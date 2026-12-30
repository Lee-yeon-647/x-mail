(() => {
  "use strict";
  const ROOT_ID = "mx-mail-root";
  if (document.getElementById(ROOT_ID)) return;
  // Hide X before the first paint; this script is injected at document_start.
  document.documentElement.classList.add("mx-mail-booting");
  const bootFailsafe = setTimeout(() => document.documentElement.classList.remove("mx-mail-booting"), 8000);
  let root, listPane, detailPane, listTitle, statusLine, faviconObserver=null, titleObserver=null;
  let currentPosts = [], currentView = "timeline", activePost = null, observer, feedEndObserver, renderQueued = false, sourceScrollFrame = 0, sourceTimelineScroller = null;
  const detailHistory = [];
  let conversationMode=false,conversationOriginalPath='',conversationRouteDepth=0,replyRequestToken=0,replyLoading=false;
  const postStore = new Map();
  const apiPostById = new Map();
  const detailLoaded = new Set();
  const REACTION_KEYS = ['liked','bookmarked','reposted'];
  // X 원본에서 확인을 기다리는 반응. 카드 객체는 렌더마다 새로 만들어지므로 '상태ID:키'로 보관한다.
  const inFlightReactions = new Map();
  // v0.9.2: timeline별 저장소 완전 분리. 키: 'forYou' | 'following' | 'list:<id>' | 'page:<path>'
  const timelineStore = {
    forYou: new Map(),
    following: new Map(),
    lists: {}
  };
  let activeTimeline = "forYou";   // Mail UI가 보여주는 타임라인
  let liveTimeline = null;         // 지금 X 화면이 실제로 보여주는 타임라인 (DOM에서 감지)
  let mergeMode = "append", followLive = true, navToken = 0, navBusy = false, refreshing = false, fillingScreen = false, noticeText = "", noticeUntil = 0;
  const CACHE_PREFIX = "mx_mail_cache_v095_", OLD_CACHE_KEY = "mx_mail_tweet_cache_v091", CACHE_LIMIT = 150;
  const loadedCaches = new Set();
  const isSavedKey = key => key === "page:/i/bookmarks" || /^page:\/[A-Za-z0-9_]+\/likes$/.test(key);
  // Gmail-style batches: keep at least 35 posts visible and stage arriving
  // posts behind a clickable banner at the top of the list.
  let batchSize = 35;
  const sleep = ms => new Promise(r => setTimeout(r, ms));
  async function waitFor(fn, timeout = 5000, step = 150) {
    const t0 = Date.now();
    while (Date.now() - t0 < timeout) { try { const v = fn(); if (v) return v; } catch (e) {} await sleep(step); }
    return null;
  }
  function storeFor(key) {
    if (key === "forYou") return timelineStore.forYou;
    if (key === "following") return timelineStore.following;
    if (!timelineStore.lists[key]) timelineStore.lists[key] = new Map();
    return timelineStore.lists[key];
  }
  const isPersisted = key => key === "forYou" || key === "following" || key.startsWith("list:");
  function saveTimelineCache(key) {
    if (!isPersisted(key)) return;
    try {
      const data = [...storeFor(key).values()].slice(0, CACHE_LIMIT).map(p => ({
        id: p.id, author: p.author, handle: p.handle, text: p.text, url: p.url, time: p.time, formattedTime: p.formattedTime,
        privateAccount: p.privateAccount, media: p.media, quote: p.quote || null, avatar: p.avatar, replyToHandle:p.replyToHandle||'', replyToId:p.replyToId||'', conversationId:p.conversationId||'', replyRootId:p.replyRootId||'', replyParentId:p.replyParentId||'', isReply:!!p.isReply, liked: p.liked, bookmarked: p.bookmarked
      }));
      localStorage.setItem(CACHE_PREFIX + key, JSON.stringify(data));
    } catch (e) {}
  }
  function loadTimelineCache(key) {
    if (loadedCaches.has(key)) return;
    loadedCaches.add(key);
    if (!isPersisted(key)) return;
    try {
      const store = storeFor(key);
      JSON.parse(localStorage.getItem(CACHE_PREFIX + key) || "[]").forEach(p => {
        if (p && p.id && (p.text || (p.media || []).length) && !store.has(p.id)) { p.media = p.media || []; p.stale = true; store.set(p.id, p); const record = apiPostById.get(statusIdOf(p)); if (record) fillReactionState(p, record); }
      });
    } catch (e) {}
  }
  // ---- 순수 병합 함수: DOM 순서를 기준으로 새 게시물만 끼워 넣고, 기존 게시물/순서는 유지 ----
  // MERGE_START
  function mergeIntoStore(store, posts, noOverlap) {
    const seen = new Set(), list = [];
    posts.forEach(p => { if (p && p.id && !seen.has(p.id)) { seen.add(p.id); list.push(p); } });
    const known = new Set(store.keys());
    const before = new Map(), after = new Map();
    let anchor = null, lead = [], added = 0;
    for (const p of list) {
      if (known.has(p.id)) {
        const cur = store.get(p.id), previousState={liked:cur.liked,bookmarked:cur.bookmarked,reposted:cur.reposted}, pending=cur.actionPending||{};
        Object.assign(cur, p);
        for(const key of ['liked','bookmarked','reposted']){if(p[key]==null)cur[key]=previousState[key];if(Object.prototype.hasOwnProperty.call(pending,key))cur[key]=pending[key];}
        cur.actionPending=pending; cur.stale = false;
        if (anchor === null && lead.length) { before.set(p.id, lead); lead = []; }
        anchor = p.id;
      } else {
        added++;
        if (anchor === null) lead.push(p);
        else { if (!after.has(anchor)) after.set(anchor, []); after.get(anchor).push(p); }
      }
    }
    if (!added) return 0;
    const out = [];
    if (lead.length && noOverlap === "prepend") out.push(...lead);
    [...store.keys()].forEach(id => {
      if (before.has(id)) out.push(...before.get(id));
      out.push(store.get(id));
      if (after.has(id)) out.push(...after.get(id));
    });
    if (lead.length && noOverlap !== "prepend") out.push(...lead);
    store.clear();
    out.forEach(p => store.set(p.id, p));
    return added;
  }
  // MERGE_END
  let visibleLimit = 35;
  let bottomFeedWorkBusy = false, initialFillComplete = false;
  const $ = (s, p=document) => p.querySelector(s);
  const $$ = (s, p=document) => [...p.querySelectorAll(s)];
  function extensionAsset(path){try{return chrome?.runtime?.id?chrome.runtime.getURL(path):'';}catch(_error){return '';}}
  function ensureGmailTabIcon(){
    const head=document.head;if(!head)return;
    const href=extensionAsset('icons/icon32.png');if(!href)return;
    let own=$('link[data-mx-gmail-favicon="true"]',head);
    if(!own){own=document.createElement('link');own.rel='icon';own.type='image/png';own.sizes='32x32';own.dataset.mxGmailFavicon='true';head.appendChild(own);}
    $$('link[rel~="icon"]',head).forEach(link=>{if(link.href!==href)link.href=href;});
    if(!faviconObserver){faviconObserver=new MutationObserver(ensureGmailTabIcon);faviconObserver.observe(head,{childList:true,subtree:true,attributes:true,attributeFilter:['href','rel']});}
  }
  function setGmailBrowserTitle(){
    const desired=detailPane&&!detailPane.classList.contains('hidden')?'Mail / Gmail':'Home / Gmail';
    if(document.title!==desired)document.title=desired;
    if(!titleObserver&&document.head){titleObserver=new MutationObserver(()=>{const current=detailPane&&!detailPane.classList.contains('hidden')?'Mail / Gmail':'Home / Gmail';if(document.title!==current)document.title=current;});titleObserver.observe(document.head,{childList:true,subtree:true,characterData:true});}
  }
  const txt = el => (el?.innerText || el?.textContent || "").replace(/\s+/g," ").trim();
  const articles = () => {
    const seen=new Set();
    return $$('article').filter(a=>{
      if(a.closest('#'+ROOT_ID)||a.parentElement?.closest('article'))return false;
      const status=$$('a[href*="/status/"]',a).map(x=>(x.getAttribute('href')||'').match(/\/status\/(\d+)/)?.[1]).find(Boolean);
      if(!status||seen.has(status))return false;
      seen.add(status);return true;
    });
  };
  const icon = name => ({inbox:'▤',bookmark:'▮',heart:'♡',user:'♙',list:'☷',search:'⌕',back:'‹',external:'↗',close:'×',refresh:'↻'}[name] || '•');
  // Material 아이콘 형태의 인라인 SVG. filled가 있으면 활성 상태에서 CSS가 바꿔 보여준다.
  const symbol=(outlined,filled)=>`<svg class="mx-ico" viewBox="0 -960 960 960" aria-hidden="true">${filled?`<path class="mx-o" d="${outlined}"/><path class="mx-f" d="${filled}"/>`:`<path d="${outlined}"/>`}</svg>`;
  const line=paths=>`<svg class="mx-ico mx-ico-line" viewBox="0 0 24 24" aria-hidden="true">${paths}</svg>`;
  const geminiPath='M12 2c.5 5.500 4.500 9.500 10 10-5.500.5-9.500 4.500-10 10-.5-5.500-4.500-9.500-10-10C7.500 11.500 11.500 7.500 12 2z';
  const geminiGlow=(id,cx,cy,color)=>`<radialGradient id="mx-gemini-${id}" gradientUnits="userSpaceOnUse" cx="${cx}" cy="${cy}" r="11"><stop offset=".25" stop-color="${color}"/><stop offset="1" stop-color="${color}" stop-opacity="0"/></radialGradient>`;
  const icons={
    menu:symbol('M120-240v-80h720v80H120Zm0-200v-80h720v80H120Zm0-200v-80h720v80H120Z'),
    search:symbol('M784-120 532-372q-30 24-69 38t-83 14q-109 0-184.5-75.5T120-580q0-109 75.5-184.5T380-840q109 0 184.5 75.5T640-580q0 44-14 83t-38 69l252 252-56 56ZM380-400q75 0 127.5-52.5T560-580q0-75-52.5-127.5T380-760q-75 0-127.5 52.5T200-580q0 75 52.5 127.5T380-400Z'),
    tune:symbol('M440-120v-240h80v80h320v80H520v80h-80Zm-320-80v-80h240v80H120Zm160-160v-80H120v-80h160v-80h80v240h-80Zm160-80v-80h400v80H440Zm160-160v-240h80v80h160v80H680v80h-80Zm-480-80v-80h400v80H120Z'),
    help:symbol('M478-240q21 0 35.5-14.5T528-290q0-21-14.5-35.5T478-340q-21 0-35.5 14.5T428-290q0 21 14.5 35.5T478-240Zm-36-154h74q0-33 7.5-52t42.5-52q26-26 41-49.5t15-56.5q0-56-41-86t-97-30q-57 0-92.5 30T342-618l66 26q5-18 22.5-39t53.5-21q32 0 48 17.5t16 38.5q0 20-12 37.5T506-526q-44 39-54 59t-10 73Zm38 314q-83 0-156-31.5T197-197q-54-54-85.5-127T80-480q0-83 31.5-156T197-763q54-54 127-85.5T480-880q83 0 156 31.5T763-763q54 54 85.5 127T880-480q0 83-31.5 156T763-197q-54 54-127 85.5T480-80Zm0-80q134 0 227-93t93-227q0-134-93-227t-227-93q-134 0-227 93t-93 227q0 134 93 227t227 93Z'),
    settings:'<svg class="mx-ico" viewBox="0 -960 960 960" aria-hidden="true"><path d="m370-80-16-128q-13-5-24.5-12T307-235l-119 50L78-375l103-78q-1-7-1-13.500v-27q0-6.500 1-13.500L78-585l110-190 119 50q11-8 23-15t24-12l16-128h220l16 128q13 5 24.500 12t22.500 15l119-50 110 190-103 78q1 7 1 13.500v27q0 6.500-2 13.500l103 78-110 190-118-50q-11 8-23 15t-24 12L590-80H370Zm70-80h79l14-106q31-8 57.500-23.500T639-327l99 41 39-68-86-65q5-14 7-29.500t2-31.500q0-16-2-31.500t-7-29.500l86-65-39-68-99 42q-22-23-48.500-38.500T533-694l-13-106h-79l-14 106q-31 8-57.500 23.500T321-633l-99-41-39 68 86 64q-5 15-7 30t-2 32q0 16 2 31t7 30l-86 65 39 68 99-42q22 23 48.500 38.500T427-266l13 106Z"/><circle cx="482" cy="-480" r="112"/></svg>',
    moon:symbol('M480-120q-150 0-255-105T120-480q0-150 105-255t255-105q14 0 27.5 1t26.5 3q-41 29-65.5 75.5T444-660q0 90 63 153t153 63q55 0 101-24.5t75-65.5q2 13 3 26.5t1 27.5q0 150-105 255T480-120Zm0-80q88 0 158-48.5T740-375q-20 5-40 8t-40 3q-123 0-209.5-86.5T364-660q0-20 3-40t8-40q-78 32-126.5 102T200-480q0 116 82 198t198 82Z'),
    sun:symbol('M480-360q50 0 85-35t35-85q0-50-35-85t-85-35q-50 0-85 35t-35 85q0 50 35 85t85 35Zm0 80q-83 0-141.5-58.5T280-480q0-83 58.5-141.5T480-680q83 0 141.5 58.5T680-480q0 83-58.5 141.5T480-280ZM200-440H40v-80h160v80Zm720 0H760v-80h160v80ZM440-760v-160h80v160h-80Zm0 720v-160h80v160h-80ZM256-650l-101-97 57-59 96 100-52 56Zm492 496-97-101 53-55 101 97-57 59Zm-98-550 97-101 59 57-100 96-56-52ZM154-212l101-97 55 53-97 101-59-57Z'),
    gemini:`<svg class="mx-gemini" viewBox="0 0 24 24" aria-hidden="true"><defs>${geminiGlow('red',12,2,'#fc413d')}${geminiGlow('yellow',2,12,'#fbbc04')}${geminiGlow('green',12,22,'#00b95c')}</defs>${['#3186ff','url(#mx-gemini-yellow)','url(#mx-gemini-green)','url(#mx-gemini-red)'].map(fill=>`<path fill="${fill}" d="${geminiPath}"/>`).join('')}</svg>`,
    apps:'<svg class="mx-ico" viewBox="0 0 24 24" aria-hidden="true"><circle cx="6" cy="6" r="2"/><circle cx="12" cy="6" r="2"/><circle cx="18" cy="6" r="2"/><circle cx="6" cy="12" r="2"/><circle cx="12" cy="12" r="2"/><circle cx="18" cy="12" r="2"/><circle cx="6" cy="18" r="2"/><circle cx="12" cy="18" r="2"/><circle cx="18" cy="18" r="2"/></svg>',
    edit:symbol('M200-200h57l391-391-57-57-391 391v57Zm-80 80v-170l528-527q12-11 26.5-17t30.5-6q16 0 31 6t26 18l55 56q12 11 17.5 26t5.5 30q0 16-5.5 30.5T817-647L290-120H120Z'),
    inbox:symbol('M200-120q-33 0-56.5-23.5T120-200v-560q0-33 23.5-56.5T200-840h560q33 0 56.5 23.5T840-760v560q0 33-23.5 56.5T760-120H200Zm0-80h560v-120H640q-30 38-71.5 59T480-240q-47 0-88.5-21T320-320H200v120Zm280-120q38 0 69-22t43-58h168v-360H200v360h168q12 36 43 58t69 22Z','M200-120q-33 0-56.5-23.5T120-200v-560q0-33 23.5-56.5T200-840h560q33 0 56.5 23.5T840-760v560q0 33-23.5 56.5T760-120H200Zm280-200q38 0 69-22t43-58h168v-360H200v360h168q12 36 43 58t69 22Z'),
    star:symbol('m354-287 126-76 126 77-33-144 111-96-146-13-58-136-58 135-146 13 111 97-33 143ZM233-120l65-281L80-590l288-25 112-265 112 265 288 25-218 189 65 281-247-149-247 149Z','M233-120l65-281L80-590l288-25 112-265 112 265 288 25-218 189 65 281-247-149-247 149Z'),
    clock:symbol('m612-292 56-56-148-148v-184h-80v216l172 172ZM480-80q-83 0-156-31.5T197-197q-54-54-85.5-127T80-480q0-83 31.5-156T197-763q54-54 127-85.5T480-880q83 0 156 31.5T763-763q54 54 85.5 127T880-480q0 83-31.5 156T763-197q-54 54-127 85.5T480-80Zm0-80q133 0 226.5-93.5T800-480q0-133-93.5-226.5T480-800q-133 0-226.5 93.5T160-480q0 133 93.5 226.5T480-160Z','m612-292 56-56-148-148v-184h-80v216l172 172ZM480-80q-83 0-156-31.5T197-197q-54-54-85.5-127T80-480q0-83 31.5-156T197-763q54-54 127-85.5T480-880q83 0 156 31.5T763-763q54 54 85.5 127T880-480q0 83-31.5 156T763-197q-54 54-127 85.5T480-80Z'),
    send:symbol('M120-160v-640l760 320-760 320Zm80-120 474-200-474-200v140l240 60-240 60v140Z','M120-160v-240l320-80-320-80v-240l760 320-760 320Z'),
    file:symbol('M240-80q-33 0-56.5-23.5T160-160v-640q0-33 23.5-56.5T240-880h320l240 240v480q0 33-23.5 56.5T720-80H240Zm280-520v-200H240v640h480v-440H520Z','M240-80q-33 0-56.5-23.5T160-160v-640q0-33 23.5-56.5T240-880h320l240 240v480q0 33-23.5 56.5T720-80H240Zm280-520h200L520-800v200Z'),
    bag:symbol('M240-80q-33 0-56.5-23.5T160-160v-480q0-33 23.5-56.5T240-720h80q0-66 47-113t113-47q66 0 113 47t47 113h80q33 0 56.5 23.5T800-640v480q0 33-23.5 56.5T720-80H240Zm0-80h480v-480h-80v80q0 17-11.5 28.5T600-520q-17 0-28.5-11.5T560-560v-80H400v80q0 17-11.5 28.5T360-520q-17 0-28.5-11.5T320-560v-80h-80v480Zm160-560h160q0-33-23.5-56.5T480-800q-33 0-56.5 23.5T400-720Z'),
    important:line('<path d="m4 6 6 6-6 6M12 6l6 6-6 6"/>'),
    scheduled:line('<path d="M10 17.5 3 20v-6.5L10 12l-7-1.5V4l17 7"/><circle cx="17" cy="17" r="4.5"/><path d="M17 15v2.2l1.5.9"/>'),
    allmail:line('<path d="M6 5h13a2 2 0 0 1 2 2v9"/><rect x="3" y="8" width="15" height="11" rx="1.5"/><path d="m3.500 9 7 5 7-5"/>'),
    spam:line('<path d="M8 3h8l5 5v8l-5 5H8l-5-5V8zM12 7.500V13M12 16.400v.2"/>'),
    unsubscribe:line('<path d="M12 18H4.500A1.500 1.500 0 0 1 3 16.500v-10A1.500 1.500 0 0 1 4.500 5h15A1.500 1.500 0 0 1 21 6.500V12M3.500 6l8.500 6.500L20.500 6M15 18h7"/>'),
    chevron:symbol('M480-345 240-585l56-56 184 184 184-184 56 56-240 240Z'),
    next:symbol('M504-480 320-664l56-56 240 240-240 240-56-56 184-184Z'),
    prev:symbol('M560-240 320-480l240-240 56 56-184 184 184 184-56 56Z'),
    plus:symbol('M440-440H200v-80h240v-240h80v240h240v80H520v240h-80v-240Z'),
    list:symbol('M280-600v-80h560v80H280Zm0 160v-80h560v80H280Zm0 160v-80h560v80H280ZM160-600q-17 0-28.5-11.5T120-640q0-17 11.5-28.5T160-680q17 0 28.5 11.5T200-640q0 17-11.5 28.5T160-600Zm0 160q-17 0-28.5-11.5T120-480q0-17 11.5-28.5T160-520q17 0 28.5 11.5T200-480q0 17-11.5 28.5T160-440Zm0 160q-17 0-28.5-11.5T120-320q0-17 11.5-28.5T160-360q17 0 28.5 11.5T200-320q0 17-11.5 28.5T160-280Z'),
    box:symbol('M200-120q-33 0-56.5-23.5T120-200v-560q0-33 23.5-56.5T200-840h560q33 0 56.5 23.5T840-760v560q0 33-23.5 56.5T760-120H200Zm0-80h560v-560H200v560Z'),
    caret:symbol('M480-360 280-560h400L480-360Z'),
    reload:'<svg class="mx-ico" viewBox="0 0 24 24" aria-hidden="true"><path d="M17.650 6.350A7.958 7.958 0 0 0 12 4c-4.420 0-7.990 3.580-7.990 8s3.570 8 7.990 8c3.730 0 6.840-2.550 7.730-6h-2.080A5.990 5.990 0 0 1 12 18c-3.310 0-6-2.690-6-6s2.690-6 6-6c1.660 0 3.140.69 4.220 1.780L13 11h7V4z"/></svg>',
    more:symbol('M480-160q-33 0-56.5-23.5T400-240q0-33 23.5-56.5T480-320q33 0 56.5 23.5T560-240q0 33-23.5 56.5T480-160Zm0-240q-33 0-56.5-23.5T400-480q0-33 23.5-56.5T480-560q33 0 56.5 23.5T560-480q0 33-23.5 56.5T480-400Zm0-240q-33 0-56.5-23.5T400-720q0-33 23.5-56.5T480-800q33 0 56.5 23.5T560-720q0 33-23.5 56.5T480-640Z'),
    tag:symbol('M856-390 570-104q-12 12-27 18t-30 6q-15 0-30-6t-27-18L103-457q-11-11-17-25.5T80-513v-287q0-33 23.5-56.5T160-880h287q16 0 31 6.5t26 17.5l352 353q12 12 17.5 27t5.5 30q0 15-5.5 29.5T856-390ZM513-160l286-286-353-354H160v286l353 354ZM260-640q25 0 42.5-17.5T320-700q0-25-17.5-42.5T260-760q-25 0-42.5 17.5T200-700q0 25 17.5 42.5T260-640Z','M856-390 570-104q-12 12-27 18t-30 6q-15 0-30-6t-27-18L103-457q-11-11-17-25.5T80-513v-287q0-33 23.5-56.5T160-880h287q16 0 31 6.5t26 17.5l352 353q12 12 17.5 27t5.5 30q0 15-5.5 29.5T856-390ZM260-640q25 0 42.5-17.5T320-700q0-25-17.5-42.5T260-760q-25 0-42.5 17.5T200-700q0 25 17.5 42.5T260-640Z'),
    people:symbol('M40-160v-112q0-34 17.5-62.5T104-378q62-31 126-46.5T360-440q66 0 130 15.5T616-378q29 15 46.5 43.5T680-272v112H40Zm720 0v-120q0-44-24.5-84.5T666-434q51 6 96 20.5t84 35.5q36 20 55 44.5t19 53.5v120H760ZM360-480q-66 0-113-47t-47-113q0-66 47-113t113-47q66 0 113 47t47 113q0 66-47 113t-113 47Zm400-160q0 66-47 113t-113 47q-11 0-28-2.5t-28-5.5q27-32 41.5-71t14.5-81q0-42-14.5-81T544-792q14-5 28-6.5t28-1.5q66 0 113 47t47 113ZM120-240h480v-32q0-11-5.5-20T580-306q-54-27-109-40.5T360-360q-56 0-111 13.5T140-306q-9 5-14.5 14t-5.5 20v32Zm240-320q33 0 56.5-23.5T440-640q0-33-23.5-56.5T360-720q-33 0-56.5 23.5T280-640q0 33 23.5 56.5T360-560Z'),
    info:symbol('M440-280h80v-240h-80v240Zm40-320q17 0 28.5-11.5T520-640q0-17-11.5-28.5T480-680q-17 0-28.5 11.5T440-640q0 17 11.5 28.5T480-600Zm0 520q-83 0-156-31.5T197-197q-54-54-85.5-127T80-480q0-83 31.5-156T197-763q54-54 127-85.5T480-880q83 0 156 31.5T763-763q54 54 85.5 127T880-480q0 83-31.5 156T763-197q-54 54-127 85.5T480-80Zm0-80q134 0 227-93t93-227q0-134-93-227t-227-93q-134 0-227 93t-93 227q0 134 93 227t227 93Z'),
    calendar:'<svg viewBox="0 0 24 24" aria-hidden="true"><rect x="3" y="3" width="18" height="18" rx="3.500" fill="#3186ff"/><text x="12" y="16" font-size="11" font-weight="700" text-anchor="middle" fill="#fff">31</text></svg>',
    keep:'<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="10" r="8" fill="#fcc010"/><path fill="#f29900" d="M8.500 16h7v3a3.500 3.500 0 0 1-7 0z"/><rect x="10" y="15" width="4" height="2" rx="1" fill="#fff"/></svg>',
    tasks:'<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="10" fill="#3186ff"/><path d="m7.500 12.500 3 3 6-6.500" fill="none" stroke="#fff" stroke-width="2"/></svg>',
    contacts:'<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="6.500" r="4" fill="#3186ff"/><rect x="4" y="12.500" width="16" height="9.500" rx="4.500" fill="#4a7dfc"/></svg>',
    minimize:symbol('M240-120v-80h480v80H240Z'),
    expand:symbol('M120-120v-320h80v184l504-504H520v-80h320v320h-80v-184L256-200h184v80H120Z'),
    shrink:symbol('m136-80-56-56 264-264H160v-80h320v320h-80v-184L136-80Zm344-400v-320h80v184l264-264 56 56-264 264h184v80H480Z'),
    close:symbol('m256-200-56-56 224-224-224-224 56-56 224 224 224-224 56 56-224 224 224 224-56 56-224-224-224 224Z'),
    format:'<svg class="mx-ico" viewBox="0 0 24 24" aria-hidden="true"><text x="12" y="18.500" font-size="18" text-anchor="middle" font-family="Arial">Aa</text></svg>',
    magic:line('<path d="m6 20 .8-3.300L16 7.500l2.500 2.500-9.200 9.200zM14 9.500l2.500 2.500"/><path class="mx-solid" d="m6 2 1.100 2.900L10 6 7.100 7.100 6 10 4.900 7.100 2 6l2.900-1.100z"/>'),
    attach:symbol('M720-330q0 104-73 177T470-80q-104 0-177-73t-73-177v-370q0-75 52.5-127.5T400-880q75 0 127.5 52.5T580-700v350q0 46-32 78t-78 32q-46 0-78-32t-32-78v-370h80v370q0 13 8.5 21.5T470-320q13 0 21.5-8.5T500-350v-350q-1-42-29.5-71T400-800q-42 0-71 29t-29 71v370q-1 71 49 120.5T470-160q70 0 119-49.5T640-330v-390h80v390Z'),
    link:symbol('M440-280H280q-83 0-141.5-58.5T80-480q0-83 58.5-141.5T280-680h160v80H280q-50 0-85 35t-35 85q0 50 35 85t85 35h160v80ZM320-440v-80h320v80H320Zm200 160v-80h160q50 0 85-35t35-85q0-50-35-85t-85-35H520v-80h160q83 0 141.5 58.5T880-480q0 83-58.5 141.5T680-280H520Z'),
    emoji:symbol('M620-520q25 0 42.5-17.5T680-580q0-25-17.5-42.5T620-640q-25 0-42.5 17.5T560-580q0 25 17.5 42.5T620-520Zm-280 0q25 0 42.5-17.5T400-580q0-25-17.5-42.5T340-640q-25 0-42.5 17.5T280-580q0 25 17.5 42.5T340-520Zm140 260q68 0 123.5-38.5T684-400H276q25 63 80.5 101.5T480-260Zm0 180q-83 0-156-31.5T197-197q-54-54-85.5-127T80-480q0-83 31.5-156T197-763q54-54 127-85.5T480-880q83 0 156 31.5T763-763q54 54 85.5 127T880-480q0 83-31.5 156T763-197q-54 54-127 85.5T480-80Zm0-80q134 0 227-93t93-227q0-134-93-227t-227-93q-134 0-227 93t-93 227q0 134 93 227t227 93Z'),
    drive:line('<path d="M10.300 4.500q1.700-2 3.400 0l7.500 12.700q.8 2.300-1.700 2.300h-15q-2.500 0-1.700-2.300zM12 10l3.500 6h-7z"/>'),
    photo:symbol('M200-120q-33 0-56.5-23.5T120-200v-560q0-33 23.5-56.5T200-840h560q33 0 56.5 23.5T840-760v560q0 33-23.5 56.5T760-120H200Zm0-80h560v-560H200v560Zm40-80h480L570-480 450-320l-90-120-120 160Z'),
    lock:line('<path d="M12 20H6q-1 0-1-1v-8q0-1 1-1h10q1 0 1 1M8 10V7a3 3 0 0 1 6 0v3"/><circle class="mx-solid" cx="17" cy="17" r="4.500"/><path class="mx-cut" d="M17 15v2.200l1.500.9"/>'),
    pen:line('<path d="m5 19.500.8-3.800 9-9 3 3-9 9z"/><path class="mx-solid" d="m13.500 6 2.300-2.300q.8-.8 1.700 0l2.300 2.300q.8.9 0 1.700L17.500 10z"/>'),
    trash:symbol('M280-120q-33 0-56.5-23.5T200-200v-520h-40v-80h200v-40h240v40h200v80h-40v520q0 33-23.5 56.5T680-120H280Zm400-600H280v520h400v-520ZM360-280h80v-360h-80v360Zm160 0h80v-360h-80v360Z')
  };
  // 목록 전용 날짜. 올해는 'M월 D일', 다른 해는 연도를 붙인다.
  function formatListDate(value,fallback=''){
    const date=new Date(value||NaN);
    if(Number.isNaN(date.getTime()))return fallback;
    const monthDay=`${date.getMonth()+1}월 ${date.getDate()}일`;
    return date.getFullYear()===new Date().getFullYear()?monthDay:`${String(date.getFullYear()).slice(2)}. ${date.getMonth()+1}. ${date.getDate()}.`;
  }
  function fillListCells(sender,date,post){
    sender.textContent=post.author||'알 수 없는 사용자';sender.title=post.handle||'';
    date.textContent=formatListDate(post.time,post.formattedTime||'');date.title=post.formattedTime||'';
  }
  // 네트워크 데이터가 행의 보낸 사람·날짜를 고친 직후 목록 형식으로 다시 맞춘다(등록 순서상 뒤에 실행).
  function reformatListRows(event){
    if(event.source!==window||event.origin!==location.origin||event.data?.source!=='gmail-x-reply-data-v1'||!listPane)return;
    for(const row of $$('.mx-row[data-post-id]',listPane)){
      const sender=$('.mx-sender-name',row),date=$('.mx-date-col',row);
      if(row.__gxPost&&sender&&date)fillListCells(sender,date,row.__gxPost);
    }
  }
  function authorOfNameBox(box) {
    const links = box ? $$('a[href]', box) : [];
    let display='', handle='';
    for (const a of links) { const t=txt(a), h=a.getAttribute('href')||''; if (h.startsWith('/') && !h.startsWith('/status/') && !h.startsWith('/i/')) { if(t.startsWith('@')) handle=t; else if(t && !display&&!/^알 수 없는 사용자$/i.test(t)) display=t; } }
    const boxText=txt(box);
    if (!handle) handle=(boxText.match(/@[A-Za-z0-9_]+/)||[])[0]||'';
    if(!display&&box){
      display=$$('span',box).map(txt).find(value=>value&&!value.startsWith('@')&&!/^알 수 없는 사용자$/.test(value)&&!/^\d+[분시간일주년]/.test(value))||'';
    }
    // X often renders quoted-post author labels as nested spans without
    // profile links. Recover the display name from the visible label text.
    if(!display&&handle){
      const at=boxText.indexOf(handle);
      display=(at>=0?boxText.slice(0,at):boxText).replace(/[·•|,\s]+$/,'').replace(/^(?:재게시|리포스트|답글|게시물)\s*/,'').trim();
    }
    const cleanHandle=(handle||'').match(/@[A-Za-z0-9_]+/)?.[0]||((links.map(a=>a.getAttribute('href')||'').find(h=>/^\/[A-Za-z0-9_]+$/.test(h))||'').slice(1));
    let rawName=display||'';
    if(!rawName&&cleanHandle){
      const handleTextFallback=cleanHandle.replace(/^@/,'');
      rawName=boxText.replace(cleanHandle,'').replace(handleTextFallback,'').replace(/[·•|,\s]+/g,' ').trim();
    }
    const handleText=cleanHandle.replace(/^@/,''), cleanName=(handleText&&rawName.toLowerCase().endsWith(handleText.toLowerCase())?rawName.slice(0,-handleText.length):rawName).replace(/\s*@+[A-Za-z0-9_]+\s*$/,'').replace(/[·•|,\s]+$/,'').trim()||'알 수 없는 사용자';
    return {display:cleanName,handle:cleanHandle?`@${cleanHandle.replace(/^@/,'')}`:'',box};
  }
  function authorOf(article) { return authorOfNameBox($('[data-testid="User-Name"]', article)); }
  function postUrl(article) { const a=$$('a[href*="/status/"]',article).find(x=>/\/status\/\d+/.test(x.getAttribute('href')||'')); return a ? new URL(a.getAttribute('href'),location.origin).href : location.href; }
  function timestamp(article) { const t=$('time',article); return t?.getAttribute('datetime') || txt(t); }
  function formatTime(v) { if(!v)return ''; const d=new Date(v); if(Number.isNaN(d.getTime()))return v; return d.toLocaleString('ko-KR',{year:'numeric',month:'numeric',day:'numeric',hour:'numeric',minute:'2-digit'}); }
  function statusIdOf(post){return String(post?.id||post?.url||'').match(/status\/(\d+)/)?.[1]||'';}
  function apiRecordToPost(record){
    const handle=record.handle||'';
    const url=`${location.origin}/${handle.replace(/^@/,'')||'i'}/status/${record.id}`;
    const state=key=>inFlightReactions.get(`${record.id}:${key}`)??record[key]??null;
    return {id:url,url,author:record.author||'알 수 없는 사용자',handle,text:record.text||'',time:record.time||'',formattedTime:formatTime(record.time),privateAccount:!!record.protectedAccount,media:record.media||[],quote:null,avatar:record.avatar||'',source:null,replyToHandle:record.replyToHandle?`@${record.replyToHandle.replace(/^@/,'')}`:'',replyToId:record.replyToId||'',conversationId:record.conversationId||'',isReply:!!record.replyToId,liked:state('liked'),bookmarked:state('bookmarked'),reposted:state('reposted'),repostText:''};
  }
  function apiRepliesFor(parentId,parentPost){
    parentId=String(parentId||'');if(!parentId)return [];
    const rootRecord=apiPostById.get(parentId);
    const conversationId=String(rootRecord?.conversationId||parentPost?.conversationId||parentId);
    const isConversationRoot=conversationId===parentId;
    // Match the working network implementation: exclude posts seen only inside
    // quote/repost payloads, but retain a quoted status when X also returned it
    // as an independent TweetDetail item.
    const quotedIds=new Set();for(const item of apiPostById.values())if(item.quotedId)quotedIds.add(String(item.quotedId));
    const records=[...apiPostById.values()].filter(record=>!record.embedded&&!(quotedIds.has(String(record.id))&&!record.viaDetail));
    // Resolve the thread exclusively from X's status-ID reply edges. A fixed-
    // point walk handles payloads where a reply arrives before its parent.
    const included=new Set();let changed=true;
    while(changed){
      changed=false;
      for(const record of records){
        const id=String(record.id||''),replyToId=String(record.replyToId||'');
        if(!id||id===parentId||!replyToId||included.has(id))continue;
        if(replyToId===parentId||included.has(replyToId)){included.add(id);changed=true;}
      }
    }
    // conversation_id equals the root status ID on root pages. It preserves
    // other users' branches if X omits an intermediate reply from this payload.
    if(isConversationRoot)for(const record of records){
      if(String(record.id)!==parentId&&String(record.conversationId||'')===conversationId&&record.replyToId)included.add(String(record.id));
    }
    return records.filter(record=>included.has(String(record.id))).map(apiRecordToPost);
  }
  function apiReplyDescendsFrom(postId,parentId){
    let cursor=apiPostById.get(String(postId)),seen=new Set();
    while(cursor?.replyToId&&!seen.has(cursor.id)){
      if(String(cursor.replyToId)===String(parentId))return true;
      seen.add(cursor.id);cursor=apiPostById.get(String(cursor.replyToId));
    }
    return false;
  }
  function receiveReplyNetworkData(event){
    if(event.source!==window||event.origin!==location.origin||event.data?.source!=='gmail-x-reply-data-v1'||!Array.isArray(event.data.records))return;
    const detailArrived=event.data.op==='TweetDetail';
    if(detailArrived&&/^\d{1,30}$/.test(String(event.data.focalId||'')))detailLoaded.add(String(event.data.focalId));
    let changed=detailArrived;
    for(const record of event.data.records){
      if(!record||!/^\d{1,30}$/.test(String(record.id||'')))continue;
      const previous=apiPostById.get(String(record.id));
      for(const key of REACTION_KEYS)record[key]=record[key]??previous?.[key]??null;
      apiPostById.set(String(record.id),record);changed=true;
      for(const [key,store] of [['posts',postStore],['forYou',timelineStore.forYou],['following',timelineStore.following],...Object.entries(timelineStore.lists).map(([name,value])=>[name,value])]){
        for(const post of store.values())if(statusIdOf(post)===String(record.id)){
          if(record.author&&record.author!=='알 수 없는 사용자')post.author=record.author;
          if(record.handle)post.handle=record.handle;
          if(record.avatar)post.avatar=record.avatar;
          if(record.time){post.time=record.time;post.formattedTime=formatTime(record.time);}
          // 정리된 본문은 더 짧아질 수 있어, 이전 API 본문을 그대로 쓰던 게시물은 길이와 무관하게 갱신한다.
          if((record.text&&record.text.length>(post.text||'').length)||(previous&&post.text===previous.text))post.text=record.text;
          if(record.media?.length)post.media=record.media;
          // A missing/partial X user object may report `false` even though
          // the rendered tweet exposes the protected-account marker. Keep
          // either positive signal instead of letting false override true.
          post.privateAccount=!!post.privateAccount||!!record.protectedAccount;
          fillReactionState(post,record);
          post.conversationId=record.conversationId||post.conversationId||'';
          if(record.replyToId){post.replyToId=String(record.replyToId);post.replyToHandle=record.replyToHandle?`@${record.replyToHandle.replace(/^@/,'')}`:(post.replyToHandle||'');post.isReply=true;markReplyInList(post.id,post,record.conversationId||record.replyToId);}
          const row=$$('.mx-row[data-post-id]',listPane||root).find(item=>item.dataset.postId===post.id);
          if(row){const sender=row.querySelector('.mx-sender-name'),date=row.querySelector('.mx-date-col'),avatar=row.querySelector('.mx-row-avatar'),message=row.querySelector('.mx-message-col');row.classList.toggle('mx-protected',!!post.privateAccount);if(sender)sender.textContent=`${post.author||'알 수 없는 사용자'} (${post.handle||''})`.replace(/\(\)/g,'').trim();if(date)date.textContent=post.formattedTime||'';if(avatar&&post.avatar)avatar.src=post.avatar;if(message&&(record.text||record.media?.length))fillMessageCell(message,post);}
          if(isPersisted(key))saveTimelineCache(key);
        }
      }
      if(activePost&&statusIdOf(activePost)===String(record.id)){
        if(record.author&&record.author!=='알 수 없는 사용자')activePost.author=record.author;
        if(record.handle)activePost.handle=record.handle;
        if(record.avatar)activePost.avatar=record.avatar;
        if(record.replyToId)activePost.replyToId=String(record.replyToId);
        fillReactionState(activePost,record);
      }
    }
    if(changed&&root&&!root.classList.contains('mx-hidden'))setTimeout(()=>{
      const section=detailPane?.querySelector('.mx-reply-thread');
      if(activePost&&section&&!detailPane.classList.contains('hidden'))renderReplyItems(section,activePost,replyPostsFor(activePost),replyLoading);
      const ancestorSection=detailPane?.querySelector('.mx-ancestor-thread');
      if(activePost&&ancestorSection&&!detailPane.classList.contains('hidden'))renderAncestorItems(ancestorSection,activePost,replyLoading);
      if(activePost&&statusIdOf(activePost)===String(apiPostById.get(statusIdOf(activePost))?.id||'')){
        const name=detailPane?.querySelector('.mx-author-line strong'),handle=detailPane?.querySelector('.mx-author-line .mx-handle');
        if(name)name.textContent=activePost.author||'알 수 없는 사용자';
        if(handle)handle.textContent=`<${activePost.handle||'@unknown'}>`;
      }
    },0);
  }
  function protectedAccount(article, box) { const nodes=$$('[aria-label]',box||article); return /protected|private|비공개|잠긴 계정/i.test(nodes.map(n=>n.getAttribute('aria-label')||'').join(' ')); }
  function getCurrentUsername() { const me=$('a[data-testid="AppTabBar_Profile_Link"]'), mh=me?.getAttribute('href')||''; if(/^\/[A-Za-z0-9_]+$/.test(mh)) return mh.slice(1); const sw=txt($('[data-testid="SideNav_AccountSwitcher_Button"]')).match(/@([A-Za-z0-9_]+)/); if(sw) return sw[1]; const p=$$('a[href^="/"]').find(a=>/^\/[A-Za-z0-9_]+$/.test(a.getAttribute('href')||'') && txt(a)); return p?.getAttribute('href').slice(1)||'i'; }
  function replyTargetFromText(articleText,bodyText=''){
    const full=(articleText||'').replace(/\r/g,'');
    const body=(bodyText||'').trim();
    const at=body?full.indexOf(body):-1;
    // X places an explicit "Replying to @handle" label before the tweet
    // body. Never scan the body itself: ordinary posts may mention "reply"
    // or start with @handle without being replies to the opened post.
    const prefix=at>=0?full.slice(0,at):full.slice(0,180);
    return replyHandleFromMetadata(prefix);
  }
  function replyHandleFromMetadata(value=''){
    const text=(value||'').replace(/\s+/g,' ');
    // Korean X copy can put the handle before the phrase ("@name 님에게
    // 보내는 답글") or after it ("답글 대상: @name"). English uses the
    // reverse order. Accept both without looking inside the tweet body.
    const patterns=[
      /@([A-Za-z0-9_]+)\s*(?:님\s*)?에게\s*(?:보내는|작성한|남긴)?\s*답글/i,
      /(?:replying\s+to|reply\s+to|답글(?:을|에|이)?(?:\s*대상)?|답글을\s*남김|에게\s*보내는\s*답글)[\s\S]{0,140}?@([A-Za-z0-9_]+)/i
    ];
    for(const pattern of patterns){const match=text.match(pattern);if(match)return match[1].toLowerCase();}
    return '';
  }
  function replyTargetFromArticle(article,bodyNode){
    const hints=$$('[aria-label],[data-testid]',article).map(node=>`${node.getAttribute('aria-label')||''} ${node.getAttribute('data-testid')||''}`).filter(value=>/reply|답글/i.test(value)).join('\n');
    const fromHints=replyTargetFromText(hints);if(fromHints)return fromHints;
    // X can place its “Replying to” line after the tweet body in the article
    // text, so inspect the remaining metadata after removing the actual tweet
    // and any quoted card. This avoids mistaking ordinary body mentions for
    // relationship metadata.
    if(article){const clone=article.cloneNode(true);clone.querySelectorAll('[data-testid="tweetText"],[data-testid="quoteTweet"],div[lang],video,button').forEach(node=>node.remove());const metadata=clone.innerText||clone.textContent||'';const fromMetadata=replyHandleFromMetadata(metadata);if(fromMetadata)return fromMetadata;}
    return replyTargetFromText(article?.innerText||'',bodyNode?.innerText||'');
  }
  function leadingMentionHandle(post){
    const firstLine=normalizePostText(post?.text||'').split(/\r?\n/,1)[0]||'';
    return firstLine.match(/^\s*@([A-Za-z0-9_]+)(?![A-Za-z0-9_])/i)?.[1]?.toLowerCase()||'';
  }
  function conversationScope(){
    const primary=$('[data-testid="primaryColumn"]');
    if(primary&&primary.getClientRects().length)return primary;
    const main=$('main');
    return main||document.body;
  }
  function morePostsMarker(scope=document.body){
    const label=/(?:게시물\s*더\s*찾아보기|더\s*많은\s*게시물|more\s+posts|more\s+from)/i;
    return $$('*',scope).filter(node=>!node.closest('#'+ROOT_ID)&&node.getClientRects().length&&label.test(txt(node))&&![...node.children].some(child=>label.test(txt(child))))
      .sort((a,b)=>txt(a).length-txt(b).length)[0]||null;
  }
  function markReplyInList(id,candidate,parentId){
    if(candidate){candidate.isReply=true;candidate.replyRootId=parentId;}
    postStore.set(id,candidate||postStore.get(id));
    for(const [key,store] of [['forYou',timelineStore.forYou],['following',timelineStore.following],...Object.entries(timelineStore.lists).map(([key,value])=>[key,value])])if(store.has(id)){const saved=store.get(id);saved.isReply=true;saved.replyRootId=parentId;if(candidate?.replyParentId)saved.replyParentId=candidate.replyParentId;if(isPersisted(key))saveTimelineCache(key);}
    const row=$$('.mx-row[data-post-id]',listPane||root).find(item=>item.dataset.postId===id),select=row?.querySelector('.mx-select-col');
    if(select&&!select.querySelector('.mx-row-reply-arrow')){const arrow=document.createElement('img');arrow.className='mx-row-reply-arrow';arrow.src=extensionAsset('icons/reply-arrow.png');arrow.alt='답글';arrow.title='답글 게시물';select.replaceChildren(arrow);}
  }
  function liveStatusArticle(statusId,scope=document){
    if(!statusId)return null;
    const matches=$$('article',scope).filter(article=>!article.closest('#'+ROOT_ID)&&!article.closest('[data-testid="quoteTweet"]')&&$$('a[href*="/status/"]',article).some(link=>{
      const linkedId=(link.getAttribute('href')||'').match(/\/status\/(\d+)/)?.[1];
      return linkedId===statusId&&link.closest('article')===article;
    }));
    return matches.sort((a,b)=>a.querySelectorAll('article').length-b.querySelectorAll('article').length)[0]||null;
  }
  function readPost(article,index) {
    const textNode=$('[data-testid="tweetText"]',article)||$$('div[lang]',article)[0];
    const a=authorOf(article),url=postUrl(article),networkRecord=apiPostById.get((url.match(/status\/(\d+)/)||[])[1]||''),text=normalizePostText((textNode?.innerText||networkRecord?.text||'').trim());
    const replyToHandle=networkRecord?.replyToHandle?`@${networkRecord.replyToHandle.replace(/^@/,'')}`:replyTargetFromArticle(article,textNode);
    const quoteWrapper=$('[data-testid="quoteTweet"]',article)||null;
    const parentStatus=(url.match(/\/status\/(\d+)/)||[])[1]||'';
    const allTweetText=$$('[data-testid="tweetText"]',article);
    let quoteBox=quoteWrapper;
    let quoteTextNode=quoteBox?($('[data-testid="tweetText"]',quoteBox)||$$('div[lang]',quoteBox)[0]):allTweetText.find(node=>node!==textNode);
    if(!quoteBox&&quoteTextNode){
      const nameBoxes=$$('[data-testid="User-Name"]',article);
      const quoteNameBox=nameBoxes.filter(box=>box!==a.box&&!!(box.compareDocumentPosition(quoteTextNode)&Node.DOCUMENT_POSITION_FOLLOWING)).pop();
      let node=quoteTextNode.parentElement;
      while(node&&node!==article){
        const ownStatus=$$('a[href*="/status/"]',node).map(link=>(link.getAttribute('href')||'').match(/\/status\/(\d+)/)?.[1]).find(id=>id&&id!==parentStatus);
        if(ownStatus&&quoteNameBox&&node.contains(quoteNameBox)){quoteBox=node;break;}
        node=node.parentElement;
      }
      // Even when X omits a status link in its quote markup, isolate the
      // smallest wrapper shared by the quoted author and quoted text without
      // including the parent tweet's text. Text-only quotes still render.
      if(!quoteBox&&quoteNameBox){
        node=quoteTextNode.parentElement;
        while(node&&node!==article){if(node.contains(quoteNameBox)&&!node.contains(textNode)){quoteBox=node;break;}node=node.parentElement;}
      }
    }
    // v0.8 media parser: extract only media belonging to this tweet and normalize X image variants.
    const media=[]; const mediaSeen=new Set();
    const normalizeMedia = (src) => {
      try {
        const u = new URL(src, location.href);
        if (u.hostname.includes('pbs.twimg.com')) {
          u.search = '?format=jpg&name=large';
        }
        return u.href;
      } catch(e) { return src; }
    };
    $$('[data-testid="tweetPhoto"], [data-testid="videoPlayer"], video', article).forEach(box=>{
      // Do not attribute the quoted tweet's attachments to the quoting tweet.
      if(quoteBox&&quoteBox!==article&&quoteBox.contains(box))return;
      const video = box.matches('video') ? box : $('video', box);
      if(video){
        const src = video.currentSrc || video.src || $('source',video)?.src;
        if(src){
          const key='v:'+src;
          if(!mediaSeen.has(key)){ mediaSeen.add(key); media.push({type:'video',src,poster:video.poster||''}); }
        }
        return;
      }
      const img=$('img',box);
      if(img){
        const src=normalizeMedia(img.currentSrc || img.src);
        const key='i:'+src.split('?')[0];
        if(src && !mediaSeen.has(key)){
          mediaSeen.add(key);
          media.push({type:'image',src,alt:img.alt||''});
        }
      }
    });
    const avatar=$$('img',a.box||article).find(img=>/profile_images|profile_banners/.test(img.src||'')) || $$('img',article).find(img=>/profile_images/.test(img.src||''));
    const like=$('[data-testid="like"]',article), unlike=$('[data-testid="unlike"]',article), bookmark=$('[data-testid="bookmark"]',article), unbookmark=$('[data-testid="removeBookmark"]',article);
    const context=$('[data-testid="socialContext"]',article), contextText=txt(context);
    const rtLink=$$('a[href^="/"]',context||article).find(x=>/^\/[A-Za-z0-9_]+$/.test(x.getAttribute('href')||''));
    const rtHandle=rtLink?.getAttribute('href')?.slice(1)||'';
    const rtName=(contextText.replace(/(?:reposted|retweeted|재게시(?:함|했습니다|했어요)?|리포스트(?:함|했습니다|했어요)?|리트윗(?:함|했습니다|했어요)?|님이|했습니다|했어요|함)/gi,'').replace(rtHandle,'').trim()||txt(rtLink));
    const isRepost=!!context&&/repost|retweet|재게시|리포스트|리트윗/i.test(contextText);
    const repostText=isRepost?(rtHandle?`${rtName||txt(rtLink)} (@${rtHandle})`:rtName):'';
    // X embeds quoted posts inside the parent tweet. Keep the embedded post
    // metadata separate so the detail view can render it as a connected card.
    let quote=null;
    if(quoteTextNode){
      const quoteNameBox=quoteBox? $('[data-testid="User-Name"]',quoteBox) : $$('[data-testid="User-Name"]',article).filter(box=>box!==a.box&&!!(box.compareDocumentPosition(quoteTextNode)&Node.DOCUMENT_POSITION_FOLLOWING)).pop();
      const quoteAuthor=quoteBox?authorOf(quoteBox):(quoteNameBox?authorOfNameBox(quoteNameBox):{display:'원본 게시물',handle:''});
      const quoteStatusLink=$$('a[href*="/status/"]',quoteBox||article).find(a=>{const id=(a.getAttribute('href')||'').match(/\/status\/(\d+)/)?.[1];return id&&id!==parentStatus;});
      const quoteUrl=quoteStatusLink?new URL(quoteStatusLink.getAttribute('href'),location.origin).href:'';
      const quoteTime=quoteBox?timestamp(quoteBox):'';
      const quoteAvatar=(quoteBox?$$('img',quoteBox):quoteNameBox?$$('img',quoteNameBox):[]).find(img=>/profile_images/.test(img.src||''));
      if(/^알 수 없는 사용자$/.test(quoteAuthor.display)&&quoteAvatar?.alt){const avatarName=quoteAvatar.alt.replace(/(?:의 )?프로필 사진|['’]s profile picture/ig,'').trim();if(avatarName&&!/^알 수 없는 사용자$/.test(avatarName))quoteAuthor.display=avatarName;}
      const quoteMedia=[];
      if(quoteBox&&quoteBox!==article)$$('[data-testid="tweetPhoto"] img, [data-testid="videoPlayer"] video, video',quoteBox).forEach(el=>{
        if(el.matches('video')){const src=el.currentSrc||el.src||$('source',el)?.src;if(src)quoteMedia.push({type:'video',src,poster:el.poster||''});}
        else {const src=normalizeMedia(el.currentSrc||el.src);if(src&&!quoteMedia.some(m=>m.src===src))quoteMedia.push({type:'image',src,alt:el.alt||''});}
      });
      const quotedText=normalizePostText((quoteTextNode?.innerText||'').trim());
      // DOM 동영상은 blob: 주소이거나 아직 없을 수 있어, 본문 게시물처럼 API 미디어를 우선한다.
      const quoteRecord=apiPostById.get(quoteUrl.match(/\/status\/(\d+)/)?.[1]||networkRecord?.quotedId||'');
      if(quotedText||quoteMedia.length||quoteUrl){quote={text:quotedText,author:quoteAuthor.display,handle:quoteAuthor.handle,url:quoteUrl,time:quoteTime,formattedTime:formatTime(quoteTime),avatar:quoteAvatar?.src||'',media:quoteRecord?.media?.length?quoteRecord.media:quoteMedia};if(quoteBox)Object.defineProperty(quote,'source',{value:quoteBox,enumerable:false});}
    }
    const likeActive=findNativeAction(article,'like',true),likeInactive=findNativeAction(article,'like',false),bookmarkActive=findNativeAction(article,'bookmark',true),bookmarkInactive=findNativeAction(article,'bookmark',false),repostActive=findNativeAction(article,'repost',true),repostInactive=findNativeAction(article,'repost',false);
    return {id:url,author:networkRecord?.author&&networkRecord.author!=='알 수 없는 사용자'?networkRecord.author:a.display,handle:networkRecord?.handle||a.handle,text,url,time:networkRecord?.time||timestamp(article),formattedTime:formatTime(networkRecord?.time||timestamp(article)),privateAccount:!!networkRecord?.protectedAccount||protectedAccount(article,a.box),media:networkRecord?.media?.length?networkRecord.media:media,quote,avatar:networkRecord?.avatar||avatar?.src||'',source:article,replyToHandle,replyToId:networkRecord?.replyToId||'',conversationId:networkRecord?.conversationId||'',isReply:!!networkRecord?.replyToId,liked:likeActive?true:likeInactive?false:networkRecord?.liked??null,bookmarked:bookmarkActive?true:bookmarkInactive?false:networkRecord?.bookmarked??null,reposted:repostActive?true:repostInactive?false:networkRecord?.reposted??null,repostText,likeButton:unlike||like,bookmarkButton:unbookmark||bookmark};
  }
  function normalizePostText(value){
    const text=(value||'').trim();
    return /^(?:\(제목 없음\)|\(텍스트 없음\)|\(텍스트 없는 게시물\))$/.test(text)?'':text;
  }
  function fillFromCachedPost(apiPost){
    const id=statusIdOf(apiPost),cached=postStore.get(apiPost.id)||[timelineStore.forYou,timelineStore.following,...Object.values(timelineStore.lists)].map(store=>[...store.values()].find(item=>statusIdOf(item)===id)).find(Boolean);
    if(cached){
      if((!apiPost.author||apiPost.author==='알 수 없는 사용자')&&cached.author)apiPost.author=cached.author;
      apiPost.handle=apiPost.handle||cached.handle;apiPost.avatar=apiPost.avatar||cached.avatar;
      apiPost.text=apiPost.text||cached.text;apiPost.time=apiPost.time||cached.time;apiPost.formattedTime=apiPost.formattedTime||cached.formattedTime;
      if(!apiPost.media?.length)apiPost.media=cached.media||[];
    }
    return cached;
  }
  // 조상 글은 목록의 답글 표시·저장소를 건드리지 않고 화면용 객체만 만든다(원글에 답글 화살표가 생기지 않게).
  function ancestorPostFrom(record){
    const ancestor=apiRecordToPost(record),cached=fillFromCachedPost(ancestor);
    if(cached){
      // 진행 중 값과 API 기록이 우선이고, 둘 다 모를 때만 저장소 사본(타임라인 먼저)에서 채운다.
      const id=statusIdOf(ancestor),timelinePosts=[timelineStore.forYou,timelineStore.following,...Object.values(timelineStore.lists)].flatMap(store=>[...store.values()].filter(item=>statusIdOf(item)===id));
      for(const key of ['liked','bookmarked','reposted'])ancestor[key]=ancestor[key]??[...timelinePosts,cached].find(item=>item[key]!=null)?.[key]??null;
      ancestor.privateAccount=ancestor.privateAccount||!!cached.privateAccount;
      ancestor.quote=cached.quote||ancestor.quote;
      ancestor.repostText=cached.repostText||ancestor.repostText;
    }
    return ancestor;
  }
  // 원글 → 직계 부모 순서. null 항목은 데이터가 없는 구간이다.
  function ancestorPostsFor(post){
    const selectedId=statusIdOf(post);
    // 인용글의 대체 ID(부모ID#quoted)는 부모의 상태 ID로 읽히므로 제외한다.
    if(!selectedId||!post.url||String(post.id||'').endsWith('#quoted'))return [];
    const selectedRecord=apiPostById.get(selectedId),visited=new Set([selectedId]),ancestors=[];
    let parentId=String(post.replyToId||selectedRecord?.replyToId||''),conversationId=String(selectedRecord?.conversationId||post.conversationId||''),hasGap=false;
    while(parentId&&!visited.has(parentId)){
      visited.add(parentId);
      const record=apiPostById.get(parentId);
      if(!record){
        hasGap=true;
        break;
      }
      ancestors.unshift(ancestorPostFrom(record));
      conversationId=conversationId||String(record.conversationId||'');
      parentId=String(record.replyToId||'');
    }
    if(hasGap){
      ancestors.unshift(null);
      const rootRecord=visited.has(conversationId)?null:apiPostById.get(conversationId);
      if(rootRecord)ancestors.unshift(ancestorPostFrom(rootRecord));
    }
    return ancestors;
  }
  function replyPostsFor(post){
    const parentId=statusIdOf(post);if(!parentId)return [];
    const replies=apiRepliesFor(parentId,post).sort((a,b)=>new Date(a.time||0)-new Date(b.time||0));
    const byId=new Map(replies.map(reply=>[statusIdOf(reply),reply]));
    for(const reply of replies){
      fillFromCachedPost(reply);
      const directParentId=String(reply.replyToId||'');
      reply.replyRootId=parentId;reply.replyParentId=(directParentId===parentId||byId.has(directParentId))?directParentId:parentId;reply.isReply=true;
      markReplyInList(reply.id,reply,parentId);
    }
    for(const [key,store] of [['forYou',timelineStore.forYou],['following',timelineStore.following],...Object.entries(timelineStore.lists).map(([key,value])=>[key,value])])if(isPersisted(key)&&replies.some(reply=>store.has(reply.id)))saveTimelineCache(key);
    return replies;
  }
  async function loadReplyConversation(post){
    const source=resolvePostSource(post),id=(post.id||post.url||'').match(/status\/(\d+)/)?.[1];
    if(!id||xTask)return false;
    await xDraftQueue;
    const wanted=`/status/${id}`;
    if(!conversationMode){conversationMode=true;conversationOriginalPath=location.pathname+location.search;conversationRouteDepth=0;}
    if(location.pathname.includes(wanted)){
      await settleConversation(post,id);
      return true;
    }
    const links=source?$$('a[href*="/status/"]',source).filter(a=>(a.getAttribute('href')||'').match(/status\/(\d+)/)?.[1]===id):[];
    const link=links.find(a=>a.querySelector('time'))||links.find(a=>a.closest('time'))||links[0];
    const before=location.pathname+location.search;
    if(link){const oldTarget=link.getAttribute('target');link.setAttribute('target','_self');link.click();if(oldTarget===null)link.removeAttribute('target');else link.setAttribute('target',oldTarget);}
    else{
      const handle=String(post.handle||'').replace(/^@/,'').match(/^[A-Za-z0-9_]+$/)?.[0]||'i';
      try{history.pushState({},'',`/${handle}/status/${id}`);window.dispatchEvent(new PopStateEvent('popstate',{state:history.state}));}catch(error){}
    }
    const moved=await waitFor(()=>location.pathname.includes(wanted),5000,100);
    if(!moved){conversationMode=false;conversationOriginalPath='';return false;}
    if(location.pathname+location.search!==before)conversationRouteDepth++;
    await settleConversation(post,id);
    return true;
  }
  async function settleConversation(post,id){await waitFor(()=>detailLoaded.has(id),5000,100);await expandConversation(post,id);}
  async function expandConversation(post,id){
    const started=Date.now(),clicked=new WeakSet(),label=/(?:답글\s*(?:더\s*)?보기|더\s*많은\s*답글|show\s+(?:more\s+)?replies)/i,skip=/offensive|불쾌|유해|스팸|spam/i;
    let known=apiRepliesFor(id,post).length,idle=0;
    try{
      // Keep X's paged reply branches loading, but stop quickly once the API
      // count is stable and there are no more visible “show replies” controls.
      for(let round=0;round<10&&idle<2&&Date.now()-started<10000;round++){
        if(activePost!==post||!conversationMode||xTask)return;
        const expanders=$$('[role="button"],button',conversationScope()).filter(node=>{if(node.closest('#'+ROOT_ID)||node.closest('[role="group"]')||clicked.has(node)||!node.getClientRects().length)return false;const text=txt(node);return text.length<40&&label.test(text)&&!skip.test(text);}).slice(0,3);
        expanders.forEach(node=>{clicked.add(node);node.click();});
        if(expanders.length||round===0)advanceXTimeline();
        const grew=!!(await waitFor(()=>apiRepliesFor(id,post).length>known,900,100)),now=apiRepliesFor(id,post).length;
        if(grew||expanders.length){idle=0;known=now;}else idle++;
      }
    }finally{if(root&&!root.classList.contains('mx-hidden'))setPageLocked(true);}
  }
  // 인용 카드가 있는 게시물만 본문 끝의 인용 원문 링크를 숨긴다. 저장된 본문은 그대로 두어 카드가 없는 화면에서는 링크가 남는다.
  function textBesideQuote(post){
    const text=normalizePostText(post?.text);
    if(!post?.quote)return text;
    const quotedId=String(apiPostById.get(statusIdOf(post))?.quotedId||post.quote.url?.match(/\/status\/(\d+)/)?.[1]||'');
    if(!/^\d{1,30}$/.test(quotedId))return text;
    return text.replace(new RegExp(`(?:^|\\s+)https?://(?:(?:www|mobile)\\.)?(?:twitter|x)\\.com/(?:i/web|[A-Za-z0-9_]+)/status/${quotedId}(?:[?#]\\S*)?$`,'i'),'');
  }
  function fillMessageCell(msg,p){
    const lines=textBesideQuote(p).split(/\r?\n/),first=lines.shift()||'',firstChars=Array.from(first),baseSubject=firstChars.slice(0,10).join('')||'(제목 없음)',subjectText=p.repostText?`RT / ${baseSubject}`:baseSubject,snippetText=[firstChars.slice(10).join(''),...lines].filter(Boolean).join(' ').trim().slice(0,140)+((p.media||[]).length?' (사진)':'');
    const subject=document.createElement('strong');subject.className='mx-subject';subject.textContent=subjectText;const snippet=document.createElement('span');snippet.className='mx-snippet';snippet.textContent=snippetText;msg.replaceChildren(subject,snippet);
  }
  function makeReplyCard(reply,parent,{isReply=true}={}){
    const item=document.createElement('article');item.className='mx-reply-item';item.tabIndex=0;item.setAttribute('role','button');item.setAttribute('aria-label',`${reply.author} ${reply.handle}의 ${isReply?'답글':'게시물'} 열기`);
    if(isReply){
      const arrow=document.createElement('img');arrow.className='mx-reply-arrow';arrow.src=extensionAsset('icons/reply-arrow.png');arrow.alt='';arrow.setAttribute('aria-hidden','true');item.appendChild(arrow);
    }
    const avatar=reply.avatar?document.createElement('img'):document.createElement('span');avatar.className='mx-reply-avatar';if(reply.avatar){avatar.src=reply.avatar;avatar.alt='';avatar.loading='lazy';}else avatar.textContent=(reply.author||'X').slice(0,1);item.appendChild(avatar);
    const content=document.createElement('div');content.className='mx-reply-content';
    const meta=document.createElement('div');meta.className='mx-reply-meta';const author=document.createElement('strong');author.textContent=reply.author||'알 수 없는 사용자';const handle=document.createElement('span');handle.textContent=reply.handle||'';const time=document.createElement('time');time.dateTime=reply.time||'';time.textContent=reply.formattedTime||'';meta.append(author,handle,time);content.appendChild(meta);
    if(normalizePostText(reply.text)){const text=document.createElement('div');text.className='mx-reply-text';text.textContent=normalizePostText(reply.text);content.appendChild(text);}
    if(reply.media?.length){const media=document.createElement('div');media.className='mx-reply-media';reply.media.forEach(m=>{const el=m.type==='image'?document.createElement('img'):document.createElement('video');el.src=m.src;if(m.type==='image'){el.alt=m.alt||(isReply?'답글 이미지':'게시물 이미지');el.loading='lazy';}else{el.controls=true;el.playsInline=true;el.preload='metadata';if(m.poster)el.poster=m.poster;}media.appendChild(el);});content.appendChild(media);}
    item.appendChild(content);
    const openReply=()=>{detailHistory.push(parent);showDetail(reply);};item.addEventListener('click',e=>{if(e.target instanceof Element&&e.target.closest('video,button,a'))return;e.preventDefault();e.stopPropagation();openReply();});item.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();e.stopPropagation();openReply();}});
    return item;
  }
  function renderAncestorItems(section,post,loading){
    // 숨김 상태에서는 위치를 잴 수 없어 서명도 남기지 않고, 다시 보일 때 revealRoot가 그린다.
    if(root.classList.contains('mx-hidden'))return;
    const ancestors=ancestorPostsFor(post),isLoadingGap=loading&&ancestors.includes(null);
    const signature=JSON.stringify([isLoadingGap,ancestors.map(ancestor=>ancestor&&[ancestor.id,ancestor.author,ancestor.handle,ancestor.avatar,ancestor.text,ancestor.formattedTime,ancestor.media,ancestor.liked,ancestor.bookmarked,ancestor.reposted,ancestor.privateAccount,ancestor.quote,ancestor.repostText])]);
    if(section.__mxSignature===signature)return;
    section.__mxSignature=signature;
    const focal=section.nextElementSibling,title=focal.querySelector('.mx-detail-title');
    const oldTitleTop=title.offsetTop,oldTop=detailPane.scrollTop;
    section.replaceChildren(...ancestors.map(ancestor=>{
      if(ancestor)return makeReplyCard(ancestor,post,{isReply:!!ancestor.replyToId});
      const missing=document.createElement('div');
      missing.className=isLoadingGap?'mx-reply-empty is-loading':'mx-reply-empty';
      missing.textContent=isLoadingGap?'이전 게시물을 불러오는 중입니다…':'이전 게시물을 불러올 수 없습니다.';
      return missing;
    }));
    section.hidden=!ancestors.length;
    // 클래스를 먼저 붙여야 짧은 글도 맨 위까지 스크롤할 높이가 생긴다.
    focal.classList.toggle('has-ancestors',ancestors.length>0);
    if(!oldTitleTop||!title.offsetTop)return;
    // scroll anchoring이 이미 옮겼더라도 겹치지 않게 절대값으로 넣는다. focal 상단은 margin 병합이 바뀌어 제목을 기준으로 잰다.
    detailPane.scrollTop=oldTop+(title.offsetTop-oldTitleTop);
  }
  function renderReplyItems(section,parent,replies,loading=replyLoading){
    section.replaceChildren(section.querySelector('.mx-reply-thread-rule'));
    if(!replies.length){const empty=document.createElement('div');empty.className=loading?'mx-reply-empty is-loading':'mx-reply-empty';empty.textContent=loading?'답글을 불러오는 중입니다…':'이 게시물에 표시할 답글이 없습니다.';section.appendChild(empty);return;}
    const rootId=(parent.id||parent.url||'').match(/status\/(\d+)/)?.[1]||'';
    const nodes=new Map(replies.map(reply=>[(reply.id||'').match(/status\/(\d+)/)?.[1]||reply.id,{reply,children:[]}]));
    const roots=[];
    for(const node of nodes.values()){
      const parentNode=node.reply.replyParentId&&node.reply.replyParentId!==rootId?nodes.get(node.reply.replyParentId):null;
      if(parentNode)parentNode.children.push(node);else roots.push(node);
    }
    const renderLevel=(host,items,depth=0,expanded=false)=>{
      const limit=expanded||depth===0?items.length:(depth>=3?0:3),visible=items.slice(0,limit),hidden=items.slice(limit);
      visible.forEach(node=>{const branch=document.createElement('div');branch.className='mx-reply-node';host.appendChild(branch);branch.appendChild(makeReplyCard(node.reply,parent));if(node.children.length){const nested=document.createElement('div');nested.className='mx-reply-children';branch.appendChild(nested);renderLevel(nested,node.children,depth+1);}});
      if(hidden.length){const more=document.createElement('button');more.type='button';more.className='mx-reply-more';more.textContent=`답글 더 보기 (${hidden.length})`;more.addEventListener('click',event=>{event.preventDefault();event.stopPropagation();more.remove();renderLevel(host,hidden,depth,true);});host.appendChild(more);}
    };
    roots.forEach((node,index)=>{
      if(index){const separator=document.createElement('div');separator.className='mx-reply-group-separator';separator.setAttribute('aria-hidden','true');section.appendChild(separator);}
      renderLevel(section,[node]);
    });
  }
  function createUI() {
    root=document.createElement('div'); root.id=ROOT_ID;
    try{if(localStorage.getItem('mx_mail_theme')==='dark')root.classList.add('mx-dark');}catch(e){}
    const mock=(label,content,className='mx-icon-btn')=>`<button type="button" class="${className}" title="${label}" aria-label="${label}" aria-disabled="true">${content}</button>`;
    const navItem=(attributes,name,label,extra='')=>`<button type="button" class="mx-nav-item" ${attributes}>${icons[name]}<span>${label}</span>${extra}</button>`;
    const tab=(key,name,label)=>`<button type="button" class="mx-tab" role="tab" data-tab="${key}">${icons[name]}<span>${label}</span></button>`;
    const mockTab=(name,label)=>`<button type="button" class="mx-tab" role="tab" aria-selected="false" aria-disabled="true">${icons[name]}<span>${label}</span></button>`;
    const moreItems=[
      navItem('data-view="unfollowers" title="구독 관리"','unsubscribe','구독 관리'),
      navItem('id="mx-label-manage" title="라벨 관리"','settings','라벨 관리'),
      navItem('id="mx-label-new" title="새 라벨 만들기"','plus','새 라벨 만들기')
    ].join('');
    root.innerHTML=`<header class="mx-topbar"><button type="button" class="mx-icon-btn" id="mx-menu" aria-label="메뉴">${icons.menu}</button><button type="button" class="mx-brand" id="mx-home" title="추천 타임라인" aria-label="Gmail 홈(추천 타임라인)"><span class="mx-brand-mark">M</span><span class="mx-brand-name">Gmail</span></button><form id="mx-search-form" class="mx-search"><button type="submit" class="mx-search-submit" aria-label="검색">${icons.search}</button><input id="mx-search-input" type="search" placeholder="메일 검색" aria-label="X 검색">${mock('검색 옵션 표시',icons.tune,'mx-search-options')}</form><div class="mx-header-actions"><button type="button" class="mx-icon-btn" id="mx-theme-toggle"></button>${mock('도움말',icons.help,'mx-icon-btn mx-help')}${mock('설정',icons.settings,'mx-icon-btn mx-settings')}${mock('Gemini',icons.gemini,'mx-icon-btn mx-gemini-btn')}${mock('업그레이드','업그레이드','mx-upgrade')}${mock('Google 앱',icons.apps,'mx-icon-btn mx-apps')}</div><button type="button" id="mx-refresh" hidden></button><button type="button" class="mx-account" id="mx-account" title="내 X 계정"><img id="mx-account-avatar" alt="내 X 프로필" src=""><span id="mx-account-fallback">X</span></button></header><div class="mx-body"><aside class="mx-app-rail">${mock('Mail',`${icons.inbox}<small>Mail</small>`,'mx-rail-item selected')}${mock('Chat',`${icons.people}<small>Chat</small>`,'mx-rail-item')}${mock('Meet',`${icons.calendar}<small>Meet</small>`,'mx-rail-item')}</aside><aside class="mx-sidebar"><button type="button" class="mx-compose" id="mx-compose" aria-label="편지쓰기">${icons.edit}<span>편지쓰기</span></button><nav>${navItem('data-view="foryou"','inbox','받은편지함')}${navItem('data-view="following"','star','별표편지함')}${navItem('data-go="/i/bookmarks"','clock','다시 알림 항목')}${navItem('data-go="@sent"','send','보낸편지함')}${navItem('data-view="drafts"','file','임시보관함','<b class="mx-nav-count" id="mx-draft-count"></b>')}${navItem('data-go="@likes"','bag','구매')}${navItem('id="mx-more" aria-expanded="false" title="더보기" aria-label="더보기"','chevron','더보기')}</nav><div id="mx-more-items" class="hidden"><nav>${moreItems}</nav><nav id="mx-labels" aria-label="라벨"></nav></div><div class="mx-nav-heading"><span>라벨</span><button type="button" id="mx-label-sync" title="라벨 새로고침" aria-label="라벨 새로고침">${icons.reload}</button><button type="button" id="mx-add-list" title="새 라벨 만들기" aria-label="새 라벨 만들기">${icons.plus}</button></div><nav id="mx-pinned" aria-label="고정 리스트"></nav></aside><main class="mx-main"><div class="mx-list-header"><div class="mx-list-toolbar">${mock('선택',icons.box+icons.caret,'mx-tool-btn mx-select-all')}<button type="button" class="mx-tool-btn" data-action="refresh" title="새로고침" aria-label="새로고침">${icons.reload}</button>${mock('더보기',icons.more,'mx-tool-btn')}<span></span><small class="mx-list-count"></small>${mock('이전',icons.prev,'mx-tool-btn mx-pager-prev')}${mock('다음',icons.next,'mx-tool-btn')}</div><div class="mx-tabs" role="tablist" aria-label="받은편지함 분류">${tab('forYou','inbox','기본')}${tab('following','tag','프로모션')}${mockTab('people','소셜')}${tab('notifications','info','업데이트')}</div><div id="mx-view-note" class="mx-view-note" role="status" hidden></div><h1 id="mx-list-title">받은편지함</h1><p id="mx-status">For You 피드에서 게시글을 불러오는 중</p></div><section id="mx-list-pane" class="mx-list-pane"></section></main><aside id="mx-detail-pane" class="mx-detail-pane hidden" aria-label="게시글 상세"></aside><aside id="mx-profile-pane" class="mx-profile-pane hidden" aria-label="프로필 정보"></aside><aside class="mx-right-rail">${mock('Calendar',icons.calendar)}${mock('Keep',icons.keep)}${mock('Tasks',icons.tasks)}${mock('주소록',icons.contacts)}<i></i>${mock('부가기능 설치',icons.plus)}${mock('측면 패널 숨기기',icons.next,'mx-icon-btn mx-rail-hide')}</aside></div><div id="mx-compose-backdrop" hidden></div><div id="mx-compose-dock"></div><div id="mx-modal" hidden></div><div id="mx-toast" role="status" aria-live="polite" hidden></div>`;
    document.documentElement.appendChild(root);
    const themeButton=$('#mx-theme-toggle',root);
    const syncThemeButton=()=>{const dark=root.classList.contains('mx-dark');themeButton.innerHTML=icons[dark?'sun':'moon'];themeButton.title=dark?'라이트 모드 켜기':'다크 모드 켜기';themeButton.setAttribute('aria-label',themeButton.title);};
    syncThemeButton();themeButton.addEventListener('click',()=>{const dark=root.classList.toggle('mx-dark');try{localStorage.setItem('mx_mail_theme',dark?'dark':'light');}catch(e){}syncThemeButton();});
    const brandIcon=extensionAsset('icons/icon128.png');if(brandIcon)$('.mx-brand-mark',root).innerHTML=`<img src="${brandIcon}" alt="">`;
    $('[data-action="refresh"]',root).addEventListener('click',refreshLatest);
    $('#mx-home',root).addEventListener('click',goHome);
    $$('.mx-tab[data-tab]',root).forEach(button=>button.addEventListener('click',()=>openTab(button.dataset.tab)));
    $('#mx-more',root).addEventListener('click',()=>{capturePinned();setMoreOpen($('#mx-more-items',root).classList.contains('hidden'));});
    listPane=$('#mx-list-pane',root); listPane.addEventListener('scroll',()=>{syncXTimelineScroll();if(listPane.scrollTop+listPane.clientHeight>=listPane.scrollHeight-80)handleFeedBottom();},{passive:true});
    listPane.addEventListener('click',e=>{
      const target=e.target instanceof Element?e.target:e.target?.parentElement;
      const row=target?.closest('.mx-row[data-post-id]');
      if(!row||target.closest('button,a,[data-like],[data-bookmark],[data-repost]'))return;
      e.preventDefault();e.stopPropagation();
      const post=[...storeFor(activeTimeline).values()].find(p=>p.id===row.dataset.postId)||postStore.get(row.dataset.postId);
      if(!post)return;
      try{detailHistory.length=0;showDetail(post);if(detailPane.classList.contains('hidden'))throw new Error('detail pane did not open');}
      catch(error){console.error('[X Mail] 게시물 상세 열기 실패',error);statusLine.textContent='게시물 상세를 표시하지 못했습니다.';}
    },true);
    if('IntersectionObserver' in window)feedEndObserver=new IntersectionObserver(entries=>{if(entries.some(entry=>entry.isIntersecting))handleFeedBottom();},{root:listPane,rootMargin:'0px',threshold:0});
    detailPane=$('#mx-detail-pane',root); listTitle=$('#mx-list-title',root); statusLine=$('#mx-status',root);
    $('#mx-compose',root).addEventListener('click',()=>openComposer()); bindLabelUI(); $('#mx-menu',root).addEventListener('click',()=>{const open=root.classList.toggle('mx-rail-open');$('#mx-menu',root).setAttribute('aria-expanded',String(open));}); $('#mx-refresh',root).addEventListener('click',refreshLatest);
    $('#mx-search-form',root).addEventListener('submit',e=>{e.preventDefault();const q=$('#mx-search-input',root).value.trim();if(q)location.href=`${location.origin}/search?q=${encodeURIComponent(q)}`;});
    $('#mx-account',root).addEventListener('click',showProfile); $('#mx-profile-nav',root)?.addEventListener('click',showProfile);
    root.addEventListener('click',e=>{
      const n=e.target.closest('[data-view],[data-go],[data-key]');if(!n||refuseWhileLocked())return;
      const key=navKeyOf(n);
      if(!key){
        if(n.dataset.go==='@likes')notify('X 계정을 확인하지 못해 좋아요한 글을 열 수 없습니다. 잠시 후 다시 눌러 주세요.');
        return;
      }
      const label=($('span',n)?.textContent||n.innerText||'').trim();
      if(n.dataset.view==='drafts'){showDrafts();return;}
      let path=null;
      if(n.dataset.key)path=pathOfKey(key);
      else if(n.dataset.go)path=n.dataset.go==='@likes'?likesPath():n.dataset.go==='@sent'?`/${getCurrentUsername()}`:n.dataset.go;
      currentView=n.dataset.go==='@sent'?'sent':(n.dataset.view||key);
      listTitle.textContent=label;
      if(isSavedKey(key)||key===UNFOLLOWERS){abandonDetail();listPane.replaceChildren();listPane.scrollTop=0;}
      switchTimeline(key,label,path);
    });
    root.addEventListener('click',e=>{
      const target=e.target instanceof Element?e.target:e.target?.parentElement;
      const control=target?.closest('[data-like],[data-bookmark],[data-repost]');if(!control)return;
      const row=control.closest('.mx-row[data-post-id]');
      let post=row?(storeFor(activeTimeline).get(row.dataset.postId)||postStore.get(row.dataset.postId)):activePost;
      e.preventDefault();e.stopPropagation();e.stopImmediatePropagation();
      const type=control.matches('.mx-like,[data-like]')?'like':control.matches('.mx-bookmark,[data-bookmark]')?'bookmark':'repost';
      const wasActive=control.classList.contains('is-active'),desired=!wasActive;
      setIconVisual(control,type,desired);
      if(!post)return;
      if(type==='like'||type==='bookmark')toggleAction(post,type,desired);
      else toggleRepost(post,desired);
    },true);
    document.addEventListener('keydown',onKey); root.querySelectorAll('button').forEach(b=>{if(!b.type)b.type='button';});
  }
  // 라벨 작업 중에는 Gmail 화면이 덮은 채 body 잠금만 푼다. 늦게 끝난 불러오기가 다시 잠그지 않게 한다.
  let xScreenOpen=false;
  function setPageLocked(locked){document.body.classList.toggle('mx-mail-active',locked&&!xScreenOpen);document.documentElement.classList.toggle('mx-mail-active',locked);}
  function hideUI(){root.classList.add('mx-hidden');setPageLocked(false);document.documentElement.classList.remove('mx-mail-booting');}
  function revealRoot(){
    root.classList.remove('mx-hidden');setPageLocked(true);
    const ancestorSection=detailPane?.querySelector('.mx-ancestor-thread');
    if(activePost&&ancestorSection)renderAncestorItems(ancestorSection,activePost,replyLoading);
  }
  function showUI(){
    revealRoot();document.documentElement.classList.remove('mx-mail-booting');refresh();
    // 숨긴 사이에 알림 읽기가 끝나지 못했으면 다시 읽는다.
    if(activeTimeline==='notifications'&&!notificationStore.size&&!activePost&&!navBusy){
      if(detectTimeline()==='notifications')settleNotifications();else openTab('notifications');
    }
  }
  function onEscape(e){
    if(root.classList.contains('mx-hidden')||e.isComposing)return;
    if(!$('#mx-modal',root).hidden){closeModal();return;}
    const focused=composers.find(win=>win.el.contains(document.activeElement));
    const maximized=composers.find(win=>win.el.classList.contains('mx-max'));
    const profile=$('#mx-profile-pane',root);
    if(focused){
      const emoji=$('.mx-emoji',focused.el);
      if(!emoji.hidden)emoji.hidden=true;else if(focused===maximized)setMaximized(focused,false);else closeComposer(focused);
    }
    else if(maximized)setMaximized(maximized,false);
    else if(!detailPane.classList.contains('hidden'))closeDetail();
    else if(notificationBundle&&activeTimeline==='notifications')closeNotificationBundle();
    else if(!profile.classList.contains('hidden'))profile.classList.add('hidden');
    else hideUI();
  }
  function onKey(e){if(xTask)return;if(e.key==='Escape')onEscape(e);if((e.ctrlKey||e.metaKey)&&e.shiftKey&&e.key.toLowerCase()==='x'){e.preventDefault();root.classList.contains('mx-hidden')?showUI():hideUI();}}
  // ===== v0.9.2 타임라인 감지 / 이동 (location.href 리로드 대신 X 자체 링크·탭을 클릭하는 SPA 방식) =====
  // 홈 탭 줄의 탭. 홈 화면이 아니면 빈 목록이다.
  function homeTabRow(){
    if(!/^\/(?:home)?\/?$/.test(location.pathname))return [];
    const tabList=$$('[data-testid="primaryColumn"] [role="tablist"]').find(list=>!list.closest('#'+ROOT_ID));
    return tabList?$$('[role="tab"]',tabList):[];
  }
  function homeTabKey(tab){
    const row=homeTabRow(),index=row.indexOf(tab);
    return index<0?homeTabKind(txt(tab)):homeRowKind(row.map(txt),index);
  }
  function homeTabs(){return $$('[role="tab"],[role="tablist"] button,[data-testid="primaryColumn"] [role="button"]').filter(t=>!t.closest('#'+ROOT_ID)&&homeTabKey(t));}
  function detectTimeline(){
    const p=location.pathname.replace(/\/+$/,'')||'/';
    // 임시저장 조회·작성 모달 뒤에 남은 게시물은 어느 타임라인에도 저장하지 않는다.
    if(p.startsWith('/compose/'))return null;
    if(p==='/home'||p==='/'){
      const tabs=homeTabs(),selected=tabs.find(t=>t.getAttribute('aria-selected')==='true');
      if(selected)return homeTabKey(selected);
      const pinned=pinnedTabs();
      const selectedPin=pinned?.find(t=>t.getAttribute('aria-selected')==='true');
      if(selectedPin)return pinnedTabKey(selectedPin);
      // 탭이 그려지기 전이거나 고정 탭 중 무엇이 선택됐는지 모르면 어느 타임라인에도 저장하지 않는다.
      if(!tabs.length||pinned?.length)return null;
      return /[?&]f=following\b/i.test(location.search)?'following':'forYou';
    }
    if(p===NOTIFICATION_PATH)return 'notifications';
    const m=p.match(/^\/i\/lists\/(\d+)$/); if(m) return 'list:'+m[1];
    return 'page:'+p+(p==='/search'?location.search:'');
  }
  function pathOfKey(key){if(key==='notifications')return NOTIFICATION_PATH;if(key.startsWith('list:'))return '/i/lists/'+key.slice(5);if(key.startsWith('page:'))return key.slice(5);return null;}
  // 프로필 주소용 내 계정 이름. 확실하지 않으면 빈 문자열.
  function ownUsername(){
    const account=currentAccount();if(!account)return '';
    const href=$('a[data-testid="AppTabBar_Profile_Link"]')?.getAttribute('href')||'';
    return href.slice(1).toLowerCase()===account?href.slice(1):account;
  }
  function likesPath(){const username=ownUsername();return username?`/${username}/likes`:'';}
  function navKeyOf(n){
    const d=n.dataset||{};
    if(d.key) return d.key;
    if(d.view===UNFOLLOWERS) return UNFOLLOWERS;
    if(d.view) return d.view==='following'?'following':d.view==='drafts'?'drafts':'forYou';
    if(d.go==='@likes'){const path=likesPath();return path?'page:'+path:null;}
    if(d.go) return 'page:'+(d.go==='@sent'?'/'+getCurrentUsername():d.go);
    return null;
  }
  let autoOpenedMore=false;
  function syncNav(){
    let hit=null;
    // 알림은 받은편지함의 분류 탭이라 사이드바는 받은편지함을 강조한다.
    const notices=activeTimeline==='notifications',navKey=notices?'forYou':activeTimeline;
    $$('.mx-nav-item',root).forEach(n=>{const on=navKeyOf(n)===navKey;n.classList.toggle('active',on);if(on)hit=n;});
    const label=hit&&$('span',hit)?.textContent; if(label) listTitle.textContent=notices?'업데이트':label;
    // 더보기 안의 화면에 처음 들어올 때만 펼친다. 매번 펼치면 '간략히'로 접을 수 없다.
    if(activeTimeline!==UNFOLLOWERS)autoOpenedMore=false;
    else if(!autoOpenedMore){autoOpenedMore=true;setMoreOpen(true);}
    const inbox=notices||((activeTimeline==='forYou'||activeTimeline==='following')&&currentView!=='sent');
    $('.mx-tabs',root).classList.toggle('hidden',!inbox);
    $$('.mx-tab[data-tab]',root).forEach(button=>{const on=button.dataset.tab===activeTimeline;button.classList.toggle('active',on);button.setAttribute('aria-selected',String(on));});
    syncViewNote();
  }
  function setMoreOpen(open){
    $('#mx-more-items',root).classList.toggle('hidden',!open);
    const more=$('#mx-more',root);
    more.setAttribute('aria-expanded',String(open));
    const name=open?'간략히':'더보기';
    $('span',more).textContent=name;more.title=name;more.setAttribute('aria-label',name);
  }
  function refuseWhileLocked(){const reason=xTask?xBusyReason():'';if(reason)notify(reason);return !!reason;}
  function openTab(key){
    if(refuseWhileLocked())return;
    detailHistory.length=0;
    if(key==='notifications'){
      currentView='notifications';notificationStore.clear();notificationState='loading';notificationMoreMessage='';notificationRetryAfter=0;notificationProfileKey='';
      listTitle.textContent='업데이트';listPane.scrollTop=0;
      switchTimeline(key,'업데이트',NOTIFICATION_PATH);return;
    }
    currentView='timeline';
    const label=key==='forYou'?'받은편지함':'별표편지함';
    listTitle.textContent=label;listPane.scrollTop=0;
    switchTimeline(key,label,null);
  }
  // Gmail 로고: 상세·대화·프로필을 정리하고 추천(For You) 타임라인으로 돌아간다.
  function goHome(){
    if(refuseWhileLocked())return;
    detailHistory.length=0;replyRequestToken++;
    // closeDetail의 history.go가 /home 이동과 경합하지 않도록 대화 모드를 먼저 끝낸다.
    conversationMode=false;conversationOriginalPath='';conversationRouteDepth=0;
    currentView='timeline';
    $('#mx-profile-pane',root).classList.add('hidden');
    listTitle.textContent='받은편지함';listPane.scrollTop=0;
    switchTimeline('forYou','받은편지함','/home');
  }
  const topArticleId=()=>{const a=articles()[0];return a?postUrl(a):null;};
  // stillWanted가 false면 그사이 다른 메뉴를 고른 것이므로 링크를 누르지 않는다.
  async function spaNavigate(path,stillWanted=()=>true){
    if(!stillWanted()) return false;
    if(location.pathname+location.search===path) return true;
    const findA=()=>$$('a[href]').find(x=>x.getAttribute('href')===path&&!x.closest('#'+ROOT_ID));
    let a=findA();
    const sub=path.match(/^(\/[A-Za-z0-9_]+)\/(likes|media|with_replies|highlights|following)$/);
    if(!a&&sub){ // 프로필 페이지를 거쳐 탭 링크를 클릭
      const me=$('a[data-testid="AppTabBar_Profile_Link"]')||$$('a[href]').find(x=>x.getAttribute('href')===sub[1]&&!x.closest('#'+ROOT_ID));
      if(me){ me.click(); a=await waitFor(()=>!stillWanted()||findA(),5000); if(!stillWanted()) return false; a=findA(); }
    }
    if(!a||!stillWanted()) return false;
    a.click();
    return !!(await waitFor(()=>location.pathname+location.search===path,3000));
  }
  // 북마크·좋아요 화면을 떠날 때 남아 있던 게시물 노드. 다른 타임라인 저장소에는 넣지 않는다.
  const leftoverArticles=new WeakMap();
  function markLeftovers(){
    const origin=detectTimeline()||'';
    if(!isSavedKey(origin))return new Set();
    const nodes=articles();
    nodes.forEach(node=>leftoverArticles.set(node,{key:origin,url:postUrl(node)}));
    return new Set(nodes);
  }
  function isLeftover(node,key){
    const left=leftoverArticles.get(node);
    return !!left&&left.key!==key&&left.url===postUrl(node);
  }
  // 남은 노드가 교체됐거나 화면이 비면 true. 제한 시간까지 그대로면 false.
  async function replaced(stale,wanted){
    if(!stale.size)return true;
    await waitFor(()=>{const first=articles()[0];return !wanted()||(first&&!stale.has(first));},5000);
    const first=articles()[0];
    return wanted()&&(!first||!stale.has(first));
  }
  async function goHomeTab(key,reload,wanted,stale){
    const p=location.pathname.replace(/\/+$/,'')||'/';
    if(p!=='/home'&&p!=='/'){ if(!(await spaNavigate('/home',wanted))) return false; }
    const tab=await waitFor(()=>!wanted()||homeTabs().find(t=>homeTabKey(t)===key),6000);
    if(!wanted())return false;
    if(!tab||tab===true){
      if(key==='forYou')return detectTimeline()==='forYou';
      if(!reload)return false;
      const path='/home?f=following';
      try{sessionStorage.setItem('mx_pending_nav',JSON.stringify({key,label:'별표편지함'}));}catch(e){}
      location.assign(path);return false;
    }
    if(tab.getAttribute('aria-selected')!=='true'){
      const top=topArticleId();
      tab.click();
      if(!(await waitFor(()=>!wanted()||detectTimeline()===key,4000))) return false;
      await waitFor(()=>{const t=topArticleId();return !wanted()||(t&&t!==top);},5000); // 새 탭의 게시물이 실제로 나타날 때까지 대기 (로딩 중 빈 상태는 변화로 보지 않음)
      await sleep(300);
    }
    if(!(await replaced(stale,wanted)))return false;
    return detectTimeline()===key;
  }
  async function gotoKey(key,wanted){
    await xDraftQueue;
    if(!wanted())return false;
    const stale=markLeftovers();
    if(key==='forYou'||key==='following') return goHomeTab(key,true,wanted,stale);
    if(key===UNFOLLOWERS) return openUnfollowers(wanted);
    if(key.startsWith('pin:')) return goPinnedTab(key.slice(4),wanted,stale);
    const path=pathOfKey(key); if(!path) return false;
    if(key.startsWith('list:')) return goList(path,key,wanted);
    // 알림은 비어 있을 수 있어 게시물 수가 아니라 경로로 판정하고, 최신 알림부터 읽도록 맨 위로 올린다.
    if(key==='notifications'){if(!(await spaNavigate(path,wanted)))return false;window.scrollTo(0,0);return wanted()&&detectTimeline()===key;}
    const moving=location.pathname+location.search!==path;
    // 북마크·좋아요 화면을 오가거나 새로 들어갈 때는 주소만 바뀐 상태로 통과하지 않게 한다.
    const previous=new Set(moving&&(isSavedKey(key)||stale.size)?articles():[]);
    if(!(await spaNavigate(path,wanted))) return false;
    await sleep(400);
    return !!(await waitFor(()=>{const first=articles()[0];return !wanted()||(detectTimeline()===key&&first&&!previous.has(first));},6000))&&wanted();
  }
  // 진행 중인 화면 이동이 모두 끝나는 시점. X 임시저장 조회는 그 뒤에 시작한다.
  let navSettled=Promise.resolve();
  async function switchTimeline(key,label,path){
    if(xTask)return;
    const token=++navToken; followLive=false; activeTimeline=key; closeDetail(); visibleLimit=batchSize; initialFillComplete=false; resetLoadMore();
    navBusy=true; syncNav(); renderActive();
    let ok=false;
    const moving=gotoKey(key,()=>token===navToken);
    navSettled=Promise.allSettled([navSettled,moving]);
    try{ ok=await moving; } finally { if(token===navToken) navBusy=false; }
    if(token!==navToken) return;
    // 북마크·좋아요 화면에 도착했지만 글이 없는 경우는 실패가 아니다.
    if(!ok&&!(isSavedKey(key)&&detectTimeline()===key)){
      if(key===UNFOLLOWERS) notify('X의 팔로우 중 피드를 열지 못했습니다. 잠시 후 다시 눌러 주세요.');
      else if(path&&key!=='following'&&!key.startsWith('list:')){ // SPA 이동 실패 시에만 페이지 이동. 이동 후 Store는 새로 시작됨
        try{sessionStorage.setItem('mx_pending_nav',JSON.stringify({key,label}));}catch(e){}
        location.href=location.origin+path; return;
      }
      else{noticeText='X 화면에서 해당 탭을 찾지 못했습니다. 저장된 게시물을 표시합니다.'; noticeUntil=Date.now()+5000;}
    }
    dbg('switchTimeline',{key,path,ok,live:detectTimeline(),dom:articles().length});
    if(key==='notifications'){settleNotifications();return;}
    await sleep(500);
    refresh();
    if(key===UNFOLLOWERS&&ok&&token===navToken) fillScreen();
    [1500,4000].forEach(ms=>setTimeout(()=>{if(token===navToken&&!navBusy)refresh();},ms));
  }
  // ===== 구독 관리: 내가 팔로우하지만 나를 팔로우하지 않는 계정의 글 =====
  // 팔로우 관계는 메모리에만 두고 계정이 바뀌면 비운다.
  const UNFOLLOWERS='unfollowers',FOLLOW_SCAN_ROUNDS=40;
  const followRelations=new Map();
  let followAccount='',followScanned=false,followScanning=0,followTruncated=false,followListSerial=0;
  function syncFollowAccount(){
    const account=currentAccount();if(!account||account===followAccount)return;
    if(followAccount){followRelations.clear();followScanned=false;followTruncated=false;}
    followAccount=account;
  }
  function receiveFollowData(event){
    if(event.source!==window||event.origin!==location.origin||event.data?.source!=='gmail-x-follow-data-v1'||!Array.isArray(event.data.users))return;
    syncFollowAccount();
    for(const user of event.data.users){
      const handle=String(user?.handle||'').toLowerCase();
      if(!/^[a-z0-9_]{1,15}$/.test(handle))continue;
      const previous=followRelations.get(handle)||{following:null,followedBy:null};
      followRelations.set(handle,{
        following:typeof user.following==='boolean'?user.following:previous.following,
        followedBy:typeof user.followedBy==='boolean'?user.followedBy:previous.followedBy
      });
    }
    if(event.data.op==='Following')followListSerial++;
  }
  // 두 값을 모두 확인한 계정만 대상이다. 모르면 제외한다.
  function isOneWayFollow(handle){
    const name=String(handle||'').replace(/^@/,'').toLowerCase(),relation=followRelations.get(name);
    return name!==followAccount&&relation?.following===true&&relation.followedBy===false;
  }
  function unfollowerPosts(){
    syncFollowAccount();
    if(followScanning)return [];
    loadTimelineCache('following');
    const merged=new Map();
    for(const store of [timelineStore.following,timelineStore.forYou])for(const post of store.values()){
      const id=statusIdOf(post)||post.id;
      if(!post.stale&&!merged.has(id)&&isOneWayFollow(post.handle))merged.set(id,post);
    }
    return [...merged.values()];
  }
  // 내 '팔로우 중' 목록을 X 화면에서 내려가며 읽어 관계 정보를 모은다.
  async function scanFollowing(token){
    const username=ownUsername(),wanted=()=>token===navToken;
    if(!username||publishing||xTask||composeDialog())return;
    // 조회를 시작한 이동 번호. 이전 조회가 끝나면서 새 조회의 표시를 지우지 않게 한다.
    followScanning=token;followTruncated=false;syncViewNote();
    try{
      if(!(await spaNavigate(`/${username}/following`,wanted))){dbg('following 목록 화면을 열지 못함');return;}
      const cells=()=>$$('[data-testid="primaryColumn"] [data-testid="UserCell"]');
      if(!(await waitFor(()=>!wanted()||cells().length,8000))||!wanted())return;
      let idle=0,round=0;
      for(;round<FOLLOW_SCAN_ROUNDS&&idle<3&&wanted();round++){
        const serial=followListSerial;
        document.body.classList.remove('mx-mail-active');
        cells().at(-1)?.scrollIntoView({block:'end',behavior:'auto'});
        window.dispatchEvent(new Event('scroll'));
        const grew=await waitFor(()=>!wanted()||followListSerial>serial,1500,150);
        idle=grew?0:idle+1;
      }
      if(wanted()){followScanned=true;followTruncated=round>=FOLLOW_SCAN_ROUNDS;}
    }finally{
      if(followScanning===token)followScanning=0;
      if(!root.classList.contains('mx-hidden'))setPageLocked(true);
      syncViewNote();
    }
  }
  async function openUnfollowers(wanted){
    const token=navToken;
    syncFollowAccount();
    if(!followScanned)await scanFollowing(token);
    if(token!==navToken)return false;
    return goHomeTab('following',false,wanted,markLeftovers());
  }
  function syncViewNote(){
    const note=root&&$('#mx-view-note',root);if(!note)return;
    note.hidden=activeTimeline!==UNFOLLOWERS;if(note.hidden)return;
    const targets=[...followRelations.keys()].filter(isOneWayFollow).length;
    const state=followScanning?'내 팔로우 중 목록을 확인하는 중입니다…'
      :`확인된 대상 ${targets}명${followTruncated?'(목록이 길어 일부만 확인)':!followScanned?'(팔로우 중 목록을 모두 확인하지 못함)':''}`;
    const text=`나를 팔로우하지 않는 계정의 글 중, 지금 불러온 피드에 있는 것만 보여줍니다. 모든 사람의 모든 게시물은 아닙니다. · ${state}`;
    if(note.textContent!==text)note.textContent=text;
  }
  // 화면에 보일 수 있는 게시물. 구독 관리는 저장소가 아니라 관계로 거른 목록이다.
  function feedPosts(key){return key===UNFOLLOWERS?unfollowerPosts():[...storeFor(key).values()].filter(p=>!p.stale);}
  // 화면에 실제로 보일 게시물. 렌더와 추가 로딩이 같은 기준으로 센다.
  function shownPosts(key){
    let posts=feedPosts(key);
    // 해제한 글과 이동 중에 섞인 글을 걸러낸다. 순서는 X 화면(DOM) 그대로다.
    if(key==='page:/i/bookmarks')posts=posts.filter(p=>p.bookmarked!==false);
    else if(isSavedKey(key))posts=posts.filter(p=>p.liked!==false);
    if(currentView==='sent'){const me=getCurrentUsername().toLowerCase();posts=posts.filter(p=>p.handle.replace(/^@/,'').toLowerCase()===me);}
    return posts;
  }
  function restoreNav(){
    let pending=null;
    try{pending=JSON.parse(sessionStorage.getItem('mx_pending_nav')||'null');sessionStorage.removeItem('mx_pending_nav');}catch(e){}
    if(pending&&pending.key){activeTimeline=pending.key;followLive=false;currentView=pending.view||currentView;}
    else activeTimeline=detectTimeline()||'forYou';
    if(activeTimeline==='notifications'){currentView='notifications';followLive=false;}
  }
  function storeSnapshotAdd(noOverlap){
    if(conversationMode||xTask)return 0;
    const key=detectTimeline(); liveTimeline=key;
    if(!key||navBusy) return 0;       // 이동 중이거나 타임라인이 아닌 화면이면 저장하지 않음 (섞임 방지)
    // 알림은 게시물 저장소·localStorage에 넣지 않는다.
    if(key==='notifications'){if(activeTimeline===key)captureNotifications();return 0;}
    loadTimelineCache(key);
    const store=storeFor(key);
    const posts=articles().filter(node=>!isLeftover(node,key)).map(readPost).filter(p=>/\/status\/\d+/.test(p.id||''));
    const added=mergeIntoStore(store,posts,noOverlap||mergeMode);
    store.forEach(p=>postStore.set(p.id,p));
    if(added) saveTimelineCache(key);
    return added;
  }
  function pushCurrentTimeline(noOverlap){ return storeSnapshotAdd(noOverlap); }
  const dbg=(...a)=>{try{console.debug('[X Mail]',...a);}catch(e){}};
  function diag(){return `[진단] 화면=${liveTimeline||'감지안됨'} · 선택=${activeTimeline} · DOM ${articles().length}개 · 저장 ${storeFor(activeTimeline).size}개`;}
  function renderActive(){
    if(activeTimeline==='drafts'){renderDrafts();return;}
    if(activeTimeline==='notifications'){renderNotifications();return;}
    loadTimelineCache(activeTimeline);
    const posts=shownPosts(activeTimeline);
    syncViewNote();
    const shown=Math.min(posts.length,visibleLimit);
    $('.mx-list-count',root).textContent=shown?`${posts.length}개 중 1–${shown}`:'0개';
    renderPosts(posts.slice(0,visibleLimit));
    if(navBusy) statusLine.textContent='불러오는 중…';
    else if(Date.now()<noticeUntil) statusLine.textContent=noticeText;
    statusLine.textContent+='  '+diag();
  }
  function refresh(){
    if(xTask)return;
    loadLabelState();
    capturePinned();
    pushCurrentTimeline();
    // 고정 탭의 리스트 ID를 뒤늦게 알게 되면 같은 화면의 키를 맞춘다.
    if(activeTimeline.startsWith('pin:')&&liveTimeline&&liveTimeline.startsWith('list:')&&pinnedRecords().some(record=>'list:'+record.id===liveTimeline&&'pin:'+record.name===activeTimeline)) activeTimeline=liveTimeline;
    if(followLive&&liveTimeline&&liveTimeline!==activeTimeline&&(liveTimeline==='forYou'||liveTimeline==='following'||!/^\/(?:home)?\/?$/.test(location.pathname))) activeTimeline=liveTimeline;
    if(!navBusy&&liveTimeline&&liveTimeline.startsWith('page:')&&activeTimeline.startsWith('page:')&&liveTimeline!==activeTimeline) activeTimeline=liveTimeline;
    syncNav();
    renderActive();
    updateAccountButton();}
  // ===== P3: 현재 타임라인 기준 최신 게시물 새로고침 =====
  function findScrollable(){
    if(sourceTimelineScroller?.isConnected&&sourceTimelineScroller.scrollHeight>sourceTimelineScroller.clientHeight+100)return sourceTimelineScroller;
    sourceTimelineScroller=null;
    let node=articles()[0]?.parentElement,best=null;
    while(node&&node!==document.body){
      const style=getComputedStyle(node),overflow=style.overflowY;
      // Keep walking outward: tweet/media wrappers can also be scrollable, but
      // the outermost scrollable ancestor is the actual X timeline viewport.
      if(node.scrollHeight>node.clientHeight+100&&(overflow==='auto'||overflow==='scroll'))best=node;
      node=node.parentElement;
    }
    if(best){best.classList.add('mx-source-feed-scroll');sourceTimelineScroller=best;return best;}
    const page=document.scrollingElement;
    if(page&&page.scrollHeight>page.clientHeight+100){page.classList.add('mx-source-feed-scroll');sourceTimelineScroller=page;return page;}
    return null;
  }
  function syncXTimelineScroll(){
    if(xTask||!initialFillComplete||!listPane||root.classList.contains('mx-hidden')||['drafts','notifications'].includes(activeTimeline))return;
    const source=findScrollable();if(!source)return;
    const listMax=Math.max(0,listPane.scrollHeight-listPane.clientHeight),sourceMax=Math.max(0,source.scrollHeight-source.clientHeight);
    if(!listMax||!sourceMax)return;
    const ratio=Math.min(1,Math.max(0,listPane.scrollTop/listMax));
    if(sourceScrollFrame)cancelAnimationFrame(sourceScrollFrame);
    sourceScrollFrame=requestAnimationFrame(()=>{
      sourceScrollFrame=0;
      const max=Math.max(0,source.scrollHeight-source.clientHeight),target=Math.round(ratio*max);
      if(Math.abs(source.scrollTop-target)>3){source.scrollTop=target;source.dispatchEvent(new Event('scroll',{bubbles:true}));}
    });
  }
  function advanceXTimeline(rows=articles()){
    const last=rows.at(-1),sc=findScrollable();
    if(!last)return false;
    const wasLocked=document.body.classList.contains('mx-mail-active');
    if(wasLocked)document.body.classList.remove('mx-mail-active');
    if(sc&&sc!==document.scrollingElement){
      const end=Math.max(0,sc.scrollHeight-sc.clientHeight);
      // If already at the bottom, step up and back down to retrigger X's
      // bottom sentinel; newly appended rows then extend the next end point.
      if(sc.scrollTop>=end-2)sc.scrollTop=Math.max(0,end-Math.max(300,Math.floor(sc.clientHeight*.35)));
      else sc.scrollTop=Math.min(end,sc.scrollTop+Math.max(700,Math.floor(sc.clientHeight*.9)));
      sc.dispatchEvent(new Event('scroll',{bubbles:true}));
      requestAnimationFrame(()=>{sc.scrollTop=sc.scrollHeight;sc.dispatchEvent(new Event('scroll',{bubbles:true}));});
      // Ensure X's bottom sentinel is brought into the viewport as well as
      // updating the scroll container; this is more reliable on virtualized
      // feeds where programmatic scrollTop changes alone do not trigger fetch.
      last.scrollIntoView({block:'end',behavior:'auto'});
    }else{
      const page=document.scrollingElement;
      if(page){const end=Math.max(0,page.scrollHeight-page.clientHeight);if(page.scrollTop>=end-2)page.scrollTop=Math.max(0,end-Math.max(300,Math.floor(innerHeight*.35)));else page.scrollTop=Math.min(end,page.scrollTop+Math.max(700,Math.floor(innerHeight*.9)));}
      last.scrollIntoView({block:'end',behavior:'auto'});
      window.dispatchEvent(new Event('scroll'));
    }
    window.dispatchEvent(new Event('scroll'));
    // Keep the source page scrollable until its lazy-load request completes.
    // Re-locking immediately can reset X's viewport before its sentinel runs.
    return true;
  }
  async function refreshLatest(){
    if(refreshing||navBusy||refuseWhileLocked()) return;
    const key=activeTimeline;
    // 고정 탭은 주소가 없어 새로고침 대신 탭을 다시 선택한다.
    if(key.startsWith('pin:')){timelineStore.lists[key]?.clear();switchTimeline(key,listTitle.textContent,null);return;}
    if(key==='drafts'){draftSignature='';requestXDrafts();renderDrafts();return;}
    const label=key==='forYou'?'받은편지함':key==='following'?'별표편지함':key==='notifications'?'업데이트':listTitle.textContent||'게시물';
    const target=key==='forYou'?'/home':key==='following'?'/home?f=following':pathOfKey(key);
    // X 재진입 시 로컬 캐시가 어제의 피드를 다시 그리지 않도록 현재 피드 캐시를 비우고 실제 타임라인을 다시 요청합니다.
    try{
      sessionStorage.setItem('mx_pending_nav',JSON.stringify({key,label,view:currentView,refreshedAt:Date.now()}));
      if(isPersisted(key))localStorage.removeItem(CACHE_PREFIX+key);
    }catch(e){}
    const here=location.pathname+location.search;
    if(target?.startsWith('/')&&target!==here)location.assign(location.origin+target);
    else location.reload();
  }
  let loadingMore=false, loadMoreRetryAfter=0, loadMoreMessage='',loadMoreAutoRetries=0,loadMoreRetryTimer=0;
  // 이전 화면의 안내 문구와 재시도 예약이 새 메뉴로 넘어가지 않게 한다.
  function resetLoadMore(){loadMoreMessage='';loadMoreRetryAfter=0;loadMoreAutoRetries=0;clearTimeout(loadMoreRetryTimer);}
  async function loadMore(){
    if(xTask||loadingMore||fillingScreen||Date.now()<loadMoreRetryAfter||root.classList.contains('mx-hidden')||['drafts','notifications'].includes(activeTimeline))return;
    loadingMore=true;const key=activeTimeline;
    loadMoreMessage='다음 게시물을 불러오는 중입니다…';renderActive();
    try{
      const before=shownPosts(key).length;
      if(before>currentPosts.length){visibleLimit=Math.min(before,Math.max(visibleLimit,currentPosts.length+batchSize));loadMoreMessage='';refresh();return;}
      // The Gmail overlay locks X's document scroll. Unlock briefly and scroll
      // the last source tweet into view so X's virtualized feed can fetch more.
      advanceXTimeline();
      // Give X's virtualized timeline time to fetch, then merge the newly
      // rendered DOM rows and reveal the next batch in the Gmail list.
      let loaded=false;
      for(let retry=0;retry<7&&!loaded&&!xTask&&activeTimeline===key;retry++){
        advanceXTimeline();
        loaded=!!(await waitFor(()=>{pushCurrentTimeline();return shownPosts(key).length>before;},850,120));
      }
      if(activeTimeline!==key)loadMoreMessage='';
      else if(loaded){visibleLimit=Math.max(visibleLimit,before+batchSize);loadMoreMessage='';loadMoreAutoRetries=0;clearTimeout(loadMoreRetryTimer);refresh();}
      else{
        loadMoreAutoRetries++;
        loadMoreMessage='다음 게시물을 불러오는 중입니다…';
        loadMoreRetryAfter=Date.now()+2500;
        // The end sentinel may remain visible after a failed X request, so an
        // IntersectionObserver will not necessarily fire again. Retry without
        // requiring the user to scroll away and back to the bottom.
        if(loadMoreAutoRetries<=6){clearTimeout(loadMoreRetryTimer);loadMoreRetryTimer=setTimeout(()=>{if(!root.classList.contains('mx-hidden')&&!['drafts','notifications'].includes(activeTimeline)&&listPane&&listPane.scrollHeight-listPane.scrollTop-listPane.clientHeight<900){loadMoreRetryAfter=0;loadMore();}},2700);}
        else loadMoreMessage='다음 게시물을 불러오는 중입니다…';
      }
    }finally{if(!root.classList.contains('mx-hidden'))setPageLocked(true);loadingMore=false;renderActive();}
  }
  function emptyFeedMessage(){
    if(navBusy)return '불러오는 중…';
    if(activeTimeline==='page:/i/bookmarks')return '북마크한 게시물이 없거나 아직 불러오지 못했습니다.';
    if(isSavedKey(activeTimeline))return '좋아요한 게시물이 없거나 아직 불러오지 못했습니다.';
    if(activeTimeline===UNFOLLOWERS)return [...followRelations.values()].some(r=>r.followedBy!==null)
      ?'지금 불러온 피드에는 나를 팔로우하지 않는 계정의 글이 없습니다.'
      :'팔로우 관계를 확인하지 못했습니다. 새로고침해 주세요.';
    return '게시글을 찾지 못했습니다. 받은 편지함을 열고 새로고침해 보세요.';
  }
  // 빈 목록에는 스크롤 끝 감지가 없어 직접 불러오는 버튼을 둔다.
  function loadMoreButton(){
    const button=document.createElement('button');
    button.type='button';button.className='mx-reply-more mx-more-feed';
    button.textContent=loadingMore?'불러오는 중…':'더 불러오기';button.disabled=loadingMore;
    button.addEventListener('click',()=>{loadMoreRetryAfter=0;handleFeedBottom();});
    return button;
  }
  function renderPosts(posts){
    const scrollTop=listPane.scrollTop; currentPosts=posts; findScrollable(); feedEndObserver?.disconnect(); clearDraftList();
    if(!posts.length){listPane.replaceChildren();const e=document.createElement('div');e.className='mx-empty';e.textContent=emptyFeedMessage();listPane.appendChild(e);if(activeTimeline===UNFOLLOWERS&&!navBusy)e.appendChild(loadMoreButton());statusLine.textContent='표시할 게시글 없음';return;}
    $('.mx-empty',listPane)?.remove();
    let h=$('.mx-row-header',listPane);if(!h){h=document.createElement('div');h.className='mx-row mx-row-header';h.innerHTML='<div></div><div>보낸 사람</div><div>제목 / 내용</div><div>날짜</div>';listPane.prepend(h);}
    const existing=new Map($$('.mx-row[data-post-id]',listPane).map(row=>[row.dataset.postId,row])),wanted=new Set(posts.map(p=>p.id));
    for(const [id,row] of existing)if(!wanted.has(id))row.remove();
    const placeBefore=()=>$('.mx-loading-row,.mx-feed-end-sentinel',listPane)||null;
    posts.forEach(p=>{
      let row=existing.get(p.id),isNew=!row;if(!row){row=document.createElement('div');row.dataset.postId=p.id;row.tabIndex=0;row.setAttribute('role','button');row.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();detailHistory.length=0;openPostRow(row);}});makeRowDraggable(row);}
      row.className=`mx-row${p.privateAccount?' mx-protected':''}`;row.__gxPost=p;
      const select=$('.mx-select-col',row)||document.createElement('div');select.className='mx-select-col';select.replaceChildren();
      const networkReply=apiPostById.get(statusIdOf(p));
      const isReplyRow=!!(p.isReply||p.replyToId||networkReply?.replyToId||p.replyToHandle);
      if(isReplyRow){const arrow=document.createElement('img');arrow.className='mx-row-reply-arrow';arrow.src=extensionAsset('icons/reply-arrow.png');arrow.alt='답글';arrow.title='답글 게시물';select.appendChild(arrow);}
      else{
        const bookmark=document.createElement('button');bookmark.type='button';bookmark.className=`mx-row-action mx-bookmark${p.bookmarked?' is-active':''}`;bookmark.title=p.bookmarked?'북마크 취소':'북마크';bookmark.setAttribute('aria-label',bookmark.title);bookmark.textContent=p.bookmarked?'☑':'□';bookmark.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();const desired=!bookmark.classList.contains('is-active');setIconVisual(bookmark,'bookmark',desired);toggleAction(p,'bookmark',desired);});select.appendChild(bookmark);
        const like=document.createElement('button');like.type='button';like.className=`mx-row-action mx-like${p.liked?' is-active':''}`;like.title=p.liked?'마음에 들어요 취소':'마음에 들어요';like.setAttribute('aria-label',like.title);like.textContent=p.liked?'★':'☆';like.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();const desired=!like.classList.contains('is-active');setIconVisual(like,'like',desired);toggleAction(p,'like',desired);});select.appendChild(like);
      }
      const sender=$('.mx-sender-col',row)||document.createElement('div');sender.className='mx-sender-col';let avatar=$('.mx-row-avatar',sender);if(p.avatar){if(!avatar){avatar=document.createElement('img');avatar.className='mx-row-avatar';avatar.alt='';sender.prepend(avatar);}if(avatar.src!==p.avatar)avatar.src=p.avatar;}else avatar?.remove();let nm=$('.mx-sender-name',sender);if(!nm){nm=document.createElement('span');nm.className='mx-sender-name';sender.appendChild(nm);}
      const msg=$('.mx-message-col',row)||document.createElement('div');msg.className='mx-message-col';fillMessageCell(msg,p);
      const date=$('.mx-date-col',row)||document.createElement('div');date.className='mx-date-col';fillListCells(nm,date,p);
      if(isNew){row.append(select,sender,msg,date);listPane.insertBefore(row,placeBefore());existing.set(p.id,row);}
    });
    // 북마크·좋아요 화면은 새 글이 위에 끼어들어도 X 화면의 순서를 그대로 보여준다.
    if(isSavedKey(activeTimeline)){
      let cursor=$('.mx-row[data-post-id]',listPane);
      for(const post of posts){
        const row=existing.get(post.id);
        if(row===cursor)cursor=row.nextElementSibling;
        else listPane.insertBefore(row,cursor);
      }
    }
    let loading=$('.mx-loading-row',listPane);if(loadingMore||loadMoreMessage){if(!loading){loading=document.createElement('div');loading.className='mx-row mx-loading-row';loading.setAttribute('role','status');loading.innerHTML=`<div class="mx-loading-slot"><span class="mx-loading-spinner" aria-hidden="true"></span></div><div class="mx-sender-col">Gmail X</div><div class="mx-message-col"><span class="mx-loading-text"></span></div><div class="mx-date-col"></div>`;}const waiting=loadingMore||/불러오는 중입니다/.test(loadMoreMessage);loading.classList.toggle('is-loading',waiting);$('.mx-loading-text',loading).textContent=loadMoreMessage||'다음 게시물을 불러오는 중입니다…';listPane.appendChild(loading);}else loading?.remove();
    let sentinel=$('.mx-feed-end-sentinel',listPane);if(!sentinel){sentinel=document.createElement('div');sentinel.className='mx-feed-end-sentinel';sentinel.setAttribute('aria-hidden','true');}listPane.appendChild(sentinel);feedEndObserver?.observe(sentinel);
    listPane.scrollTop=scrollTop;statusLine.textContent=`${posts.length}개 게시글 · 목록을 내리면 다음 게시물을 불러옵니다`;
  }
  function openPostRow(row){const p=row.__gxPost;if(!p)return;try{detailHistory.length=0;showDetail(p);if(detailPane.classList.contains('hidden'))throw new Error('detail pane did not open');}catch(error){console.error('[X Mail] 게시물 상세 열기 실패',error);statusLine.textContent='게시물 상세를 표시하지 못했습니다.';}}
  function openAuthorTimeline(post){
    if(refuseWhileLocked())return;
    const username=String(post?.handle||'').replace(/^@/,'').match(/^[A-Za-z0-9_]+$/)?.[0];if(!username)return;
    const path='/'+username,label=`${post.author||username} (@${username})`;
    // The detail view may have temporarily navigated X to /status/:id for
    // replies. Clear that return hook so opening an author profile stays on
    // the requested profile timeline instead of bouncing back to the feed.
    conversationMode=false;conversationOriginalPath='';conversationRouteDepth=0;detailHistory.length=0;replyRequestToken++;
    if(currentView==='notifications')currentView='timeline';
    listTitle.textContent=label;
    switchTimeline('page:'+path,label,path);
  }
  // ===== 알림(업데이트 탭): X /notifications의 DOM을 읽어 메모리에만 보관한다 =====
  // NOTIFICATION_PARSE_START
  const NOTIFICATION_PATH='/notifications';
  const NOTIFICATION_ACTIONS={like:'마음에 들어합니다',repost:'재게시 했습니다',reply:'답글을 달았습니다',quote:'인용했습니다',mention:'멘션했습니다',follow:'팔로우했습니다'};
  // 위에서부터 먼저 맞는 종류를 쓴다("재게시를 마음에 들어함"은 like, "답글을 재게시"는 repost).
  const NOTIFICATION_PATTERNS=[
    ['like',/마음에 들어|좋아요를?\s*(?:눌|표시|했)|좋아합니다|\bliked\b/i],
    ['follow',/팔로우(?:했|합니다|하기 시작)|followed you/i],
    ['repost',/(?:재게시|리포스트|리트윗)(?:\s*했|함|합니다)|\b(?:reposted|retweeted)\b/i],
    ['quote',/인용(?:\s*했|함|합니다)|\bquoted\b/i],
    ['reply',/답글을?\s*(?:달|남|작성|보냈|게시)|\breplied\b/i],
    ['mention',/(?:멘션|언급)(?:\s*했|함|합니다)|\bmentioned\b/i]
  ];
  // X 아이콘 path 시작값. 사람 이름에 흔들리지 않도록 좋아요·재게시·팔로우는 아이콘을 문구보다 먼저 본다.
  const NOTIFICATION_ICONS=[['like','M20.884 13.19'],['repost','M4.75 3.79'],['follow','M17.863 13.44']];
  const RESERVED_PATHS=new Set(['home','explore','notifications','messages','search','settings','compose','i']);
  const classifyNotification=phrase=>NOTIFICATION_PATTERNS.find(([,pattern])=>pattern.test(phrase))?.[0]||'';
  // 화면이 visibility:hidden이면 innerText가 비므로 노드를 직접 읽는다. 이모지 img는 alt를 쓴다. skip은 선택자나 판별 함수다.
  function rawTextOf(node,skip){
    let out='';
    const walk=current=>{
      if(current.nodeType===3){out+=current.nodeValue;return;}
      if(current.nodeType!==1||(skip&&current!==node&&(typeof skip==='function'?skip(current):current.matches(skip))))return;
      if(current.tagName==='IMG')out+=current.getAttribute('alt')||'';
      else current.childNodes.forEach(walk);
    };
    if(node)walk(node);
    return out;
  }
  const textOf=(node,skip)=>rawTextOf(node,skip).replace(/\s+/g,' ').trim();
  // 게시물·인용 본문은 줄바꿈을 남기고 줄 안의 공백만 합친다.
  const postTextOf=node=>rawTextOf(node).replace(/\r\n?/g,'\n').replace(/[^\S\n]+/g,' ').replace(/ ?\n ?/g,'\n').trim();
  function handleFromHref(href){
    const handle=String(href||'').match(/^\/([A-Za-z0-9_]{1,15})$/)?.[1]||'';
    return RESERVED_PATHS.has(handle.toLowerCase())?'':handle;
  }
  const statusIdFromHref=href=>String(href||'').match(/^\/(?:[A-Za-z0-9_]{1,15}|i\/web)\/status\/(\d{1,30})(?:[/?]|$)/)?.[1]||'';
  // "1.2천", "1.2K" 같은 줄인 인원수를 숫자로 바꾼다.
  function notificationExtraCount(phrase){
    const found=phrase.match(/외\s*([\d.,]+)\s*([천만억]?)\s*명/)||phrase.match(/\band\s+([\d.,]+)\s*([KMB]?)\s+others?\b/i);
    if(!found)return 0;
    const unit={천:1e3,만:1e4,억:1e8,K:1e3,M:1e6,B:1e9}[found[2].toUpperCase()]||1;
    return Math.round(Number(found[1].replace(/,/g,''))*unit)||0;
  }
  // 알림 문장 요소: 첫 이름 링크에서 올라가며 행위 문구가 완성되는 가장 작은 블록을 찾는다.
  // bare는 사람 이름을 뺀 문자열을 돌려줘 이름 속 단어가 판별에 섞이지 않게 한다.
  function notificationSentence(article,nameLink,bare){
    if(nameLink){
      for(let node=nameLink.parentElement;node&&node!==article;node=node.parentElement){
        const phrase=bare(node);
        if(classifyNotification(phrase)||(node.hasAttribute('dir')&&phrase.length>=4))return node;
      }
    }
    const blocks=$$('[dir],span',article).filter(node=>!node.closest('[data-testid="tweetText"]'));
    return blocks.find(node=>classifyNotification(bare(node)))||blocks.find(node=>node.hasAttribute('dir')&&!node.closest('a')&&bare(node).length>3)||null;
  }
  // 게시물에 붙은 사진·동영상 ID. 글이 없는 게시물끼리 구분하는 데 쓴다. 이미지는 늦게 붙을 수 있어 키에는 넣지 않는다.
  function notificationMediaKey(article){
    return $$('img,video',article).map(node=>String(node.getAttribute('poster')||node.getAttribute('src')||'').match(/pbs\.twimg\.com\/(?:media|ext_tw_video_thumb|amplify_video_thumb|tweet_video_thumb)\/([^?./]+)/)?.[1]).filter(Boolean).join(',');
  }
  function parseGroupedNotification(article){
    const profileLinks=$$('a[href]',article).filter(link=>handleFromHref(link.getAttribute('href'))&&!link.closest('[data-testid="tweetText"]'));
    const nameLinks=profileLinks.filter(link=>textOf(link)&&!link.closest('[data-testid^="UserAvatar-Container"]'));
    const linkSet=new Set(nameLinks);
    const bare=node=>textOf(node,current=>linkSet.has(current)||current.matches('[data-testid="tweetText"],time'));
    const sentence=notificationSentence(article,nameLinks[0],bare);
    const phrase=textOf(sentence||article,'[data-testid="tweetText"],time');
    if(!phrase)return null;
    // X 링크에는 이름만 들어 있으므로 끝 글자 "님"도 이름의 일부다.
    let names=[...new Set(nameLinks.filter(link=>!sentence||sentence.contains(link)).map(link=>textOf(link)).filter(name=>!/^(?:외\s*)?[\d.,]+\s*(?:[천만억]?\s*명|[KMB]?\s*others?)$/i.test(name)))];
    let rest=bare(sentence||article);
    if(!names.length){
      const lead=phrase.match(/^(.+?)님(?=(?:이|과|은|께서)?(?:\s|,|$))/)?.[1]||phrase.match(/^(.+?)\s+(?:and\s+[\d.,]+\s*[KMB]?\s+others?|liked|reposted|retweeted|followed|replied|quoted|mentioned)\b/i)?.[1];
      if(lead){names=[lead.trim()];rest=phrase.slice(lead.length);}
    }
    const iconPaths=$$('svg path',article).filter(path=>!path.closest('[data-testid="tweetText"],a')).map(path=>path.getAttribute('d')||'');
    const type=NOTIFICATION_ICONS.find(([,start])=>iconPaths.some(d=>d.startsWith(start)))?.[0]||classifyNotification(rest)||'other';
    const extra=notificationExtraCount(rest);
    const avatarHandles=$$('[data-testid^="UserAvatar-Container-"]',article).map(node=>handleFromHref('/'+node.getAttribute('data-testid').slice('UserAvatar-Container-'.length)));
    const handles=[...new Set([...nameLinks,...profileLinks].map(link=>handleFromHref(link.getAttribute('href'))).concat(avatarHandles).filter(Boolean))];
    const statusIds=[...new Set($$('a[href*="/status/"]',article).filter(link=>!link.closest('[data-testid="tweetText"]')).map(link=>statusIdFromHref(link.getAttribute('href'))).filter(Boolean))],statusId=statusIds[0]||'';
    let preview=textOf($('[data-testid="tweetText"]',article));
    if(!preview&&sentence){
      const after=$$('[dir="auto"],[dir="ltr"]',article).filter(node=>!node.contains(sentence)&&!sentence.contains(node)&&!node.closest('a,button,time')&&!node.querySelector('a[href^="/"],time')&&!!(sentence.compareDocumentPosition(node)&Node.DOCUMENT_POSITION_FOLLOWING));
      preview=after.map(node=>textOf(node)).sort((a,b)=>b.length-a.length)[0]||'';
    }
    if(!names.length&&!handles.length&&type==='other'&&!preview)return null;
    const time=$('time',article)?.getAttribute('datetime')||'';
    const media=notificationMediaKey(article);
    const privateAccount=$$('[data-testid="icon-lock"],svg[aria-label]',article).some(node=>!node.closest('[data-testid="tweetText"]')&&(node.getAttribute('data-testid')==='icon-lock'||/protected|private|비공개|잠긴 계정/i.test(node.getAttribute('aria-label')||'')));
    const groupKey=`${type}|${statusId||preview||(type==='other'?phrase:'')}`;
    return {type,names:names.length?names:[handles[0]?`@${handles[0]}`:'알 수 없는 사용자'],total:Math.max(1,names.length+extra),handles,statusId,statusIds,preview,phrase,time,media,privateAccount,groupKey,identity:`${groupKey}|${time}|${[...handles].sort().join(',')||phrase}`};
  }
  // NOTIFICATION_PARSE_END
  function parseTweetNotification(article){
    const post=readPost(article);
    const statusId=statusIdOf(post);if(!statusId)return null;
    // 인용 카드는 작성자 이름 칸이 하나 더 있다. innerText에 기대지 않고 구조로 판별한다.
    const secondName=$$('[data-testid="User-Name"]',article)[1];
    const quoteBox=$('[data-testid="quoteTweet"]',article)||secondName?.closest('[role="link"]')||null;
    const textNodes=$$('[data-testid="tweetText"]',article);
    const isQuote=!!(quoteBox||secondName);
    const mainText=textNodes.find(node=>quoteBox?!quoteBox.contains(node):!secondName||!!(node.compareDocumentPosition(secondName)&Node.DOCUMENT_POSITION_FOLLOWING));
    post.text=mainText?normalizePostText(postTextOf(mainText)):isQuote?'':post.text;
    const quoteText=textNodes.find(node=>node!==mainText);
    if(post.quote&&quoteText)post.quote.text=normalizePostText(postTextOf(quoteText));
    // 인용 대상이 내 글일 때만 "인용"이다. 계정을 못 읽으면 답글이 아닌 인용만 "인용"으로 둔다.
    const account=currentAccount(),isReply=!!(post.isReply||post.replyToHandle);
    const quotedName=secondName||(quoteBox&&$('[data-testid="User-Name"]',quoteBox));
    const quotedHandle=textOf(quotedName).match(/@([A-Za-z0-9_]{1,15})/)?.[1]?.toLowerCase()||'';
    const type=isQuote&&(account?quotedHandle===account:!isReply)?'quote':isReply?'reply':'mention';
    const handle=handleFromHref('/'+String(post.handle||'').replace(/^@/,''));
    return {id:`status:${statusId}`,type,names:[post.author||'알 수 없는 사용자'],total:1,handles:handle?[handle]:[],statusId,preview:(post.text||'').replace(/\s+/g,' ')||((post.media||[]).length?'(사진)':''),phrase:'',time:post.time,privateAccount:!!post.privateAccount,post};
  }
  const notificationStore=new Map();
  let notificationState='loading',notificationLoading=false,notificationMoreMessage='',notificationRetryAfter=0,notificationProfileKey='',notificationOpening=false;
  // 알림 화면이 아직 그려지기 전의 이전 타임라인 글을 알림으로 읽지 않도록 알림 화면 표식을 확인한다.
  function notificationArticles(){
    if(detectTimeline()!=='notifications')return [];
    const scope=conversationScope();
    if(!$('article[data-testid="notification"],a[href="/notifications/mentions"]',scope))return [];
    return $$('article[data-testid="notification"],article[data-testid="tweet"]',scope).filter(article=>!article.closest('#'+ROOT_ID)&&!article.parentElement?.closest('article'));
  }
  function readNotification(article){
    try{return article.getAttribute('data-testid')==='notification'?parseGroupedNotification(article):parseTweetNotification(article);}
    catch(error){console.warn('[X Mail] 알림 해석 실패',error);return null;}
  }
  // 묶음 알림에 ID를 배정한다. 같은 내용(identity)을 먼저 잇고, 그다음 같은 대상이면서 사람이 겹치고
  // 시각이 같거나 인원이 늘어난 것을 갱신으로 본다. 나머지는 새 알림이며 겹치는 ID에는 순번을 붙인다.
  function assignNotificationIds(items){
    const taken=new Set(),saved=[...notificationStore.values()],grouped=items.filter(item=>!item.id);
    // 미디어는 양쪽에 다 있을 때만 비교한다.
    const claim=(item,match)=>{const found=saved.find(old=>!taken.has(old.id)&&(!old.media||!item.media||old.media===item.media)&&match(old));if(found){item.id=found.id;item.media=item.media||found.media;taken.add(found.id);}};
    for(const item of grouped)claim(item,old=>old.identity===item.identity);
    for(const item of grouped)if(!item.id)claim(item,old=>old.groupKey===item.groupKey&&old.handles.some(handle=>item.handles.includes(handle))&&(old.time===item.time||item.total>old.total));
    for(const item of grouped){
      if(item.id)continue;
      let id=item.identity;
      for(let order=2;taken.has(id)||notificationStore.has(id);order++)id=`${item.identity}#${order}`;
      item.id=id;taken.add(id);
    }
  }
  // 화면에 보이는 묶음은 X의 DOM 순서 그대로 둔다. 맨 위라면 목록 앞에, 아니면 원래 겹치던 자리에 끼운다.
  function placeNotifications(items,atTop){
    const batch=new Map(items.map(item=>[item.id,item])),old=[...notificationStore.values()];
    const added=items.filter(item=>!notificationStore.has(item.id)).length;
    const others=old.filter(item=>!batch.has(item.id));
    const first=old.findIndex(item=>batch.has(item.id));
    const at=atTop?0:first<0?others.length:old.slice(0,first).length;
    others.splice(at,0,...batch.values());
    notificationStore.clear();others.forEach(item=>notificationStore.set(item.id,item));
    return added;
  }
  function readNotifications(){
    const items=[];
    for(const article of notificationArticles()){
      const item=readNotification(article);if(!item)continue;
      item.source=article;items.push(item);
    }
    assignNotificationIds(items);
    return items;
  }
  function captureNotifications(){
    if(conversationMode||xTask)return 0;
    const items=readNotifications();
    items.forEach(item=>{item.sourceTop=window.scrollY;});
    return items.length?placeNotifications(items,window.scrollY<200):0;
  }
  async function settleNotifications(){
    const token=navToken,isCurrent=()=>token===navToken&&activeTimeline==='notifications';
    const emptyShown=()=>detectTimeline()==='notifications'&&!!$('[data-testid="emptyState"]',conversationScope());
    notificationState='loading';notificationBundle=null;renderActive();
    await waitFor(()=>{if(!isCurrent())return true;captureNotifications();return notificationStore.size||emptyShown();},8000,200);
    if(!isCurrent())return;
    notificationState=notificationStore.size?'ready':emptyShown()?'empty':notificationArticles().length?'parse-error':'timeout';
    renderActive();
  }
  // 이름은 칸에 들어가는 만큼만 보이고 나머지는 "외 N명"으로 줄인다.
  function fitSenderNames(row){
    const item=row.__gxNotification,name=$('.mx-sender-name',row),more=$('.mx-sender-more',row);
    if(!item||!name||!more)return;
    for(let shown=item.names.length;shown>0;shown--){
      const rest=item.total-shown;
      name.textContent=item.names.slice(0,shown).join(', ');more.textContent=rest>0?`외 ${rest}명`:'';
      // 폭을 잴 수 없으면(화면이 숨겨진 상태) 첫 이름만 남긴다.
      if(name.clientWidth&&name.scrollWidth<=name.clientWidth)break;
    }
  }
  function notificationRow(id){
    const row=document.createElement('div');row.className='mx-row mx-notification-row';row.dataset.notificationId=id;row.tabIndex=0;row.setAttribute('role','button');
    row.innerHTML='<div class="mx-select-col"></div><div class="mx-sender-col"><span class="mx-sender-name"></span><span class="mx-sender-more"></span></div><div class="mx-message-col"><strong class="mx-subject"></strong><span class="mx-snippet"></span></div><div class="mx-date-col"></div>';
    row.addEventListener('click',event=>{event.preventDefault();openNotification(row.dataset.notificationId);});
    row.addEventListener('keydown',event=>{if(event.key==='Enter'||event.key===' '){event.preventDefault();openNotification(row.dataset.notificationId);}});
    return row;
  }
  // ----- 묶음 알림: 게시물 여러 개를 확장 안의 작은 목록으로 보여준다 -----
  let notificationBundle=null;
  const BUNDLE_MAX=50;
  function closeNotificationBundle(){
    if(!notificationBundle)return;
    notificationBundle=null;listPane.scrollTop=0;renderActive();
  }
  function bundleRow(post){
    const row=document.createElement('div');row.className='mx-row mx-bundle-row';row.tabIndex=0;row.setAttribute('role','button');
    row.innerHTML='<div class="mx-select-col"></div><div class="mx-sender-col"><span class="mx-sender-name"></span></div><div class="mx-message-col"></div><div class="mx-date-col"></div>';
    $('.mx-sender-name',row).textContent=post.author||'알 수 없는 사용자';
    fillMessageCell($('.mx-message-col',row),post);
    $('.mx-date-col',row).textContent=post.time?formatListDate(post.time):'';
    const open=()=>{if(refuseWhileLocked())return;detailHistory.length=0;showDetail(post);};
    row.addEventListener('click',open);
    row.addEventListener('keydown',event=>{if(event.key==='Enter'||event.key===' '){event.preventDefault();open();}});
    return row;
  }
  function renderBundle(list){
    const {posts,title}=notificationBundle;
    $('.mx-list-count',root).textContent=posts.length?`${posts.length}개 중 1–${posts.length}`:'0개';
    const signature=JSON.stringify(['bundle',title,posts.map(post=>post.id)]);
    if(list.__mxSignature===signature)return;
    list.__mxSignature=signature;feedEndObserver?.disconnect();
    const head=element('div','mx-bundle-head');
    head.append(modalButton('← 알림 목록','mx-bundle-back',closeNotificationBundle),element('span','',title));
    const rows=posts.map(bundleRow);
    if(!rows.length)rows.push(element('div','mx-empty','묶인 게시물을 읽지 못했습니다. Ctrl+Shift+X를 눌러 X 알림 화면에서 확인해 주세요.'));
    list.replaceChildren(head,...rows);
  }
  function knownBundlePosts(item){
    return (item.statusIds||[]).map(id=>apiPostById.get(id)).filter(Boolean).map(record=>{const post=apiRecordToPost(record);fillFromCachedPost(post);return post;});
  }
  // X가 묶음을 눌러 연 화면에서 게시물을 읽는다. stale은 누르기 전부터 있던 노드다.
  async function readBundlePosts(token,stale){
    const found=new Map();
    const shown=()=>$$('article[data-testid="tweet"]',conversationScope()).filter(article=>!stale.has(article)&&!article.closest('#'+ROOT_ID)&&!article.parentElement?.closest('article'));
    const read=()=>{
      for(const article of shown()){
        try{
          const post=readPost(article),id=statusIdOf(post);
          if(!id||found.has(id))continue;
          post.text=normalizePostText(postTextOf($('[data-testid="tweetText"]',article)))||post.text;
          found.set(id,post);
        }catch(error){console.warn('[X Mail] 묶음 알림의 게시물 해석 실패',error);}
      }
      return found.size;
    };
    await waitFor(()=>token!==navToken||read(),6000,150);
    try{
      for(let idle=0,round=0;found.size&&found.size<BUNDLE_MAX&&idle<2&&round<6&&token===navToken;round++){
        const count=found.size;
        advanceXTimeline(shown());
        await waitFor(()=>read()>count,700,120);
        idle=found.size>count?0:idle+1;
      }
    }finally{if(!root.classList.contains('mx-hidden'))setPageLocked(true);}
    return [...found.values()];
  }
  async function openBundle(item,{moved,stale,token}){
    let posts=[];
    if(moved){
      posts=await readBundlePosts(token,stale);
      if(token!==navToken)return;
      history.back();
      if(!(await waitFor(()=>location.pathname===NOTIFICATION_PATH,5000,100)))routeTo('replaceState',NOTIFICATION_PATH);
    }
    conversationMode=false;conversationOriginalPath='';conversationRouteDepth=0;
    if(token!==navToken)return;
    if(!posts.length){
      posts=knownBundlePosts(item);
      if(!posts.length)console.warn('[X Mail] 묶음 알림을 읽지 못함',{type:item.type,moved,links:item.statusIds?.length||0});
    }
    const names=item.names[0]+(item.total>1?` 외 ${item.total-1}명`:'');
    notificationBundle={token,posts,title:`${names} · ${NOTIFICATION_ACTIONS[item.type]||item.phrase}`};
    listPane.scrollTop=0;renderActive();
  }
  function renderNotifications(){
    currentPosts=[];listTitle.textContent='업데이트';
    let list=$('.mx-notification-list',listPane);
    if(!list){feedEndObserver?.disconnect();list=document.createElement('div');list.className='mx-notification-list';listPane.replaceChildren(list);}
    if(notificationBundle&&notificationBundle.token!==navToken)notificationBundle=null;
    if(notificationBundle){renderBundle(list);return;}
    const items=[...notificationStore.values()];
    $('.mx-list-count',root).textContent=items.length?`${items.length}개 중 1–${items.length}`:'0개';
    const state=items.length?'ready':navBusy?'loading':notificationState;
    const signature=JSON.stringify([state,notificationLoading,notificationMoreMessage,items.map(item=>[item.id,item.type,item.names,item.total,item.preview,item.phrase,item.time,item.privateAccount])]);
    if(list.__mxSignature!==signature){
      list.__mxSignature=signature;
      feedEndObserver?.disconnect();
      const scrollTop=listPane.scrollTop;
      const existing=new Map($$('.mx-notification-row',list).map(row=>[row.dataset.notificationId,row]));
      const nodes=items.map(item=>{
        const row=existing.get(item.id)||notificationRow(item.id);
        row.__gxNotification=item;row.classList.toggle('mx-protected',!!item.privateAccount);
        $('.mx-subject',row).textContent=NOTIFICATION_ACTIONS[item.type]||item.phrase;
        $('.mx-snippet',row).textContent=item.preview.slice(0,140);
        $('.mx-date-col',row).textContent=item.time?formatListDate(item.time):'';
        return row;
      });
      if(!items.length){
        const empty=document.createElement('div');empty.className='mx-empty';empty.setAttribute('role','status');
        empty.textContent={loading:'알림을 불러오는 중입니다…',ready:'알림을 불러오는 중입니다…',empty:'표시할 알림이 없습니다.',timeout:'알림을 불러오지 못했습니다(시간 초과). 새로고침해 주세요.','parse-error':'X 알림 화면을 해석하지 못했습니다. X 화면 구조가 바뀌었을 수 있습니다.'}[state];
        nodes.push(empty);
      }else{
        if(notificationLoading||notificationMoreMessage){
          const footer=document.createElement('div');footer.className=`mx-row mx-loading-row${notificationLoading?' is-loading':''}`;footer.setAttribute('role','status');
          footer.innerHTML='<div class="mx-loading-slot"><span class="mx-loading-spinner" aria-hidden="true"></span></div><div class="mx-sender-col">Gmail X</div><div class="mx-message-col"><span class="mx-loading-text"></span></div><div class="mx-date-col"></div>';
          $('.mx-loading-text',footer).textContent=notificationLoading?'이전 알림을 불러오는 중입니다…':notificationMoreMessage;
          nodes.push(footer);
        }
        const sentinel=document.createElement('div');sentinel.className='mx-feed-end-sentinel';sentinel.setAttribute('aria-hidden','true');nodes.push(sentinel);
      }
      // 남아 있는 행은 옮기지 않아야 키보드 포커스가 유지된다.
      const keep=new Set(nodes);
      [...list.children].forEach(node=>{if(!keep.has(node))node.remove();});
      nodes.forEach((node,index)=>{if(list.children[index]!==node)list.insertBefore(node,list.children[index]||null);});
      listPane.scrollTop=scrollTop;
      const sentinel=$('.mx-feed-end-sentinel',list);if(sentinel)feedEndObserver?.observe(sentinel);
    }
    fitNotificationNames();
  }
  function fitNotificationNames(){$$('.mx-notification-row',listPane).forEach(fitSenderNames);}
  async function loadMoreNotifications(){
    const token=navToken,isCurrent=()=>!xTask&&token===navToken&&activeTimeline==='notifications'&&!conversationMode&&!activePost&&!root.classList.contains('mx-hidden');
    if(notificationLoading||notificationOpening||notificationBundle||navBusy||Date.now()<notificationRetryAfter||!notificationStore.size||!isCurrent()||detectTimeline()!=='notifications')return;
    const before=notificationStore.size;
    let loaded=false;
    notificationLoading=true;notificationMoreMessage='';renderActive();
    try{
      for(let retry=0;retry<6&&!loaded&&isCurrent();retry++){
        advanceXTimeline(notificationArticles());
        await waitFor(()=>{if(!isCurrent())return true;captureNotifications();return notificationStore.size>before;},850,120);
        loaded=notificationStore.size>before;
      }
    }finally{
      notificationLoading=false;
      if(!root.classList.contains('mx-hidden'))setPageLocked(true);
      if(!loaded&&isCurrent()){notificationRetryAfter=Date.now()+5000;notificationMoreMessage='이전 알림을 더 찾지 못했습니다. 잠시 뒤 아래로 스크롤하면 다시 시도합니다.';}
      if(activeTimeline==='notifications')renderActive();
    }
  }
  // X가 화면에서 치운 알림은 읽었던 위치로 되돌려 다시 그려지게 한 뒤 찾는다.
  async function findNotificationArticle(item){
    const match=()=>readNotifications().find(found=>found.id===item.id)?.source;
    if(item.source?.isConnected&&match()===item.source)return item.source;
    window.scrollTo(0,item.sourceTop||0);window.dispatchEvent(new Event('scroll'));
    return waitFor(match,3000,150);
  }
  async function openNotification(id){
    const item=notificationStore.get(id);if(!item||notificationOpening||refuseWhileLocked())return;
    if(item.type==='follow'&&item.handles[0]){
      notificationProfileKey='page:/'+item.handles[0];
      openAuthorTimeline({handle:'@'+item.handles[0],author:item.total===1?item.names[0]:item.handles[0]});
      return;
    }
    detailHistory.length=0;
    if(item.post){showDetail(item.post);return;}
    const many=item.statusIds?.length>1,byClick=many||!item.statusId;
    const known=many?null:apiPostById.get(item.statusId);
    if(known){const post=apiRecordToPost(known);fillFromCachedPost(post);showDetail(post);return;}
    notificationOpening=true;
    const token=navToken;
    try{
      const article=byClick?await findNotificationArticle(item):null;
      if(token!==navToken)return;
      if(byClick&&!article){
        if(many){await openBundle(item,{moved:false,stale:new Set(),token});return;}
        notify('X 화면에서 해당 알림을 찾지 못했습니다. 새로고침해 주세요.');return;
      }
      const stale=new Set($$('article'));
      // 뒤로 가기로 알림 목록에 돌아오도록 상세와 같은 대화 모드로 이동한다.
      conversationMode=true;conversationOriginalPath=location.pathname+location.search;conversationRouteDepth=0;
      if(article)article.click();
      else{history.pushState({},'',`/i/status/${item.statusId}`);window.dispatchEvent(new PopStateEvent('popstate',{state:history.state}));}
      const moved=await waitFor(()=>location.pathname!==NOTIFICATION_PATH,5000,100);
      if(token!==navToken)return;
      if(moved)conversationRouteDepth=1;
      const statusId=location.pathname.match(/\/status\/(\d{1,30})/)?.[1]||'';
      if(byClick&&!statusId){await openBundle(item,{moved,stale,token});return;}
      const found=statusId?await waitFor(()=>apiPostById.get(statusId)||liveStatusArticle(statusId),6000,100):null;
      if(token!==navToken)return;
      if(!found){
        conversationMode=false;conversationOriginalPath='';conversationRouteDepth=0;
        if(moved)history.back();
        notify('이 알림은 게시물 하나로 열 수 없습니다.');return;
      }
      const post=found instanceof Element?readPost(found):apiRecordToPost(found);
      if(found instanceof Element)post.text=normalizePostText(postTextOf($('[data-testid="tweetText"]',found)))||post.text;
      else fillFromCachedPost(post);
      showDetail(post);
    }finally{notificationOpening=false;}
  }
  // 팔로우 알림에서 연 프로필은 브라우저 뒤로 가기로 알림 목록에 돌아온다.
  function returnToNotifications(){
    if(xTask||location.pathname!==NOTIFICATION_PATH||navBusy||conversationMode||!notificationProfileKey||activeTimeline!==notificationProfileKey)return;
    navToken++;activeTimeline='notifications';currentView='notifications';notificationProfileKey='';detailHistory.length=0;
    closeDetail();listPane.scrollTop=0;syncNav();renderActive();
  }
  // ===== X 자동 조작 잠금 =====
  // X 화면을 바꾸는 작업(게시·라벨)은 한 번에 하나만 실행한다. 잠금 중에는 수집·이동·반응을 멈춘다.
  let xTask='';
  function xBusyReason(allowDrafts){
    if(xTask)return `${xTask} 중입니다. 끝난 뒤 다시 시도해 주세요.`;
    if(navBusy||followScanning||notificationOpening||inFlightReactions.size||(!allowDrafts&&xDraftPendingToken!==null))return 'X 화면에서 다른 작업이 진행 중입니다. 잠시 후 다시 시도해 주세요.';
    return '';
  }
  function setProgress(message){
    let box=document.getElementById('mx-x-progress');
    if(!message){box?.remove();return;}
    if(!box){box=document.createElement('div');box.id='mx-x-progress';box.setAttribute('role','status');box.appendChild(document.createElement('span'));document.documentElement.appendChild(box);}
    box.firstChild.textContent=message;
  }
  // task는 실패 안내 문구를, 성공하면 빈 문자열을 돌려준다.
  async function runExclusive(name,task,{allowDrafts=false}={}){
    const reason=xBusyReason(allowDrafts);if(reason)return reason;
    xTask=name;setProgress(`${name} 중…`);
    try{
      // 이미 돌고 있는 목록 불러오기는 잠금을 보고 스스로 멈춘다. 끝난 뒤에 시작한다.
      if(!(await waitFor(()=>!fillingScreen&&!loadingMore&&!notificationLoading&&!(replyLoading&&activePost),20000)))return '게시글을 불러오는 작업이 끝나지 않았습니다. 잠시 후 다시 시도해 주세요.';
      return await task();
    }finally{xTask='';setProgress('');}
  }
  function blockKeysWhileLocked(event){
    if(!xTask||!event.isTrusted)return;
    event.preventDefault();event.stopImmediatePropagation();
  }
  // ===== 라벨(내 X 리스트)·고정 리스트 =====
  // LABEL_PURE_START
  const LABEL_NAME_MAX=25;
  const isListId=value=>/^\d{1,30}$/.test(String(value||''));
  const isHandle=value=>/^[A-Za-z0-9_]{1,15}$/.test(String(value||''));
  const cleanName=value=>String(value||'').replace(/\s+/g,' ').trim();
  const homeTabKind=text=>/^(?:for you|추천)$/i.test(text)?'forYou':/^(?:following|팔로우 중|팔로잉)$/i.test(text)?'following':null;
  // 앞의 두 탭만 추천·팔로우다. 두 문구를 모두 모르는 언어면 위치로 판정한다.
  function homeRowKind(texts,index){
    if(index<0||index>1)return null;
    return homeTabKind(texts[index])||(texts.slice(0,2).some(text=>homeTabKind(text))?null:['forYou','following'][index]);
  }
  // ----- 판정 -----
  const hasExactHandle=(texts,handle)=>texts.some(text=>cleanName(text).toLowerCase()==='@'+String(handle).toLowerCase());
  const isPrivateLabel=text=>/private|비공개/i.test(String(text||''));
  // 이번 방문의 응답이 성공했고 소유자를 모르는 항목이 없을 때만 라벨 목록을 교체한다.
  const canReplaceLabels=(since,answeredSerial,incompleteSerial)=>answeredSerial>since&&!(incompleteSerial>since);
  const isConfirmedAdd=(operation,listId)=>operation?.ok===true&&operation.ids.includes(listId);
  function listRecordOf(value){
    const id=String(value?.id||''),name=cleanName(value?.name),owner=String(value?.owner||'').toLowerCase();
    const mode=/^(?:public|private)$/i.test(value?.mode)?String(value.mode).toLowerCase():'';
    const pinned=typeof value?.pinned==='boolean'?value.pinned:null;
    return isListId(id)&&name&&name.length<=100?{id,name,owner:isHandle(owner)?owner:'',mode,pinned}:null;
  }
  // 소유자를 확인한 내 리스트만 라벨이 된다.
  const ownedLists=(records,account)=>account?records.filter(record=>record.owner===account).map(({id,name})=>({id,name})):[];
  // 고정 탭의 저장 키. 같은 이름의 리스트가 하나뿐일 때만 ID를 쓴다.
  function pinnedKey(name,records){
    const ids=[...new Set(records.filter(record=>record.name===name).map(record=>record.id))];
    return ids.length===1?'list:'+ids[0]:'pin:'+name;
  }
  // LABEL_PURE_END
  const LABEL_STORE_KEY='mxLabels:';
  // 다른 탭에서 계정을 바꾸면 화면은 그대로여도 쿠키가 달라진다. 값은 비교에만 쓴다.
  const readTwid=()=>{try{return document.cookie.match(/(?:^|;\s*)twid=([^;]*)/)?.[1]||'';}catch(e){return '';}};
  const loadedTwid=readTwid();
  const twidUnchanged=()=>{const now=readTwid();return !loadedTwid||!now||now===loadedTwid;};
  const listSeen=new Map();
  let listSerial=0,ownListSerial=0,incompleteListSerial=0,labelAccount='',labelState={labels:null,pinned:null,syncTried:false,synced:false},labelLoading='',modalOpener=null;
  const listOps=[];
  function receiveListData(event){
    if(event.source!==window||event.origin!==location.origin||event.data?.source!=='gmail-x-list-data-v1'||!Array.isArray(event.data.lists))return;
    const op=String(event.data.op||''),serial=++listSerial,ok=event.data.ok===true,ids=[];
    const isListView=/^(?:ListsManagementPageTimeline|ListOwnerships|CombinedLists)$/.test(op);
    let ownerless=false;
    for(const item of event.data.lists){
      const record=listRecordOf(item);if(!record)continue;
      const previous=listSeen.get(record.id);
      const merged={...record,owner:record.owner||previous?.owner||'',mode:record.mode||previous?.mode||'',pinned:op==='PinnedTimelines'?true:record.pinned??previous?.pinned??null,op,serial};
      if(!merged.owner)ownerless=true;
      ids.push(record.id);listSeen.set(record.id,merged);
    }
    if(isListView){if(ok)ownListSerial=serial;if(!ok||ownerless)incompleteListSerial=serial;}
    if(/^(?:CreateList|DeleteList|ListAddMember)$/.test(op)){listOps.push({op,ok,ids,serial});if(listOps.length>20)listOps.shift();}
  }
  const listOpSince=(op,serial)=>listOps.find(item=>item.op===op&&item.serial>serial);
  const knownLists=()=>[...listSeen.values(),...(labelState.labels||[])];
  // 고정 탭 이름을 ID로 바꿀 때는 X가 고정됐다고 알려준 리스트만 쓴다.
  const pinnedRecords=()=>[...listSeen.values()].filter(record=>record.pinned===true);
  async function loadLabelState(){
    const account=currentAccount();if(!account||account===labelAccount||labelLoading===account)return;
    labelLoading=account;
    let stored=null;
    try{stored=(await draftsCall('get',[LABEL_STORE_KEY+account]))?.[LABEL_STORE_KEY+account]||null;}
    catch(error){console.debug('[X Mail] 라벨 캐시를 읽지 못함',error);}
    finally{labelLoading='';}
    if(currentAccount()!==account)return;
    const clean=list=>Array.isArray(list)?list.map(item=>({id:isListId(item?.id)?String(item.id):'',name:cleanName(item?.name)})).filter(item=>item.name):null;
    // 다른 계정에서 본 리스트는 섞지 않는다.
    if(labelAccount){listSeen.clear();listOps.length=0;}
    labelAccount=account;
    labelState={synced:stored?.synced===true,labels:clean(stored?.labels)?.filter(item=>item.id)??null,pinned:clean(stored?.pinned),syncTried:stored?.syncTried===true};
    renderLabels();renderPinned();
  }
  function saveLabelState(){
    if(!labelAccount)return;
    draftsCall('set',{[LABEL_STORE_KEY+labelAccount]:labelState}).catch(error=>console.debug('[X Mail] 라벨 캐시를 저장하지 못함',error));
  }
  function listNavItem(key,name){
    const button=document.createElement('button');button.type='button';button.className='mx-nav-item';button.dataset.key=key;button.title=name;button.setAttribute('aria-label',name);
    button.innerHTML=icons.tag;
    const label=document.createElement('span');label.textContent=name;button.appendChild(label);
    button.classList.toggle('active',key===activeTimeline);
    return button;
  }
  function navNote(text){const note=document.createElement('p');note.className='mx-nav-note';note.textContent=text;return note;}
  function acceptRowDrop(button,label){
    button.addEventListener('dragover',event=>{if(!isRowDrag(event))return;event.preventDefault();event.dataTransfer.dropEffect='copy';button.classList.add('mx-drop');});
    button.addEventListener('dragleave',()=>button.classList.remove('mx-drop'));
    button.addEventListener('drop',event=>{
      button.classList.remove('mx-drop');if(!isRowDrag(event))return;
      event.preventDefault();const handle=draggedHandle;draggedHandle='';addAuthorToLabel(handle,label);
    });
  }
  function renderLabels(){
    const host=$('#mx-labels',root);if(!host)return;
    const labels=labelState.labels;
    if(!labels?.length)host.replaceChildren(navNote(labels?'라벨이 없습니다.':'라벨을 아직 불러오지 않았습니다.'));
    else host.replaceChildren(...labels.map(label=>{const button=listNavItem('list:'+label.id,label.name);acceptRowDrop(button,label);return button;}));
    // 고정 리스트의 담기 가능 여부가 라벨 목록에 달려 있다.
    renderPinned();
  }
  function renderPinned(){
    const host=$('#mx-pinned',root);if(!host)return;
    const pinned=labelState.pinned;
    if(!pinned?.length){host.replaceChildren(navNote(pinned?'표시할 리스트가 없습니다.':'X 홈에서 고정한 리스트를 아직 확인하지 못했습니다.'));return;}
    host.replaceChildren(...pinned.map(item=>{
      const button=listNavItem(item.id?'list:'+item.id:'pin:'+item.name,item.name);
      const own=item.id&&labelState.labels?.find(label=>label.id===item.id);
      if(own)acceptRowDrop(button,own);
      return button;
    }));
  }
  // ----- 라벨에 끌어다 놓기: 이 화면의 메일 행에서 시작한 끌기만 받는다 -----
  const ROW_DRAG_TYPE='application/x-mx-row';
  let draggedHandle='',openedForDrag=false;
  const isRowDrag=event=>!!draggedHandle&&!!event.dataTransfer?.types.includes(ROW_DRAG_TYPE);
  // 라벨이 '더보기' 안에 있어 끄는 동안만 펼치고, 끝나면 원래 상태로 돌린다.
  function endRowDrag(){
    draggedHandle='';window.removeEventListener('mousemove',endReleasedDrag,true);
    if(openedForDrag){openedForDrag=false;setMoreOpen(false);}
  }
  // 끄던 행이 다시 그려져 사라지면 dragend가 오지 않는다. 버튼을 뗀 첫 이동에서 마무리한다.
  function endReleasedDrag(event){if(!event.buttons)endRowDrag();}
  function makeRowDraggable(row){
    row.draggable=true;
    row.addEventListener('dragstart',event=>{
      const handle=String(row.__gxPost?.handle||'').replace(/^@/,'');
      if(!isHandle(handle)){event.preventDefault();return;}
      draggedHandle=handle;event.dataTransfer.setData(ROW_DRAG_TYPE,row.dataset.postId);event.dataTransfer.effectAllowed='copy';
      window.addEventListener('mousemove',endReleasedDrag,true);
      // dragstart 안에서 배치를 바꾸면 Chrome이 끌기를 취소할 수 있어 다음 틱에 펼친다.
      setTimeout(()=>{if(draggedHandle&&!openedForDrag&&$('#mx-more-items',root).classList.contains('hidden')){openedForDrag=true;setMoreOpen(true);}},0);
    });
    row.addEventListener('dragend',endRowDrag);
  }
  // ----- 고정 리스트: X 홈 탭 줄에서 읽는다 -----
  function pinnedTabs(){
    const tabList=homeTabs().find(tab=>homeTabKey(tab)==='forYou')?.closest('[role="tablist"]');
    if(!tabList)return null;
    return $$('[role="tab"]',tabList).filter(tab=>!homeTabKey(tab)&&textOf(tab));
  }
  function pinnedTabKey(tab){
    const id=(tab.getAttribute('href')||'').match(/^\/i\/lists\/(\d{1,30})$/)?.[1];
    return id?'list:'+id:pinnedKey(textOf(tab),pinnedRecords());
  }
  function capturePinned(){
    const path=location.pathname.replace(/\/+$/,'');
    if(!labelAccount||(path&&path!=='/home'))return;
    const tabs=pinnedTabs();if(!tabs)return;
    const pinned=tabs.map(tab=>{const key=pinnedTabKey(tab);return {id:key.startsWith('list:')?key.slice(5):'',name:textOf(tab)};});
    if(JSON.stringify(pinned)===JSON.stringify(labelState.pinned))return;
    labelState.pinned=pinned;saveLabelState();renderPinned();
  }
  async function goPinnedTab(name,wanted,stale){
    const path=location.pathname.replace(/\/+$/,'');
    if(path&&path!=='/home'&&!(await spaNavigate('/home',wanted)))return false;
    const matches=()=>(pinnedTabs()||[]).filter(tab=>textOf(tab)===name);
    await waitFor(()=>!wanted()||pinnedTabs(),6000);
    if(!wanted()||matches().length!==1)return false;
    const tab=matches()[0];
    if(tab.getAttribute('aria-selected')!=='true'){
      const top=topArticleId();
      tab.click();
      if(!(await waitFor(()=>!wanted()||matches()[0]?.getAttribute('aria-selected')==='true',4000)))return false;
      await waitFor(()=>{const t=topArticleId();return !wanted()||(t&&t!==top);},5000);
      await sleep(300);
    }
    return (await replaced(stale,wanted))&&wanted();
  }
  // 글이 없는 리스트도 도착하면 성공이다. 이전 화면의 글이 남아 있으면 실패로 본다.
  async function goList(path,key,wanted){
    const moving=location.pathname!==path,previous=new Set(moving?articles():[]);
    if(moving){
      // 이동 전 화면의 글은 실패해도 이 리스트에 저장하지 않는다.
      previous.forEach(node=>leftoverArticles.set(node,{key:'away',url:postUrl(node)}));
      const link=$$('a[href]').find(a=>a.getAttribute('href')===path&&!a.closest('#'+ROOT_ID));
      if(link)link.click();else routeTo('pushState',path);
    }
    const settled=()=>{const first=articles()[0];return detectTimeline()===key&&(first?!previous.has(first)&&!isLeftover(first,key):!!$('[data-testid="emptyState"]',conversationScope()));};
    await sleep(400);
    await waitFor(()=>!wanted()||settled(),6000);
    const first=articles()[0];
    return wanted()&&detectTimeline()===key&&(!first||!previous.has(first)&&!isLeftover(first,key));
  }
  // ----- 공통 자동 조작: Gmail 화면 아래에서 X 화면을 조작하고, 끝나면 연 창을 닫고 원래 주소로 돌아온다 -----
  const newXDialog=(before,matches)=>xDialogs().find(dialog=>!before.has(dialog)&&matches(dialog));
  // X 창을 닫지 못했을 때 새로 여는 주소. 안내를 띄운 뒤 이동한다.
  let xReloadPath='';
  // 늦게 뜨는 창까지 닫는다. 1초 동안 새 창이 없어야 끝난 것으로 본다.
  async function closeXWindows(before){
    const clicked=new Set(),opened=()=>xDialogs().filter(found=>!before.has(found));
    const closeButton=dialog=>{
      // '완료'는 새 리스트의 멤버 추가 단계에서만 누른다. 다른 창에서는 저장이 될 수 있다.
      const words=/^\/i\/lists\/\d+\/members/.test(location.pathname)?/^(?:close|닫기|done|완료)$/i:/^(?:close|닫기)$/i;
      return $('[data-testid="app-bar-close"]',dialog)||$$('button,[role="button"]',dialog).find(button=>words.test(textOf(button)||button.getAttribute('aria-label')||''));
    };
    for(let round=0,quiet=0;round<30&&quiet<5;round++){
      const dialogs=opened();
      if(dialogs.length){
        quiet=0;$('[data-testid="confirmationSheetCancel"]')?.click();
        const button=closeButton(dialogs.at(-1));
        if(button&&!clicked.has(button)){clicked.add(button);button.click();}
      }else quiet++;
      await sleep(200);
    }
    return !opened().length;
  }
  async function onXScreen(work,returnPath){
    if(xDialogs().length)return 'X 화면에 열린 창이 있어 중단했습니다. X 화면에서 닫은 뒤 다시 시도해 주세요.';
    const account=currentAccount();if(!account)return '현재 X 계정을 확인하지 못해 중단했습니다.';
    await loadLabelState();
    if(labelAccount!==account)return '현재 계정의 라벨 정보를 준비하지 못해 중단했습니다. 다시 시도해 주세요.';
    if(!twidUnchanged())return '다른 탭에서 X 계정이 바뀐 것 같아 중단했습니다. 페이지를 새로고침해 주세요.';
    if(activePost||conversationMode){
      const back=conversationMode&&conversationRouteDepth>0?conversationOriginalPath:'';
      detailHistory.length=0;replyRequestToken++;closeDetail();
      if(back&&!(await waitFor(()=>location.pathname+location.search===back,8000,100)))return '상세 화면을 닫지 못해 중단했습니다.';
    }
    const original=location.pathname+location.search,before=new Set(xDialogs()),away=new Set();
    const wasHidden=root.classList.contains('mx-hidden');
    // body가 보여야 X 입력란에 초점과 글자가 들어간다. 사용자가 꺼 둔 화면은 그대로 둔다.
    if(!wasHidden){xScreenOpen=true;setPageLocked(true);}
    try{
      return await work({account,before,away,sameAccount:()=>currentAccount()===account&&twidUnchanged()});
    }catch(error){
      console.warn('[X Mail] X 화면 작업 실패',error);return '작업 중 오류가 발생했습니다. X에서 결과를 확인해 주세요.';
    }finally{
      try{
        await closeXWindows(before);
        const target=returnPath?returnPath(original):original;
        if(location.pathname+location.search!==target){
          // 다녀온 화면의 글은 돌아온 타임라인에 저장하지 않는다.
          articles().forEach(node=>away.add(node));
          away.forEach(node=>leftoverArticles.set(node,{key:'away',url:postUrl(node)}));
          routeTo('replaceState',target);
          await waitFor(()=>location.pathname+location.search===target&&!articles().some(node=>away.has(node)),5000,100);
        }
        // 주소를 돌린 뒤에도 창이 남으면 X의 홈 링크로, 그래도 남으면 새로 열어 없앤다.
        if(!(await closeXWindows(before))){
          $('a[data-testid="AppTabBar_Home_Link"],a[href="/home"]')?.click();
          if(!(await closeXWindows(before)))xReloadPath=target;
        }
      }finally{if(!wasHidden){xScreenOpen=false;revealRoot();}}
    }
  }
  function finishLabelTask(failure,success){
    const message=failure||success;
    notify(message,failure?10000:6000);
    if(xReloadPath){
      const path=xReloadPath;xReloadPath='';
      try{sessionStorage.setItem('mx_pending_toast',message);}catch(e){}
      // 라벨 캐시 저장이 끝날 시간을 둔다.
      setTimeout(()=>location.assign(location.origin+path),300);return;
    }
    setTimeout(()=>refresh(),600);
  }
  // ----- 읽기 -----
  async function readMyLists(){
    return onXScreen(async({account,sameAccount})=>{
      const since=listSerial,path=`/${account}/lists`;
      routeTo('pushState',path);
      const cells=()=>$$('[data-testid="primaryColumn"] [data-testid="listCell"]');
      const arrived=await waitFor(()=>location.pathname.toLowerCase()===path&&(ownListSerial>since||cells().length),10000);
      if(!arrived)return '내 리스트 화면을 읽지 못했습니다. 라벨 관리에서 다시 불러올 수 있습니다.';
      for(let idle=0,round=0;round<10&&idle<2;round++){
        const serial=listSerial;
        cells().at(-1)?.scrollIntoView({block:'end',behavior:'auto'});window.dispatchEvent(new Event('scroll'));
        idle=(await waitFor(()=>listSerial>serial,1200,150))?0:idle+1;
      }
      if(!sameAccount())return 'X 계정이 바뀌어 중단했습니다.';
      const all=[...listSeen.values()],fresh=all.filter(record=>record.serial>since);
      // 이번 방문에 X가 목록을 다시 보냈으면 그 결과만, 캐시를 썼으면 이번 페이지에서 본 것 전체를 쓴다.
      const answered=canReplaceLabels(since,ownListSerial,incompleteListSerial),labels=ownedLists(answered?fresh:all,account);
      if(!labels.length&&!answered)return '내 리스트를 확인하지 못했습니다. 페이지를 새로고침한 뒤 다시 시도해 주세요.';
      labelState.labels=answered?labels:[...labels,...(labelState.labels||[]).filter(old=>!labels.some(label=>label.id===old.id))];
      if(answered)labelState.synced=true;
      saveLabelState();renderLabels();
      return '';
    });
  }
  async function syncLabels(){
    await loadLabelState();
    const failure=await runExclusive('라벨 불러오기',()=>{labelState.syncTried=true;saveLabelState();return readMyLists();});
    finishLabelTask(failure,'라벨을 불러왔습니다.');
    return failure;
  }
  // 아직 읽지 않은 계정은 홈 화면이 한가할 때 한 번만 자동으로 읽는다. 실패해도 자동으로 다시 시도하지 않는다.
  function autoSyncLabels(){
    const idle=()=>!xBusyReason(false)&&!fillingScreen&&!loadingMore&&!activePost&&!composers.length&&!root.classList.contains('mx-hidden')&&$('#mx-modal',root).hidden&&$('#mx-toast',root).hidden
      &&(activeTimeline==='forYou'||activeTimeline==='following')&&(detectTimeline()==='forYou'||detectTimeline()==='following');
    let checking=false;
    setInterval(async()=>{
      if(checking||xTask)return;
      checking=true;
      try{
        await loadLabelState();
        if(labelAccount&&labelAccount===currentAccount()&&!labelState.synced&&!labelState.syncTried&&idle())await syncLabels();
      }finally{checking=false;}
    },2000);
  }
  // ----- 만들기 -----
  async function createList(name,isPrivate,onCreated){
    return onXScreen(async({account,before,sameAccount})=>{
      const known=new Set(knownLists().map(record=>record.id));
      routeTo('pushState','/i/lists/create');
      const dialog=await waitFor(()=>newXDialog(before,found=>$('input[name="name"]',found)),6000);
      if(!dialog)return 'X의 새 리스트 창을 찾지 못해 중단했습니다.';
      const input=$('input[name="name"]',dialog),boxes=$$('input[type="checkbox"]',dialog);
      if(boxes.length!==1)return '비공개 설정을 찾지 못해 만들지 않았습니다.';
      const box=boxes[0];
      // 이 체크박스가 비공개 설정인지 주변 문구로 확인한다.
      const describes=()=>{
        const labelled=(box.getAttribute('aria-labelledby')||'').split(/\s+/).map(id=>id&&document.getElementById(id)?.textContent||'').join(' ');
        if(isPrivateLabel(box.getAttribute('aria-label'))||isPrivateLabel(labelled))return true;
        for(let node=box.parentElement;node&&node!==dialog&&!node.contains(input)&&!$('button',node);node=node.parentElement)if(isPrivateLabel(node.textContent))return true;
        return false;
      };
      if(!describes())return '체크박스가 비공개 설정인지 확인하지 못해 만들지 않았습니다.';
      input.focus();
      Object.getOwnPropertyDescriptor(HTMLInputElement.prototype,'value').set.call(input,name);
      input.dispatchEvent(new Event('input',{bubbles:true}));
      if(box.checked!==isPrivate)box.click();
      await sleep(300);
      if(input.value!==name||box.checked!==isPrivate)return '이름 또는 비공개 설정을 확인하지 못해 만들지 않았습니다.';
      const nextButtons=()=>$$('button,[role="button"]',dialog).filter(button=>/^(?:next|다음)$/i.test(textOf(button))&&!button.disabled&&button.getAttribute('aria-disabled')!=='true');
      if(!(await waitFor(()=>nextButtons().length===1,3000,100)))return '새 리스트 창의 다음 버튼을 찾지 못해 만들지 않았습니다.';
      // 여기부터 click까지는 await를 두지 않는다.
      if(!sameAccount()||location.pathname!=='/i/lists/create'||!dialog.isConnected||input.value!==name||box.checked!==isPrivate)return '화면 상태가 달라져 만들지 않았습니다.';
      const since=listSerial;
      nextButtons()[0].click();
      const createdId=()=>{
        const record=[...listSeen.values()].find(item=>item.serial>since&&item.op==='CreateList'&&item.name===name&&!known.has(item.id));
        const fromPath=location.pathname.match(/^\/i\/lists\/(\d{1,30})(?:\/|$)/)?.[1];
        return record?.id||(fromPath&&!known.has(fromPath)?fromPath:'');
      };
      const id=await waitFor(createdId,10000,200);
      // 다음 단계(멤버 추가) 창이 뜬 뒤에 닫도록 화면이 넘어가기를 기다린다.
      if(id)await waitFor(()=>location.pathname!=='/i/lists/create',3000,100);
      if(!id)return '리스트가 만들어졌는지 확인하지 못했습니다. 중복 생성을 막기 위해 X에서 먼저 확인해 주세요.';
      listSeen.set(id,{mode:'',pinned:null,serial:since,...listSeen.get(id),id,name,owner:account,op:'CreateList'});
      labelState.labels=[...(labelState.labels||[]).filter(label=>label.id!==id),{id,name}];
      saveLabelState();renderLabels();
      onCreated({id,name});
      if(isPrivate&&!(await waitFor(()=>listSeen.get(id)?.serial>since&&listSeen.get(id).mode==='private',4000,200)))return '비공개 여부를 확인하지 못했습니다. X에서 바로 확인해 주세요.';
      return '';
    });
  }
  async function createLabel(name,isPrivate){
    if(labelExists(name)){notify('이미 있는 라벨입니다');return;}
    let created=null;
    const failure=await runExclusive('라벨 만들기',()=>createList(name,isPrivate,item=>{created=item;}));
    // 기존 리스트를 아직 읽지 않은 상태에서 만들었으면 이어서 읽는다.
    // 새로 열 예정이면 읽지 않는다. syncTried만 저장되면 자동 읽기가 다시 돌지 않는다.
    if(created&&!labelState.synced&&!xReloadPath){
      const readFailure=await runExclusive('라벨 불러오기',()=>{labelState.syncTried=true;saveLabelState();return readMyLists();});
      if(readFailure)console.debug('[X Mail] 생성 뒤 라벨 읽기 실패',readFailure);
      if(!labelState.labels?.some(label=>label.id===created.id)){labelState.labels=[...(labelState.labels||[]),created];saveLabelState();renderLabels();}
    }
    finishLabelTask(failure,`'${name}' 라벨을 만들었습니다.`);
  }
  // ----- 담기: 작성자를 리스트에 추가만 한다 -----
  async function addMember(handle,label){
    return onXScreen(async({before,sameAccount})=>{
      if(!labelState.labels?.some(item=>item.id===label.id))return '현재 계정의 라벨이 아니어서 중단했습니다.';
      const path='/'+handle,onProfile=()=>location.pathname.toLowerCase()===path.toLowerCase();
      routeTo('pushState',path);
      const actions=await waitFor(()=>{
        const column=$('[data-testid="primaryColumn"]'),userName=column&&$('[data-testid="UserName"]',column);
        return onProfile()&&userName&&hasExactHandle($$('span',userName).map(node=>textOf(node)),handle)&&$('[data-testid="userActions"]',column);
      },8000);
      if(!actions)return `@${handle} 프로필의 메뉴를 찾지 못해 중단했습니다.`;
      actions.click();
      const item=await waitFor(()=>$$('[role="menu"] a[href="/i/lists/add_member"],[role="menu"] [data-testid="add_member"]').find(found=>!found.closest('#'+ROOT_ID)),3000,100);
      if(!item){$('[data-testid="mask"]')?.click();return "프로필 메뉴에서 '리스트에 추가'를 찾지 못해 중단했습니다.";}
      item.click();
      const dialog=await waitFor(()=>newXDialog(before,found=>$('[data-testid="listCell"]',found)),8000);
      if(!dialog)return "'리스트에 추가' 창을 확인하지 못해 중단했습니다.";
      const cells=()=>$$('[data-testid="listCell"]',dialog);
      // 셀의 첫 글자 요소가 리스트 이름이다. 설명·소유자 문구는 비교하지 않는다.
      const nameOf=cell=>textOf($$('[dir],span',cell).find(node=>textOf(node)));
      const visible=()=>cells().filter(cell=>nameOf(cell)===label.name);
      const found=new Set();let duplicated=false;
      const collect=()=>{const now=visible();if(now.length>1)duplicated=true;now.forEach(cell=>found.add(textOf(cell)));};
      // 화면 밖 셀은 DOM에서 빠질 수 있어 내려가며 확인한다.
      for(let round=0;round<30;round++){
        collect();
        const last=textOf(cells().at(-1));
        cells().at(-1)?.scrollIntoView({block:'start',behavior:'auto'});
        if(!(await waitFor(()=>textOf(cells().at(-1))!==last,800,100)))break;
      }
      collect();
      if(duplicated||found.size>1)return '같은 이름의 리스트가 여러 개라 대상을 정할 수 없어 중단했습니다.';
      for(let round=0;round<30&&found.size&&!visible().length;round++){
        const first=textOf(cells()[0]);
        cells()[0]?.scrollIntoView({block:'end',behavior:'auto'});
        if(!(await waitFor(()=>textOf(cells()[0])!==first,800,100)))break;
      }
      const matches=visible();
      if(matches.length!==1)return `'${label.name}' 리스트를 창에서 찾지 못해 중단했습니다.`;
      const cell=matches[0],checkOf=node=>node.matches('[aria-checked]')?node:$('[aria-checked]',node)||node.closest('[aria-checked]');
      const box=checkOf(cell),state=box?.getAttribute('aria-checked');
      if(state==='true')return `@${handle} 계정은 이미 '${label.name}' 라벨에 담겨 있습니다.`;
      if(state!=='false')return '선택 상태를 확인하지 못해 중단했습니다.';
      const others=()=>cells().filter(other=>other!==cell).map(other=>checkOf(other)?.getAttribute('aria-checked')).join();
      const untouched=others();
      // 여기부터 click까지는 await를 두지 않는다.
      if(!sameAccount()||!dialog.isConnected||!cell.isConnected)return '화면 상태가 달라져 중단했습니다.';
      const since=listSerial;
      box.click();
      if(!(await waitFor(()=>box.getAttribute('aria-checked')==='true',3000,100)))return '리스트 선택을 확인하지 못했습니다. X에서 확인해 주세요.';
      if(others()!==untouched||!sameAccount())return '다른 리스트의 선택이나 계정이 달라져 저장하지 않았습니다.';
      const save=$$('button,[role="button"]',dialog).filter(button=>/^(?:save|저장|done|완료)$/i.test(textOf(button)));
      if(save.length>1)return '저장 버튼을 정할 수 없어 저장하지 않았습니다.';
      if(save.length){
        if(!(await waitFor(()=>!save[0].disabled&&save[0].getAttribute('aria-disabled')!=='true',3000,100)))return '저장 버튼이 활성화되지 않아 저장하지 않았습니다.';
        save[0].click();
      }
      // 창이 닫힌 것은 근거가 아니다. 이 리스트에 대한 X 응답만 성공이다.
      const added=await waitFor(()=>listOps.find(item=>item.op==='ListAddMember'&&item.serial>since&&(!item.ok||isConfirmedAdd(item,label.id))),8000,100);
      return isConfirmedAdd(added,label.id)?'':'담겼는지 확인하지 못했습니다. X에서 확인해 주세요.';
    });
  }
  async function addAuthorToLabel(handle,label){
    if(!isHandle(handle)||!isListId(label?.id))return;
    if((labelState.labels||[]).filter(item=>item.name===label.name).length!==1){notify('같은 이름의 라벨이 여러 개라 대상을 정할 수 없습니다.');return;}
    const failure=await runExclusive('라벨에 담기',()=>addMember(handle,label));
    finishLabelTask(failure,`@${handle} 계정을 '${label.name}' 라벨에 담았습니다.`);
  }
  // ----- 삭제 -----
  function forgetList(id){
    const key='list:'+id;
    listSeen.delete(id);delete timelineStore.lists[key];loadedCaches.delete(key);
    try{localStorage.removeItem(CACHE_PREFIX+key);}catch(e){}
    labelState.labels=(labelState.labels||[]).filter(label=>label.id!==id);
    if(labelState.pinned)labelState.pinned=labelState.pinned.filter(item=>item.id!==id);
    saveLabelState();renderLabels();renderPinned();
  }
  async function deleteList(label){
    const listPath='/i/lists/'+label.id;
    return onXScreen(async({before,away,sameAccount})=>{
      if(!labelState.labels?.some(item=>item.id===label.id))return '현재 계정의 라벨이 아니어서 삭제하지 않았습니다.';
      routeTo('pushState',listPath);
      const column=()=>$('[data-testid="primaryColumn"]');
      // 리스트 수정 링크는 내 리스트에만 있다.
      const edit=await waitFor(()=>location.pathname===listPath&&column()&&$$('span',column()).some(node=>textOf(node)===label.name)&&$(`a[href="${listPath}/info"]`,column()),8000);
      if(!edit)return '내 리스트의 수정 버튼과 이름을 확인하지 못해 삭제하지 않았습니다.';
      articles().forEach(node=>away.add(node));
      edit.click();
      const dialog=await waitFor(()=>newXDialog(before,found=>$('input[name="name"]',found)),6000);
      if(!dialog)return '리스트 수정 창을 찾지 못해 삭제하지 않았습니다.';
      const input=$('input[name="name"]',dialog);
      if(!(await waitFor(()=>cleanName(input.value)===label.name,3000,100)))return '리스트 이름이 달라 삭제하지 않았습니다.';
      // testid가 없는 X 화면이 있어, 문구가 정확히 삭제인 버튼 하나만 대신 쓴다.
      const buttons=()=>$$('button,[role="button"]',dialog);
      const findRemove=()=>{
        const marked=$('[data-testid="deleteList"]',dialog);
        if(marked)return marked;
        const named=buttons().filter(button=>/^(?:리스트 ?삭제(?:하기)?|delete list)$/i.test(textOf(button)));
        // 버튼 역할이 겹쳐 감싸진 경우는 안쪽 하나로 센다.
        const inner=named.filter(button=>!named.some(other=>other!==button&&button.contains(other)));
        return inner.length===1?inner[0]:null;
      };
      const remove=await waitFor(findRemove,4000,100);
      if(!remove){
        console.warn('[X Mail] 리스트 수정 창의 버튼',buttons().map(button=>textOf(button)));
        return '삭제 버튼을 찾지 못해 중단했습니다.';
      }
      if(!sameAccount()||!dialog.isConnected||!remove.isConnected||cleanName(input.value)!==label.name)return '화면 상태가 달라져 삭제하지 않았습니다.';
      if($('[data-testid="confirmationSheetConfirm"]'))return '다른 확인 창이 열려 있어 삭제하지 않았습니다.';
      remove.click();
      const confirm=await waitFor(()=>$('[data-testid="confirmationSheetConfirm"]'),4000,100);
      if(!confirm)return '삭제 확인 창을 찾지 못해 중단했습니다.';
      if(!sameAccount()||location.pathname!==listPath+'/info'&&location.pathname!==listPath)return '화면 상태가 달라져 삭제하지 않았습니다.';
      const since=listSerial;
      confirm.click();
      const result=await waitFor(()=>listOpSince('DeleteList',since),10000,200);
      if(!result?.ok)return '삭제됐는지 확인하지 못했습니다. X에서 확인해 주세요.';
      forgetList(label.id);
      return '';
    },original=>original.startsWith(listPath)?'/home':original);
  }
  async function deleteLabel(label){
    if((labelState.labels||[]).filter(item=>item.name===label.name).length!==1){notify('같은 이름의 라벨이 여러 개입니다. X에서 직접 삭제해 주세요.');return;}
    const viewing=activeTimeline==='list:'+label.id;
    const failure=await runExclusive('라벨 삭제',()=>deleteList(label));
    finishLabelTask(failure,`'${label.name}' 라벨을 삭제했습니다.`);
    if(!failure&&viewing)goHome();
  }
  // ----- 새 라벨·라벨 관리 창 -----
  function element(tag,className,text){const node=document.createElement(tag);if(className)node.className=className;if(text!==undefined)node.textContent=text;return node;}
  function modalButton(text,className,onClick){const button=element('button',className,text);button.type='button';button.addEventListener('click',onClick);return button;}
  function closeModal(){
    const modal=$('#mx-modal',root);if(!modal||modal.hidden)return;
    modal.hidden=true;modal.replaceChildren();
    if(modalOpener?.isConnected)modalOpener.focus();
    modalOpener=null;
  }
  function showModal(title,...content){
    const modal=$('#mx-modal',root);
    if(modal.hidden)modalOpener=document.activeElement;
    const box=element('div','mx-modal-box'),heading=element('h2','',title);
    box.setAttribute('role','dialog');box.setAttribute('aria-modal','true');box.setAttribute('aria-labelledby','mx-modal-title');heading.id='mx-modal-title';
    box.append(heading,...content);modal.replaceChildren(box);modal.hidden=false;
    return box;
  }
  function trapModalFocus(event){
    if(event.key!=='Tab')return;
    const items=$$('button,input',event.currentTarget).filter(node=>!node.disabled);if(!items.length)return;
    const index=items.indexOf(document.activeElement),next=event.shiftKey?index-1:index+1;
    if(index<0||next<0||next>=items.length){event.preventDefault();items[event.shiftKey?items.length-1:0].focus();}
  }
  const labelExists=name=>(labelState.labels||[]).some(label=>label.name===cleanName(name));
  function openNewLabel(){
    const form=element('form'),field=element('label','mx-modal-field'),input=element('input'),check=element('label','mx-modal-check'),box=element('input');
    input.type='text';input.maxLength=LABEL_NAME_MAX;input.autocomplete='off';
    field.append(element('span','','새 라벨 이름'),input);
    box.type='checkbox';box.checked=true;check.append(box,element('span','','비공개'));
    const actions=element('div','mx-modal-actions'),submit=element('button','mx-modal-primary','만들기');
    submit.type='submit';submit.disabled=true;
    actions.append(modalButton('취소','mx-modal-text',closeModal),submit);
    const duplicate=element('p','mx-modal-error','이미 있는 라벨입니다');duplicate.setAttribute('role','alert');duplicate.hidden=true;
    input.addEventListener('input',()=>{duplicate.hidden=!labelExists(input.value);submit.disabled=!cleanName(input.value)||!duplicate.hidden;});
    input.addEventListener('keydown',event=>{if(event.key==='Enter'&&event.isComposing)event.preventDefault();});
    form.addEventListener('submit',event=>{
      event.preventDefault();
      const name=cleanName(input.value);if(!name||labelExists(name))return;
      closeModal();createLabel(name,box.checked);
    });
    form.append(field,duplicate,check,actions);
    showModal('새 라벨',form);input.focus();
  }
  function openLabelManager(){
    const list=element('ul','mx-modal-list'),actions=element('div','mx-modal-actions');
    for(const label of labelState.labels||[]){
      const item=element('li');
      const remove=modalButton('삭제','mx-modal-text',()=>confirmDeleteLabel(label));
      remove.setAttribute('aria-label',`${label.name} 삭제`);
      item.append(element('span','',label.name),remove);list.appendChild(item);
    }
    if(!list.childElementCount)list.appendChild(element('li','',labelState.labels?'라벨이 없습니다.':'라벨을 아직 불러오지 않았습니다.'));
    const close=modalButton('닫기','mx-modal-primary',closeModal);
    actions.append(modalButton('새로고침','mx-modal-text',()=>{closeModal();syncLabels();}),close);
    showModal('라벨 관리',list,actions);close.focus();
  }
  function confirmDeleteLabel(label){
    const actions=element('div','mx-modal-actions'),cancel=modalButton('취소','mx-modal-primary',openLabelManager);
    actions.append(cancel,modalButton('삭제','mx-modal-text mx-modal-danger',()=>{closeModal();deleteLabel(label);}));
    showModal('라벨 삭제',element('p','',`'${label.name}' 라벨을 삭제할까요? X의 리스트가 삭제되며 되돌릴 수 없습니다.`),actions);
    cancel.focus();
  }
  function bindLabelUI(){
    $('#mx-add-list',root).addEventListener('click',openNewLabel);
    $('#mx-label-new',root).addEventListener('click',openNewLabel);
    $('#mx-label-manage',root).addEventListener('click',openLabelManager);
    $('#mx-label-sync',root).addEventListener('click',syncLabels);
    $('#mx-modal',root).addEventListener('keydown',trapModalFocus);
    window.addEventListener('keydown',blockKeysWhileLocked,true);
    renderLabels();renderPinned();
  }
  // ===== 임시보관 저장소 =====
  function draftsCall(method,argument){
    return new Promise((resolve,reject)=>{
      try{
        if(!chrome?.runtime?.id||!chrome.storage?.local){reject(new Error('storage unavailable'));return;}
        chrome.storage.local[method](argument,value=>{
          const error=chrome.runtime.lastError;
          if(error)reject(new Error(error.message));else resolve(value);
        });
      }catch(error){reject(error);}
    });
  }
  const DRAFT_KEY='mxDraft:',IMAGE_KEY='mxDraftImages:',LEGACY_KEY='mxDrafts';
  const DRAFT_DELETED=new Error('draft deleted');
  const DELETED_MESSAGE='다른 곳에서 삭제된 초안입니다. 내용을 복사한 뒤 창을 닫아 주세요.';
  const draftCache=new Map();
  let draftsReady=null,draftQueue=Promise.resolve();
  const legacyDrafts=stored=>Array.isArray(stored?.[LEGACY_KEY])?stored[LEGACY_KEY].filter(draft=>draft&&draft.id):[];
  const draftMeta=draft=>({...draft,images:(draft.images||[]).map(({name,type})=>({name,type}))});
  // 예전 단일 배열(mxDrafts)을 초안별 키로 옮긴다. 쓰기를 확인한 뒤에만 원본을 지운다.
  async function migrateDrafts(){
    const stored=await draftsCall('get',{[LEGACY_KEY]:[]}),list=Array.isArray(stored?.[LEGACY_KEY])?stored[LEGACY_KEY]:[];
    if(!list.length)return;
    const drafts=list.filter(Boolean).map(draft=>draft.id?draft:{...draft,id:crypto.randomUUID()});
    const existing=await draftsCall('get',drafts.map(draft=>DRAFT_KEY+draft.id)),entries={};
    for(const draft of drafts){
      if(existing[DRAFT_KEY+draft.id])continue;
      entries[DRAFT_KEY+draft.id]=draftMeta(draft);
      if(draft.images?.length)entries[IMAGE_KEY+draft.id]=draft.images;
    }
    await draftsCall('set',entries);
    const written=await draftsCall('get',drafts.map(draft=>DRAFT_KEY+draft.id));
    if(drafts.every(draft=>written[DRAFT_KEY+draft.id]))await draftsCall('remove',LEGACY_KEY);
  }
  async function loadDrafts(){
    await migrateDrafts().catch(error=>console.warn('[X Mail] 임시보관 이전 실패, 원본 유지',error));
    const all=await draftsCall('get',null);
    draftCache.clear();
    for(const draft of legacyDrafts(all))draftCache.set(draft.id,draftMeta(draft));
    for(const [key,value] of Object.entries(all))if(key.startsWith(DRAFT_KEY)&&value?.id)draftCache.set(value.id,value);
    updateDraftCount();
  }
  function ensureDrafts(){
    if(!draftsReady)draftsReady=loadDrafts().catch(error=>{draftsReady=null;throw error;});
    return draftsReady;
  }
  // 이 탭의 쓰기를 한 줄로 세운다. 저장소를 읽지 못하면 쓰지 않는다.
  function queueDraftWrite(task){
    const run=draftQueue.then(async()=>{await ensureDrafts();await task();});
    draftQueue=run.catch(()=>{});
    return run;
  }
  async function draftExists(id){
    const stored=await draftsCall('get',[DRAFT_KEY+id,LEGACY_KEY]);
    return !!stored[DRAFT_KEY+id]||legacyDrafts(stored).some(draft=>draft.id===id);
  }
  async function draftImages(id){
    const stored=await draftsCall('get',[IMAGE_KEY+id,LEGACY_KEY]);
    return stored[IMAGE_KEY+id]||legacyDrafts(stored).find(draft=>draft.id===id)?.images||[];
  }
  // images가 null이면 이미지 키는 다시 쓰지 않는다. mustExist면 다른 탭에서 지운 초안을 되살리지 않는다.
  function writeDraft(record,images,mustExist){
    return queueDraftWrite(async()=>{
      if(mustExist()&&!(await draftExists(record.id)))throw DRAFT_DELETED;
      const entries={[DRAFT_KEY+record.id]:record};
      if(images)entries[IMAGE_KEY+record.id]=images;
      await draftsCall('set',entries);
      draftCache.set(record.id,record);updateDraftCount();
    });
  }
  function removeDraft(id){
    return queueDraftWrite(async()=>{
      const stored=await draftsCall('get',{[LEGACY_KEY]:[]});
      if(legacyDrafts(stored).some(draft=>draft.id===id))await draftsCall('set',{[LEGACY_KEY]:stored[LEGACY_KEY].filter(draft=>draft?.id!==id)});
      await draftsCall('remove',[DRAFT_KEY+id,IMAGE_KEY+id]);
      draftCache.delete(id);updateDraftCount();
    });
  }
  // 게시에 쓰는 계정은 X의 프로필 링크와 계정 전환 버튼에서만 읽는다. 못 읽거나 서로 다르면 빈 문자열.
  function currentAccount(){
    const href=$('a[data-testid="AppTabBar_Profile_Link"]')?.getAttribute('href')||'';
    const fromLink=href.match(/^\/([A-Za-z0-9_]+)$/)?.[1]?.toLowerCase()||'';
    const fromSwitcher=(txt($('[data-testid="SideNav_AccountSwitcher_Button"]')).match(/@[A-Za-z0-9_]+/g)||[]).pop()?.slice(1).toLowerCase()||'';
    if(fromLink&&fromSwitcher&&fromLink!==fromSwitcher)return '';
    return fromLink||fromSwitcher;
  }
  // 계정 정보가 없는 예전 초안은 어느 계정에서나 보이고, 나머지는 현재 계정 것만 보인다.
  function visibleDrafts(){
    const account=currentAccount();
    return [...draftCache.values()].filter(draft=>!draft.account||draft.account===account).sort((a,b)=>(b.savedAt||0)-(a.savedAt||0));
  }
  function updateDraftCount(){
    const count=root&&$('#mx-draft-count',root);if(!count)return;
    const total=visibleDrafts().length+xDraftView().items.length,label=total?String(total):'';
    if(count.textContent!==label)count.textContent=label;
  }
  function watchDrafts(){
    try{
      chrome.storage.onChanged.addListener((changes,area)=>{
        if(area!=='local')return;
        let touched=false;
        for(const [key,change] of Object.entries(changes)){
          if(!key.startsWith(DRAFT_KEY))continue;
          const id=key.slice(DRAFT_KEY.length);touched=true;
          if(change.newValue)draftCache.set(id,change.newValue);
          else{
            draftCache.delete(id);
            const open=composers.find(win=>win.id===id&&win.persisted&&!win.closed);
            if(open)lockComposer(open);
          }
        }
        if(!touched)return;
        updateDraftCount();
        if(activeTimeline==='drafts')renderDrafts();
      });
    }catch(_error){}
    ensureDrafts().catch(()=>{});
  }
  let toastTimer=0;
  function notify(message,duration=6000){
    const toast=$('#mx-toast',root);
    toast.textContent=message;toast.hidden=false;
    clearTimeout(toastTimer);toastTimer=setTimeout(()=>{toast.hidden=true;},duration);
  }
  // ===== 작성창 =====
  const composers=[];
  const MAX_COMPOSERS=3;
  const IMAGE_TYPES=['image/jpeg','image/png','image/webp','image/gif'];
  const EMOJIS=['😀','😄','😁','😂','🤣','😊','😍','😘','😎','🤔','😅','😢','😭','😡','😱','🥰','😴','🤗','🙄','😉','👍','👎','👏','🙏','💪','👀','🔥','✨','🎉','🎂','❤️','💙','💚','💛','💜','💯','✅','❌','⭐','☀️','🌧️','🍀','☕','🍕','🐶','🐱','🚀','📌'];
  const MOCK_TOOLS=[['format','서식 옵션'],['magic','글쓰기 도움말'],['attach','파일 첨부'],['link','링크 삽입'],['emoji','그림 이모지 삽입'],['drive','Drive 파일 삽입'],['photo','사진 삽입'],['lock','비밀 모드'],['pen','서명 삽입'],['more','옵션 더보기']];
  const composePayload=win=>[$('[data-subject]',win.el).value.trim(),$('[data-body]',win.el).value.trim()].filter(Boolean).join('\n');
  const isComposerEmpty=win=>!$('[data-subject]',win.el).value.trim()&&!$('[data-body]',win.el).value.trim()&&!win.attachments.length;
  const LINK_PATTERN=/(?:https?:\/\/[!-~]+|(?<![@\w.-])(?:[a-z0-9-]+\.)+(?:com|net|org|kr|io|co|dev|app|me|ai|jp|gg|ly|be|tv)(?![\w-])(?:\/[!-~]*)?)/gi;
  const LINK_WEIGHT=23,MAX_WEIGHT=280;
  const LIGHT_RANGES=[[0,4351],[8192,8205],[8208,8223],[8242,8247]];
  const graphemes=new Intl.Segmenter();
  // twitter-text v3 설정: 지정 범위 문자는 1, 그 밖은 2, 이모지 묶음은 2, 링크는 23.
  function weightedLength(value){
    let total=0;
    const rest=String(value).normalize('NFC').replace(LINK_PATTERN,link=>{const trailing=link.match(/[.,:;!?)\]'"]*$/)[0];total+=LINK_WEIGHT;return trailing;});
    for(const {segment} of graphemes.segment(rest)){
      if(/\p{Extended_Pictographic}|\p{Regional_Indicator}|\u20E3/u.test(segment)){total+=2;continue;}
      for(const symbol of segment){const code=symbol.codePointAt(0);total+=LIGHT_RANGES.some(([from,to])=>code>=from&&code<=to)?1:2;}
    }
    return total;
  }
  function composerError(win,message){const box=$('.mx-compose-error',win.el);box.textContent=message;box.hidden=!message;}
  const SAVE_FAILED='임시보관함에 저장하지 못했습니다.';
  function syncComposer(win){
    const count=weightedLength(composePayload(win)),counter=$('.mx-compose-count',win.el);
    counter.textContent=`${count} / ${MAX_WEIGHT}`;counter.classList.toggle('over',count>MAX_WEIGHT);
    $('[data-send]',win.el).disabled=win.sending||win.deleted||count>MAX_WEIGHT||(!count&&!win.attachments.length);
  }
  // 다른 곳에서 삭제된 초안의 창은 저장·게시를 막고 내용만 복사할 수 있게 둔다.
  function lockComposer(win){
    win.deleted=true;clearTimeout(win.timer);
    $$('[data-subject],[data-body]',win.el).forEach(field=>{field.readOnly=true;});
    $$('[data-send],[data-tool],.mx-attachment button,.mx-emoji button',win.el).forEach(control=>{control.disabled=true;});
    composerError(win,DELETED_MESSAGE);
  }
  function saveComposer(win){
    if(win.closed||win.deleted||!win.dirty||(!win.persisted&&isComposerEmpty(win)))return Promise.resolve();
    if(!win.persisted&&!win.account&&!win.legacy)win.account=currentAccount();
    const record={id:win.id,account:win.account,subject:$('[data-subject]',win.el).value,body:$('[data-body]',win.el).value,savedAt:Date.now(),unconfirmed:win.unconfirmed,lossNote:win.lossNote,sourceXId:win.sourceXId,images:win.attachments.map(item=>({name:item.file.name,type:item.file.type}))};
    const version=win.version,imageVersion=win.imageVersion;
    const images=!win.persisted||win.savedImageVersion!==imageVersion?win.attachments.map(item=>({name:item.file.name,type:item.file.type,dataUrl:item.dataUrl})):null;
    return writeDraft(record,images,()=>win.persisted).then(()=>{
      win.persisted=true;win.savedImageVersion=imageVersion;
      if(version===win.version)win.dirty=false;
      if($('.mx-compose-error',win.el).textContent===SAVE_FAILED)composerError(win,'');
    },error=>{if(error===DRAFT_DELETED)lockComposer(win);throw error;});
  }
  function touchComposer(win){
    if(win.deleted)return;
    win.dirty=true;win.version++;syncComposer(win);
    clearTimeout(win.timer);
    win.timer=setTimeout(()=>saveComposer(win).catch(()=>{if(!win.deleted)composerError(win,SAVE_FAILED);}),600);
  }
  function syncBackdrop(){$('#mx-compose-backdrop',root).hidden=!composers.some(win=>win.el.classList.contains('mx-max'));}
  // 화면 폭에 들어가는 만큼만 펼쳐 두고, 넘치면 오래된 창부터 최소화한다.
  function fitComposers(keep){
    const capacity=Math.max(1,Math.floor((window.innerWidth-420)/608));
    const expanded=composers.filter(win=>!win.el.classList.contains('mx-min')&&!win.el.classList.contains('mx-max'));
    let excess=expanded.length-capacity;
    for(const win of expanded){if(excess<=0)break;if(win===keep)continue;setMinimized(win,true);excess--;}
  }
  function setMinimized(win,minimized){
    win.el.classList.toggle('mx-min',minimized);
    if(minimized)win.el.classList.remove('mx-max');else fitComposers(win);
    const button=$('[data-act="min"]',win.el);button.title=minimized?'원래 크기로':'최소화';button.setAttribute('aria-label',button.title);
    syncMaxButton(win);syncBackdrop();
  }
  function syncMaxButton(win){
    const max=win.el.classList.contains('mx-max'),button=$('[data-act="max"]',win.el);
    button.title=max?'전체 화면 종료':'전체 화면';button.setAttribute('aria-label',button.title);button.innerHTML=icons[max?'shrink':'expand'];
  }
  function setMaximized(win,maximized){
    if(maximized)for(const other of composers)if(other!==win&&other.el.classList.contains('mx-max')){other.el.classList.remove('mx-max');setMinimized(other,true);}
    if(maximized)setMinimized(win,false);
    win.el.classList.toggle('mx-max',maximized);syncMaxButton(win);if(!maximized)fitComposers(win);syncBackdrop();
    $('[data-body]',win.el).focus();
  }
  function destroyComposer(win){
    win.closed=true;clearTimeout(win.timer);
    win.attachments.forEach(item=>URL.revokeObjectURL(item.url));
    const at=composers.indexOf(win);if(at>=0)composers.splice(at,1);
    win.el.remove();syncBackdrop();
  }
  async function closeComposer(win){
    if(win.sending)return false;
    clearTimeout(win.timer);
    await win.pending;
    const changed=win.dirty&&(win.persisted||!isComposerEmpty(win));
    try{await saveComposer(win);}
    catch(_error){if(!win.deleted){composerError(win,'임시보관함에 저장하지 못해 창을 닫지 않았습니다.');return false;}}
    destroyComposer(win);
    if(changed)notify('임시보관함에 저장했습니다.');
    return true;
  }
  async function discardComposer(win){
    if(win.sending)return;
    clearTimeout(win.timer);win.closed=true;
    try{await removeDraft(win.id);}
    catch(_error){win.closed=false;composerError(win,'초안을 삭제하지 못했습니다.');return;}
    destroyComposer(win);
  }
  function renderAttachments(win){
    const list=$('.mx-attachments',win.el);
    list.replaceChildren(...win.attachments.map(item=>{
      const chip=document.createElement('figure');chip.className='mx-attachment';
      const image=document.createElement('img');image.src=item.url;image.alt='';
      const caption=document.createElement('figcaption');caption.textContent=item.file.name;
      const remove=document.createElement('button');remove.type='button';remove.innerHTML=icons.close;remove.setAttribute('aria-label',`${item.file.name} 첨부 삭제`);
      remove.disabled=win.sending||win.deleted;
      remove.onclick=()=>{URL.revokeObjectURL(item.url);win.attachments.splice(win.attachments.indexOf(item),1);win.imageVersion++;renderAttachments(win);touchComposer(win);};
      chip.append(image,caption,remove);return chip;
    }));
    list.hidden=!win.attachments.length;
  }
  function imageRejection(file,current){
    if(!IMAGE_TYPES.includes(file.type))return 'JPG, PNG, WEBP, GIF 이미지만 첨부할 수 있습니다.';
    const gif=file.type==='image/gif';
    if(file.size>(gif?15:5)*1024*1024)return gif?'GIF는 15MB 이하만 첨부할 수 있습니다.':'사진은 5MB 이하만 첨부할 수 있습니다.';
    if(current.length&&(gif||current.some(item=>item.file.type==='image/gif')))return 'GIF는 한 개만 단독으로 첨부할 수 있습니다.';
    if(current.length>=4)return '사진은 4장까지 첨부할 수 있습니다.';
    return '';
  }
  const fileToDataUrl=file=>new Promise((resolve,reject)=>{const reader=new FileReader();reader.onload=()=>resolve(reader.result);reader.onerror=()=>reject(reader.error);reader.readAsDataURL(file);});
  function dataUrlToFile(stored){
    const binary=atob(String(stored.dataUrl).split(',')[1]||''),bytes=new Uint8Array(binary.length);
    for(let i=0;i<binary.length;i++)bytes[i]=binary.charCodeAt(i);
    return new File([bytes],stored.name||'image',{type:stored.type});
  }
  function addAttachments(win,files){
    win.pending=win.pending.then(async()=>{
      let rejection='';
      for(const file of files){
        if(win.deleted)return;
        const reason=imageRejection(file,win.attachments);
        if(reason){rejection=reason;continue;}
        try{
          const dataUrl=await fileToDataUrl(file);
          if(win.closed)return;
          win.attachments.push({file,dataUrl,url:URL.createObjectURL(file)});win.imageVersion++;
          renderAttachments(win);touchComposer(win);
        }catch(_error){rejection='이미지를 읽지 못했습니다.';}
      }
      composerError(win,rejection);
    });
  }
  let openQueue=Promise.resolve();
  // 열기를 순서대로 처리해 더블클릭·연속 클릭에도 같은 초안 창이 둘 생기지 않게 한다.
  function openComposer(draft={}){
    openQueue=openQueue.then(()=>createComposer(draft)).catch(error=>{console.warn('[X Mail] 작성창 열기 실패',error);notify('초안을 열지 못했습니다.');});
    return openQueue;
  }
  async function createComposer(draft){
    const existing=composers.find(win=>win.id===draft.id||(draft.sourceXId&&win.sourceXId===draft.sourceXId));
    if(existing){setMinimized(existing,false);$('[data-body]',existing.el).focus();return;}
    const storedImages=draft.id?await draftImages(draft.id):[];
    if(composers.length>=MAX_COMPOSERS){
      const oldest=composers.find(win=>!win.sending);
      if(!oldest||!(await closeComposer(oldest)))return;
    }
    const el=document.createElement('section');el.className='mx-composer-window';el.setAttribute('role','dialog');el.setAttribute('aria-label','새 메일');
    const tools=MOCK_TOOLS.map(([name,label])=>{
      const live=name==='emoji'||name==='photo';
      return `<button type="button" class="mx-tool" data-tool="${name}" title="${label}" aria-label="${label}"${live?'':' aria-disabled="true"'}>${icons[name]}</button>`;
    }).join('');
    el.innerHTML=`<header class="mx-compose-head"><button type="button" class="mx-compose-title" data-act="title">새 메일</button><button type="button" data-act="min" title="최소화" aria-label="최소화">${icons.minimize}</button><button type="button" data-act="max" title="전체 화면" aria-label="전체 화면">${icons.expand}</button><button type="button" data-act="close" title="저장하고 닫기" aria-label="저장하고 닫기">${icons.close}</button></header><div class="mx-compose-main"><input data-subject placeholder="제목" aria-label="제목"><textarea data-body aria-label="본문"></textarea><div class="mx-attachments" hidden></div><div class="mx-compose-note" role="status" hidden></div><div class="mx-compose-error" role="alert" hidden></div><div class="mx-emoji" role="group" aria-label="이모지" hidden></div><footer><div class="mx-send-split"><button type="button" data-send>보내기</button><button type="button" class="mx-send-more" aria-label="보내기 옵션 더보기" aria-disabled="true">${icons.caret}</button></div>${tools}<span class="mx-compose-count"></span><button type="button" class="mx-tool" data-act="trash" title="초안 삭제" aria-label="초안 삭제">${icons.trash}</button></footer><input type="file" data-files accept="${IMAGE_TYPES.join(',')}" multiple hidden></div>`;
    const win={id:draft.id||crypto.randomUUID(),el,attachments:[],pending:Promise.resolve(),timer:0,version:0,dirty:false,persisted:!!draft.id,closed:false,sending:false,deleted:false,account:draft.id?draft.account||'':draft.account||currentAccount(),legacy:!!draft.id&&!draft.account,unconfirmed:!!draft.unconfirmed,imageVersion:0,savedImageVersion:0,sourceXId:draft.sourceXId||'',lossNote:draft.lossNote||''};
    const subject=$('[data-subject]',el),body=$('[data-body]',el),picker=$('[data-files]',el),emoji=$('.mx-emoji',el);
    subject.value=draft.subject||'';body.value=draft.body||'';
    for(const stored of storedImages){
      try{const file=dataUrlToFile(stored);win.attachments.push({file,dataUrl:stored.dataUrl,url:URL.createObjectURL(file)});}
      catch(_error){composerError(win,'저장된 이미지 일부를 읽지 못했습니다.');}
    }
    let lastField=body;
    for(const field of [subject,body]){field.addEventListener('input',()=>touchComposer(win));field.addEventListener('focus',()=>{lastField=field;});}
    for(const symbol of EMOJIS){
      const button=document.createElement('button');button.type='button';button.textContent=symbol;
      button.onclick=()=>{lastField.setRangeText(symbol,lastField.selectionStart,lastField.selectionEnd,'end');lastField.focus();touchComposer(win);};
      emoji.appendChild(button);
    }
    picker.addEventListener('change',()=>{addAttachments(win,[...picker.files]);picker.value='';});
    $('[data-tool="photo"]',el).onclick=()=>picker.click();
    el.addEventListener('paste',event=>{
      // 작성창에 붙여넣은 내용이 X 페이지의 붙여넣기 처리로 넘어가지 않게 한다.
      event.stopPropagation();
      if(win.sending||win.deleted)return;
      // 기본 동작은 막지 않는다. 글이 함께 있는 클립보드는 글도 입력란에 들어가야 한다.
      const images=[...(event.clipboardData?.files||[])].filter(file=>file.type.startsWith('image/'));
      if(images.length)addAttachments(win,images);
    });
    $('[data-tool="emoji"]',el).onclick=()=>{emoji.hidden=!emoji.hidden;};
    $('[data-act="title"]',el).onclick=()=>setMinimized(win,!el.classList.contains('mx-min'));
    $('[data-act="min"]',el).onclick=()=>setMinimized(win,!el.classList.contains('mx-min'));
    $('[data-act="max"]',el).onclick=()=>setMaximized(win,!el.classList.contains('mx-max'));
    $('[data-act="close"]',el).onclick=()=>closeComposer(win);
    $('[data-act="trash"]',el).onclick=()=>discardComposer(win);
    $('[data-send]',el).onclick=()=>publish(win);
    composers.push(win);$('#mx-compose-dock',root).appendChild(el);
    renderAttachments(win);syncComposer(win);fitComposers(win);body.focus();
    showLossNote(win);
    if(draft.sourceXId&&!draft.id)win.pending=win.pending.then(()=>fillXMedia(win,draft)).catch(error=>console.debug('[X Mail] X 임시저장 첨부 처리 실패',error));
  }
  function showLossNote(win){
    const note=$('.mx-compose-note',win.el);
    note.textContent=win.lossNote;note.hidden=!win.lossNote;
  }
  // X 임시저장의 사진을 창에 채운다. 가져오지 못한 항목은 창에 남겨 알린다. 사용자가 고치기 전에는 저장하지 않는다.
  async function fillXMedia(win,draft){
    const lost=[];
    if(draft.reply||draft.quote||draft.thread)lost.push('답글 대상·인용·이어쓰기(스레드)는 가져오지 않아, 보내면 일반 게시물 하나로 게시됩니다.');
    const expected=Math.max(draft.mediaCount,draft.mediaUrls.length);
    let filled=0;
    if(expected){
      win.lossNote=[...lost,'X 임시저장의 첨부를 가져오는 중입니다.'].join(' ');showLossNote(win);
      for(const url of draft.mediaUrls){
        if(win.closed||win.deleted)return;
        try{
          const response=await fetch(url,{credentials:'omit',redirect:'error',signal:AbortSignal.timeout(10000)});
          if(!response.ok)throw new Error(`HTTP ${response.status}`);
          const blob=await response.blob();
          const file=new File([blob],`x-draft-${filled+1}.${blob.type.split('/')[1]||'jpg'}`,{type:blob.type});
          const reason=imageRejection(file,win.attachments);
          if(reason)throw new Error(reason);
          const dataUrl=await fileToDataUrl(file);
          if(win.closed||win.deleted)return;
          win.attachments.push({file,dataUrl,url:URL.createObjectURL(file)});win.imageVersion++;filled++;
        }catch(error){console.debug('[X Mail] X 임시저장 첨부를 가져오지 못함',error);}
      }
      if(filled<expected)lost.push(`첨부 ${expected}개 중 ${expected-filled}개를 가져오지 못했습니다. X 원본에는 남아 있습니다.`);
    }
    win.lossNote=lost.join(' ');showLossNote(win);
    renderAttachments(win);
    if(win.dirty||win.persisted)touchComposer(win);else syncComposer(win);
  }
  // ===== 게시 =====
  let publishing=false;
  const xDialogs=()=>$$('[role="dialog"]').filter(dialog=>!dialog.closest('#'+ROOT_ID));
  const composeDialog=()=>xDialogs().find(dialog=>$('[data-testid="tweetTextarea_0"]',dialog));
  const squash=value=>String(value||'').replace(/[\s\u200B\uFEFF]+/g,'');
  // 본문 비교용: 줄바꿈 표현과 특수 공백만 맞추고 글자·줄 구분은 그대로 둔다.
  const normalizeLines=value=>String(value||'').normalize('NFC').replace(/\r\n?/g,'\n').replace(/\u00A0/g,' ').replace(/[\u200B\uFEFF\uFE0F]/g,'').replace(/[ \t]*\n+[ \t]*/g,'\n').trim();
  // Draft.js는 줄마다 data-block을 만든다. innerText는 숨김 상태에서 줄바꿈과 이모지(img alt)를 잃는다.
  const editorText=editor=>{
    const blocks=$$('[data-block="true"]',editor);
    return normalizeLines(blocks.length?blocks.map(block=>rawTextOf(block)).join('\n'):editor.innerText||editor.textContent);
  };
  // 붙여넣기는 X 입력기의 내부 상태까지 바꾼다. 처리하지 않는 입력란에만 직접 넣는다.
  async function typeIntoX(editor,text){
    editor.focus();
    const data=new DataTransfer();data.setData('text/plain',text);
    const handled=!editor.dispatchEvent(new ClipboardEvent('paste',{clipboardData:data,bubbles:true,cancelable:true}));
    if(handled&&await waitFor(()=>squash(editor.textContent),1000,100))return;
    editor.focus();document.execCommand('insertText',false,text);
  }
  // 어디서 어긋났는지만 남긴다. 본문 내용은 기록하지 않는다.
  function textDifference(expected,actual){
    let at=0;while(at<expected.length&&expected[at]===actual[at])at++;
    const codes=value=>[...value.slice(at,at+4)].map(symbol=>symbol.codePointAt(0).toString(16)).join(' ');
    return {expectedLength:expected.length,actualLength:actual.length,at,expectedCodes:codes(expected),actualCodes:codes(actual)};
  }
  const attachedCount=dialog=>Math.max($$('[data-testid="attachments"] img,[data-testid="attachments"] video',dialog).length,$$('[data-testid="attachments"] [aria-label="Remove media"],[data-testid="attachments"] [aria-label="미디어 삭제"]',dialog).length);
  const readySubmit=dialog=>{const button=$('[data-testid="tweetButton"]',dialog);return button&&!button.disabled&&button.getAttribute('aria-disabled')!=='true'?button:null;};
  const UNCONFIRMED='게시 완료를 확인하지 못했습니다. 중복 게시를 막기 위해 X에서 먼저 확인해 주세요.';
  // X 작성 대화상자 안에서만 입력·첨부·전송한다. 실패 사유를 문자열로 돌려주고, 성공하면 빈 문자열을 돌려준다.
  // blocker는 클릭 직전에 계정·초안 상태를 다시 확인한다.
  async function sendThroughX(text,files,blocker){
    // 임시저장 조회가 X 작성 화면을 쓰는 중이면 중단시키고 닫힌 뒤에 게시한다.
    xDraftAbort=true;await xDraftQueue;
    if(followScanning)return '구독 관리 목록을 확인하는 중입니다. 끝난 뒤 다시 보내 주세요.';
    if(blocker())return blocker();
    if(composeDialog())return 'X 작성창이 이미 열려 있습니다. X 화면에서 닫은 뒤 다시 보내 주세요.';
    // 이전 실패로 작성 주소만 남아 있으면 버튼이 먹지 않아 먼저 홈으로 돌린다.
    if(onComposeRoute())routeTo('replaceState','/home');
    const original=location.pathname+location.search;
    // X가 스스로 돌아가지 않아 작성 주소가 남으면 원래 화면으로 되돌린다.
    const restoreRoute=async()=>{if(!(await waitFor(()=>!onComposeRoute(),2000,100))&&!composeDialog())routeTo('replaceState',original);};
    const open=$('[data-testid="SideNav_NewTweet_Button"]')||$('a[href="/compose/post"]');
    if(!open)return 'X 게시물 작성 화면을 찾지 못했습니다.';
    const before=new Set(xDialogs());
    // Gmail 화면이 덮은 채 body 잠금만 풀어 X 작성창이 아래에서 열리게 한다.
    if(!root.classList.contains('mx-hidden')){xScreenOpen=true;setPageLocked(true);}
    open.click();
    const openedDialog=()=>{const found=composeDialog();return found&&!before.has(found)?found:null;};
    let dialog=await waitFor(openedDialog,5000);
    if(!dialog){
      // 버튼 클릭이 먹지 않으면 작성 주소로 직접 이동해 X 라우터가 창을 열게 한다. 이미 그 주소면 조금 더 기다린다.
      console.warn('[X Mail] 작성창이 늦거나 열리지 않아 작성 주소로 다시 시도',{path:location.pathname,dialogs:xDialogs().length});
      if(location.pathname!=='/compose/post')routeTo('pushState','/compose/post');
      dialog=await waitFor(openedDialog,8000);
    }
    if(!dialog){
      console.warn('[X Mail] 게시 중단: 작성창 열기 실패',{path:location.pathname,dialogs:xDialogs().length,editors:$$('[data-testid="tweetTextarea_0"]').length});
      await closeXWindows(before);await restoreRoute();return 'X 게시물 작성창이 열리지 않았습니다.';
    }
    const editor=$('[data-testid="tweetTextarea_0"]',dialog),expected=normalizeLines(text);
    // 실패하면 우리가 연 작성창을 버리고 닫는다. 내용은 확장 초안에 남아 있다.
    const abandon=async message=>{
      console.warn('[X Mail] 게시 중단',{step:message,path:location.pathname,files:files.length,attached:dialog.isConnected?attachedCount(dialog):0,...textDifference(expected,editor.isConnected?editorText(editor):'')});
      if(!(await closeXWindows(before)))return `${message} X 작성창을 닫지 못했습니다. Ctrl+Shift+X를 눌러 직접 닫아 주세요.`;
      await restoreRoute();
      return message;
    };
    // X가 이전에 쓰던 내용을 늦게 되살릴 수 있어 잠시 기다린 뒤 비어 있는지 본다.
    await sleep(500);
    if(!editor.isConnected)return abandon('X 작성창이 닫혀 게시를 중단했습니다.');
    if(squash(editor.textContent)||attachedCount(dialog)){
      console.warn('[X Mail] 게시 중단: X 작성창에 이미 내용이 있음',{length:editor.textContent.length,attached:attachedCount(dialog)});
      return 'X 작성창에 작성 중인 내용이 있어 중단했습니다. Ctrl+Shift+X를 눌러 X 작성창을 정리해 주세요.';
    }
    if(text){
      await typeIntoX(editor,text);
      if(!(await waitFor(()=>editorText(editor)===expected,3000,100)))return abandon('본문을 X 작성창에 입력하지 못해 게시를 중단했습니다.');
    }
    if(files.length){
      const input=$('input[data-testid="fileInput"]',dialog);
      if(!input)return abandon('X 작성창에서 첨부 입력을 찾지 못해 게시를 중단했습니다.');
      const transfer=new DataTransfer();files.forEach(file=>transfer.items.add(file));
      input.files=transfer.files;input.dispatchEvent(new Event('change',{bubbles:true}));
      if(!(await waitFor(()=>attachedCount(dialog)>=files.length,15000,200)))return abandon('이미지 첨부를 확인하지 못해 게시를 중단했습니다.');
      await sleep(1000);
    }
    const submit=await waitFor(()=>readySubmit(dialog),files.length?90000:5000,200);
    if(!submit)return abandon('X 게시 버튼이 활성화되지 않아 게시를 중단했습니다(글자 수·업로드 상태 확인).');
    // 여기부터 click까지는 await를 두지 않는다. 확인한 상태 그대로 눌러야 한다.
    if(!dialog.isConnected||!editor.isConnected||!submit.isConnected||!dialog.contains(editor)||!dialog.contains(submit))return abandon('X 작성창이 닫혀 게시를 중단했습니다.');
    if(attachedCount(dialog)<files.length)return abandon('첨부 이미지가 빠져 게시를 중단했습니다.');
    if(editorText(editor)!==expected)return abandon('X 작성창의 본문이 달라져 게시를 중단했습니다.');
    if(blocker())return abandon(blocker());
    submit.click();
    if(await waitFor(()=>!editor.isConnected&&!composeDialog(),20000,200)){await restoreRoute();return '';}
    // 결과를 모르는 상태에서는 다시 누르지 않는다.
    return abandon(UNCONFIRMED);
  }
  async function publish(win){
    if(publishing){composerError(win,'다른 게시물을 보내는 중입니다.');return;}
    if(win.deleted)return;
    publishing=true;win.sending=true;composerError(win,'');
    const controls=$$('input,textarea,.mx-compose-main button,[data-act="close"]',win.el);
    controls.forEach(control=>{control.disabled=true;});
    let failure='';
    try{
      await win.pending;
      clearTimeout(win.timer);
      if(win.persisted&&!(await draftExists(win.id)))lockComposer(win);
      const account=currentAccount();
      if(win.deleted)failure=DELETED_MESSAGE;
      else if(!account)failure='현재 X 계정을 확인하지 못해 게시를 중단했습니다.';
      else if(win.account&&win.account!==account)failure=`@${win.account} 계정에서 작성한 초안이라 @${account} 계정으로는 게시하지 않습니다.`;
      else{
        if(!win.account){win.account=account;win.legacy=false;win.dirty=true;win.version++;}
        await saveComposer(win).catch(()=>{});
        const blocker=()=>win.deleted?DELETED_MESSAGE:currentAccount()!==account?'X 계정이 바뀌어 게시를 중단했습니다.':'';
        failure=await runExclusive('게시',()=>sendThroughX(composePayload(win),win.attachments.map(item=>item.file),blocker),{allowDrafts:true});
      }
    }catch(error){
      console.warn('[X Mail] 게시 실패',error);failure='게시 중 오류가 발생했습니다.';
    }finally{
      publishing=false;win.sending=false;controls.forEach(control=>{control.disabled=false;});
      xScreenOpen=false;revealRoot();
    }
    if(failure){
      syncComposer(win);
      if(failure.startsWith(UNCONFIRMED)){win.unconfirmed=true;touchComposer(win);}
      if(win.deleted)lockComposer(win);else composerError(win,failure);
      notify(failure,15000);return;
    }
    win.closed=true;
    let removed=true;
    await removeDraft(win.id).catch(()=>{removed=false;});
    destroyComposer(win);
    const sent=removed?'게시물을 전송했습니다.':'게시물은 전송했지만 임시보관 초안을 삭제하지 못했습니다.';
    notify(win.sourceXId?`${sent} X의 임시저장 원본은 그대로 남아 있습니다.`:sent);
    setTimeout(()=>refresh(),600);
  }
  // ===== X 임시저장 트윗 =====
  const X_DRAFTS_PATH='/compose/post/unsent/drafts';
  const X_DRAFTS_FAILED='X 임시저장 트윗을 불러오지 못했습니다. 페이지를 새로고침한 뒤 임시보관함을 다시 눌러 주세요.';
  // 메모리에만 둔다. items가 null이면 아직 받지 못한 상태.
  let xDrafts={account:'',items:null,loading:false,error:''};
  let xDraftRequestAccount='';
  let xDraftQueue=Promise.resolve(),xDraftPendingToken=null,xDraftSerial=0,xDraftAbort=false;
  function xDraftView(){
    const account=currentAccount();
    if(account&&xDrafts.account&&xDrafts.account!==account)xDrafts={account:'',items:null,loading:false,error:''};
    return {items:account&&xDrafts.account===account?xDrafts.items||[]:[],loading:xDrafts.loading,error:xDrafts.error};
  }
  function isXMediaUrl(value){
    try{const url=new URL(value);return url.protocol==='https:'&&url.hostname==='pbs.twimg.com'&&!url.port&&!url.username&&!url.password&&url.pathname.startsWith('/media/');}
    catch(_error){return false;}
  }
  function cleanXDraft(item){
    if(!item||typeof item.id!=='string'||!item.id||typeof item.text!=='string')return null;
    const mediaUrls=(Array.isArray(item.mediaUrls)?item.mediaUrls:[]).filter(url=>typeof url==='string'&&isXMediaUrl(url)).slice(0,4);
    return {id:item.id,text:item.text.slice(0,30000),mediaUrls,mediaCount:Math.min(4,Math.max(0,Number(item.mediaCount)||0)),reply:!!item.reply,quote:!!item.quote,thread:!!item.thread};
  }
  function receiveXDrafts(event){
    if(event.source!==window||event.origin!==location.origin||event.data?.source!=='gmail-x-drafts-v1')return;
    const account=currentAccount();
    if(xDraftRequestAccount&&account!==xDraftRequestAccount){
      console.debug('[X Mail] 요청한 계정과 달라 X 임시저장 응답을 버림');
      xDrafts={account:'',items:null,loading:xDrafts.loading,error:'X 계정이 바뀌어 임시저장 응답을 버렸습니다. 다시 눌러 주세요.'};
    }else if(event.data.ok&&Array.isArray(event.data.items)&&account){
      xDrafts={...xDrafts,account,items:event.data.items.map(cleanXDraft).filter(Boolean),error:''};
    }else{
      console.debug('[X Mail] X 임시저장 응답을 사용할 수 없음',{op:event.data.op,reason:event.data.reason,account:!!account});
      xDrafts={...xDrafts,error:account?'X 임시저장 응답의 형식을 읽지 못했습니다.':'X 계정을 확인하지 못해 X 임시저장 트윗을 표시하지 않습니다.'};
    }
    xDraftSerial++;
    updateDraftCount();
    if(activeTimeline==='drafts')renderDrafts();
  }
  const routeTo=(method,path)=>{history[method]({},'',path);window.dispatchEvent(new PopStateEvent('popstate',{state:history.state}));};
  const onComposeRoute=()=>location.pathname.startsWith('/compose/');
  // 조회에 쓴 X 모달을 닫고 원래 주소로 돌아간다. 남아 있으면 게시가 거부되고 타임라인 저장도 멈춘다.
  async function closeXDrafts(original){
    if(onComposeRoute())history.back();
    const restored=await waitFor(()=>location.pathname+location.search===original&&!composeDialog(),3000,100);
    if(restored)return;
    xDialogs().map(dialog=>$('[data-testid="app-bar-close"]',dialog)).find(Boolean)?.click();
    await waitFor(()=>!onComposeRoute()&&!composeDialog(),2000,100);
    if(onComposeRoute())routeTo('replaceState',original);
    if(!(await waitFor(()=>!composeDialog(),2000,100)))notify('X 작성 화면이 닫히지 않았습니다. Ctrl+Shift+X를 눌러 X 화면에서 닫아 주세요.');
  }
  async function fetchXDrafts(token){
    if(token!==navToken||activeTimeline!=='drafts')return;
    if(publishing||composeDialog()||onComposeRoute()){
      xDrafts={...xDrafts,error:'게시 중이거나 X 작성 화면이 열려 있어 X 임시저장 트윗을 불러오지 않았습니다.'};
      return;
    }
    xDraftRequestAccount=currentAccount();
    if(!xDraftRequestAccount){xDrafts={...xDrafts,error:'X 계정을 확인하지 못해 X 임시저장 트윗을 불러오지 않았습니다.'};return;}
    const original=location.pathname+location.search,serial=xDraftSerial;
    xDraftAbort=false;xDrafts={...xDrafts,loading:true,error:''};
    renderDrafts();
    try{
      routeTo('pushState',X_DRAFTS_PATH);
      await waitFor(()=>xDraftSerial!==serial||token!==navToken||xDraftAbort,8000,100);
    }finally{await closeXDrafts(original);}
    if(serial!==xDraftSerial||token!==navToken||xDraftAbort)return;
    console.debug('[X Mail] X 임시저장 응답이 없음',{path:X_DRAFTS_PATH});
    // X가 캐시를 써서 다시 요청하지 않으면 마지막으로 받은 목록을 그대로 둔다.
    xDrafts={...xDrafts,error:xDrafts.items?'X 임시저장 트윗을 새로 받지 못해 마지막으로 확인한 목록을 표시합니다.':X_DRAFTS_FAILED};
  }
  // 임시보관함 클릭과 새로고침에서만 부른다.
  function requestXDrafts(){
    const token=navToken;
    if(xTask||xDraftPendingToken===token)return;
    xDraftPendingToken=token;
    const settled=navSettled;
    xDraftQueue=xDraftQueue.then(()=>settled).then(()=>fetchXDrafts(token)).catch(error=>{
      console.warn('[X Mail] X 임시저장 조회 실패',error);
      xDrafts={...xDrafts,error:X_DRAFTS_FAILED};
    }).then(()=>{
      if(xDraftPendingToken===token)xDraftPendingToken=null;
      xDrafts={...xDrafts,loading:false};
      if(activeTimeline==='drafts')renderDrafts();
    });
  }
  // ===== 임시보관 목록 =====
  let draftRenderToken=0,draftSignature='';
  const draftNote=message=>{const note=document.createElement('div');note.className='mx-empty';note.textContent=message;return note;};
  function localDraftRow(draft){
    const row=document.createElement('div');row.className='mx-row mx-draft-row';row.tabIndex=0;row.setAttribute('role','button');
    row.innerHTML=`<div class="mx-select-col"></div><div class="mx-sender-col"><span class="mx-draft-label">임시보관</span>${draftDeleteButton}</div><div class="mx-message-col"><strong class="mx-subject"></strong><span class="mx-snippet"></span></div><div class="mx-date-col"></div>`;
    $('.mx-subject',row).textContent=draft.subject||'(제목 없음)';
    $('.mx-snippet',row).textContent=`${draft.body||''}${draft.images?.length?' (사진)':''}`.trim();
    $('.mx-date-col',row).textContent=formatListDate(draft.savedAt);
    bindDraftDelete(row,'이 초안을 삭제할까요? 되돌릴 수 없습니다.',async()=>{
      const open=composers.find(win=>win.id===draft.id);
      if(open){
        if(open.sending){notify('보내는 중인 초안은 삭제할 수 없습니다.');return;}
        await discardComposer(open);
      }else await removeDraft(draft.id).catch(()=>notify('초안을 삭제하지 못했습니다.'));
      renderDrafts();
    });
    bindDraftRow(row,()=>openComposer(draft));
    return row;
  }
  const draftDeleteButton=`<button type="button" class="mx-row-action" data-delete aria-label="초안 삭제" title="초안 삭제">${icons.close}</button>`;
  // x 클릭은 행 열기로 번지지 않는다. 삭제는 확인 창(기본 취소)을 거친다.
  function bindDraftDelete(row,message,run){
    $('[data-delete]',row).addEventListener('click',event=>{
      event.stopPropagation();
      if(refuseWhileLocked())return;
      const actions=element('div','mx-modal-actions'),cancel=modalButton('취소','mx-modal-primary',closeModal);
      actions.append(cancel,modalButton('삭제','mx-modal-text mx-modal-danger',()=>{closeModal();run();}));
      showModal('임시보관 삭제',element('p','',message),actions);
      cancel.focus();
    });
  }
  // ----- X 임시저장 삭제: 대상이 하나로 정해질 때만 X 화면에서 지운다 -----
  let draftDeleteSerial=0,draftDeleteOk=false;
  function receiveDraftDelete(event){
    if(event.source!==window||event.origin!==location.origin||event.data?.source!=='gmail-x-draft-delete-v1')return;
    draftDeleteSerial++;draftDeleteOk=event.data.ok===true;
  }
  async function deleteXDraftOnX(item,{before,sameAccount}){
    const want=squash(item.text);
    routeTo('pushState',X_DRAFTS_PATH);
    const dialog=await waitFor(()=>location.pathname===X_DRAFTS_PATH&&newXDialog(before,()=>true),6000);
    if(!dialog)return 'X 임시저장 창을 찾지 못해 삭제하지 않았습니다.';
    // 선택 칸은 글 요소의 왼쪽 형제일 수 있다. 글 하나만 담은 가장 큰 조상을 한 줄로 보되,
    // 탭·화면 버튼·'모두 선택'·다른 선택 칸이 섞이면 그 아래에서 멈춘다.
    const UNSENT='[data-testid="unsentTweet"]';
    const screenButton=/^(?:edit|done|수정|편집|완료|(?:delete|삭제(?:하기)?)(?:\s*\(\d+\))?)$/i;
    const selectAll=/select all|모두\s*선택|전체\s*선택/i;
    const boxes='input[type="checkbox"],[role="checkbox"]';
    const rowOf=(node,all)=>{
      let row=node;
      for(let up=node.parentElement;up&&up!==dialog&&dialog.contains(up);up=up.parentElement){
        if(all.filter(other=>up.contains(other)).length!==1||$('[role="tab"],[role="tablist"]',up))break;
        if($$('button,[role="button"]',up).some(button=>!button.closest(UNSENT)&&screenButton.test(textOf(button))))break;
        if(selectAll.test(textOf(up,UNSENT))||$$('[aria-label]',up).some(item=>selectAll.test(item.getAttribute('aria-label'))))break;
        const outer=$$(boxes,up).filter(box=>!box.parentElement.closest(boxes));
        if(outer.length>1)break;
        row=up;
      }
      return row;
    };
    const cells=()=>{
      const marked=$$(UNSENT,dialog);
      return marked.length?marked.map(node=>rowOf(node,marked)):$$('[data-testid="cellInnerDiv"]',dialog);
    };
    // 멘션·링크 조각이 아니라 본문 전체(셀 안에서 가장 바깥 [dir])가 같아야 대상이다.
    const bodies=cell=>[cell,...$$('[dir]',cell)].filter(node=>{const up=node.parentElement?.closest('[dir]');return node.matches('[dir]')&&!(up&&cell.contains(up));});
    const matches=()=>cells().filter(cell=>bodies(cell).some(node=>squash(textOf(node))===want));
    const buttons=()=>$$('button,[role="button"]',dialog);
    const only=words=>{const found=buttons().filter(button=>words.test(textOf(button)));const inner=found.filter(button=>!found.some(other=>other!==button&&button.contains(other)));return inner.length===1?inner[0]:null;};
    // 진단에는 구조만 남긴다. 글자와 속성 값(선택 상태 제외)은 기록하지 않는다.
    const shape=(node,depth=0)=>{
      if(!node||depth>7)return '';
      const names=[...node.attributes].map(item=>item.name).filter(name=>name.startsWith('aria-')).map(name=>/^aria-(?:checked|selected|pressed|disabled)$/.test(name)?`${name}=${node.getAttribute(name)}`:name);
      for(const key of ['role','type','data-testid','tabindex'])if(node.hasAttribute(key))names.push(`${key}=${node.getAttribute(key)}`);
      const inner=[...node.children].slice(0,8).map(child=>shape(child,depth+1)).filter(Boolean).join(',');
      return node.tagName.toLowerCase()+(names.length?`[${names.join(' ')}]`:'')+(inner?`(${inner})`:'');
    };
    const stop=message=>{
      const rows=cells(),outside=buttons().filter(button=>!rows.some(cell=>cell.contains(button)||button.contains(cell)));
      console.warn('[X Mail] X 임시저장 삭제 중단',{step:message,cells:rows.length,matched:matches().length,buttons:outside.map(button=>textOf(button).slice(0,20)),structure:shape(matches()[0]||rows[0])});
      return message;
    };
    if(!(await waitFor(()=>matches().length,6000,150)))return stop('X 임시저장 창에서 대상을 찾지 못해 삭제하지 않았습니다.');
    await sleep(300);
    if(matches().length!==1)return stop('대상을 하나로 정할 수 없어 삭제하지 않았습니다.');
    const edit=await waitFor(()=>only(/^(?:edit|수정|편집)$/i),3000,100);
    if(!edit)return stop('X 임시저장 창의 수정 버튼을 찾지 못해 삭제하지 않았습니다.');
    edit.click();
    // 선택 상태를 드러내는 표식만 근거로 쓴다. 위쪽 탭의 aria-selected는 제외한다.
    const markSelector='input[type="checkbox"],input[type="radio"],[role="checkbox"],[aria-checked],[aria-selected]';
    const isMark=node=>node.matches(markSelector)&&!node.closest('[role="tab"],[role="tablist"]');
    const checked=node=>node.checked===true||node.getAttribute('aria-checked')==='true'||node.getAttribute('aria-selected')==='true';
    const selected=()=>[...(isMark(dialog)?[dialog]:[]),...$$(markSelector,dialog)].filter(node=>isMark(node)&&checked(node));
    const markOf=cell=>{
      if(isMark(cell))return cell;
      const inside=$$(markSelector,cell).find(isMark);if(inside)return inside;
      const around=cell.parentElement?.closest(markSelector);
      return around&&around!==dialog&&dialog.contains(around)&&isMark(around)&&cells().filter(other=>around.contains(other)).length===1?around:null;
    };
    // 수정 모드가 켜졌다는 표시(선택 표식이나 삭제 버튼)가 있어야 누른다.
    const removeButton=()=>only(/^(?:delete|삭제(?:하기)?)(?:\s*\(1\))?$/i);
    const editing=()=>removeButton()||only(/^(?:done|완료)$/i);
    if(!(await waitFor(()=>matches().length===1&&(markOf(matches()[0])||editing()),3000,100)))return stop('X 임시저장의 선택 칸을 찾지 못해 삭제하지 않았습니다.');
    await sleep(300);
    if(matches().length!==1)return stop('대상을 하나로 정할 수 없어 삭제하지 않았습니다.');
    if(selected().length)return stop('이미 선택된 항목이 있어 삭제하지 않았습니다.');
    // 표식이 없으면 글 왼쪽의 요소(없으면 글 자체)를 누르고, 선택 표식이 생기는지 본다.
    const target=matches()[0];
    const leftOfTweet=()=>{
      let node=$(UNSENT,target);
      while(node&&node!==target&&!node.previousElementSibling)node=node.parentElement;
      const left=node&&node!==target?node.previousElementSibling:null;
      if(!left||left.closest('a')||$('a',left))return null;
      let inner=$('input,label,[role="button"],[tabindex]',left);
      if(!inner){inner=left;while(inner.firstElementChild instanceof HTMLElement)inner=inner.firstElementChild;}
      return inner;
    };
    (markOf(target)||leftOfTweet()||bodies(target).find(node=>squash(textOf(node))===want)).click();
    // 선택된 표식이 모두 대상 한 칸의 것이어야 한다. 다른 칸이나 '모두 선택'이 켜지면 중단한다.
    const onlyTarget=()=>{
      const found=matches(),now=selected();
      return found.length===1&&now.length>0&&now.every(node=>{const touched=cells().filter(cell=>cell.contains(node)||node.contains(cell));return touched.length===1&&touched[0]===found[0];});
    };
    if(!(await waitFor(onlyTarget,3000,100)))return stop('대상 선택을 확인하지 못해 삭제하지 않았습니다.');
    const remove=await waitFor(()=>{const button=removeButton();return button&&!button.disabled&&button.getAttribute('aria-disabled')!=='true'&&button;},3000,100);
    if(!remove)return stop('X 임시저장 창의 삭제 버튼을 찾지 못해 삭제하지 않았습니다.');
    if($('[data-testid="confirmationSheetConfirm"]'))return stop('다른 확인 창이 열려 있어 삭제하지 않았습니다.');
    if(!sameAccount()||!dialog.isConnected||!remove.isConnected||!onlyTarget())return stop('화면 상태가 달라져 삭제하지 않았습니다.');
    remove.click();
    const confirm=await waitFor(()=>$('[data-testid="confirmationSheetConfirm"]'),4000,100);
    if(!confirm)return stop('삭제 확인 창을 찾지 못해 중단했습니다.');
    if(!sameAccount()||!onlyTarget())return stop('화면 상태가 달라져 삭제하지 않았습니다.');
    const since=draftDeleteSerial;
    confirm.click();
    if(!(await waitFor(()=>draftDeleteSerial>since,10000,200))||!draftDeleteOk)return stop('삭제됐는지 확인하지 못했습니다. X에서 확인해 주세요.');
    return '';
  }
  async function deleteXDraft(item){
    const want=squash(item.text);
    if(!want){notify('글이 없는 임시저장은 대상을 특정할 수 없습니다. X에서 삭제해 주세요.');return;}
    if((xDrafts.items||[]).filter(other=>squash(other.text)===want).length!==1){notify('내용이 같은 임시저장이 여러 개라 대상을 정할 수 없습니다. X에서 삭제해 주세요.');return;}
    const account=xDrafts.account;
    const failure=await runExclusive('X 임시저장 삭제',async()=>{
      xDraftAbort=true;await xDraftQueue;
      if(currentAccount()!==account)return 'X 계정이 바뀌어 삭제하지 않았습니다.';
      return onXScreen(context=>deleteXDraftOnX(item,context));
    },{allowDrafts:true});
    if(!failure){xDrafts={...xDrafts,items:(xDrafts.items||[]).filter(other=>other.id!==item.id)};updateDraftCount();}
    if(activeTimeline==='drafts')renderDrafts();
    finishLabelTask(failure,'X 임시저장 트윗을 삭제했습니다.');
  }
  function xDraftRow(item){
    const row=document.createElement('div');row.className='mx-row mx-draft-row';row.tabIndex=0;row.setAttribute('role','button');
    row.innerHTML=`<div class="mx-select-col"></div><div class="mx-sender-col"><span class="mx-draft-label" title="X에 임시저장한 트윗">임시보관</span>${draftDeleteButton}</div><div class="mx-message-col"></div><div class="mx-date-col"></div>`;
    const letters=Array.from(cleanName(item.text)),preview=letters.slice(0,40).join('')+(letters.length>40?'…':'');
    bindDraftDelete(row,`X에 임시저장한 트윗${preview?` "${preview}"`:''}을 삭제할까요? X에서 실제로 삭제되며 되돌릴 수 없습니다.`,()=>deleteXDraft(item));
    fillMessageCell($('.mx-message-col',row),{text:item.text,media:item.mediaCount||item.mediaUrls.length?[true]:[]});
    const account=xDrafts.account;
    // 이미 고쳐서 저장한 사본이 있으면 그것을 열어 같은 원본의 초안이 늘지 않게 한다.
    bindDraftRow(row,()=>openComposer(visibleDrafts().find(draft=>draft.sourceXId===item.id)||{...item,id:undefined,account,sourceXId:item.id,subject:'',body:item.text}));
    return row;
  }
  function bindDraftRow(row,open){
    row.addEventListener('click',open);
    row.addEventListener('keydown',event=>{if(event.target===row&&(event.key==='Enter'||event.key===' ')){event.preventDefault();open();}});
  }
  async function renderDrafts(){
    currentView='drafts';listTitle.textContent='임시보관함';
    const token=++draftRenderToken;
    const loaded=await ensureDrafts().then(()=>true,()=>false);
    const drafts=loaded?visibleDrafts():null;
    if(loaded)updateDraftCount();
    if(token!==draftRenderToken||activeTimeline!=='drafts')return;
    feedEndObserver?.disconnect();currentPosts=[];
    const remote=xDraftView(),total=(drafts?.length||0)+remote.items.length;
    $('.mx-list-count',root).textContent=total?`${total}개 중 1–${total}`:'0개';
    const signature=JSON.stringify([currentAccount(),drafts&&drafts.map(draft=>[draft.id,draft.savedAt]),remote]);
    if(signature===draftSignature&&$('.mx-draft-list',listPane))return;
    draftSignature=signature;
    const list=document.createElement('div');list.className='mx-draft-list';
    list.append(...(drafts||[]).map(localDraftRow),...remote.items.map(xDraftRow));
    if(!drafts)list.appendChild(draftNote('임시보관함을 불러오지 못했습니다.'));
    if(remote.loading)list.appendChild(draftNote('X 임시저장 트윗을 불러오는 중입니다…'));
    else if(remote.error)list.appendChild(draftNote(remote.error));
    else if(drafts&&!total)list.appendChild(draftNote('임시보관함이 비어 있습니다.'));
    listPane.replaceChildren(list);
  }
  // 상세·대화를 history.go 없이 정리한다. 뒤로 가기가 곧 시작할 화면 이동과 경합하지 않게 한다.
  function abandonDetail(){
    detailHistory.length=0;replyRequestToken++;
    conversationMode=false;conversationOriginalPath='';conversationRouteDepth=0;
    closeDetail();
  }
  function showDrafts(){
    if(refuseWhileLocked())return;
    navToken++;navBusy=false;followLive=false;activeTimeline='drafts';currentView='drafts';
    abandonDetail();resetLoadMore();
    draftSignature='';listPane.replaceChildren();listPane.scrollTop=0;
    syncNav();renderActive();
    requestXDrafts();
  }
  // 다른 화면으로 바뀔 때 임시보관·알림 행이 게시물 목록에 남지 않게 한다.
  function clearDraftList(){if($('.mx-draft-list,.mx-notification-list',listPane))listPane.replaceChildren();}
  function syncActionState(post){
    const source=resolvePostSource(post);
    if(source){
      for(const [key,type] of [['liked','like'],['bookmarked','bookmark'],['reposted','repost']]){
        const active=findNativeAction(source,type,true),inactive=findNativeAction(source,type,false);
        const pending=post.actionPending||{};
        if(Object.prototype.hasOwnProperty.call(pending,key)){
          const expected=!!pending[key];
          if(expected?!!active:!!inactive){post[key]=expected;delete pending[key];}
        }else if(active||inactive)post[key]=!!active;
      }
    }
    updateActionIcons(post);return {liked:post.liked,bookmarked:post.bookmarked,reposted:post.reposted};
  }
  function resolvePostSource(post){
    if(String(post.id||'').endsWith('#quoted'))return post.source?.isConnected?post.source:null;
    if(post.source?.isConnected)return post.source;
    const statusId=(post.id||post.url||'').match(/status\/(\d+)/)?.[1];
    const source=articles().find(article=>{const href=postUrl(article);return statusId&&href.includes(`/status/${statusId}`);});
    if(source)post.source=source;return source||null;
  }
  function findNativeAction(article,type,active){
    if(!article)return null;
    const tests={like:['unlike','like'],bookmark:['removeBookmark','bookmark'],repost:['unretweet','retweet']}[type];
    const testId=active?tests[0]:tests[1],byTestId=article.querySelector(`[data-testid="${testId}"]`);if(byTestId)return byTestId;
    return [...article.querySelectorAll('button,[role="button"]')].find(button=>{
      const label=button.getAttribute('aria-label')||button.getAttribute('title')||'';
      if(type==='like')return active?/unlike|좋아요 취소|마음에 들어요 취소/i.test(label):(/like|좋아요|마음에 들어요/i.test(label)&&!/unlike|취소/i.test(label));
      if(type==='bookmark')return active?/remove bookmark|북마크 취소/i.test(label):(/bookmark|북마크/i.test(label)&&!/remove|취소/i.test(label));
      return active?/undo repost|undo retweet|재게시 취소|리포스트 취소/i.test(label):(/repost|retweet|재게시|리포스트/i.test(label)&&!/undo|취소/i.test(label));
    })||null;
  }
  function updateActionIcons(post){
    const row=$$('.mx-row[data-post-id]',listPane||root).find(el=>el.dataset.postId===post.id);
    if(row){const like=$('.mx-like',row),bookmark=$('.mx-bookmark',row);if(like){setIconVisual(like,'like',!!post.liked);like.title=post.liked?'마음에 들어요 취소':'마음에 들어요';}if(bookmark){setIconVisual(bookmark,'bookmark',!!post.bookmarked);bookmark.title=post.bookmarked?'북마크 취소':'북마크';}}
    if(activePost===post)refreshDetailActions(post);
  }
  function setIconVisual(control,type,active){
    const color=type==='repost'?'#188038':'#1a73e8';
    control.classList.toggle('is-active',active);control.setAttribute('aria-pressed',String(active));
    control.style.setProperty('color',active?color:'');control.style.removeProperty('background-color');
    const path=$('svg path',control);if(path){path.style.setProperty('fill',active&&type!=='repost'?color:'none');path.style.setProperty('stroke',active?color:'');}
  }
  // 활성 버튼을 먼저 본다. 활성 버튼의 라벨(Liked 등)이 비활성 라벨 검색에도 걸릴 수 있다.
  function nativeState(source,type){
    if(findNativeAction(source,type,true))return true;
    return findNativeAction(source,type,false)?false:null;
  }
  // URL 없는 인용글의 대체 ID(부모ID#quoted)는 부모 ID로 읽히므로 상태를 공유하지 않는다.
  function reactionStatusId(post){return String(post.id||'').endsWith('#quoted')?'':statusIdOf(post);}
  function reactionFlightKey(post,key){return `${reactionStatusId(post)||post.id}:${key}`;}
  function fillReactionState(post,record){
    if(!reactionStatusId(post))return;
    let filled=false;
    for(const key of REACTION_KEYS){
      if(post[key]!=null||record[key]==null||inFlightReactions.has(reactionFlightKey(post,key))||Object.prototype.hasOwnProperty.call(post.actionPending||{},key))continue;
      post[key]=record[key];filled=true;
    }
    if(filled)updateActionIcons(post);
  }
  // X 원본에서 확인된 값을 같은 게시물의 모든 사본과 API 기록에 반영한다.
  function commitReaction(post,key,value){
    const id=reactionStatusId(post),record=apiPostById.get(id);
    if(record)record[key]=value;
    const isCopy=target=>target===post||(!!id&&!!target&&reactionStatusId(target)===id);
    const apply=target=>{target[key]=value;if(target.actionPending)delete target.actionPending[key];updateActionIcons(target);};
    apply(post);
    for(const target of [activePost,...detailHistory,...postStore.values()])if(isCopy(target))apply(target);
    for(const [cacheKey,store] of [['forYou',timelineStore.forYou],['following',timelineStore.following],...Object.entries(timelineStore.lists)]){
      const copies=[...store.values()].filter(isCopy);
      copies.forEach(apply);
      if(copies.length&&isPersisted(cacheKey))saveTimelineCache(cacheKey);
    }
  }
  function toggleAction(post,type,requestedState){
    if(refuseWhileLocked()){updateActionIcons(post);return;}
    const key=type==='like'?'liked':'bookmarked',flightKey=reactionFlightKey(post,key);
    if(inFlightReactions.has(flightKey)){post[key]=inFlightReactions.get(flightKey);updateActionIcons(post);return;}
    const source=resolvePostSource(post),current=nativeState(source,type);
    const wasActive=Object.prototype.hasOwnProperty.call(post.actionPending||{},key)?!!post.actionPending[key]:post[key]!=null?!!post[key]:current===true;
    const desired=typeof requestedState==='boolean'?requestedState:!wasActive;
    if(current===desired){commitReaction(post,key,desired);statusLine.textContent=type==='like'?'X의 좋아요 상태에 맞춰 표시를 바로잡았습니다.':'X의 북마크 상태에 맞춰 표시를 바로잡았습니다.';return;}
    post[key]=desired;post.actionPending={...(post.actionPending||{}),[key]:desired};updateActionIcons(post);
    // 원하는 상태의 반대 버튼을 눌러야 원하는 상태가 된다.
    const btn=source?findNativeAction(source,type,!desired):null;
    if(!btn){statusLine.textContent=`${type==='like'?'좋아요':'북마크'} 표시를 바꿨습니다. X 원본 반응 버튼을 찾지 못해 서버 반영은 확인하지 못했습니다.`;const cacheKey=detectTimeline();if(isPersisted(cacheKey))saveTimelineCache(cacheKey);return;}
    inFlightReactions.set(flightKey,desired);
    btn.click();
    statusLine.textContent=type==='like'?'좋아요 상태를 X에 반영하는 중…':type==='bookmark'?'북마크 상태를 X에 반영하는 중…':'재게시 상태를 X에 반영하는 중…';
    waitFor(()=>nativeState(resolvePostSource(post),type)===desired,5000,120).then(confirmed=>{
      inFlightReactions.delete(flightKey);
      if(confirmed){commitReaction(post,key,desired);statusLine.textContent=type==='like'?'좋아요를 반영했습니다.':'북마크를 반영했습니다.';}
      else statusLine.textContent=type==='like'?'좋아요 표시를 유지했습니다. X 반응 상태 확인이 지연되고 있습니다.':'북마크 표시를 유지했습니다. X 반응 상태 확인이 지연되고 있습니다.';
      updateActionIcons(post);
    });
  }
  function refreshDetailActions(post){
    const like=detailPane?.querySelector('[data-like]'),bookmark=detailPane?.querySelector('[data-bookmark]'),repost=detailPane?.querySelector('[data-repost]');
    if(like){setIconVisual(like,'like',!!post.liked);like.title=post.liked?'마음에 들어요 취소':'마음에 들어요';}
    if(bookmark){setIconVisual(bookmark,'bookmark',!!post.bookmarked);bookmark.title=post.bookmarked?'북마크 취소':'북마크';}
    if(repost){setIconVisual(repost,'repost',!!post.reposted);repost.title=post.reposted?'재게시 취소':'재게시';}
  }
  async function toggleRepost(post,requestedState){
    if(refuseWhileLocked()){updateActionIcons(post);return;}
    const flightKey=reactionFlightKey(post,'reposted');
    if(inFlightReactions.has(flightKey)){post.reposted=inFlightReactions.get(flightKey);updateActionIcons(post);return;}
    const source=resolvePostSource(post),current=nativeState(source,'repost');
    const wasReposted=Object.prototype.hasOwnProperty.call(post.actionPending||{},'reposted')?!!post.actionPending.reposted:post.reposted!=null?!!post.reposted:current===true;
    const desired=typeof requestedState==='boolean'?requestedState:!wasReposted;
    if(current===desired){commitReaction(post,'reposted',desired);statusLine.textContent='X의 재게시 상태에 맞춰 표시를 바로잡았습니다.';return;}
    post.reposted=desired;post.actionPending={...(post.actionPending||{}),reposted:desired};updateActionIcons(post);
    const button=source?findNativeAction(source,'repost',!desired):null;
    if(!button){statusLine.textContent='재게시 표시를 바꿨습니다. X 원본 반응 버튼을 찾지 못해 서버 반영은 확인하지 못했습니다.';const cacheKey=detectTimeline();if(isPersisted(cacheKey))saveTimelineCache(cacheKey);return;}
    inFlightReactions.set(flightKey,desired);
    let confirmed=null;
    try{
      button.click();
      const confirmPattern=desired?/^(repost|retweet|재게시(?:하기)?|리포스트(?:하기)?)$/i:/undo\s*(repost|retweet)|재게시\s*취소|리포스트\s*취소/i;
      const confirm=await waitFor(()=>$$('[data-testid="retweetConfirm"], [data-testid="unretweetConfirm"], [role="menuitem"], [role="menu"] button').find(el=>!el.closest('#'+ROOT_ID)&&confirmPattern.test(txt(el).trim())),1800,80);
      if(confirm)confirm.click();
      confirmed=await waitFor(()=>nativeState(resolvePostSource(post),'repost')===desired,5000,120);
    }finally{inFlightReactions.delete(flightKey);}
    if(confirmed){commitReaction(post,'reposted',desired);statusLine.textContent=desired?'재게시했습니다.':'재게시를 취소했습니다.';}
    else statusLine.textContent='재게시 표시를 유지했습니다. X 반응 상태 확인이 지연되고 있습니다.';
    updateActionIcons(post);
  }
  async function openNativePostMenu(post){
    if(refuseWhileLocked())return;
    if(!post.source?.isConnected){statusLine.textContent='원문 게시물이 현재 화면에 없어 게시물 메뉴를 열 수 없습니다.';return;}
    const caret=post.source.querySelector('[data-testid="caret"]')||$$('button[aria-label]').find(b=>post.source.contains(b)&&/more|더 보기|더보기/i.test(b.getAttribute('aria-label')||''));
    if(!caret){statusLine.textContent='X 원문에서 게시물 메뉴를 찾지 못했습니다.';return;}
    hideUI();post.source.scrollIntoView({block:'center',behavior:'instant'});caret.click();
    const menu=await waitFor(()=>$$('[role="menu"], [data-testid="Dropdown"]').find(el=>!el.closest('#'+ROOT_ID)),2500);
    if(!menu){showUI();statusLine.textContent='X 게시물 메뉴를 열지 못했습니다.';return;}
    statusLine.textContent='X 메뉴에서 작업을 마치면 Gmail 화면으로 돌아옵니다.';
    const started=Date.now();const poll=setInterval(()=>{
      const openMenu=$$('[role="menu"], [data-testid="Dropdown"]').some(el=>!el.closest('#'+ROOT_ID)&&el.getClientRects().length);
      const dialog=$$('[role="dialog"]').some(el=>!el.closest('#'+ROOT_ID)&&el.getClientRects().length);
      if((!openMenu&&!dialog)||Date.now()-started>180000){clearInterval(poll);showUI();}
    },500);
  }
  function closeDetail(){if(detailHistory.length){showDetail(detailHistory.pop());return;}detailPane.classList.add('hidden');detailPane.innerHTML='';activePost=null;$('.mx-main',root)?.classList.remove('mx-reading');setGmailBrowserTitle();if(conversationMode){const back=conversationRouteDepth;const original=conversationOriginalPath;conversationMode=false;conversationOriginalPath='';conversationRouteDepth=0;if(back>0){history.go(-back);waitFor(()=>location.pathname+location.search===original,8000,100).then(()=>refresh());}}}
  function quotedPostFrom(post){
    const q=post?.quote;if(!q)return null;
    const statusId=q.url?.match(/\/status\/(\d+)/)?.[1];
    const source=q.source?.isConnected?q.source:(statusId?$$('article').filter(article=>!article.closest('#'+ROOT_ID)&&postUrl(article).match(/\/status\/(\d+)/)?.[1]===statusId).sort((a,b)=>a.querySelectorAll('article').length-b.querySelectorAll('article').length)[0]:null);
    // 인용 카드에는 반응 버튼이 없을 수 있다. 모르는 상태는 false가 아니라 null로 둔다.
    const record=statusId?apiPostById.get(statusId):null,state=(type,key)=>(statusId?inFlightReactions.get(`${statusId}:${key}`):null)??nativeState(source,type)??record?.[key]??null;
    return {id:q.url||`${post.id}#quoted`,url:q.url||'',author:q.author||'알 수 없는 사용자',handle:q.handle||'',text:q.text||'',time:q.time||'',formattedTime:q.formattedTime||formatTime(q.time),privateAccount:false,media:q.media||[],quote:null,avatar:q.avatar||'',liked:state('like','liked'),bookmarked:state('bookmark','bookmarked'),reposted:state('repost','reposted'),repostText:'',source:source||null};
  }
  function openQuotedDetail(parent){
    const quoted=quotedPostFrom(parent);
    if(!quoted){if(statusLine)statusLine.textContent='인용 게시물 정보를 찾을 수 없습니다.';return;}
    if(parent)detailHistory.push(parent);
    showDetail(quoted);
  }
  function showDetail(p){
    activePost=p;$('.mx-main',root).classList.add('mx-reading');$('#mx-profile-pane',root).classList.add('hidden');detailPane.innerHTML='';detailPane.classList.remove('hidden');detailPane.scrollTop=0;
    setGmailBrowserTitle();
    const toolbar=document.createElement('div');toolbar.className='mx-detail-toolbar';
    toolbar.innerHTML='<button class="mx-plain-btn" data-close title="메일 목록으로">←</button><span class="mx-toolbar-spacer"></span>';
    toolbar.querySelector('[data-close]').onclick=closeDetail;detailPane.appendChild(toolbar);
    const ancestorSection=document.createElement('section');ancestorSection.className='mx-ancestor-thread';ancestorSection.setAttribute('aria-label','이전 게시물');ancestorSection.hidden=true;detailPane.appendChild(ancestorSection);
    const focal=document.createElement('div');focal.className='mx-focal';detailPane.appendChild(focal);
    const postText=textBesideQuote(p);
    const title=document.createElement('h2');title.className='mx-detail-title';title.textContent=Array.from(postText.split(/\r?\n/)[0]||'').slice(0,10).join('')||'(제목 없음)';focal.appendChild(title);
    const sender=document.createElement('div');sender.className='mx-detail-sender';
    const profileTarget=el=>{el.classList.add('mx-profile-link');el.tabIndex=0;el.setAttribute('role','link');el.setAttribute('aria-label',`${p.author||'사용자'} 프로필 게시물 보기`);el.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();openAuthorTimeline(p);});el.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();e.stopPropagation();openAuthorTimeline(p);}});};
    if(p.avatar){const img=document.createElement('img');img.className='mx-avatar-img';img.src=p.avatar;img.alt='';profileTarget(img);sender.appendChild(img);}else{const av=document.createElement('div');av.className='mx-avatar';av.textContent=(p.author||'X').slice(0,1);profileTarget(av);sender.appendChild(av);}
    const identity=document.createElement('div');identity.className='mx-sender-text';identity.innerHTML='<div class="mx-author-line"><strong></strong><span class="mx-muted mx-handle"></span></div><div class="mx-muted mx-repost-by"></div>';
    identity.querySelector('strong').textContent=p.author||'알 수 없는 사용자';identity.querySelector('.mx-handle').textContent=`<${p.handle||'@unknown'}>`;
    profileTarget(identity.querySelector('.mx-author-line'));
    const repostBy=identity.querySelector('.mx-repost-by');repostBy.textContent=p.repostText?`RT: ${p.repostText}`:'';repostBy.hidden=!p.repostText;
    sender.appendChild(identity);
    const postTime=document.createElement('time');postTime.className='mx-post-time';postTime.dateTime=p.time||'';postTime.textContent=p.formattedTime||p.time||'';sender.appendChild(postTime);
    const actions=document.createElement('div');actions.className='mx-sender-actions';
    actions.innerHTML='<button class="mx-detail-action mx-detail-like" data-like title="마음에 들어요"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 20.2 4.7 13.4C.3 9.3 6.1 2.5 12 7.1c5.9-4.6 11.7 2.2 7.3 6.3L12 20.2Z"/></svg></button><button class="mx-detail-action mx-detail-bookmark" data-bookmark title="북마크"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M5.5 3.5h13v17l-6.5-4-6.5 4v-17Z"/></svg></button><button class="mx-detail-action mx-detail-repost" data-repost title="재게시"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M7 7h11l-2.5-2.5M18 7l-2.5 2.5M17 17H6l2.5 2.5M6 17l2.5-2.5"/></svg></button><button class="mx-detail-action mx-detail-menu" data-post-menu title="게시물 메뉴">⋮</button>';
    sender.appendChild(actions);focal.appendChild(sender);
    if(postText){const body=document.createElement('div');body.className='mx-detail-body';body.textContent=postText;focal.appendChild(body);}
    if(p.media.length){const wrap=document.createElement('div');wrap.className='mx-detail-media';p.media.forEach(m=>{let el;if(m.type==='image'){el=document.createElement('img');el.src=m.src;el.alt=m.alt||'게시물 이미지';el.loading='lazy';}else{el=document.createElement('video');el.src=m.src;el.controls=true;el.playsInline=true;el.preload='metadata';if(m.poster)el.poster=m.poster;}wrap.appendChild(el);});focal.appendChild(wrap);}
    if(p.quote){
      const quote=document.createElement('article');quote.className='mx-quoted-post';quote.setAttribute('aria-label','인용된 원본 게시물');
      const head=document.createElement('div');head.className='mx-quoted-head';
      if(p.quote.avatar){const avatar=document.createElement('img');avatar.src=p.quote.avatar;avatar.alt='';avatar.loading='lazy';head.appendChild(avatar);}else{const avatar=document.createElement('span');avatar.className='mx-quoted-avatar-fallback';avatar.textContent=(p.quote.author||'X').slice(0,1);head.appendChild(avatar);}
      const meta=document.createElement('div');meta.className='mx-quoted-meta';const name=document.createElement('strong');name.textContent=p.quote.author||'알 수 없는 사용자';const handle=document.createElement('span');handle.textContent=p.quote.handle||'';meta.append(name,handle);head.appendChild(meta);
      if(p.quote.formattedTime){const time=document.createElement('time');time.dateTime=p.quote.time||'';time.textContent=p.quote.formattedTime;head.appendChild(time);}
      const openButton=document.createElement('button');openButton.type='button';openButton.className='mx-quoted-open-button';openButton.textContent='원문 열기';openButton.setAttribute('aria-label','인용한 원문 게시물 상세 열기');head.appendChild(openButton);
      quote.appendChild(head);
      if(p.quote.text){const text=document.createElement('div');text.className='mx-quoted-text';text.textContent=p.quote.text;quote.appendChild(text);}
      if(p.quote.media?.length){const media=document.createElement('div');media.className='mx-quoted-media';p.quote.media.forEach(m=>{let el;if(m.type==='image'){el=document.createElement('img');el.src=m.src;el.alt=m.alt||'인용 게시물 이미지';el.loading='lazy';}else{el=document.createElement('video');el.src=m.src;el.controls=true;el.playsInline=true;el.preload='metadata';if(m.poster)el.poster=m.poster;}media.appendChild(el);});quote.appendChild(media);}
      quote.tabIndex=0;quote.setAttribute('role','button');quote.title='인용 게시물 상세 열기';
      const openQuote=(e)=>{if(e.target instanceof Element&&e.target.closest('video,button'))return;e.preventDefault();e.stopPropagation();openQuotedDetail(p);};
      quote.addEventListener('click',openQuote);
      openButton.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();openQuotedDetail(p);});
      quote.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();e.stopPropagation();openQuotedDetail(p);}});
      focal.appendChild(quote);
    }
    const replySection=document.createElement('section');replySection.className='mx-reply-thread';replySection.setAttribute('aria-label','답글');
    const replyRule=document.createElement('div');replyRule.className='mx-reply-thread-rule';replyRule.setAttribute('aria-hidden','true');replySection.appendChild(replyRule);
    focal.appendChild(replySection);
    const initialReplies=replyPostsFor(p);
    if(initialReplies.length)renderReplyItems(replySection,p,initialReplies);
    else{
      const replyLoading=document.createElement('div');replyLoading.className='mx-reply-empty is-loading';replyLoading.textContent='답글을 불러오는 중입니다…';replySection.appendChild(replyLoading);
    }
    // 답글 영역까지 붙인 뒤에 정렬해야 스크롤 높이가 확보된다.
    renderAncestorItems(ancestorSection,p,true);
    if(ancestorSection.childElementCount)detailPane.scrollTop=focal.offsetTop-toolbar.offsetHeight;
    const replyToken=++replyRequestToken;replyLoading=true;
    const renderLatestReplies=()=>{
      if(replyToken===replyRequestToken&&activePost===p&&replySection.isConnected){
        renderReplyItems(replySection,p,replyPostsFor(p),replyLoading);
        renderAncestorItems(ancestorSection,p,replyLoading);
      }
    };
    const replyWatchdog=setTimeout(()=>{if(replyToken===replyRequestToken){replyLoading=false;renderLatestReplies();}},18000);
    (async()=>{try{await loadReplyConversation(p);}catch(error){console.warn('[X Mail] 답글 불러오기 실패',error);}finally{clearTimeout(replyWatchdog);if(replyToken===replyRequestToken)replyLoading=false;renderLatestReplies();}})();
    actions.querySelector('[data-post-menu]').onclick=()=>openNativePostMenu(p);refreshDetailActions(p);
  }  function accountInfo(){
    const profileLink=$('a[data-testid="AppTabBar_Profile_Link"]');
    const switcher=$('[data-testid="SideNav_AccountSwitcher_Button"]');
    const username=getCurrentUsername();
    const avatar=$('img[src*="profile_images"]',profileLink||document)||$('img[src*="profile_images"]',switcher||document);
    const switchLines=(switcher?.innerText||'').split(/\r?\n/).map(x=>x.trim()).filter(Boolean);
    const aria=profileLink?.getAttribute('aria-label')||'';
    let name=(switchLines.find(x=>!x.startsWith('@'))||aria.replace(/profile|프로필/ig,'').trim()||username).trim();
    if(name.toLowerCase().endsWith(username.toLowerCase())&&name.length>username.length)name=name.slice(0,-username.length).trim();
    name=name.replace(/\s*@+[A-Za-z0-9_]+\s*$/,'').trim();
    if(!name||name.toLowerCase()==='x')name=username;
    return {username,name,handle:'@'+username,avatar:avatar?.src||'',profileLink,switcher};
  }
  function updateAccountButton(){
    if(!root)return;updateDraftCount();const info=accountInfo(),img=$('#mx-account-avatar',root),fallback=$('#mx-account-fallback',root);
    if(info.avatar){img.src=info.avatar;img.hidden=false;fallback.hidden=true;}else{img.removeAttribute('src');img.hidden=true;fallback.hidden=false;fallback.textContent=(info.name||info.username||'X').slice(0,1).toUpperCase();}
  }
  function showProfile(){
    const pane=$('#mx-profile-pane',root);
    if(!pane.classList.contains('hidden')){pane.classList.add('hidden');return;}
    const info=accountInfo();pane.innerHTML='';pane.classList.remove('hidden');pane.classList.add('mx-account-popover');
    const close=document.createElement('button');close.className='mx-profile-close';close.textContent='×';close.setAttribute('aria-label','닫기');close.onclick=()=>pane.classList.add('hidden');pane.appendChild(close);
    const card=document.createElement('div');card.className='mx-account-card';
    const avatar=document.createElement('div');avatar.className='mx-account-avatar-large';
    if(info.avatar){const image=document.createElement('img');image.src=info.avatar;image.alt='';avatar.appendChild(image);}else avatar.textContent=(info.name||info.username).slice(0,1).toUpperCase();
    const name=document.createElement('strong');name.textContent=info.name;
    const handle=document.createElement('span');handle.textContent=info.handle;
    const identity=document.createElement('div');identity.className='mx-account-identity';identity.append(name,handle);
    card.append(avatar,identity);pane.appendChild(card);
    const profile=document.createElement('a');profile.className='mx-account-action';profile.href=location.origin+'/'+info.username;profile.textContent='X 프로필 보기';profile.onclick=()=>pane.classList.add('hidden');pane.appendChild(profile);
    const switchButton=document.createElement('button');switchButton.className='mx-account-action';switchButton.textContent='계정 전환 또는 계정 추가';switchButton.onclick=()=>{if(refuseWhileLocked())return;pane.classList.add('hidden');hideUI();info.switcher?.click();};pane.appendChild(switchButton);
    const settings=document.createElement('a');settings.className='mx-account-action';settings.href=location.origin+'/settings/account';settings.textContent='X 계정 설정';settings.onclick=()=>pane.classList.add('hidden');pane.appendChild(settings);
    const foot=document.createElement('div');foot.className='mx-account-foot';foot.textContent='로그인 계정 정보는 X에서 가져옵니다.';pane.appendChild(foot);
  }
  function queueRefresh(){if(xTask||conversationMode||renderQueued||root.classList.contains('mx-hidden'))return;renderQueued=true;setTimeout(()=>{renderQueued=false;refresh();},120);}
  async function fillScreen(){
    if(fillingScreen||xTask)return;fillingScreen=true;
    try{
      if(root.classList.contains('mx-hidden')||activeTimeline==='drafts'||activeTimeline==='notifications')return;
      const key=activeTimeline,needed=Math.max(batchSize,Math.ceil(listPane.clientHeight/52)+2);
      pushCurrentTimeline();
      // 구독 관리는 거른 결과가 늘지 않아도 팔로우 중 피드가 늘면 계속 불러온다.
      const sourceCount=()=>key===UNFOLLOWERS?feedPosts('following').length:0;
      let previous=shownPosts(key).length,source=sourceCount(),idle=0;
      if(previous){visibleLimit=Math.max(visibleLimit,Math.min(previous,batchSize));refresh();}
      // Render the posts already present immediately, then make short background
      // fetch passes for the rest of the first batch. The old nested retry loop
      // could wait over a minute before reaching 35 items.
      for(let i=0;i<12&&previous<needed&&idle<4&&!xTask&&activeTimeline===key;i++){
        if(!advanceXTimeline())break;
        await waitFor(()=>{pushCurrentTimeline();return shownPosts(key).length>previous||sourceCount()>source;},900,120);
        const now=shownPosts(key).length,loaded=sourceCount();
        const grew=loaded>source;source=loaded;
        if(now>previous){previous=now;idle=0;visibleLimit=Math.max(visibleLimit,Math.min(now,batchSize));refresh();}
        else if(grew)idle=0;
        else{idle++;await sleep(180);}
      }
    }finally{initialFillComplete=true;if(!root.classList.contains('mx-hidden'))setPageLocked(true);fillingScreen=false;}
  }
  async function handleFeedBottom(){
    if(activeTimeline==='notifications'){loadMoreNotifications();return;}
    if(bottomFeedWorkBusy||root.classList.contains('mx-hidden')||activeTimeline==='drafts'||navBusy)return;
    bottomFeedWorkBusy=true;
    try{await loadMore();}finally{bottomFeedWorkBusy=false;}
  }
  function init(){ensureGmailTabIcon();createUI();watchDrafts();window.addEventListener('resize',()=>{fitComposers();fitNotificationNames();});window.addEventListener('popstate',returnToNotifications);window.addEventListener('pagehide',()=>composers.forEach(win=>{saveComposer(win).catch(()=>{});}));setGmailBrowserTitle();try{localStorage.removeItem(OLD_CACHE_KEY);Object.keys(localStorage).filter(k=>k.startsWith('mx_mail_cache_v')&&!k.startsWith(CACHE_PREFIX)).forEach(k=>localStorage.removeItem(k));}catch(e){}restoreNav();refresh();observer=new MutationObserver(records=>{const relevant=records.some(r=>{const t=r.target instanceof Element?r.target:r.target.parentElement;if(!t||t.closest('#'+ROOT_ID))return false;if(t.closest('article'))return true;return [...r.addedNodes].some(node=>node.nodeType===1&&(node.matches?.('article,[data-testid="cellInnerDiv"]')||node.querySelector?.('article,[data-testid="cellInnerDiv"]')));});if(relevant)queueRefresh();});observer.observe(document.body,{childList:true,subtree:true,characterData:true});if(location.pathname==='/') { /* X home usually opens For You; preserve its own selected tab */ } root.classList.remove('mx-hidden');setPageLocked(true);document.documentElement.classList.remove('mx-mail-booting');clearTimeout(bootFailsafe);setTimeout(async()=>{
      if(activeTimeline==='notifications'){settleNotifications();return;}
      if(activeTimeline!==UNFOLLOWERS){
        // X가 고정 탭을 선택한 채 열렸으면 받은편지함(For You)으로 맞춘다.
        const onHome=/^\/(?:home)?\/?$/.test(location.pathname);
        if(onHome&&activeTimeline==='forYou')await waitFor(()=>articles().length||$$('[role="tab"]').some(tab=>!tab.closest('#'+ROOT_ID)&&tab.getAttribute('aria-selected')==='true'),6000);
        const pinnedSelected=onHome&&activeTimeline==='forYou'&&pinnedTabs()?.some(tab=>tab.getAttribute('aria-selected')==='true');
        if(pinnedSelected)await switchTimeline('forYou','받은편지함',null);
        fillScreen();return;
      }
      const token=navToken;
      await waitFor(()=>currentAccount(),8000);
      if(token===navToken)switchTimeline(UNFOLLOWERS,'구독 관리',null);
    },50);setTimeout(()=>{if(!root.classList.contains('mx-hidden')&&activeTimeline!=='drafts')refresh();},1400);autoSyncLabels();
    try{const pending=sessionStorage.getItem('mx_pending_toast');if(pending){sessionStorage.removeItem('mx_pending_toast');notify(pending,10000);}}catch(e){}}
  window.addEventListener('message',receiveReplyNetworkData);
  window.addEventListener('message',reformatListRows);
  window.addEventListener('message',receiveXDrafts);
  window.addEventListener('message',receiveDraftDelete);
  window.addEventListener('message',receiveFollowData);
  window.addEventListener('message',receiveListData);
  if(document.body)init();else addEventListener('DOMContentLoaded',init,{once:true});
})();
