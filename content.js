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
  const CACHE_PREFIX = "mx_mail_cache_v094_", OLD_CACHE_KEY = "mx_mail_tweet_cache_v091", CACHE_LIMIT = 150;
  const loadedCaches = new Set();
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
          if(record.text&&record.text.length>(post.text||'').length)post.text=record.text;
          if(record.media?.length)post.media=record.media;
          // A missing/partial X user object may report `false` even though
          // the rendered tweet exposes the protected-account marker. Keep
          // either positive signal instead of letting false override true.
          post.privateAccount=!!post.privateAccount||!!record.protectedAccount;
          fillReactionState(post,record);
          post.conversationId=record.conversationId||post.conversationId||'';
          if(record.replyToId){post.replyToId=String(record.replyToId);post.replyToHandle=record.replyToHandle?`@${record.replyToHandle.replace(/^@/,'')}`:(post.replyToHandle||'');post.isReply=true;markReplyInList(post.id,post,record.conversationId||record.replyToId);}
          const row=$$('.mx-row[data-post-id]',listPane||root).find(item=>item.dataset.postId===post.id);
          if(row){const sender=row.querySelector('.mx-sender-name'),date=row.querySelector('.mx-date-col'),avatar=row.querySelector('.mx-row-avatar'),message=row.querySelector('.mx-message-col');row.classList.toggle('mx-protected',!!post.privateAccount);if(sender)sender.textContent=`${post.author||'알 수 없는 사용자'} (${post.handle||''})`.replace(/\(\)/g,'').trim();if(date)date.textContent=post.formattedTime||'';if(avatar&&post.avatar)avatar.src=post.avatar;if(message&&record.text)fillMessageCell(message,post);}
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
      if(quotedText||quoteMedia.length||quoteUrl){quote={text:quotedText,author:quoteAuthor.display,handle:quoteAuthor.handle,url:quoteUrl,time:quoteTime,formattedTime:formatTime(quoteTime),avatar:quoteAvatar?.src||'',media:quoteMedia};if(quoteBox)Object.defineProperty(quote,'source',{value:quoteBox,enumerable:false});}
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
    if(!id)return false;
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
        if(activePost!==post||!conversationMode)return;
        const expanders=$$('[role="button"],button',conversationScope()).filter(node=>{if(node.closest('#'+ROOT_ID)||node.closest('[role="group"]')||clicked.has(node)||!node.getClientRects().length)return false;const text=txt(node);return text.length<40&&label.test(text)&&!skip.test(text);}).slice(0,3);
        expanders.forEach(node=>{clicked.add(node);node.click();});
        if(expanders.length||round===0)advanceXTimeline();
        const grew=!!(await waitFor(()=>apiRepliesFor(id,post).length>known,900,100)),now=apiRepliesFor(id,post).length;
        if(grew||expanders.length){idle=0;known=now;}else idle++;
      }
    }finally{if(root&&!root.classList.contains('mx-hidden'))setPageLocked(true);}
  }
  function fillMessageCell(msg,p){
    const lines=normalizePostText(p.text).split(/\r?\n/),first=lines.shift()||'',firstChars=Array.from(first),baseSubject=firstChars.slice(0,10).join('')||'(제목 없음)',subjectText=p.repostText?`RT / ${baseSubject}`:baseSubject,snippetText=[firstChars.slice(10).join(''),...lines].filter(Boolean).join(' ').trim().slice(0,140)+((p.media||[]).length?' (사진)':'');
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
  function listsOnPage() { const m=new Map(); $$('a[href*="/i/lists/"]').forEach(a=>{const h=a.getAttribute('href')||'', label=txt(a); if(label&&/\/i\/lists\/\d+/.test(h))m.set(new URL(h,location.origin).href,label);}); return [...m].map(([url,label])=>({url,label})); }
  function createUI() {
    root=document.createElement('div'); root.id=ROOT_ID;
    try{if(localStorage.getItem('mx_mail_theme')==='dark')root.classList.add('mx-dark');}catch(e){}
    root.innerHTML=`<header class="mx-topbar"><button class="mx-icon-btn" id="mx-menu" aria-label="메뉴">☰</button><div class="mx-brand"><span class="mx-brand-mark">M</span><span>Gmail</span></div><form id="mx-search-form" class="mx-search"><span class="mx-search-icon">⌕</span><input id="mx-search-input" type="search" placeholder="메일 검색" aria-label="X 검색"><button type="submit">검색</button></form><button class="mx-icon-btn" id="mx-refresh" title="새로고침">↻</button><button class="mx-account" id="mx-account" title="내 X 계정"><img id="mx-account-avatar" alt="내 X 프로필" src=""><span id="mx-account-fallback">X</span></button></header><div class="mx-body"><aside class="mx-sidebar"><button class="mx-compose" id="mx-compose">✎　편지쓰기</button><nav><button class="mx-nav-item active" data-view="foryou">▣<span>받은편지함</span></button><button class="mx-nav-item" data-view="following">☆<span>별표편지함</span></button><button class="mx-nav-item" data-view="snoozed">◷<span>다시 알림 항목</span></button><button class="mx-nav-item" data-go="@sent">➤<span>보낸편지함</span></button><button class="mx-nav-item" data-view="drafts">▯<span>임시보관함</span></button><button class="mx-nav-item" id="mx-categories">▸<span>카테고리</span></button></nav><div class="mx-nav-heading">라벨 <button id="mx-add-list" title="새 리스트 만들기">+</button></div><nav id="mx-nav-lists" class="hidden"></nav><button class="mx-nav-item mx-more-dummy">⌄<span>더보기</span></button><p class="mx-sidebar-note">Esc: 닫기 · Ctrl+Shift+X: 전환</p></aside><main class="mx-main"><div class="mx-list-header"><div><h1 id="mx-list-title">받은편지함</h1><p id="mx-status">For You 피드에서 게시글을 불러오는 중</p></div></div><section id="mx-list-pane" class="mx-list-pane"></section></main><aside id="mx-detail-pane" class="mx-detail-pane hidden" aria-label="게시글 상세"></aside><aside id="mx-profile-pane" class="mx-profile-pane hidden" aria-label="프로필 정보"></aside></div>`;
    document.documentElement.appendChild(root);
    const appRail=document.createElement('aside');appRail.className='mx-app-rail';appRail.innerHTML='<button class="mx-rail-item selected"><span>✉</span><small>Mail</small></button><button class="mx-rail-item"><span>▢</span><small>Chat</small></button><button class="mx-rail-item"><span>▣</span><small>Meet</small></button>';
    const rightRail=document.createElement('aside');rightRail.className='mx-right-rail';rightRail.innerHTML='<button title="Calendar">▦</button><button title="Keep">💡</button><button title="Tasks">✓</button><button title="Contacts">♙</button><i></i><button title="추가">＋</button>';
    $('.mx-body',root).prepend(appRail);$('.mx-body',root).append(rightRail);
    const headerActions=document.createElement('div');headerActions.className='mx-header-actions';headerActions.innerHTML='<span class="mx-presence">●　활성⌄</span><button title="도움말">?</button><button title="설정">⚙</button><button title="앱">⠿</button><button id="mx-theme-toggle" type="button" title="다크 모드 켜기" aria-label="다크 모드 켜기">☾</button>';
    $('#mx-account',root).before(headerActions);
    const themeButton=$('#mx-theme-toggle',root);
    const syncThemeButton=()=>{const dark=root.classList.contains('mx-dark');themeButton.textContent=dark?'☀':'☾';themeButton.title=dark?'라이트 모드 켜기':'다크 모드 켜기';themeButton.setAttribute('aria-label',themeButton.title);};
    syncThemeButton();themeButton.addEventListener('click',()=>{const dark=root.classList.toggle('mx-dark');try{localStorage.setItem('mx_mail_theme',dark?'dark':'light');}catch(e){}syncThemeButton();});
    const brandIcon=extensionAsset('icons/icon128.png');if(brandIcon)$('.mx-brand-mark',root).innerHTML=`<img src="${brandIcon}" alt="Gmail">`;
    $('.mx-search button',root).innerHTML='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 6h16M7 12h10M10 18h4"/><path d="M8 4v4M16 10v4M11 16v4"/></svg>';
    const toolbar=document.createElement('div');toolbar.className='mx-list-toolbar';toolbar.innerHTML='<button title="선택">□⌄</button><button title="새로고침">↻</button><button title="더보기">⋮</button><span></span><small>1–50개 중 1–50</small><button title="이전">‹</button><button title="다음">›</button>';
    $('.mx-list-header',root).prepend(toolbar);$('.mx-list-header h1',root).textContent='받은편지함';
    toolbar.querySelectorAll('button')[1].addEventListener('click',refreshLatest);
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
    $('#mx-compose',root).addEventListener('click',openComposer); $('#mx-add-list',root).addEventListener('click',()=>location.assign(location.origin+'/i/lists/add')); $('#mx-categories',root).addEventListener('click',()=>{const panel=$('#mx-nav-lists',root);panel.classList.toggle('hidden');if(!panel.classList.contains('hidden'))renderNav();}); $('#mx-menu',root).addEventListener('click',()=>{const open=root.classList.toggle('mx-rail-open');$('#mx-menu',root).setAttribute('aria-expanded',String(open));}); $('#mx-refresh',root).addEventListener('click',refreshLatest);
    $('#mx-search-form',root).addEventListener('submit',e=>{e.preventDefault();const q=$('#mx-search-input',root).value.trim();if(q)location.href=`${location.origin}/search?q=${encodeURIComponent(q)}`;});
    $('#mx-account',root).addEventListener('click',showProfile); $('#mx-profile-nav',root)?.addEventListener('click',showProfile);
    root.addEventListener('click',e=>{const n=e.target.closest('[data-view],[data-go],[data-list-url]');if(!n)return;
      const key=navKeyOf(n); if(!key)return;
      const label=($('span',n)?.textContent||n.innerText||'').trim();
      let path=null;
      if(n.dataset.view==='drafts'){
        const bookmarkPath='/i/bookmarks',bookmarkKey='page:/i/bookmarks';
        currentView='bookmarks';listTitle.textContent=label;activeTimeline=bookmarkKey;followLive=false;visibleLimit=batchSize;syncNav();
        if(location.pathname.replace(/\/+$/,'')===bookmarkPath){refresh(false);return;}
        try{sessionStorage.setItem('mx_pending_nav',JSON.stringify({key:bookmarkKey,label,view:'bookmarks'}));}catch(e){}
        location.assign(location.origin+bookmarkPath);return;
      }
      if(n.dataset.view==='snoozed'){currentView='snoozed';listTitle.textContent='다시 알림 항목';loadCombinedTimeline();return;}
      if(n.dataset.go) path=n.dataset.go==='@likes'?`/${getCurrentUsername()}/likes`:n.dataset.go==='@sent'?`/${getCurrentUsername()}`:n.dataset.go;
      else if(n.dataset.listUrl) path=new URL(n.dataset.listUrl,location.origin).pathname;
      currentView=n.dataset.go==='@sent'?'sent':(n.dataset.view||key);
      listTitle.textContent=label;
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
  function setPageLocked(locked){document.body.classList.toggle('mx-mail-active',locked);document.documentElement.classList.toggle('mx-mail-active',locked);}
  function hideUI(){root.classList.add('mx-hidden');setPageLocked(false);document.documentElement.classList.remove('mx-mail-booting');}
  function revealRoot(){
    root.classList.remove('mx-hidden');setPageLocked(true);
    const ancestorSection=detailPane?.querySelector('.mx-ancestor-thread');
    if(activePost&&ancestorSection)renderAncestorItems(ancestorSection,activePost,replyLoading);
  }
  function showUI(){revealRoot();document.documentElement.classList.remove('mx-mail-booting');refresh(false);}
  function onKey(e){if(e.key==='Escape'){if($('#mx-composer',root))$('#mx-composer',root).remove();else if(!detailPane.classList.contains('hidden'))closeDetail();else if(!$('#mx-profile-pane',root).classList.contains('hidden'))$('#mx-profile-pane',root).classList.add('hidden');else hideUI();}if((e.ctrlKey||e.metaKey)&&e.shiftKey&&e.key.toLowerCase()==='x'){e.preventDefault();root.classList.contains('mx-hidden')?showUI():hideUI();}}
  function renderNav(){const nav=$('#mx-nav-lists',root);if(!nav)return;nav.innerHTML='';const lists=listsOnPage();if(!lists.length){const b=document.createElement('button');b.className='mx-nav-item mx-list-manager';b.dataset.go='/i/lists';b.innerHTML='☷<span>X 리스트 열기</span>';nav.appendChild(b);return;}lists.forEach(l=>{const b=document.createElement('button');b.className='mx-nav-item';b.dataset.listUrl=l.url;b.innerHTML=`☷<span></span>`;$('span',b).textContent=l.label;nav.appendChild(b);});}
  // ===== v0.9.2 타임라인 감지 / 이동 (location.href 리로드 대신 X 자체 링크·탭을 클릭하는 SPA 방식) =====
  function homeTabKey(tab){const t=txt(tab);if(/following|팔로잉|팔로우 중/i.test(t))return 'following';if(/for you|추천/i.test(t))return 'forYou';return null;}
  function homeTabs(){return $$('[role="tab"],[role="tablist"] button,[data-testid="primaryColumn"] [role="button"]').filter(t=>!t.closest('#'+ROOT_ID)&&homeTabKey(t));}
  function detectTimeline(){
    const p=location.pathname.replace(/\/+$/,'')||'/';
    if(p==='/home'||p==='/'){const sel=homeTabs().find(t=>t.getAttribute('aria-selected')==='true');if(sel)return homeTabKey(sel);if(/[?&]f=following\b/i.test(location.search))return 'following';return 'forYou';}
    const m=p.match(/^\/i\/lists\/(\d+)$/); if(m) return 'list:'+m[1];
    return 'page:'+p+(p==='/search'?location.search:'');
  }
  function pathOfKey(key){if(key.startsWith('list:'))return '/i/lists/'+key.slice(5);if(key.startsWith('page:'))return key.slice(5);return null;}
  function navKeyOf(n){
    const d=n.dataset||{};
    if(d.view) return d.view==='following'?'following':d.view==='drafts'?'page:/i/bookmarks':d.view==='snoozed'?'snoozed':'forYou';
    if(d.listUrl){const m=d.listUrl.match(/\/i\/lists\/(\d+)/);return m?'list:'+m[1]:null;}
    if(d.go) return 'page:'+(d.go==='@likes'?'/'+getCurrentUsername()+'/likes':d.go==='@sent'?'/'+getCurrentUsername():d.go);
    return null;
  }
  function syncNav(){
    let hit=null;
    $$('.mx-nav-item',root).forEach(n=>{const on=navKeyOf(n)===activeTimeline;n.classList.toggle('active',on);if(on)hit=n;});
    const label=hit&&$('span',hit)?.textContent; if(label) listTitle.textContent=label;
  }
  const topArticleId=()=>{const a=articles()[0];return a?postUrl(a):null;};
  async function spaNavigate(path){
    if(location.pathname+location.search===path) return true;
    const findA=()=>$$('a[href]').find(x=>x.getAttribute('href')===path&&!x.closest('#'+ROOT_ID));
    let a=findA();
    const sub=path.match(/^(\/[A-Za-z0-9_]+)\/(likes|media|with_replies|highlights)$/);
    if(!a&&sub){ // 프로필 페이지를 거쳐 탭 링크를 클릭
      const me=$('a[data-testid="AppTabBar_Profile_Link"]')||$$('a[href]').find(x=>x.getAttribute('href')===sub[1]&&!x.closest('#'+ROOT_ID));
      if(me){ me.click(); a=await waitFor(findA,5000); }
    }
    if(!a) return false;
    a.click();
    return !!(await waitFor(()=>location.pathname+location.search===path,3000));
  }
  async function goHomeTab(key){
    const p=location.pathname.replace(/\/+$/,'')||'/';
    if(p!=='/home'&&p!=='/'){ if(!(await spaNavigate('/home'))) return false; }
    const tab=await waitFor(()=>homeTabs().find(t=>homeTabKey(t)===key),6000);
    if(!tab){
      if(key==='forYou')return detectTimeline()==='forYou';
      const path='/home?f=following';
      try{sessionStorage.setItem('mx_pending_nav',JSON.stringify({key,label:'별표편지함'}));}catch(e){}
      location.assign(path);return false;
    }
    if(tab.getAttribute('aria-selected')!=='true'){
      const top=topArticleId();
      tab.click();
      if(!(await waitFor(()=>detectTimeline()===key,4000))) return false;
      await waitFor(()=>{const t=topArticleId();return t&&t!==top;},5000); // 새 탭의 게시물이 실제로 나타날 때까지 대기 (로딩 중 빈 상태는 변화로 보지 않음)
      await sleep(300);
    }
    return detectTimeline()===key;
  }
  async function gotoKey(key){
    if(key==='forYou'||key==='following') return goHomeTab(key);
    const path=pathOfKey(key); if(!path) return false;
    if(!(await spaNavigate(path))) return false;
    await sleep(400);
    return !!(await waitFor(()=>detectTimeline()===key&&articles().length,6000));
  }
  async function switchTimeline(key,label,path){
    const token=++navToken; followLive=false; activeTimeline=key; closeDetail(); visibleLimit=batchSize; initialFillComplete=false;
    navBusy=true; syncNav(); renderActive();
    let ok=false;
    try{ ok=await gotoKey(key); } finally { if(token===navToken) navBusy=false; }
    if(token!==navToken) return;
    if(!ok){
      if(path&&key!=='forYou'&&key!=='following'){ // SPA 이동 실패 시에만 페이지 이동. 이동 후 Store는 새로 시작됨
        try{sessionStorage.setItem('mx_pending_nav',JSON.stringify({key,label}));}catch(e){}
        location.href=location.origin+path; return;
      }
      noticeText='X 화면에서 해당 탭을 찾지 못했습니다. 저장된 게시물을 표시합니다.'; noticeUntil=Date.now()+5000;
    }
    dbg('switchTimeline',{key,path,ok,live:detectTimeline(),dom:articles().length});
    await sleep(500);
    refresh(false);
    [1500,4000].forEach(ms=>setTimeout(()=>{if(token===navToken&&!navBusy)refresh(false);},ms));
  }
  async function loadCombinedTimeline(){
    const token=++navToken;activeTimeline='snoozed';followLive=false;navBusy=true;closeDetail();
    try{await gotoKey('page:/i/bookmarks');if(token!==navToken)return;navBusy=false;pushCurrentTimeline();navBusy=true;await gotoKey(`page:/${getCurrentUsername()}/likes`);if(token!==navToken)return;navBusy=false;pushCurrentTimeline();}
    finally{if(token===navToken){navBusy=false;activeTimeline='snoozed';renderNav();syncNav();renderActive();}}
  }
  function restoreNav(){
    let pending=null;
    try{pending=JSON.parse(sessionStorage.getItem('mx_pending_nav')||'null');sessionStorage.removeItem('mx_pending_nav');}catch(e){}
    if(pending&&pending.key){activeTimeline=pending.key;followLive=false;currentView=pending.view||currentView;}
    else activeTimeline=detectTimeline()||'forYou';
  }
  function storeSnapshotAdd(noOverlap){
    if(conversationMode)return 0;
    const key=detectTimeline(); liveTimeline=key;
    if(!key||navBusy) return 0;       // 이동 중이거나 타임라인이 아닌 화면이면 저장하지 않음 (섞임 방지)
    loadTimelineCache(key);
    const store=storeFor(key);
    const posts=articles().map(readPost).filter(p=>/\/status\/\d+/.test(p.id||''));
    const added=mergeIntoStore(store,posts,noOverlap||mergeMode);
    store.forEach(p=>postStore.set(p.id,p));
    if(added) saveTimelineCache(key);
    return added;
  }
  function pushCurrentTimeline(noOverlap){ return storeSnapshotAdd(noOverlap); }
  const dbg=(...a)=>{try{console.debug('[X Mail]',...a);}catch(e){}};
  function diag(){return `[진단] 화면=${liveTimeline||'감지안됨'} · 선택=${activeTimeline} · DOM ${articles().length}개 · 저장 ${storeFor(activeTimeline).size}개`;}
  function renderActive(){
    loadTimelineCache(activeTimeline);
    let posts=[...storeFor(activeTimeline).values()].filter(p=>!p.stale);
    if(activeTimeline==='snoozed')posts=combinedSavedPosts().filter(p=>!p.stale);
    if(activeTimeline==='drafts'){renderDrafts();return;}
    if(currentView==='sent'){const me=getCurrentUsername().toLowerCase();posts=posts.filter(p=>p.handle.replace(/^@/,'').toLowerCase()===me);}
    renderPosts(posts.slice(0,visibleLimit));
    if(navBusy) statusLine.textContent='불러오는 중…';
    else if(Date.now()<noticeUntil) statusLine.textContent=noticeText;
    statusLine.textContent+='  '+diag();
  }
  function combinedSavedPosts(){
    const merged=new Map();
    for(const store of [timelineStore.forYou,timelineStore.following,...Object.values(timelineStore.lists)])for(const post of store.values())if(post.bookmarked||post.liked)merged.set(post.id,post);
    return [...merged.values()].sort((a,b)=>new Date(b.time||0)-new Date(a.time||0));
  }
  function refresh(updateNav=true){
    if(updateNav)renderNav();
    pushCurrentTimeline();
    if(followLive&&liveTimeline&&liveTimeline!==activeTimeline) activeTimeline=liveTimeline;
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
    if(!initialFillComplete||!listPane||root.classList.contains('mx-hidden')||['drafts','snoozed'].includes(activeTimeline))return;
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
  function advanceXTimeline(){
    const rows=articles(),last=rows.at(-1),sc=findScrollable();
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
    if(refreshing||navBusy) return;
    const key=activeTimeline;
    if(key==='drafts'){statusLine.textContent='임시보관함은 최신 게시물을 새로고침하지 않습니다.';return;}
    const label=key==='forYou'?'받은편지함':key==='following'?'별표편지함':listTitle.textContent||'게시물';
    const target=key==='forYou'?'/home':key==='following'?'/home?f=following':pathOfKey(key);
    // X 재진입 시 로컬 캐시가 어제의 피드를 다시 그리지 않도록 현재 피드 캐시를 비우고 실제 타임라인을 다시 요청합니다.
    try{
      sessionStorage.setItem('mx_pending_nav',JSON.stringify({key,label,view:currentView,refreshedAt:Date.now()}));
      if(isPersisted(key))localStorage.removeItem(CACHE_PREFIX+key);
    }catch(e){}
    const here=location.pathname+location.search;
    if(target&&target!==here)location.assign(target);
    else location.reload();
  }
  let loadingMore=false, loadMoreRetryAfter=0, loadMoreMessage='',loadMoreAutoRetries=0,loadMoreRetryTimer=0;
  const freshCount=store=>[...store.values()].filter(p=>!p.stale).length;
  async function loadMore(){
    if(loadingMore||fillingScreen||Date.now()<loadMoreRetryAfter||root.classList.contains('mx-hidden')||['drafts','snoozed'].includes(activeTimeline))return;
    loadingMore=true;
    loadMoreMessage='다음 게시물을 불러오는 중입니다…';renderActive();
    try{
      const store=storeFor(activeTimeline),before=freshCount(store);
      if(before>currentPosts.length){visibleLimit=Math.min(before,Math.max(visibleLimit,currentPosts.length+batchSize));loadMoreMessage='';refresh(false);return;}
      // The Gmail overlay locks X's document scroll. Unlock briefly and scroll
      // the last source tweet into view so X's virtualized feed can fetch more.
      advanceXTimeline();
      // Give X's virtualized timeline time to fetch, then merge the newly
      // rendered DOM rows and reveal the next batch in the Gmail list.
      let loaded=false;
      for(let retry=0;retry<7&&!loaded;retry++){
        advanceXTimeline();
        loaded=!!(await waitFor(()=>{pushCurrentTimeline();return freshCount(store)>before;},850,120));
      }
      if(loaded){visibleLimit=Math.max(visibleLimit,before+batchSize);loadMoreMessage='';loadMoreAutoRetries=0;clearTimeout(loadMoreRetryTimer);refresh(false);}
      else{
        loadMoreAutoRetries++;
        loadMoreMessage='다음 게시물을 불러오는 중입니다…';
        loadMoreRetryAfter=Date.now()+2500;
        // The end sentinel may remain visible after a failed X request, so an
        // IntersectionObserver will not necessarily fire again. Retry without
        // requiring the user to scroll away and back to the bottom.
        if(loadMoreAutoRetries<=6){clearTimeout(loadMoreRetryTimer);loadMoreRetryTimer=setTimeout(()=>{if(!root.classList.contains('mx-hidden')&&!['drafts','snoozed'].includes(activeTimeline)&&listPane&&listPane.scrollHeight-listPane.scrollTop-listPane.clientHeight<900){loadMoreRetryAfter=0;loadMore();}},2700);}
        else loadMoreMessage='다음 게시물을 불러오는 중입니다…';
      }
    }finally{if(!root.classList.contains('mx-hidden'))setPageLocked(true);loadingMore=false;renderActive();}
  }
  function renderPosts(posts){
    const scrollTop=listPane.scrollTop; currentPosts=posts; findScrollable(); feedEndObserver?.disconnect();
    if(!posts.length){listPane.replaceChildren();const e=document.createElement('div');e.className='mx-empty';e.textContent='게시글을 찾지 못했습니다. 받은 편지함을 열고 새로고침해 보세요.';listPane.appendChild(e);statusLine.textContent='표시할 게시글 없음';return;}
    $('.mx-empty',listPane)?.remove();
    let h=$('.mx-row-header',listPane);if(!h){h=document.createElement('div');h.className='mx-row mx-row-header';h.innerHTML='<div></div><div>보낸 사람</div><div>제목 / 내용</div><div>날짜</div>';listPane.prepend(h);}
    const existing=new Map($$('.mx-row[data-post-id]',listPane).map(row=>[row.dataset.postId,row])),wanted=new Set(posts.map(p=>p.id));
    for(const [id,row] of existing)if(!wanted.has(id))row.remove();
    const placeBefore=()=>$('.mx-loading-row,.mx-feed-end-sentinel',listPane)||null;
    posts.forEach(p=>{
      let row=existing.get(p.id),isNew=!row;if(!row){row=document.createElement('div');row.dataset.postId=p.id;row.tabIndex=0;row.setAttribute('role','button');row.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();detailHistory.length=0;openPostRow(row);}});}
      row.className=`mx-row${p.privateAccount?' mx-protected':''}`;row.__gxPost=p;
      const select=$('.mx-select-col',row)||document.createElement('div');select.className='mx-select-col';select.replaceChildren();
      const networkReply=apiPostById.get(statusIdOf(p));
      const isReplyRow=!!(p.isReply||p.replyToId||networkReply?.replyToId||p.replyToHandle);
      if(isReplyRow){const arrow=document.createElement('img');arrow.className='mx-row-reply-arrow';arrow.src=extensionAsset('icons/reply-arrow.png');arrow.alt='답글';arrow.title='답글 게시물';select.appendChild(arrow);}
      else{
        const bookmark=document.createElement('button');bookmark.type='button';bookmark.className=`mx-row-action mx-bookmark${p.bookmarked?' is-active':''}`;bookmark.title=p.bookmarked?'북마크 취소':'북마크';bookmark.setAttribute('aria-label',bookmark.title);bookmark.textContent=p.bookmarked?'☑':'□';bookmark.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();const desired=!bookmark.classList.contains('is-active');setIconVisual(bookmark,'bookmark',desired);toggleAction(p,'bookmark',desired);});select.appendChild(bookmark);
        const like=document.createElement('button');like.type='button';like.className=`mx-row-action mx-like${p.liked?' is-active':''}`;like.title=p.liked?'마음에 들어요 취소':'마음에 들어요';like.setAttribute('aria-label',like.title);like.textContent=p.liked?'★':'☆';like.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();const desired=!like.classList.contains('is-active');setIconVisual(like,'like',desired);toggleAction(p,'like',desired);});select.appendChild(like);
      }
      const sender=$('.mx-sender-col',row)||document.createElement('div');sender.className='mx-sender-col';let avatar=$('.mx-row-avatar',sender);if(p.avatar){if(!avatar){avatar=document.createElement('img');avatar.className='mx-row-avatar';avatar.alt='';sender.prepend(avatar);}if(avatar.src!==p.avatar)avatar.src=p.avatar;}else avatar?.remove();let nm=$('.mx-sender-name',sender);if(!nm){nm=document.createElement('span');nm.className='mx-sender-name';sender.appendChild(nm);}nm.textContent=`${p.author} (${p.handle})`.replace(/\(\)/g,'').trim();
      const msg=$('.mx-message-col',row)||document.createElement('div');msg.className='mx-message-col';fillMessageCell(msg,p);
      const date=$('.mx-date-col',row)||document.createElement('div');date.className='mx-date-col';date.textContent=p.formattedTime||'';
      if(isNew){row.append(select,sender,msg,date);listPane.insertBefore(row,placeBefore());}
    });
    let loading=$('.mx-loading-row',listPane);if(loadingMore||loadMoreMessage){if(!loading){loading=document.createElement('div');loading.className='mx-row mx-loading-row';loading.setAttribute('role','status');loading.innerHTML=`<div class="mx-loading-slot"><span class="mx-loading-spinner" aria-hidden="true"></span></div><div class="mx-sender-col">Gmail X</div><div class="mx-message-col"><span class="mx-loading-text"></span></div><div class="mx-date-col"></div>`;}const waiting=loadingMore||/불러오는 중입니다/.test(loadMoreMessage);loading.classList.toggle('is-loading',waiting);$('.mx-loading-text',loading).textContent=loadMoreMessage||'다음 게시물을 불러오는 중입니다…';listPane.appendChild(loading);}else loading?.remove();
    let sentinel=$('.mx-feed-end-sentinel',listPane);if(!sentinel){sentinel=document.createElement('div');sentinel.className='mx-feed-end-sentinel';sentinel.setAttribute('aria-hidden','true');}listPane.appendChild(sentinel);feedEndObserver?.observe(sentinel);
    listPane.scrollTop=scrollTop;statusLine.textContent=`${posts.length}개 게시글 · 목록을 내리면 다음 게시물을 불러옵니다`;
  }
  function openPostRow(row){const p=row.__gxPost;if(!p)return;try{detailHistory.length=0;showDetail(p);if(detailPane.classList.contains('hidden'))throw new Error('detail pane did not open');}catch(error){console.error('[X Mail] 게시물 상세 열기 실패',error);statusLine.textContent='게시물 상세를 표시하지 못했습니다.';}}
  function openAuthorTimeline(post){
    const username=String(post?.handle||'').replace(/^@/,'').match(/^[A-Za-z0-9_]+$/)?.[0];if(!username)return;
    const path='/'+username,label=`${post.author||username} (@${username})`;
    // The detail view may have temporarily navigated X to /status/:id for
    // replies. Clear that return hook so opening an author profile stays on
    // the requested profile timeline instead of bouncing back to the feed.
    conversationMode=false;conversationOriginalPath='';conversationRouteDepth=0;detailHistory.length=0;replyRequestToken++;
    listTitle.textContent=label;
    switchTimeline('page:'+path,label,path);
  }
  function draftStorage(){return {get:()=>new Promise(resolve=>{try{if(!chrome?.runtime?.id||!chrome.storage?.local){resolve([]);return;}chrome.storage.local.get({mxDrafts:[]},v=>resolve(v?.mxDrafts||[]));}catch(_error){resolve([]);}}),set:v=>new Promise(resolve=>{try{if(!chrome?.runtime?.id||!chrome.storage?.local){resolve();return;}chrome.storage.local.set({mxDrafts:v},resolve);}catch(_error){resolve();}})};}
  function openComposer(draft={subject:'',body:''}){
    $('#mx-composer',root)?.remove();const box=document.createElement('section');box.id='mx-composer';box.className='mx-composer-window';box.innerHTML='<header><strong>새 메일</strong><span class="mx-compose-count">0 / 280</span><button type="button" data-minimize title="임시보관함에 저장">_</button><button type="button" data-close title="닫기">×</button></header><input data-subject placeholder="제목"><textarea data-body placeholder="메시지 입력"></textarea><footer><button type="button" data-send>보내기</button></footer>';root.appendChild(box);
    const subj=$('[data-subject]',box), body=$('[data-body]',box), send=$('[data-send]',box);subj.value=draft.subject||'';body.value=draft.body||'';
    const payload=()=>[subj.value.trim(),body.value.trim()].filter(Boolean).join('\n'), update=()=>{const count=Array.from(payload()).length;$('.mx-compose-count',box).textContent=`${count} / 280`;$('.mx-compose-count',box).classList.toggle('over',count>280);send.disabled=!count||count>280;};subj.addEventListener('input',update);body.addEventListener('input',update);update();$('[data-close]',box).onclick=()=>box.remove();
    $('[data-minimize]',box).onclick=async()=>{const ds=await draftStorage().get();ds.unshift({id:crypto.randomUUID(),subject:subj.value,body:body.value,savedAt:Date.now()});await draftStorage().set(ds);box.remove();statusLine.textContent='임시보관함에 저장했습니다.';};send.onclick=()=>publish(payload(),box);
  }
  async function publish(text,box){const open=$('[data-testid="SideNav_NewTweet_Button"]')||$('a[href="/compose/post"]');if(!open){statusLine.textContent='X 게시물 작성 화면을 찾지 못했습니다.';return;}root.classList.add('mx-hidden');setPageLocked(false);open.click();const editor=await waitFor(()=> $('[data-testid="tweetTextarea_0"]'),5000);if(!editor){revealRoot();statusLine.textContent='X 게시물 작성창이 열리지 않았습니다.';return;}const dialog=editor.closest('[role="dialog"]');editor.focus();document.execCommand('insertText',false,text);const submit=await waitFor(()=>{const b=$('[data-testid="tweetButton"]');return b&&!b.disabled?b:null;},2500);if(!submit){revealRoot();statusLine.textContent='X 게시물 전송 버튼을 찾지 못했습니다.';return;}submit.click();box.remove();revealRoot();statusLine.textContent='게시물을 전송했습니다.';setTimeout(refresh,false);}
  async function renderDrafts(){currentView='drafts';listTitle.textContent='임시보관함';const drafts=await draftStorage().get();listPane.innerHTML='';if(!drafts.length){listPane.innerHTML='<div class="mx-empty">임시보관함이 비어 있습니다.</div>';return;}drafts.forEach(d=>{const row=document.createElement('div');row.className='mx-row';row.innerHTML='<div><button class="mx-row-action" data-delete>×</button></div><div class="mx-sender-col">임시보관</div><div class="mx-message-col"><strong class="mx-subject"></strong><span class="mx-snippet"></span></div><div class="mx-date-col"></div>';$('.mx-subject',row).textContent=d.subject||'(제목 없음)';$('.mx-snippet',row).textContent=d.body||'';$('.mx-date-col',row).textContent=new Date(d.savedAt).toLocaleDateString();row.addEventListener('click',async e=>{if(e.target.closest('[data-delete]')){e.stopPropagation();await draftStorage().set(drafts.filter(x=>x.id!==d.id));renderDrafts();return;}await draftStorage().set(drafts.filter(x=>x.id!==d.id));openComposer(d);});listPane.appendChild(row);});}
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
  function closeDetail(){if(detailHistory.length){showDetail(detailHistory.pop());return;}detailPane.classList.add('hidden');detailPane.innerHTML='';activePost=null;$('.mx-main',root)?.classList.remove('mx-reading');setGmailBrowserTitle();if(conversationMode){const back=conversationRouteDepth;const original=conversationOriginalPath;conversationMode=false;conversationOriginalPath='';conversationRouteDepth=0;if(back>0){history.go(-back);waitFor(()=>location.pathname+location.search===original,8000,100).then(()=>refresh(false));}}}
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
    const postText=normalizePostText(p.text);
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
    if(!root)return;const info=accountInfo(),img=$('#mx-account-avatar',root),fallback=$('#mx-account-fallback',root);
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
    const switchButton=document.createElement('button');switchButton.className='mx-account-action';switchButton.textContent='계정 전환 또는 계정 추가';switchButton.onclick=()=>{pane.classList.add('hidden');hideUI();info.switcher?.click();};pane.appendChild(switchButton);
    const settings=document.createElement('a');settings.className='mx-account-action';settings.href=location.origin+'/settings/account';settings.textContent='X 계정 설정';settings.onclick=()=>pane.classList.add('hidden');pane.appendChild(settings);
    const foot=document.createElement('div');foot.className='mx-account-foot';foot.textContent='로그인 계정 정보는 X에서 가져옵니다.';pane.appendChild(foot);
  }
  let lastRefreshRoute=location.pathname+location.search;
  function queueRefresh(){if(conversationMode||renderQueued||root.classList.contains('mx-hidden'))return;renderQueued=true;setTimeout(()=>{renderQueued=false;const route=location.pathname+location.search,routeChanged=route!==lastRefreshRoute;lastRefreshRoute=route;refresh(routeChanged);},120);}
  async function fillScreen(){
    if(fillingScreen)return;fillingScreen=true;
    try{
      if(root.classList.contains('mx-hidden')||activeTimeline==='drafts')return;
      const store=storeFor(activeTimeline),needed=Math.max(batchSize,Math.ceil(listPane.clientHeight/52)+2);
      pushCurrentTimeline();
      let previous=freshCount(store),idle=0;
      if(previous){visibleLimit=Math.max(visibleLimit,Math.min(previous,batchSize));refresh(false);}
      // Render the posts already present immediately, then make short background
      // fetch passes for the rest of the first batch. The old nested retry loop
      // could wait over a minute before reaching 35 items.
      for(let i=0;i<12&&previous<needed&&idle<4;i++){
        if(!advanceXTimeline())break;
        await waitFor(()=>{pushCurrentTimeline();return freshCount(store)>previous;},900,120);
        const now=freshCount(store);
        if(now>previous){previous=now;idle=0;visibleLimit=Math.max(visibleLimit,Math.min(now,batchSize));refresh(false);}
        else{idle++;await sleep(180);}
      }
    }finally{initialFillComplete=true;if(!root.classList.contains('mx-hidden'))setPageLocked(true);fillingScreen=false;}
  }
  async function handleFeedBottom(){
    if(bottomFeedWorkBusy||root.classList.contains('mx-hidden')||['drafts','snoozed'].includes(activeTimeline)||navBusy)return;
    bottomFeedWorkBusy=true;
    try{await loadMore();}finally{bottomFeedWorkBusy=false;}
  }
  function init(){ensureGmailTabIcon();createUI();setGmailBrowserTitle();try{localStorage.removeItem(OLD_CACHE_KEY);}catch(e){}restoreNav();renderNav();refresh(false);observer=new MutationObserver(records=>{const relevant=records.some(r=>{const t=r.target instanceof Element?r.target:r.target.parentElement;if(!t||t.closest('#'+ROOT_ID))return false;if(t.closest('article'))return true;return [...r.addedNodes].some(node=>node.nodeType===1&&(node.matches?.('article,[data-testid="cellInnerDiv"]')||node.querySelector?.('article,[data-testid="cellInnerDiv"]')));});if(relevant)queueRefresh();});observer.observe(document.body,{childList:true,subtree:true,characterData:true});if(location.pathname==='/') { /* X home usually opens For You; preserve its own selected tab */ } root.classList.remove('mx-hidden');setPageLocked(true);document.documentElement.classList.remove('mx-mail-booting');clearTimeout(bootFailsafe);setTimeout(()=>activeTimeline==='snoozed'?loadCombinedTimeline():fillScreen(),50);setTimeout(()=>{if(!root.classList.contains('mx-hidden')&&activeTimeline!=='drafts'&&activeTimeline!=='snoozed')refresh(false);},1400);}
  window.addEventListener('message',receiveReplyNetworkData);
  if(document.body)init();else addEventListener('DOMContentLoaded',init,{once:true});
})();
