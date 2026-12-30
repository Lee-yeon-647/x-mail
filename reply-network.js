(() => {
  'use strict';
  const HOOK_KEY='__gmailXReplyNetworkHook_v1__';
  const MESSAGE_TYPE='gmail-x-reply-data-v1';
  if(window[HOOK_KEY])return;
  window[HOOK_KEY]=true;

  const sentById=new Map();
  const MAX_SEEN=6000;
  // Keys under which X nests a post that is only *embedded* in another post
  // (quote card, repost source). Such posts are not conversation members.
  const EMBEDDED_KEYS=new Set(['quoted_status_result','retweeted_status_result','quoted_status','retweeted_status','quoted_tweet_results','quoted_post_results']);
  // Diagnostics: counters and field-presence only. No post text, no tokens.
  const diag=window.__gmailXReplyDiag={responses:0,detailResponses:0,posts:0,withParent:0,embedded:0,withoutAuthor:0,withoutHandle:0,emptyResponses:0,lastOp:'',lastTopKeys:[]};

  const send=(records,meta)=>{
    if(records.length||meta.op==='TweetDetail')window.postMessage({source:MESSAGE_TYPE,records,op:meta.op||'',focalId:meta.focalId||''},location.origin);
  };
  const idOf=value=>String(value??'');
  const isId=value=>/^\d{1,30}$/.test(String(value||''));
  const flagOf=value=>typeof value==='boolean'?value:null;

  // X has moved user fields between result.legacy.* (old) and result.core.* /
  // result.avatar.* / result.privacy.* (new), and sometimes wraps the user in
  // one or two extra `result` levels. Read every known location.
  function userOf(post){
    const holder=post.core?.user_results||post.core?.user_result||post.user_results||post.author_results;
    let user=holder?.result||holder;
    for(let depth=0;depth<3&&user&&user.result&&!user.rest_id&&!user.legacy&&!user.core;depth++)user=user.result;
    if(user&&user.user&&!user.legacy&&!user.core)user=user.user;
    if(!user||typeof user!=='object')return {name:'',screenName:'',avatar:'',protectedAccount:false};
    const legacy=user.legacy||{},core=user.core||{};
    return {
      name:String(core.name||legacy.name||user.name||''),
      screenName:String(core.screen_name||legacy.screen_name||user.screen_name||'').replace(/^@/,''),
      avatar:String(user.avatar?.image_url||legacy.profile_image_url_https||core.profile_image_url_https||user.profile_image_url_https||''),
      protectedAccount:user.privacy?.protected===true||legacy.protected===true||core.protected===true||user.protected===true
    };
  }
  // API text arrives with &amp; &lt; &gt; encoded and with t.co links. Both are
  // handled in one pass so nothing is decoded twice. A media link is dropped only
  // when every attachment behind it was extracted; otherwise it stays.
  const ENTITIES={amp:'&',lt:'<',gt:'>'};
  function cleanText(raw,urls,mediaItems,extracted){
    const replacements=new Map();
    for(const item of mediaItems){
      if(!item?.url)continue;
      const complete=extracted.has(item.media_url_https)&&replacements.get(item.url)!==null;
      replacements.set(item.url,complete?'':null);
    }
    for(const item of urls)if(item?.url&&item.expanded_url)replacements.set(item.url,String(item.expanded_url));
    let removed=false;
    const text=raw.replace(/&(amp|lt|gt);|([ \t]*)(https?:\/\/t\.co\/[A-Za-z0-9]+)/g,(match,entity,space,url)=>{
      if(entity)return ENTITIES[entity];
      const replacement=replacements.get(url);
      if(replacement===''){removed=true;return '';}
      return replacement?space+replacement:match;
    });
    return removed?text.trim():text;
  }
  // 보는 사람 기준의 팔로우 관계. 값이 없으면 null(모름)로 둔다.
  function followRecord(value){
    const legacy=value.legacy||{},perspective=value.relationship_perspectives||{};
    const handle=value.core?.screen_name||legacy.screen_name;
    if(typeof handle!=='string'||!handle)return null;
    const following=flagOf(perspective.following??legacy.following),followedBy=flagOf(perspective.followed_by??legacy.followed_by);
    return following===null&&followedBy===null?null:{handle,following,followedBy};
  }
  // 리스트(라벨) 정보. 소유자를 모르면 빈 값으로 둔다.
  function listRecord(value){
    const id=idOf(value.id_str);
    if(!isId(id)||typeof value.name!=='string'||!/^(?:public|private)$/i.test(value.mode)||(typeof value.member_count!=='number'&&typeof value.subscriber_count!=='number'))return null;
    return {id,name:value.name,owner:userOf(value).screenName,mode:value.mode,pinned:flagOf(value.pinning)};
  }
  function tweetRecord(value,embedded,meta){
    if(!value||typeof value!=='object'||Array.isArray(value))return null;
    // Wrappers (TweetWithVisibilityResults, TimelineTweet, tweet_results) are
    // walked into; only the object that owns `legacy` is a post. Requiring an
    // ID and a text field keeps user/media objects from being read as posts.
    const legacy=value.legacy;
    if(!legacy||typeof legacy!=='object')return null;
    const id=idOf(value.rest_id||legacy.id_str);
    const note=value.note_tweet?.note_tweet_results?.result;
    const longText=note?.text;
    const baseText=typeof legacy.full_text==='string'?legacy.full_text:(typeof legacy.text==='string'?legacy.text:null);
    if(!isId(id)||(baseText===null&&typeof longText!=='string'))return null;
    const rawText=typeof longText==='string'&&longText.length>(baseText||'').length?longText:(baseText||'');
    const user=userOf(value);
    const replyId=idOf(legacy.in_reply_to_status_id_str||value.in_reply_to_status_id_str);
    const conversationId=idOf(legacy.conversation_id_str||value.conversation_id_str||value.conversation_id||'');
    const quotedId=idOf(legacy.quoted_status_id_str||value.quoted_status_result?.result?.rest_id||value.quoted_status_result?.result?.tweet?.rest_id||'');
    const noteEntities=note?.entity_set||{};
    const mediaSource=legacy.extended_entities?.media||legacy.entities?.media||noteEntities.media||[];
    const media=[],extracted=new Set();
    for(const item of mediaSource){
      const before=media.length;
      if(item.type==='photo'&&item.media_url_https)media.push({type:'image',src:item.media_url_https,alt:item.ext_alt_text||''});
      else if(item.type==='video'||item.type==='animated_gif'){
        const variants=item.video_info?.variants||[];
        const video=variants.filter(v=>v.content_type==='video/mp4'&&v.url).sort((a,b)=>(b.bitrate||0)-(a.bitrate||0))[0];
        if(video)media.push({type:'video',src:video.url,poster:item.media_url_https||''});
      }
      if(media.length>before&&item.media_url_https)extracted.add(item.media_url_https);
    }
    const permalink=legacy.quoted_status_permalink;
    const text=cleanText(rawText,
      [{url:permalink?.url,expanded_url:permalink?.expanded},...(legacy.entities?.urls||[]),...(noteEntities.urls||[])],
      [...mediaSource,...(legacy.entities?.media||[]),...(noteEntities.media||[])],
      extracted);
    return {
      id,
      replyToId:isId(replyId)?replyId:'',
      conversationId:isId(conversationId)?conversationId:'',
      replyToHandle:idOf(legacy.in_reply_to_screen_name),
      quotedId:isId(quotedId)?quotedId:'',
      text,
      // Source length: cleaning shortens text, so completeness is compared on this.
      textLength:rawText.length,
      author:user.name||'알 수 없는 사용자',
      handle:user.screenName?`@${user.screenName}`:'',
      avatar:user.avatar,
      time:legacy.created_at||'',
      protectedAccount:user.protectedAccount,
      // Viewer's own reaction state; null when this payload does not carry it.
      liked:flagOf(legacy.favorited),
      bookmarked:flagOf(legacy.bookmarked),
      reposted:flagOf(legacy.retweeted),
      // embedded: seen only inside a quote/repost card so far.
      // viaDetail: delivered as a standalone item of a TweetDetail response.
      embedded:!!embedded,
      viaDetail:!embedded&&meta.op==='TweetDetail',
      media
    };
  }
  function mergeRecord(old,record){
    if(!old)return record;
    // On equal source text, keep the version that resolved the media link.
    const newerText=record.textLength>old.textLength||(record.textLength===old.textLength&&(record.media.length>0||!old.media.length));
    return {
      ...old,...record,
      author:record.author&&record.author!=='알 수 없는 사용자'?record.author:old.author,
      handle:record.handle||old.handle,avatar:record.avatar||old.avatar,
      replyToId:record.replyToId||old.replyToId,
      replyToHandle:record.replyToHandle||old.replyToHandle,
      conversationId:record.conversationId||old.conversationId,
      quotedId:record.quotedId||old.quotedId,
      time:record.time||old.time,
      // ??, not ||: false is a real value and must replace true.
      liked:record.liked??old.liked,
      bookmarked:record.bookmarked??old.bookmarked,
      reposted:record.reposted??old.reposted,
      text:newerText?record.text:old.text,
      textLength:Math.max(record.textLength,old.textLength),
      media:record.media.length?record.media:old.media,
      protectedAccount:!!old.protectedAccount||!!record.protectedAccount,
      // A standalone sighting overrides an embedded one, never the reverse.
      embedded:!!old.embedded&&!!record.embedded,
      viaDetail:!!old.viaDetail||!!record.viaDetail
    };
  }
  // ===== X 임시저장 트윗 =====
  // 응답 구조는 공식 문서가 없어 알려진 위치를 넓게 살핀다. 목록을 찾지 못하면 '0건'이 아니라 실패로 알린다.
  const DRAFT_MESSAGE_TYPE='gmail-x-drafts-v1';
  const isDraftMutation=op=>/^(?:create|delete|edit|update|add|remove)/i.test(op);
  const isDraftQuery=op=>/draft/i.test(op)&&!isDraftMutation(op);
  const postDrafts=(meta,payload)=>window.postMessage({source:DRAFT_MESSAGE_TYPE,op:meta.op||'',...payload},location.origin);
  function findValue(data,matches){
    const queue=[data],visited=new Set();
    while(queue.length){
      const value=queue.shift();
      if(!value||typeof value!=='object'||visited.has(value))continue;
      visited.add(value);
      for(const [key,child] of Object.entries(value)){
        if(child&&typeof child==='object'&&matches(key,child))return child;
        queue.push(child);
      }
    }
    return null;
  }
  function draftList(data){
    const container=findValue(data,key=>/draft/i.test(key));
    if(Array.isArray(container))return container;
    if(container){
      const list=container.response_data||container.drafts||container.items||Object.values(container).find(Array.isArray);
      if(Array.isArray(list))return list;
      // 빈 목록은 배열 없이 올 수 있다.
      return Object.keys(container).every(key=>key==='__typename'||/cursor|slice_info|page_info/i.test(key))?[]:null;
    }
    return findValue(data,(key,child)=>key==='response_data'&&Array.isArray(child));
  }
  function draftMediaUrls(item){
    const urls=new Map(),stack=[item];
    while(stack.length){
      const value=stack.pop();
      if(typeof value==='string'){
        if(value.startsWith('https://pbs.twimg.com/media/'))urls.set(value.split('?')[0],value);
      }else if(value&&typeof value==='object'){
        for(const [key,child] of Object.entries(value).reverse())if(!/thread|quoted|reply|user/i.test(key))stack.push(child);
      }
    }
    return [...urls.values()];
  }
  function draftRecord(entry){
    const item=entry?.draft_tweet||entry?.draft||entry;
    if(!item||typeof item!=='object')return null;
    const request=item.tweet_create_request||item.post_tweet_request||item.tweet||item;
    const id=String(item.rest_id||item.id_str||item.draft_tweet_id||item.draft_id||item.id||'');
    const text=[request.status,request.tweet_text,request.text,request.full_text].find(value=>typeof value==='string');
    const mediaUrls=draftMediaUrls(item);
    const mediaCount=Math.max(mediaUrls.length,...[request.media_ids,request.media?.media_entities,request.media_entities,item.media_entities].map(list=>Array.isArray(list)?list.length:0));
    if(!id||(text===undefined&&!mediaCount))return null;
    return {
      id,text:text||'',mediaUrls,mediaCount,
      reply:!!(request.reply||request.in_reply_to_status_id||request.in_reply_to_tweet_id),
      quote:!!(request.attachment_url||request.quote_tweet_id),
      thread:!!(request.thread_tweets?.length||item.thread_tweets?.length)
    };
  }
  function collectDrafts(data,meta){
    const list=draftList(data);
    if(!list){postDrafts(meta,{ok:false,reason:data?.errors?'error':'no-list'});return;}
    const items=list.map(draftRecord).filter(Boolean);
    if(list.length&&!items.length){postDrafts(meta,{ok:false,reason:'unknown-item'});return;}
    postDrafts(meta,{ok:true,items});
  }
  function collect(data,meta){
    meta=meta||{op:'',focalId:''};
    const records=[],visited=new WeakSet(),stack=[[data,false]],found=[];
    let hasDraftList=false;
    const follows=[],lists=[];
    while(stack.length){
      const [value,embedded]=stack.pop();
      if(!value||typeof value!=='object'||visited.has(value))continue;
      visited.add(value);
      const record=tweetRecord(value,embedded,meta);
      if(record)found.push(record);
      const follow=followRecord(value);
      if(follow)follows.push(follow);
      const list=listRecord(value);
      if(list)lists.push(list);
      if(Object.prototype.hasOwnProperty.call(value,'draft_list'))hasDraftList=true;
      for(const key of Object.keys(value))stack.push([value[key],embedded||EMBEDDED_KEYS.has(key)]);
    }
    diag.responses++;diag.lastOp=meta.op;
    if(meta.op==='TweetDetail')diag.detailResponses++;
    try{diag.lastTopKeys=Object.keys(data?.data||data||{}).slice(0,8);}catch(_e){}
    if(!found.length)diag.emptyResponses++;
    for(const record of found){
      const old=sentById.get(record.id);
      const merged=mergeRecord(old,record);
      const signature=JSON.stringify(merged);
      if(!old||old.__signature!==signature){
        Object.defineProperty(merged,'__signature',{value:signature,enumerable:false,configurable:true});
        sentById.set(record.id,merged);records.push(merged);
        if(sentById.size>MAX_SEEN)sentById.delete(sentById.keys().next().value);
        diag.posts++;if(merged.replyToId)diag.withParent++;if(merged.embedded)diag.embedded++;
        if(!merged.author||merged.author==='알 수 없는 사용자')diag.withoutAuthor++;
        if(!merged.handle)diag.withoutHandle++;
      }
    }
    send(records,meta);
    if(/^Delete\w*Draft\w*$/i.test(meta.op))window.postMessage({source:'gmail-x-draft-delete-v1',op:meta.op,ok:!!data?.data&&!data.errors},location.origin);
    if(follows.length||meta.op==='Following')window.postMessage({source:'gmail-x-follow-data-v1',op:meta.op||'',users:follows},location.origin);
    const listOp=/^(?:CreateList|DeleteList|ListAddMember|ListsManagementPageTimeline|ListOwnerships|CombinedLists|PinnedTimelines)$/.test(meta.op);
    if(lists.length||listOp)window.postMessage({source:'gmail-x-list-data-v1',op:meta.op||'',ok:!!data?.data&&!data.errors,lists},location.origin);
    if(isDraftQuery(meta.op)||(hasDraftList&&!isDraftMutation(meta.op)))collectDrafts(data,meta);
  }
  function collectFailed(meta){if(isDraftQuery(meta.op))postDrafts(meta,{ok:false,reason:'unreadable'});}
  function observeUrl(url){return typeof url==='string'&&/\/graphql\/[^/?]+\/[A-Za-z0-9_]+/.test(url);}
  // Operation name and focal post ID come from the request URL only; no
  // headers, cookies or tokens are read.
  function metaOf(url){
    const meta={op:'',focalId:''};
    try{
      const parsed=new URL(url,location.origin);
      meta.op=(parsed.pathname.match(/\/graphql\/[^/]+\/([A-Za-z0-9_]+)/)||[])[1]||'';
      const variables=parsed.searchParams.get('variables');
      if(variables){const focal=JSON.parse(variables)?.focalTweetId;if(isId(focal))meta.focalId=String(focal);}
    }catch(_error){}
    return meta;
  }

  if(typeof window.fetch==='function'){
    const originalFetch=window.fetch;
    window.fetch=function(...args){
      const requestUrl=typeof args[0]==='string'?args[0]:(args[0]?.url||String(args[0]||''));
      const result=originalFetch.apply(this,args);
      if(observeUrl(requestUrl)){
        const meta=metaOf(requestUrl);
        result.then(response=>{
          try{response.clone().json().then(data=>collect(data,meta)).catch(()=>collectFailed(meta));}catch(_error){collectFailed(meta);}
        }).catch(()=>{});
      }
      return result;
    };
  }
  if(typeof window.XMLHttpRequest==='function'){
    const originalOpen=XMLHttpRequest.prototype.open;
    XMLHttpRequest.prototype.open=function(method,url,...rest){
      this.__gmailXReplyUrl=String(url||'');
      return originalOpen.call(this,method,url,...rest);
    };
    const originalSend=XMLHttpRequest.prototype.send;
    XMLHttpRequest.prototype.send=function(...args){
      if(observeUrl(this.__gmailXReplyUrl)){
        const meta=metaOf(this.__gmailXReplyUrl);
        this.addEventListener('load',()=>{
          try{
            if(this.responseType===''||this.responseType==='text')collect(JSON.parse(this.responseText),meta);
            else if(this.responseType==='json')collect(this.response,meta);
          }catch(_error){collectFailed(meta);}
        },{once:true});
      }
      return originalSend.apply(this,args);
    };
  }
})();
