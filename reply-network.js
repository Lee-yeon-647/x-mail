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
  function tweetRecord(value,embedded,meta){
    if(!value||typeof value!=='object'||Array.isArray(value))return null;
    // Wrappers (TweetWithVisibilityResults, TimelineTweet, tweet_results) are
    // walked into; only the object that owns `legacy` is a post. Requiring an
    // ID and a text field keeps user/media objects from being read as posts.
    const legacy=value.legacy;
    if(!legacy||typeof legacy!=='object')return null;
    const id=idOf(value.rest_id||legacy.id_str);
    const longText=value.note_tweet?.note_tweet_results?.result?.text;
    const baseText=typeof legacy.full_text==='string'?legacy.full_text:(typeof legacy.text==='string'?legacy.text:null);
    if(!isId(id)||(baseText===null&&typeof longText!=='string'))return null;
    const text=typeof longText==='string'&&longText.length>(baseText||'').length?longText:(baseText||'');
    const user=userOf(value);
    const replyId=idOf(legacy.in_reply_to_status_id_str||value.in_reply_to_status_id_str);
    const conversationId=idOf(legacy.conversation_id_str||value.conversation_id_str||value.conversation_id||'');
    const quotedId=idOf(legacy.quoted_status_id_str||value.quoted_status_result?.result?.rest_id||value.quoted_status_result?.result?.tweet?.rest_id||'');
    const mediaSource=legacy.extended_entities?.media||legacy.entities?.media||[];
    const media=[];
    for(const item of mediaSource){
      if(item.type==='photo'&&item.media_url_https)media.push({type:'image',src:item.media_url_https,alt:item.ext_alt_text||''});
      else if(item.type==='video'||item.type==='animated_gif'){
        const variants=item.video_info?.variants||[];
        const video=variants.filter(v=>v.content_type==='video/mp4'&&v.url).sort((a,b)=>(b.bitrate||0)-(a.bitrate||0))[0];
        if(video)media.push({type:'video',src:video.url,poster:item.media_url_https||''});
      }
    }
    return {
      id,
      replyToId:isId(replyId)?replyId:'',
      conversationId:isId(conversationId)?conversationId:'',
      replyToHandle:idOf(legacy.in_reply_to_screen_name),
      quotedId:isId(quotedId)?quotedId:'',
      text,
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
      text:record.text.length>=old.text.length?record.text:old.text,
      media:record.media.length?record.media:old.media,
      protectedAccount:!!old.protectedAccount||!!record.protectedAccount,
      // A standalone sighting overrides an embedded one, never the reverse.
      embedded:!!old.embedded&&!!record.embedded,
      viaDetail:!!old.viaDetail||!!record.viaDetail
    };
  }
  function collect(data,meta){
    meta=meta||{op:'',focalId:''};
    const records=[],visited=new WeakSet(),stack=[[data,false]],found=[];
    while(stack.length){
      const [value,embedded]=stack.pop();
      if(!value||typeof value!=='object'||visited.has(value))continue;
      visited.add(value);
      const record=tweetRecord(value,embedded,meta);
      if(record)found.push(record);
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
  }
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
          try{response.clone().json().then(data=>collect(data,meta)).catch(()=>{});}catch(_error){}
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
          try{if(this.responseType===''||this.responseType==='text')collect(JSON.parse(this.responseText),meta);}catch(_error){}
        },{once:true});
      }
      return originalSend.apply(this,args);
    };
  }
})();
