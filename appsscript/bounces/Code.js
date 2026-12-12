/**
 * Denwix bounce scanner (cloud only, no PC).
 * Runs inside each Gmail mailbox (hourly time trigger). Reads mailer-daemon / postmaster
 * notices from the last 3 days (read-only, nothing marked read) and reports the failed
 * addresses to the hub. GitHub Actions (cloud_run.py) pulls them and marks leads bounced.
 * A mailbox joins by opening this project's web app link once and clicking Allow.
 */
var KEY = 'OMQMqKejYZ6H-KGr6ghgZMK-0lh60C7MpyxWlOKLdVA';
var HUB_URL = 'https://script.google.com/macros/s/AKfycby4RxynCZ3lTKzxHL0M0tWxCF2Fsm-HuXcDEip0OZu0TClMutZvTUiBiU9hm7OO9XfasA/exec';

function hub_(payload) {
  payload.key = KEY;
  var r = UrlFetchApp.fetch(HUB_URL, { method: 'post', contentType: 'application/json',
    payload: JSON.stringify(payload), muteHttpExceptions: true });
  var out = JSON.parse(r.getContentText());
  if (!out.ok) throw new Error('hub: ' + out.error);
  return out;
}

function me_() { return Session.getEffectiveUser().getEmail().toLowerCase(); }

var SKIP = /(@|\.)(google\.com|googlemail\.com|gmail-smtp|denwix\.com)$|^(mailer-daemon|postmaster|noreply|no-reply)@/;

/** Failed recipient addresses in one bounce message ([] for Gmail blocking our own mailbox). */
function failed_(msg, me) {
  var raw = msg.getRawContent();
  var low = raw.toLowerCase();
  if (low.indexOf('message blocked') >= 0 && low.indexOf('support.google.com/mail/answer/69585') >= 0) return [];
  var out = {};
  var hdr = /^x-failed-recipients:\s*(.+)$/gim, m;
  while ((m = hdr.exec(raw))) m[1].split(',').forEach(function (a) { out[a.trim().toLowerCase()] = 1; });
  var fr = /final-recipient:\s*rfc822;\s*<?([^\s<>;]+@[^\s<>;]+)>?/gi;
  while ((m = fr.exec(raw))) out[m[1].toLowerCase()] = 1;
  if (!Object.keys(out).length) {
    // no machine-readable part: take addresses from the body text (cloud side only marks known leads)
    var body = msg.getPlainBody() || '';
    (body.match(/[a-z0-9._%+-]+@[a-z0-9.-]+\.[a-z]{2,}/gi) || []).forEach(function (a) { out[a.toLowerCase()] = 1; });
  }
  return Object.keys(out).filter(function (a) { return a !== me && !SKIP.test(a); });
}

/** Hourly trigger, as each mailbox. */
function scanBounces() {
  var me = me_(), up = PropertiesService.getUserProperties();
  var done = JSON.parse(up.getProperty('DONE') || '{}');
  var threads = GmailApp.search('from:(mailer-daemon OR postmaster) newer_than:3d', 0, 100);
  var emails = {}, ids = [];
  threads.forEach(function (t) {
    t.getMessages().forEach(function (msg) {
      var id = msg.getId();
      if (done[id]) return;
      var f = msg.getFrom().toLowerCase();
      if (!/mailer-daemon|postmaster/.test(f)) return;
      failed_(msg, me).forEach(function (a) { emails[a] = 1; });
      ids.push(id);
    });
  });
  var list = Object.keys(emails);
  if (list.length) hub_({ action: 'bounced', sender: me, emails: list });
  var now = Date.now();
  ids.forEach(function (id) { done[id] = now; });
  Object.keys(done).forEach(function (id) { if (now - done[id] > 5 * 86400000) delete done[id]; });
  up.setProperty('DONE', JSON.stringify(done));
  return list;
}

function installTrigger_() {
  ScriptApp.getProjectTriggers().forEach(function (t) {
    if (t.getHandlerFunction() === 'scanBounces') ScriptApp.deleteTrigger(t);
  });
  ScriptApp.newTrigger('scanBounces').timeBased().everyHours(1).create();
}

/** SETUP web app (runs as the visitor): one visit + Allow = this mailbox's bounces get caught. */
function doGet(e) {
  var who = me_();
  installTrigger_();
  var n = 0, err = '';
  try { n = scanBounces().length; } catch (x) { err = String(x); }
  var html = '<div style="font:18px sans-serif;padding:40px;max-width:640px">' +
    '<h2 style="color:#188038">Ho gaya &#10004;</h2>' +
    '<p><b>' + who + '</b> ke bounces ab har ghante khud pakde jayenge.</p>' +
    '<p>Abhi ' + n + ' bounce address mile.' + (err ? ' (masla: ' + err + ')' : '') + '</p>' +
    '<p>Ye tab band kar dein. Agla mailbox kholein.</p></div>';
  return HtmlService.createHtmlOutput(html).setTitle('Denwix bounces - ' + who);
}
