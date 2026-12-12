#!/usr/bin/env bash
# Encrypted state bundles for the cloud runner.
#   bundle.sh unpack|pack outreach|backlinks
# Bundle files live in ../data/<name>.bin (branches data-outreach / data-backlinks), AES-256 with
# the DATA_KEY secret. Code stays in engine/ on main; only state and passwords are in the bundle.
set -euo pipefail
cd "$(dirname "$0")"
act=$1
name=$2
case $name in
  outreach)
    files="leads.db auto_overrides.json sender_state.json cloud_state.json service_assignments.json
           do_not_contact_cache.txt sent_pending.txt scraped_emails.csv blocklist.txt gh_runs.json
           cloud_run_state.json STATUS.txt cloud.log pipeline.log secrets" ;;
  backlinks)
    files="backlinks/prospects.db backlinks/state.json backlinks/pages_cache.json backlinks/dnc.txt
           backlinks/inbox backlinks/secrets backlinks/backlinks.log backlinks/STATUS.txt
           backlinks/NO-EMAIL.txt backlinks/PREVIEW.txt backlinks/WON-LINKS.txt" ;;
  *) echo "unknown bundle $name"; exit 2 ;;
esac
bin=../data/$name.bin
if [ "$act" = unpack ]; then
  openssl enc -d -aes-256-cbc -pbkdf2 -iter 200000 -pass env:DATA_KEY -in "$bin" | tar xzf -
  echo "unpacked $name ($(du -sh "$bin" | cut -f1))"
elif [ "$act" = pack ]; then
  have=""
  for f in $files; do [ -e "$f" ] && have="$have $f"; done
  if [ "$name" = outreach ]; then
    # never save a broken database over the good one
    [ "$(stat -c %s leads.db)" -gt 5000000 ] || { echo "leads.db too small - not saving"; exit 3; }
  fi
  mkdir -p ../data
  tar czf - $have | openssl enc -aes-256-cbc -pbkdf2 -iter 200000 -salt -pass env:DATA_KEY -out "$bin"
  echo "packed $name ($(du -sh "$bin" | cut -f1))"
else
  echo "usage: bundle.sh unpack|pack outreach|backlinks"; exit 2
fi
