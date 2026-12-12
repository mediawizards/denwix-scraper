Private: Denwix outreach in the cloud (the PC is retired since 2026-12-12).

- scrape.yml     Google Maps scrape (only while ready leads < 18000)
- outreach.yml   engine/cloud_run.py twice a day: sync cloud sends, replies, new leads, verify, 7-day plans to the Apps Script hub
- backlinks.yml  engine/backlinks/backlinks.py (admin@denwix.com link-building)

State (leads.db, passwords, logs) = AES bundles on branches data-outreach / data-backlinks, key = secret DATA_KEY
(copy on the old PC: secrets/data_key.txt). Unpack: DATA_KEY=... bash engine/bundle.sh unpack outreach
