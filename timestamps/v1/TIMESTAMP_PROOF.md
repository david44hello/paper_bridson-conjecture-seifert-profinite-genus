# Cryptographic Timestamp Proof — paper_bridson-conjecture-seifert-profinite-genus (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bridson-conjecture-seifert-profinite-genus (v1)`
- **Proof Package Generated:** `2026-12-20 05:36:02 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cf18c106287529a25fc211685bd81e22ffad9056ed12a8669222f1ac16ead856`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 05:35:55 UTC** (signed by DigiCert, serial `0xC61194902E7F1009151CAD14406F38EA`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 05:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 399 | `088c2b61b2f371518de108b2ca03be760e7db07807fcc5ce6ed2ecf93871f64c` |
| `bridson_conjecture_seifert_profinite_genus_v1.pdf` | 436,078 | `8e5a8e4d3f1d5ef08c8ed828ed9fabd01e87a97742267d6b126030d730108003` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cf18c106287529a25fc211685bd81e22ffad9056ed12a8669222f1ac16ead856`) at **`2026-12-20 05:35:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bridson_conjecture_seifert_profinite_genus_v1.pdf.tsr` certifies `bridson_conjecture_seifert_profinite_genus_v1.pdf` (SHA-256 `8e5a8e4d3f1d5ef08c8ed828ed9fabd01e87a97742267d6b126030d730108003`) at **`2026-12-20 05:35:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cf18c106287529a25fc211685bd81e22ffad9056ed12a8669222f1ac16ead856`) — **Pending Bitcoin confirmation — submitted 2026-12-20 05:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bridson_conjecture_seifert_profinite_genus_v1.pdf.ots` certifies `bridson_conjecture_seifert_profinite_genus_v1.pdf` (SHA-256 `8e5a8e4d3f1d5ef08c8ed828ed9fabd01e87a97742267d6b126030d730108003`) — **Pending Bitcoin confirmation — submitted 2026-12-20 05:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus/tree/v1
- **Wayback Machine** (`https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bridson-conjecture-seifert-profinite-genus (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bridson_conjecture_seifert_profinite_genus_v1.pdf` and `bridson_conjecture_seifert_profinite_genus_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
