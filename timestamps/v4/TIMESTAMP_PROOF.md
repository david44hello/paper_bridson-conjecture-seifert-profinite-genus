# Cryptographic Timestamp Proof — paper_bridson-conjecture-seifert-profinite-genus (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bridson-conjecture-seifert-profinite-genus (v4)`
- **Proof Package Generated:** `2026-12-28 01:04:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4fd1b425c7737dbb00aa19ca1060d0acd861a424f6ccfb6ff15ba0177d7d393c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 01:04:29 UTC** (signed by DigiCert, serial `0x29D9722ACB13AB0280BB0F44A48D8D3D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-28 01:04 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bridson_conjecture_seifert_profinite_genus_v4.pdf` | 716,216 | `8406bbd07c52a47d0a29f8fe0e347a0effc6c7247be59d1d4e78bb897304b777` |
| `bridson_conjecture_seifert_profinite_genus_v4.tex` | 87,425 | `4ed0f83476b2fa0f3272f2f6bda0f658afe496754a4736fe2dc062ff735e87af` |
| `bridson_conjecture_seifert_profinite_genus_v4_source.zip` | 172,361 | `a443e974eb62c9811036528f8c431f4d4e80a6d3d272a0c518e54c24c0eae6ca` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4fd1b425c7737dbb00aa19ca1060d0acd861a424f6ccfb6ff15ba0177d7d393c`) at **`2026-12-28 01:04:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bridson_conjecture_seifert_profinite_genus_v4.pdf.tsr` certifies `bridson_conjecture_seifert_profinite_genus_v4.pdf` (SHA-256 `8406bbd07c52a47d0a29f8fe0e347a0effc6c7247be59d1d4e78bb897304b777`) at **`2026-12-28 01:04:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4fd1b425c7737dbb00aa19ca1060d0acd861a424f6ccfb6ff15ba0177d7d393c`) — **Pending Bitcoin confirmation — submitted 2026-12-28 01:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bridson_conjecture_seifert_profinite_genus_v4.pdf.ots` certifies `bridson_conjecture_seifert_profinite_genus_v4.pdf` (SHA-256 `8406bbd07c52a47d0a29f8fe0e347a0effc6c7247be59d1d4e78bb897304b777`) — **Pending Bitcoin confirmation — submitted 2026-12-28 01:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25701300
- **GitHub:** https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25701300`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bridson-conjecture-seifert-profinite-genus (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bridson_conjecture_seifert_profinite_genus_v4.pdf` and `bridson_conjecture_seifert_profinite_genus_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
