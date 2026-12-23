# Cryptographic Timestamp Proof — paper_blackadar_1985_semiprojective_two_sphere (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_blackadar_1985_semiprojective_two_sphere (v2)`
- **Proof Package Generated:** `2026-12-23 02:40:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `15ae56be96b3b0833593713402ec4dddbfb22ac03e60e7efa2d66a77bed21a09`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:40:12 UTC** (signed by DigiCert, serial `0xB847736D554F4F60DCA9CB08E883B842`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `blackadar_1985_semiprojective_two_sphere_v2.pdf` | 480,270 | `42d1919f67285050e50f5576fd7ef1c662b190f1f467f2bf64415fba3765a2b8` |
| `blackadar_1985_semiprojective_two_sphere_v2.tex` | 34,005 | `8c414482da420a1110ae53cdb7021cc48ba848dcac8bae6209768c51544f6f8c` |
| `blackadar_1985_semiprojective_two_sphere_v2_source.zip` | 12,404 | `21e1d3b6dee618428d430755c77c24af80c6a421b2a703ddc0801e8aed503217` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `15ae56be96b3b0833593713402ec4dddbfb22ac03e60e7efa2d66a77bed21a09`) at **`2026-12-23 02:40:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `blackadar_1985_semiprojective_two_sphere_v2.pdf.tsr` certifies `blackadar_1985_semiprojective_two_sphere_v2.pdf` (SHA-256 `42d1919f67285050e50f5576fd7ef1c662b190f1f467f2bf64415fba3765a2b8`) at **`2026-12-23 02:40:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `15ae56be96b3b0833593713402ec4dddbfb22ac03e60e7efa2d66a77bed21a09`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `blackadar_1985_semiprojective_two_sphere_v2.pdf.ots` certifies `blackadar_1985_semiprojective_two_sphere_v2.pdf` (SHA-256 `42d1919f67285050e50f5576fd7ef1c662b190f1f467f2bf64415fba3765a2b8`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549164
- **GitHub:** https://github.com/david44hello/paper_blackadar_1985_semiprojective_two_sphere/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549164`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_blackadar_1985_semiprojective_two_sphere/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_blackadar_1985_semiprojective_two_sphere`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `blackadar_1985_semiprojective_two_sphere_v2.pdf` and `blackadar_1985_semiprojective_two_sphere_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
