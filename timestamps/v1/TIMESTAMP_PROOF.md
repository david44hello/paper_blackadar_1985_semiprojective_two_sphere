# Cryptographic Timestamp Proof — paper_blackadar_1985_semiprojective_two_sphere (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_blackadar_1985_semiprojective_two_sphere (v1)`
- **Proof Package Generated:** `2026-12-22 05:41:50 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `aea0b02cb31d07be36059d0501ad5892d87ffcfa5cd0282039fe9f99bae7da3e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 05:41:44 UTC** (signed by DigiCert, serial `0xC495AB34431AD0654BCC388D1C22EFA5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 05:41 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `blackadar_1985_semiprojective_two_sphere_v1.pdf` | 475,280 | `17c5ec989ff8c25c52afef799c6f4ac1b04bf925e2bcdbb676df26616bfe47ff` |
| `blackadar_1985_semiprojective_two_sphere.tex` | 32,471 | `bd07133f0377cafc2d4e4f51a3fa9cb4ac4036b4f58322414df1c6ecf40cad82` |
| `blackadar_1985_semiprojective_two_sphere_v1_source.zip` | 11,903 | `288eb69a90d9dd80ba56e075d9ce631e5d09e7a93caec48804aa220304dd39a5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `aea0b02cb31d07be36059d0501ad5892d87ffcfa5cd0282039fe9f99bae7da3e`) at **`2026-12-22 05:41:44 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `blackadar_1985_semiprojective_two_sphere_v1.pdf.tsr` certifies `blackadar_1985_semiprojective_two_sphere_v1.pdf` (SHA-256 `17c5ec989ff8c25c52afef799c6f4ac1b04bf925e2bcdbb676df26616bfe47ff`) at **`2026-12-22 05:41:44 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `aea0b02cb31d07be36059d0501ad5892d87ffcfa5cd0282039fe9f99bae7da3e`) — **Pending Bitcoin confirmation — submitted 2026-12-22 05:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `blackadar_1985_semiprojective_two_sphere_v1.pdf.ots` certifies `blackadar_1985_semiprojective_two_sphere_v1.pdf` (SHA-256 `17c5ec989ff8c25c52afef799c6f4ac1b04bf925e2bcdbb676df26616bfe47ff`) — **Pending Bitcoin confirmation — submitted 2026-12-22 05:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25514123
- **GitHub:** https://github.com/david44hello/paper_blackadar_1985_semiprojective_two_sphere/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25514123`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_blackadar_1985_semiprojective_two_sphere/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_blackadar_1985_semiprojective_two_sphere`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_blackadar_1985_semiprojective_two_sphere (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `blackadar_1985_semiprojective_two_sphere_v1.pdf` and `blackadar_1985_semiprojective_two_sphere_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
