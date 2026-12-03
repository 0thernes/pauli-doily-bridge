# Operations, Deployment, Archival & Backups (`docs/operations.md`)

## 1. GitHub Pages Deployment & Rollback
- **Hosting:** Static zero-CDN GitHub Pages deployed automatically from `site/` on every push to `main` via `.github/workflows/pages.yml`.
- **Deploy Command:** `just deploy` (runs `just test` and `just timestamps`, then pushes verified `main`).
- **Rollback Command:** `just rollback v1.1.0` (restores `site/` from a known-good signed release tag via a clean forward revert commit — never force-pushes `main`).
- **Smoke Verification:** Verify HTTP 200 across all 5 primary observatory entry points:
  - `https://0thernes.github.io/pauli-doily-bridge/`
  - `https://0thernes.github.io/pauli-doily-bridge/doily-bridge.html`
  - `https://0thernes.github.io/pauli-doily-bridge/splits-and-replay.html`
  - `https://0thernes.github.io/pauli-doily-bridge/tsotchke-bridge.html`
  - `https://0thernes.github.io/pauli-doily-bridge/blueprint/`
  - `https://0thernes.github.io/pauli-doily-bridge/Donahue_2026_pauli_doily_bridge.pdf`

## 2. Cryptographic Provenance & Timestamping
- `MANIFEST.sha256` seals all core Lean, Rust, C11, Python, JS, WASM, figure, PDF, and receipt files.
- `data/MANIFEST.sha256` seals all deterministic dataset fixtures and verification receipts, stamped with:
  - **DigiCert RFC 3161 Trusted Timestamp (`data/MANIFEST.sha256.tsr`)**
  - **3-Calendar Bitcoin OpenTimestamps Proof (`data/MANIFEST.sha256.ots`)**
- GitHub Actions attaches **SLSA Build Provenance Attestations** (`actions/attest-build-provenance@v2`) to release artifacts on push/tag.

## 3. Offsite Archival, Mirror & Git Bundle Backups
To ensure long-term durability independent of any single hosting provider:
1. **Software Heritage Archive:** Every tagged release is archived via Save Code Now at `https://archive.softwareheritage.org/` (generating a permanent intrinsic SWHID).
2. **Master Research Archive Mirror:** Every release is pinned as a git submodule inside the independent `0thernes-research-archive` repository (`Entry 0TH-2026-031`) alongside its frozen PDF and independent archive-level DigiCert RFC 3161 `.tsr`.
3. **Offline Git Bundle Backup:** Create a complete self-contained offline mirror bundle at any time with:
   ```bash
   git bundle create pauli-doily-bridge-v1.1.0.bundle --all
   git bundle verify pauli-doily-bridge-v1.1.0.bundle
   ```
   Store verified `.bundle` archives on encrypted offline storage alongside `SHA256SUMS`.
