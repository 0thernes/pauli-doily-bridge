# Third-Party Notices & Provenance

This repository is licensed under Apache-2.0 (`LICENSE`). The following unmodified third-party
open-source artifacts are vendored with their upstream license and cryptographic provenance:

## 1. Moonlab WebAssembly Runtime (`tsotchke/moonlab`)
- **Upstream Repository:** <https://github.com/tsotchke/moonlab>
- **Pinned Commit:** `cd3b2347e3739327548708073d7e4ac710cc6a6c` (Version `1.2.1`)
- **License:** MIT License (full text retained in `third_party/moonlab/LICENSE` and `site/vendor/moonlab/LICENSE`)
- **Vendored Paths:**
  - `third_party/moonlab/moonlab.js` & `site/vendor/moonlab/moonlab.js`
    - SHA-256 (LF-normalized matching upstream Git blob `08814417`): `40d9ba95c0de395c43dbeaf4ee88e44f48abd4020d0cbe0bbd42aff9074e528a`
  - `third_party/moonlab/moonlab.wasm` & `site/vendor/moonlab/moonlab.wasm`
    - SHA-256: `96eadbd927e77dbb6d2d6155c43f6440a8030a226b91c5b17d90ff890cfd0950`
- **Usage Scope:** Classical CPU WebAssembly statevector simulation for independent cross-checking of
  all 33 certified doilies (495 signed contexts) and the 36-configuration XXZ/H2 measurement-grouping pilot.

## 2. Published Copper Nitrate Neutron-Scattering Dataset
- **Upstream Reference:** A. Scheie et al., *Tutorial: Extracting entanglement signatures from neutron spectroscopy*, arXiv:2409.15249 (2024), <https://github.com/asche1/EntanglementWitnessesTutorial>
- **Pinned Commit:** `9b1d5ebeb066cd1de029c0edf9eedb516d6f7274`
- **File:** `CopperNitrate_dimer/CopperNitrate_Swq_2pid.dat` (SHA-256: `8f531888de224cd0af202c511819fa56199b12365d4814e6ea3f8ab268ae6cb3`)
- **Usage Scope:** External published benchmark summarized in `results/spectroscopy_receipt.json` and plotted in `site/copper-nitrate.png`.
