# Upgrading & Deprecation Guide (`UPGRADING.md`)

## Upgrading from `v1.0.0` to `v1.1.0`

`v1.1.0` is **100% backwards-compatible** with `v1.0.0` at the mathematical, Lean API, fixture schema, and canonical digest level (`2d6e76ef4b00f0e0`).

### Breaking Changes
- **None.** All 20 Palomar Comparator theorem names in `lean/comparator.json`, all 31 declarations in `lean/VerifyAxioms.lean`, all CLI flags in `rust/` and `c/`, and the `fixtures/pauli-doily-bridge-v2.json` schema remain unchanged.

### New Verification Capabilities in `v1.1.0`
1. **Six-Kernel Lean Replay:** Run `cd lean && lake check --paranoid && lake comparator --config comparator.json --paranoid` (requires Linux + `bubblewrap`, executed automatically in CI).
2. **Independent Naive Oracle & Mutation Testing:** Run `python reference/naive_oracle.py` and `python scripts/mutate.py`.
3. **Cryptographic Data Timestamps:** Verify `data/MANIFEST.sha256` against DigiCert RFC 3161 and Bitcoin OpenTimestamps via `python scripts/stamp_timestamps.py --verify --negative-test`.
4. **One-Command Replication:** Run `just reproduce` (see `justfile`).

### Deprecation Policy
- No public CLI flags, Python functions, or Lean challenge declarations are deprecated in `v1.1.0`.
- Future breaking changes to fixture JSON schemas or Lean `Challenge.lean` signatures will bump the major version (`v2.0.0`) with at least one minor release of deprecation notice.
