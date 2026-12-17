# Phase 7 Milestone L5: Clean-Room Stock Lean 4.33.1 Certification (`5n/8` Bound)

**Status:** `VERDICT: CLEAN_ROOM_STOCK_LEAN_4_33_1_CERTIFIED_PASS`
**Target:** `AuditBound5_8` and `RefereeAudit` (`16 * pn(G) + o(G) <= 10 * n_act(G) + 2 * t_{K3}(G)`, yielding `pn(G) <= floor(5n/8)` for every connected finite simple graph `G != K_3`, including every connected graph of order `n >= 4`)
**Staging Environment:** Zero prebuilt project `.olean` files; direct stock `lean -t0 -j2 -DwarningAsError=true` compilation without Lake.

## 1. Stock Toolchain and Pinned Environment

| Artifact | Revision | SHA-256 / Status |
|---|---|---|
| Stock `lean` | `v4.33.1` (`arm64-apple-darwin24.6.0`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Release) | `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` OK |
| Stock `leanchecker` | `v4.33.1` | `9b9a22ecb11e8e5962ddfa09ed547851e599495e7eeb5eba2ee82ccf5ec930a1` OK |
| Upstream `formal-conjectures` | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` | Pinned read-only |
| `mathlib4` | `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`) | Pinned `lake-manifest.json` |
| `batteries` / `aesop` / `Qq` / `proofwidgets` | `4488d40d` / `3448c0bc` / `92c15be1` / `4be2e3d5` | Pinned `lake-manifest.json` |

## 2. Frozen Source Manifest (22 Files, 54,286 Lines)

| Role | Module | Lines | Build Time | SHA-256 |
|---|---|---:|---:|---|
| Upstream library | `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition` | 41 | `3.11s` | `86bf339ad988733c67e443e7fc922bbc278fc48871f7e9ba515f0659d8fceff2` |
| Proof 1/19 | `GallaiBridge` | 2,002 | `5.38s` | `43beb33c3cecfb40a02f892e36c306f8c0aad3e82c500622429e2f1544b00109` |
| Proof 2/19 | `GallaiRotations` | 2,081 | `2.69s` | `4610d9b1f384f575bf301df0ac9235214991b14d97e961030058681360b45b48` |
| Proof 3/19 | `GallaiShort` | 1,746 | `5.96s` | `aa656da03d67fb5accb6d20fc2bc2d7d9c3721c657c761f8ba282e51157b9857` |
| Proof 4/19 | `GallaiFiveColor` | 817 | `4.75s` | `97845dd4c820503333e32e1d83b5f6d3e0e8fbe311e653e9e859725d66ac231b` |
| Proof 5/19 | `GallaiRainbowM8` | 1,263 | `2.97s` | `e87f129c0790820b1aad0bfcc9d91a60a77db42e1705c2eefc96555ad13408c5` |
| Proof 6/19 | `GallaiPacket7` | 613 | `1.42s` | `0a4475da426b6fbbb88909c2309a4e83278872c585bafc6136e94cb890a5f073` |
| Proof 7/19 | `GallaiDegTwo` | 1,665 | `2.86s` | `397bedead8b1cd06e560108f5a1dc1335fc1fa27d4cdf8b26050df9e4cec3f1b` |
| Proof 8/19 | `GallaiLovasz` | 760 | `1.74s` | `623eb5197ef019ca0322fbca756f9b830d16f4189ce8e60f855816df0b3781a1` |
| Proof 9/19 | `GallaiP7Bridge` | 287 | `1.31s` | `c2e2ceb529c574eda2aa714fdd6fc89174f876ff09688db0fb959c6af57db06e` |
| Proof 10/19 | `GallaiEulerianBlockCut` | 1,975 | `3.17s` | `62372951e3778a0937d8a644a8a22958a1aeb46ed37ecfce8cb745d3aceb53c4` |
| Proof 11/19 | `GallaiBotlerSambinelli` | 5,085 | `113.67s` | `9269e6b3e1afe7af4b1799e9903b1152bc100d65f3c0f515a72c878c1ceda991` |
| Proof 12/19 | `GallaiDK` | 1,364 | `5.39s` | `f99f0df7926bff50938cab9c8ca1f489f6a306c839411281d136872dcc35cdfb` |
| Proof 13/19 | `GallaiK6Hx3` | 4,196 | `21.82s` | `cf7ee60d166e062ff3d0cbdf0b97f35f6c30e7c4f5fc23f31b38931ffd27fceb` |
| Proof 14/19 | `GallaiK6Reductions` | 4,666 | `13.12s` | `69dfb36b1e19a4e519497577a8b3ad96eb0505d75caea4ee27331263cc7b6dca` |
| Proof 15/19 | `GallaiTwoCentre` | 5,258 | `20.39s` | `90a55d304286d77fd74740ba678d0f4a46dc7f9985e578a8a9361cd9b99e916d` |
| Proof 16/19 | `GallaiPacket9Tables` | 1,346 | `29.06s` | `105c031c60bf827d17af95cebb3106adabe499dfb7837caa620edb523b292a16` |
| Proof 17/19 | `GallaiPacket9` | 8,178 | `72.67s` | `29fad8c02e67deb37802e3eb3a40cc21cc884b10108a1abab3bdae3b15f5a41c` |
| Proof 18/19 | `GallaiSeparatedPacking5_8` | 7,936 | `23.55s` | `e8492b749c302b91671a2cb7b6aaaa9b83b5f8ea7affc559093c00a95a4a26ad` |
| Proof 19/19 | `GallaiBound5_8` | 2,746 | `10.46s` | `a3125b4a9792475632569460f155b8976157e0d8a70a8b98bd598f6b6a7c00ad` |
| Audit export | `AuditBound5_8` | 109 | `1.06s` | `c264f19d07ec43f84a7f01fb0223b2a50f1ccab53cdc1491bc9e20fd901a9544` |
| Zero-shadow check | `RefereeAudit` | 152 | `1.10s` | `a03cdf236ec8526d96769a029da3cdeab02dff7645acfd8625c83cc0af3930b4` |

## 3. Clean-Room Verification Results

1. **Banned-Token and `set_option` Scan:** PASS across all `22` files (`0` banned tokens in both raw and comment-stripped source; only allowlisted `set_option maxHeartbeats <N> in` in proof files and `set_option pp.all true in` in `RefereeAudit`).
2. **Zero-`.olean` Build (`-t0 -j2 -DwarningAsError=true`):** PASS across all `21` modules in `346.53s` (`0` errors, `0` warnings) plus `RefereeAudit` in `1.10s`.
3. **Axiom & `pp.all` Audit:** All `12/12` audited declarations (`8` in `AuditBound5_8` + `4` in `RefereeAudit`) depend solely on `[propext, Classical.choice, Quot.sound]`. The complete `pp.all` elaboration transcript (`PP_ALL_TRANSCRIPT.txt`) contains `0` occurrences of `Gallai.` and `0` occurrences of `Packet9Tables.`.
4. **Kernel Replay (`leanchecker`):** Per-module `leanchecker` PASS (`22/22` modules in `103.38s`); transitive `leanchecker --fresh AuditBound5_8` PASS (`104.53s`); transitive `leanchecker --fresh RefereeAudit` PASS (`99.09s`).
5. **Resource Profile:** Total wall time `655.28s`, child peak RSS `3.49 GB`.
