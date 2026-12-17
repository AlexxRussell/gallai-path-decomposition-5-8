# A Universal Five-Eighths Bound for Path Decompositions

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0

[Read the paper](paper/GALLAI_5_8_PAPER.pdf) · [LaTeX source](paper/GALLAI_5_8_PAPER.tex) · [Citation metadata](ZENODO_METADATA.json)

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))
**Citation:** A. J. D. Russell
**Verification:** Unmodified stock Lean `4.33.1` + transitive `leanchecker --fresh` across all `22` source files / `54,286` lines using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`; complete zero-computer human proof plus optional standalone Python 3 standard-library cross-check `checks/verify_below_19_30.py`.

## Main Theorem

For every finite simple undirected graph $G$, counting positive-degree vertices in $n$, odd-degree vertices in $o$, and connected components isomorphic to $K_3$ in $t_3$,

$$16 \operatorname{pn}(G) \le 10 n - o + 2 t_3.$$

Consequently, every connected finite simple graph $G$ of order $n \ge 4$ (as well as $K_1$ and $K_2$, with only $K_3$ requiring two paths) satisfies

$$\operatorname{pn}(G) \le \left\lfloor \frac{5n}{8} \right\rfloor.$$

This lowers the longstanding published universal upper bound $\lfloor 2n/3 \rfloor$ of Yan (1998) and Dean and Kouider (2000) to $\lfloor 5n/8 \rfloor$, closing one full quarter ($1/24$ out of $1/6$) of the gap to Gallai's Path Decomposition Conjecture $\operatorname{pn}(G) \le \lceil n/2 \rceil$ (Erdős Problem #583) unconditionally, with zero girth, sparsity, or degree assumptions and zero computational premises. Seven explicit Farkas dual certificates (Part IV, Remark 1) prove that both the leading rate $5/8$ and the odd-vertex bonus $-1/16$ are algebraically optimal within this two-stage framework. The complete proof of Theorem 1 and Corollary 2 is independently machine-checked end-to-end in unmodified stock Lean `4.33.1` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Archive Contents

* `paper/GALLAI_5_8_PAPER.{tex,pdf}`: Complete AMS-style LaTeX monograph (Sections 1 through 7 covering Main Theorem and historical context, Parts I through V, seven explicit Farkas optimality duals, standalone cross-check and Lean `4.33.1` verification boundary, Appendices A through D including all 1,355 direct link-identity triples, 5 recut rows, Paper-to-Lean correspondence table, and complete 22-file SHA-256 manifest, Lean-verified AI disclosure, and 16-item verified bibliography; zero em dashes and zero triple hyphens).
* `lean/src/` (`21` frozen `.lean` files, `54,245` lines, zero `.olean`s): `19` proof modules (`53,984` lines) + `AuditBound5_8.lean` (`109` lines) + independent zero-shadowing export check `RefereeAudit.lean` (`152` lines); combined with `1` pinned upstream library file (`Decomposition.lean`, `41` lines), the formalization totals `22` files and `54,286` lines.
* `lean/lean-toolchain`, `lean/build.sh`, `lean/verify_l5.py`, `lean/SOURCES_SHA256.txt` (`22` entries): Reproducible zero-Lake stock Lean `4.33.1` build and `leanchecker --fresh` replay harness.
* `lean/KERNEL_AUDIT_RECEIPT.txt`, `lean/PP_ALL_TRANSCRIPT.txt`, and `lean/L5_CLEAN_ROOM_CERT.md`: Clean-room build/kernel timings (`346.53 s` compile, `306.99 s` `leanchecker`, `655.28 s` total, `3.49 GB` peak RSS), `12/12` axiom reports strictly `[propext, Classical.choice, Quot.sound]`, and untruncated `pp.all` elaboration transcript (`0` `Gallai.` hits, `0` `Packet9Tables.` hits).
* `checks/verify_below_19_30.py`: Standalone Python 3 standard-library audit and stress harness (optional cross-check, NOT a proof premise). Executes `222,842` path-decomposition witness audits in ~8 seconds, checks `8/8` negative corruption tests, independently enumerates and expands all `166` link-identity triples for $4 \le r \le 7$ and all `1,195 = 1,189 + 5 + 1` eight-contact cyclic orders from `checks/packet9_tables.md`, checks all exact rational (`fractions.Fraction`) potential inequalities across $1 \le m \le 500$, even $10 \le D \le 4,000$, and $4 \le k \le 10,000$, and verifies the Part V obstructions (10-vertex matching-order obstruction and 3,486-vertex closed-class separator cuts).
* `checks/packet9_tables.md`: Verbatim finite link-identity tables extracted from Part III and Appendix B of `paper/GALLAI_5_8_PAPER.tex`.
* `ZENODO_METADATA.json`, `LICENSE-CODE.txt`.

## Reproducible Verification

Verify the 22-file Lean source inventory, banned-token scan, import order, and 12 recorded axiom reports without compiling:

```sh
./lean/build.sh --sources-only
```

Rebuild all 22 modules from zero `.olean` files and run transitive `leanchecker --fresh` (requires stock Lean `4.33.1` commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and a prepared `formal-conjectures` checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib `v4.33.1`):

```sh
LEAN_BIN=/path/to/lean FORMAL_CONJECTURES_DIR=/path/to/formal-conjectures ./lean/build.sh --jobs 2
```

Run the optional standalone Python 3 cross-check (standard library only, ~8 seconds):

```sh
python3 -B checks/verify_below_19_30.py
```

Running the Python script with assertions disabled (`python3 -B -O` or `-OO`) intentionally aborts immediately with exit code `1` so no verification check can be silently skipped.

## Honest Scope and Licensing

* **Zero-computer proof plus Lean certification:** Every step of $16\operatorname{pn}(G) \le 10n - o + 2t_3$ is both a complete hand-checkable mathematical proof and an independently machine-checked stock Lean `4.33.1` formal proof using only standard axioms.
* **Open problems:** Gallai's full conjecture $\operatorname{pn}(G) \le \lceil n/2 \rceil$ (Erdős Problem #583) and the stronger restoration questions in Part V ($8\operatorname{pn}(G) \le 5n - o + s(G)$, unrestricted zero-cost five-spoke / matching / hybrid restorations, and the saturated three-plus-three two-centre case) remain open.

Manuscript and explanatory text: CC-BY-4.0. Original Lean 4 and Python verification code and data tables: MIT (`LICENSE-CODE.txt`).
