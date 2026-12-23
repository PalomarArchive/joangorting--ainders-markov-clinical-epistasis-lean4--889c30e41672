# DK10 `MarkovClinical` — Certified Degree-Optimal Markov Bases & Sharp Fiber-Connectivity Thresholds in Lean `v4.36.0`

**Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, Ainders Math Lab, Copenhagen — `ainders.dk`)  
**License:** MIT (see `LICENSE`)  
**Toolchain:** Lean `v4.36.0` (`module` mode) / Mathlib `v4.36.0`  
**Sequel to:** Anders Houlberg, *The Markov degree of multiway tables with fixed line sums and fixed alphabet size*, `aiXiv:2612.07830`, DOI [`10.5281/zenodo.25303631`](https://doi.org/10.5281/zenodo.25303631) (prior Lean `v4.34.1` repository: [`ainders-markov-degree-multiway-tables`](https://github.com/joangorting/ainders-markov-degree-multiway-tables)).

## Overview

Exact conditional goodness-of-fit and interaction tests on contingency tables can be evaluated by exact enumeration, network algorithms (Agresti 1992), or—for larger tables—Markov chain Monte Carlo (MCMC) random walks over nonnegative integer table fibers with fixed sufficient statistics (Diaconis–Sturmfels 1998). When an MCMC sampler proposes only naive low-degree moves that do not form a Markov basis for the active conditional model, sparse fibers can split into disconnected components, restricting the chain to a proper subset of the conditional support and potentially distorting exact conditional $p$-value estimates whenever the test statistic varies across components. (The Lean theorems formalize fiber connectivity and disconnection only, not MCMC proposal kernels, stationary distributions, or mixing rates.)

Two modeling distinctions are kept explicit throughout:
- **Conditioning model in Model 1 ($2 \times 3 \times K$):** fixing all three two-way margins fixes the pooled treatment–outcome association as well as stratum sizes and stratum-by-treatment / stratum-by-outcome counts, yielding the **no-three-way interaction** (homogeneity of treatment–outcome association across strata) fiber—not the ordinary Cochran–Mantel–Haenszel test of conditional independence, which leaves the treatment–outcome margin free.
- **Structural zeros vs. random sufficient statistics:** Model 3 enforces structural zeros $u(i,i)=0$ that restrict the sample space itself, whereas Models 1, 2, and 4 fix random sufficient statistics (two-way marginals or row/column/diagonal sums).

This repository provides a self-contained, zero-`sorry` (outside `Challenge.lean`), zero-`native_decide`, multi-kernel-verified Lean `v4.36.0` formalization proving **10 theorems** across **4 canonical contingency-table models** used in stratified clinical trials and diploid genetic epistasis. All four models formally certify **universal fiber connectivity**, **degree-optimal (minimum-degree) Markov bases**, **exact Markov degrees** (upper and lower bounds), **naive-move disconnection witnesses**, and **sharp positive-margin thresholds vs. unbounded anti-threshold barriers** (note: inclusion-minimality and per-move indispensability modulo sign—cf. Hara–Takemura–Yoshida 2009—are not separately formalized in Lean):

| Model | Clinical / Genetic Domain | Certified Degree-Optimal Basis | Exact Markov Degree | Positive-Margin Threshold $N_0$ |
|---|---|---|---|---|
| **1. Stratified $2 \times 3 \times K$ ($\forall K \in \mathbb{N}$)** *(incl. $3 \times 3 \times 2$ diploid SNP epistasis; Skilling via Bunea–Besag 2000; Rapallo–Yoshida 2010; degree-optimality certified for $K \ge 3$)* | 2-arm $\times$ 3-outcome $\times$ $K$-center no-three-way interaction (homogeneity across strata); two diploid SNPs $\times$ case/control | Degree-4 swaps + Degree-6 cycles (`MinBasis23K K`) | **$6$** ($K \ge 3$) | **Sharp finite $N_0 = 1$ ($K \ge 3$)** and sufficient `NoZeroTransversal23K` criterion $\implies$ degree-4 alone connects every fiber |
| **2. $3 \times 3 \times 3$ No-Three-Way Interaction** *(independently proves Aoki–Takemura 2003 upper bound $D_3(3) \le 6$ and independently reproves $D_3(3) \ge 6$, previously formalized as `Blind.ternary_cube` in `aiXiv:2612.07830`)* | Two diploid SNPs $\times$ 3-level ordinal severity; 3-arm $\times$ 3-outcome $\times$ 3-center no-three-way interaction | Degree-4 basic swaps + Degree-6 axis cycles (`MinBasis333`) | **$D_3(3) = 6$** | **No finite threshold ($N_0 = \infty$):** $\forall M_0$, fibers with all 27 margins $\ge M_0$ can be disconnected under deg-4 basic moves (proved via scaled Latin-square incidence-tensor witnesses) |
| **3. $n \times n$ Quasi-Independence ($\forall n \in \mathbb{N}$)** *(Aoki–Takemura 2005, restated for $I,J \ge 4$ in Rapallo–Yoshida 2010 Prop. 2; row-only $N_0=1$ at $n = 4$)* | Matched-pairs / crossover / transition tables with structural diagonal zeros $u(i,i)=0$ | Off-diagonal deg-2 swaps + deg-3 cycles (`MinBasisQuasi n`; diff-set cycles factor for $n \ge 4$) | **$3$** ($n \ge 3$) | **Sharp row-only finite $N_0 = 1$ ($n = 4$):** all 4 row sums $\ge 1$ $\implies$ off-diagonal deg-2 alone connects every fiber; zero row sum admits disconnected fibers |
| **4. $3 \times 3$ Common Diagonal Effect / Diagonal Subtable-Sum** *(Hara–Takemura–Yoshida 2009)* | Conditional goodness-of-fit for the common diagonal effect model (unweighted Cohen's $\kappa$ is constant on fibers whenever defined) | Degree-$\le 4$ kernel ball (`MinBasisDiag33`; 0 nonzero deg-$<3$ moves) | **$4$** | **No finite threshold ($N_0 = \infty$):** $\forall M_0$, fibers with all row, column, and diagonal sums $\ge M_0$ can be disconnected under deg-3 kernel moves (proved via parametric $U(m)$ witnesses) |

## Repository Layout (18 Manifested Payload Files + `SHA256SUMS.txt`, 11 Lean Files)

- `Challenge.lean` — Mathlib-only Palomar challenge specification defining all four models and the 10 exported theorem statements.
- `Solution.lean` — Complete zero-`sorry` proof exporting all 10 theorems (`[propext, Classical.choice, Quot.sound]` only; does not import `Challenge.lean`).
- `MarkovClinical/Defs.lean` — Verbatim shared model definitions.
- `MarkovClinical/Core.lean` — Generic `moveDeg`, `applyMove`, `Reachable`, `l1Dist`, isolated-table, and size-2 fiber lemmas.
- `MarkovClinical/Cube3Cert.lean` — 5,152-node pure inductive decision-tree certificate (`rfl` kernel reduction, zero `native_decide`) certifying the $3 \times 3 \times 3$ combinatorial sign-pattern dichotomy.
- `MarkovClinical/Model23K.lean` — Proofs of Theorems 1–3 (stratified $2 \times 3 \times K$ & $3 \times 3 \times 2$ epistasis).
- `MarkovClinical/Model333.lean` — Proofs of Theorems 4–6 ($3 \times 3 \times 3$, $D_3(3) = 6$, anti-threshold barrier).
- `MarkovClinical/ModelQuasi.lean` — Proofs of Theorems 7–8 ($n \times n$ quasi-independence & sharp row-only $4 \times 4$ threshold).
- `MarkovClinical/ModelDiag33.lean` — Proofs of Theorems 9–10 ($3 \times 3$ common diagonal effect / diagonal subtable-sum & anti-threshold barrier).
- `MarkovClinical/Main.lean` & `MarkovClinical.lean` — Aggregator modules.
- `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`, `SHA256SUMS.txt`.

## Staging and Full Verification

### 1. Standard Standalone Build

From a writable checkout of this 18-manifested-file repository with `elan` / Lean `v4.36.0` installed (fetch the 9 locked Mathlib/dependency checkouts listed in `lake-manifest.json` via `lake exe cache get` or a pre-staged `.lake/packages` cache):

```bash
lake --wfail build Solution
lake --wfail build
```

### 2. Full 9-Stage Clean-Room Verification Harness

In the full development workspace (where `../scripts/` sits alongside `repo/` outside the 18-manifested-file repository payload), the verification harness requires:
- Lean toolchain `leanprover/lean4:v4.36.0` (`lean`, `lake`, and toolchain source `src/lean/lake/Lake/CLI/Check.lean` under `TOOLCHAIN_DIR`, default `${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0`),
- All 9 locked dependency checkouts populated in `repo/.lake/packages` matching `lake-manifest.json` with clean Git working trees,
- Installed external checkers in `$TOOLCHAIN_DIR/bin`, on `PATH`, or via explicit env overrides (`LEANCHECKER_BIN`, `LEANEXPORT_BIN`, `NANODA_BIN`, `CONRON_BIN`): `leanchecker`, `leanexport`, `nanoda_bin`, and `con-ron`,
- Required Palomar validator directory (`PALOMAR_VALIDATORS_DIR`, containing `venv/bin/python`, `v0.4.schema.json`, and `PalomarSubmission/scripts/submission_contract.py`) for Gate 0b metadata validation.

From inside the writable `repo/` directory, run the harness into an external output directory outside `repo/`:

```bash
bash ../scripts/verify_all.sh /tmp/dk10_verify --clean-build
```

This runs: Gate 0 (18/18 SHA-256 manifest, Lean-aware lexer hygiene scan, 9/9 locked Git dependency verification, and `formalization.yaml` schema + `submission_contract.py` validation), Gate 1 (fresh `lake --wfail build Solution` & `lake --wfail build`), Gate 2 (exact-set `#print axioms` on all 10 theorems), Gate 3 (`leanchecker --fresh -v Solution`), Gate 4 (isolated `Challenge`/`Solution` `leanexport`), Gate 5 (`nanoda_bin` with exact-set axiom verification), Gate 6 (`con-ron --verified`), Gate 7 (local unsandboxed `lake comparator` with `external_kernels={}`), and Gate 8 (`Fidelity.lean`, 7/7 hardened positive/negative controls including Gate 0 lexer and target-inventory regression tests, and post-run manifest + script/tool hash re-verification).
