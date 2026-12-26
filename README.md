# Erdős #142 Triple-Crown, All-k D-Flow, 4c Matrix Half-Rank Obstruction, Exact Affine Plane/Cube Crowns & Erdős #160 Engine

[![CI](https://github.com/0thernes/erdos-142-triple-crown-dflow-cube-and-obstruction-engine/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-triple-crown-dflow-cube-and-obstruction-engine/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(Zero_Mathlib)-2ea44f.svg)](lean-toolchain)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--8168--9648-A6CE39.svg)](https://orcid.org/0009-0006-8168-9648)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache_2.0_%2F_CC_BY_4.0-blue.svg)](LICENSE)

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`)  
**Affiliation:** Independent Researcher, Spokane, WA, USA  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)  
**Repository:** `https://github.com/0thernes/erdos-142-triple-crown-dflow-cube-and-obstruction-engine`  
**Status:** Machine-checked Lean 4.36.0 research monograph and verification artifact (**Not peer reviewed**).

---

## Honest Scope & Verification Boundary

> **CRITICAL EPISTEMIC BOUNDARY:** This repository does **NOT** solve Erdős Problem #142 (asymptotic formula for $r_k(N)$), Erdős Problem #3 (divergent reciprocal sums force arbitrary-length APs), the asymptotic cap-set constant $c_3$ (4a), the exact Furstenberg–Sárközy exponent $\alpha_{\mathrm{sq}}$ (4b), the sub-2 Behrend/Elkin constant $C < 2$ for $r_3(N)$ (4c), Erdős Problem #160 asymptotics $h(N)$, or all-state closure of $D$-flow `C07`. All grand open problems remain **OPEN**.

What this repository **DOES** unconditionally prove in **zero-Mathlib Lean 4.36.0** (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, verified by fresh `leanchecker --fresh` replay plus an AST-audited zero-float exact-integer Python oracle and live Lean tamper test):

| Module | File | Principal Machine-Checked Theorems | Axioms |
|---|---|---|---|
| **Core** | `TripleCrown/Core.lean` | Exact finite sums (`sumNat`, `countNat`), averaging, Cauchy–Schwarz, integer log-brackets (`Log2UpperCert`), exact rationals (`QRat`) | `[propext, Quot.sound]` |
| **Module 1 (All-$k$ $D$-Flow & Exact Atlas)** | `TripleCrown/DFlowAllKAndExactAtlas.lean` | Universal all-$k$ periodic averaging, universal all-$k$ $D$-zero-padding $(k-1)(N+D_N)\le kN$, byte-packed $O(1)$ GMP potential dual soundness, pure-kernel exact $\beta_3(1..8)$ (`2/3, 1/2, 1/2, 4/9, 4/9, 4/9, 4/9, 4/9`) and $\beta_4(1..3)$ (`3/4, 2/3, 2/3`), all-prime orbit-direction gate, exact cubic alteration gate, geometric-grid loss transfer, and zero-Mathlib Erdős #3 $\leftrightarrow$ $D$-flow dyadic reciprocal-sum bridge | `[propext, Classical.choice, Quot.sound]` |
| **Module 2 (4c Matrix Half-Rank & Budgets)** | `TripleCrown/FourCMatrixObstructionAndBudgets.lean` | Exact sub-2 integer criterion ($2a^2\le b^2 \implies C\ge 2$), all 5 Operations Atlas v5 powering brackets, multi-dimensional digit-loss AM–GM barrier, **binary observability rank-nullity budget** $2^d \le 2^m |\ker(M)|$ via XOR-involution halving, finite-grid coarea $\sum 2^{r(y)} \le (2M)^d$, **universal rank-1-even spectral obstruction** ($4^d (T_{\mathrm{eff}}^d \mathbf{1})_i \le (19 S)^d$, $C > 2.097 > 2$), carry-rectangle contamination counterexample (`(1,7,13)` and `(3,4,5)`) + general all-base carry-guard soundness, and non-rectangular correlated cap dominance (`6 > 4` on $[0,3)^2$, `5 > 4` parabola on $\mathbb{Z}_5^2$) | `[propext, Quot.sound]` (module headline theorems); `Classical.choice` only in finite existential witness extraction |
| **Module 3 (4a Cap-Set Assembly & Dichotomy)** | `TripleCrown/FourACapSetOuterAssemblyAndDichotomy.lean` | Unconditional tag-fibered cap-set product over $\mathbb{F}_3^{m+n}$, exact all-$N$ pure-integer multinomial weight-entropy theorem $\binom{N}{a,b,c} a^a b^b c^c \le N^N$, general all-modulus codimension-1 **Affine Hyperplane Label-Extension Dichotomy** (`Group52` $3^8 = 6561 = 2187 + 4374$), exact $r_3(\mathbb{F}_3^{1..2}) = 2, 4$, 9-cap in $\mathbb{F}_3^3$, and pure-kernel verified 20-point Pellegrino cap in $\mathbb{F}_3^4$ ($2.11474 < 20^{1/4} < 2.11475$) | `[propext, Quot.sound]` (`solve_C3` uses **0 `Classical.choice`**) |
| **Module 4 (4b Sárközy Locality & $r_{\mathrm{sq}}(1..50)$)** | `TripleCrown/FourBSarkozyLocalityAndExactExtremals.lean` + `SarkozyCertData.lean` | Universal all-$(B,k,w)$ square-difference locality obstruction ($q = B^w+1$ avoids all width-$w$ differences while containing $q(q+1)-q = q^2$, with exact `(4,8,2)` witness `|A|=3855, 306-17=17^2`), general coprime CRT square-difference lift (`M=5, 13, 65` + Ruzsa powering $65^{103} < 7^{221} < 65^{104}$), and **pure-kernel exact Furstenberg–Sárközy extremals $r_{\mathrm{sq}}(1..50)$** (all 50 consecutive OEIS A030193 values via a strictly non-circular 763-node clique-cover + span-split proof tree, including the 12-length plateau $r_{\mathrm{sq}}(23..34) = 10$) | `[propext, Classical.choice, Quot.sound]` |
| **Module 5 (Exact $\mathbb{F}_5^2=11$, $\mathbb{F}_7^2=22$, & 3D Cube Crowns)** | `TripleCrown/ExactFiniteCubeAndPlaneCrowns.lean` | Exact $k$-AP-free $\iff$ line-cap equivalences on $\mathbb{F}_5$ ($\le 3$) and $\mathbb{F}_7$ ($\le 4$), **end-to-end pure-kernel geometric proof of exact $r_5(\mathbb{F}_7^2) = 22$** ($t_1=0$, odd-parity parallel-class bound $\implies Z\ge 6$, cleared-integer Bonferroni $14Z \le 52 + Z(Z-1)$ + 22-pt witness), **end-to-end pure-kernel geometric proof of exact $r_4(\mathbb{F}_5^2) = 11$** (even-parity bound $\implies Z\ge 3$, origin translation, bitmask-Kernighan completion kill + 11-pt witness), universal all-prime 3D parallel-plane deficit-square theorem ($r_3(\mathbb{F}_3^3)\le 9$, $r_4(\mathbb{F}_5^3)\le 49$, $r_5(\mathbb{F}_7^3)\le 144$), and pure-kernel verified 42-pt $\mathbb{F}_5^3$ (775 lines) and 104-pt $\mathbb{F}_7^3$ (2,793 lines) cube witnesses + all-dimension supersaturation transfer | `[propext, Classical.choice, Quot.sound]` |
| **Module 6 (Erdős #160 & Controls)** | `TripleCrown/Erdos160ChromaticInverseAndControls.lean` | All-$k$ chromatic-density duality $N \le r R$, exact Erdős #160 pairwise-union $2N \le c r_4(N)$ and $r_3$-transfer $M \le c r_3(M)$ ($3M \le 2N+1$), exact finite anti-substitution separation $\chi_4(4..34) = 2 < 3 = h(4..12)$, plus non-vacuity and adversarial negative controls across all 6 modules | `[propext, Classical.choice, Quot.sound]` |
| **Palomar Spec / Solution** | `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean` | Six isolated Palomar challenge propositions `C1`–`C6` cleanly discharged by `Solution.solve_C1`–`solve_C6` with 43 `#print axioms` checks | Strictly `[propext, Classical.choice, Quot.sound]` |

---

## Verbatim Lean 4.36.0 Axiom Audit (`audit_artifacts/verify_axioms_output.txt`)

Generated by `lake env lean VerifyAxioms.lean` and parity-checked on every CI run by `scripts/check_readme_axioms.py`:

```text
'TripleCrown.DFlowAllK.dflow_periodic_implies_rk_lower' depends on axioms: [propext, Quot.sound]
'TripleCrown.DFlowAllK.dflow_zero_padding_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleCrown.DFlowAllK.dflow_sandwich_factor_all_k' depends on axioms: [propext, Quot.sound]
'TripleCrown.DFlowAllK.dflow_potential_dual_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleCrown.DFlowAllK.dflow_exact_atlas_k3_D1_to_8_and_k4_D1_to_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TripleCrown.DFlowAllK.orbit_direction_gate_all_k' depends on axioms: [propext, Quot.sound]
'TripleCrown.DFlowAllK.alteration_gate_exact_cubic_bound' depends on axioms: [propext, Quot.sound]
'TripleCrown.DFlowAllK.geometric_grid_loss_transfer' depends on axioms: [propext]
'TripleCrown.DFlowAllK.erdos3_dflow_dyadic_summability_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TripleCrown.FourCMatrix.fourc_sub2_exact_integer_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleCrown.FourCMatrix.fourc_atlas_v5_exact_threshold_brackets' does not depend on any axioms
'TripleCrown.FourCMatrix.multidim_digit_loss_amgm_bound' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourCMatrix.binary_observability_rank_nullity_budget' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourCMatrix.finite_grid_coarea_bound' depends on axioms: [propext]
'TripleCrown.FourCMatrix.rank1_even_spectral_obstruction_all_machines' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourCMatrix.carry_rectangle_counterexample_and_guard' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourCMatrix.carry_guard_product_3ap_free' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourCMatrix.nonrectangular_correlated_cap_beats_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TripleCrown.FourACapSet.tag_fibered_capset_product_3ap_free' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourACapSet.multinomial_weight_entropy_all_N' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourACapSet.affine_label_dichotomy_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleCrown.FourACapSet.exact_r3_f3_dim1_to_4_and_capset_powering' depends on axioms: [propext]
'TripleCrown.FourBSarkozy.sarkozy_locality_obstruction_all_B_k_w' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourBSarkozy.sarkozy_general_crt_product' depends on axioms: [propext, Quot.sound]
'TripleCrown.FourBSarkozy.sarkozy_modular_witnesses_and_powering' depends on axioms: [propext]
'TripleCrown.FourBSarkozy.exact_sarkozy_extremals_1_to_50' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleCrown.FiniteCubeAndPlaneCrowns.f5_line_4ap_free_iff_le_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TripleCrown.FiniteCubeAndPlaneCrowns.f7_line_5ap_free_iff_le_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TripleCrown.FiniteCubeAndPlaneCrowns.exact_r5_f7_sq_eq_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleCrown.FiniteCubeAndPlaneCrowns.exact_r4_f5_sq_eq_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleCrown.FiniteCubeAndPlaneCrowns.universal_fp3_plane_deficit_bound' depends on axioms: [propext, Quot.sound]
'TripleCrown.FiniteCubeAndPlaneCrowns.universal_fp3_three_cube_ceilings' depends on axioms: [propext, Quot.sound]
'TripleCrown.FiniteCubeAndPlaneCrowns.exact_f5_cube_42_and_f7_cube_104_and_supersat' depends on axioms: [propext,
 Quot.sound]
'TripleCrown.Erdos160AndControls.chromatic_density_duality_all_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TripleCrown.Erdos160AndControls.erdos160_exact_transfers' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleCrown.Erdos160AndControls.erdos160_anti_substitution_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TripleCrown.Erdos160AndControls.nonvacuity_and_adversarial_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C2' depends on axioms: [propext, Quot.sound]
'Solution.solve_C3' depends on axioms: [propext, Quot.sound]
'Solution.solve_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Independent Reproduction

```bash
# 1. Build all zero-Mathlib Lean 4.36.0 modules (0 warnings, warningAsError = true)
lake build TripleCrown Challenge Solution VerifyAxioms

# 2. Fresh kernel replay on both the library umbrella and Palomar Solution
lake env leanchecker --fresh TripleCrown
lake env leanchecker --fresh Solution

# 3. Verify verbatim axiom audit and README parity
lake env lean VerifyAxioms.lean
python3 scripts/check_readme_axioms.py

# 4. Run AST-audited zero-float, zero-ast.Div exact-integer oracle + live Lean tamper test
python3 scripts/verify_triple_crown.py

# 5. Recompile the AMS-LaTeX monograph (optional, Tectonic)
tectonic -X compile paper/main.tex --outdir paper/build
```

---

## Authorship, Licensing & AI Assistance Disclosure

- **Human Author & Responsibility:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA) directed the research program, problem formulation, structural scope gates, verification standards, and final publication review.
- **AI Assistance Disclosure:** Large language model tooling assisted in drafting Lean 4 proof scripts, Python exact-integer verification oracles, and AMS-LaTeX typesetting under continuous human direction. Every formal mathematical theorem is independently machine-checked by the Lean 4.36.0 kernel (`leanchecker --fresh`) strictly within standard foundations, and every computational check is independently verified by the zero-float Python oracle.
- **Licenses:** Lean code, scripts, and workflows are licensed under **Apache-2.0** (`LICENSE`). The research monograph, figures, and documentation are licensed under **CC-BY-4.0**.
