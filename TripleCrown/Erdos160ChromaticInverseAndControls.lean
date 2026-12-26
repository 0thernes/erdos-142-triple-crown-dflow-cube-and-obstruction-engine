/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Module 6: All-k Chromatic-Density Duality (chi_k * r_k >= N) & VdW Inverse,
Erdos #160 Rainbow-4-AP vs Ordinary chi_4 Anti-Substitution Separation
(h(4..12) = 3 vs chi_4(4..34) = 2, sharp 2*N <= c*r_4(N) pairwise-union bound,
and exact M <= h(N)*r_3(M) transfer for 3M <= 2N+1), plus Comprehensive
Non-Vacuity & Adversarial Controls across all 6 Modules (zero Mathlib, Lean 4.36.0).
-/

import TripleCrown.Core
import TripleCrown.DFlowAllKAndExactAtlas
import TripleCrown.FourCMatrixObstructionAndBudgets
import TripleCrown.FourACapSetOuterAssemblyAndDichotomy
import TripleCrown.FourBSarkozyLocalityAndExactExtremals
import TripleCrown.ExactFiniteCubeAndPlaneCrowns

namespace TripleCrown.Erdos160AndControls

open TripleCrown.Core
open TripleCrown.DFlowAllK
open TripleCrown.FourCMatrix
open TripleCrown.FourACapSet
open TripleCrown.FourBSarkozy
open TripleCrown.FiniteCubeAndPlaneCrowns

/-! ### Part 1: Universal All-`k` Chromatic-Density Duality & Van der Waerden Inverse -/

/-- A coloring `col : Nat → Nat` of `[0, N)` using colors `< r` avoids monochromatic `k`-APs. -/
def IsOrdinaryKApColoring (k N r : Nat) (col : Nat → Nat) : Prop :=
  (∀ x, x < N → col x < r) ∧
  (∀ a d : Nat, 0 < d → a + (k - 1) * d < N →
    ∃ t : Nat, t < k ∧ col (a + t * d) ≠ col a)

/-- Color class indicator `C_c(x) := (col x == c)`. -/
def colorClass (col : Nat → Nat) (c : Nat) : Nat → Bool :=
  fun x => col x == c

/-- Exact partition identity: summing sizes of all `r` color classes on `[0, N)` equals `N`. -/
theorem sum_colorClasses_eq_N {N r : Nat} {col : Nat → Nat}
    (hrange : ∀ x, x < N → col x < r) :
    sumNat r (fun c => countNat N (colorClass col c)) = N := by
  unfold countNat colorClass
  rw [sumNat_swap]
  have h1 : ∀ x, x < N → sumNat r (fun c => if (col x == c) = true then 1 else 0) = 1 := by
    intro x hx
    have hlt := hrange x hx
    have hrew : sumNat r (fun c => if (col x == c) = true then 1 else 0) =
        sumNat r (fun c => if c = col x then 1 else 0) := by
      apply sumNat_congr; intro c _
      by_cases h : c = col x
      · subst h; simp
      · have hne : (col x == c) = false := beq_false_of_ne (fun e => h e.symm)
        simp [h, hne]
    rw [hrew]
    have hdelta : ∀ (m target : Nat), target < m → sumNat m (fun c => if c = target then 1 else 0) = 1 := by
      intro m target ht
      induction m with
      | zero => omega
      | succ k ih =>
        simp only [sumNat]
        by_cases htk : target = k
        · subst htk
          have hz : sumNat target (fun c => if c = target then 1 else 0) = 0 := by
            have hc : sumNat target (fun c => if c = target then 1 else 0) = sumNat target (fun _ => 0) := by
              apply sumNat_congr; intro c hc; simp [show ¬ (c = target) by omega]
            rw [hc, sumNat_const, Nat.mul_zero]
          rw [hz]; simp
        · rw [ih (by omega)]; simp [show ¬ (k = target) by omega]
    exact hdelta r (col x) hlt
  rw [sumNat_congr h1, sumNat_const, Nat.mul_one]

/-- **Theorem 6.1 (Universal All-`k` Chromatic-Density Duality `χ_k(N) * r_k(N) ≥ N` & VdW Inverse):**
    For EVERY `k ≥ 2`, `N ≥ 1`, `r ≥ 1`, and ANY uniform `k`-AP-free extremal ceiling `R`
    (`∀ A, IsKApFreeOn k N A → |A| ≤ R`):
    1. Every ordinary `r`-coloring of `[0, N)` avoiding monochromatic `k`-APs has every color
       class `k`-AP-free, hence **`N ≤ r * R`**!
    2. Contrapositively (Van der Waerden upper bridge): if `r * R < N`, then NO `r`-coloring
       of `[0, N)` can avoid monochromatic `k`-APs (so `W(k, r) ≤ N` and `χ_k(N) > r`). -/
theorem chromatic_density_duality_all_k {k N r R : Nat}
    (hk : 2 ≤ k)
    (hR : ∀ A : Nat → Bool, IsKApFreeOn k N A → countNat N A ≤ R) :
    (∀ col : Nat → Nat, IsOrdinaryKApColoring k N r col → N ≤ r * R) ∧
    (r * R < N → ∀ col : Nat → Nat, ¬ IsOrdinaryKApColoring k N r col) := by
  have hmain : ∀ col : Nat → Nat, IsOrdinaryKApColoring k N r col → N ≤ r * R := by
    intro col ⟨hrange, hnomono⟩
    have hclass_free : ∀ c, c < r → IsKApFreeOn k N (colorClass col c) := by
      intro c _ a d hd hlt
      by_cases ha : col a = c
      · obtain ⟨t, ht, hne⟩ := hnomono a d hd hlt
        refine ⟨t, ht, ?_⟩
        unfold colorClass; exact beq_false_of_ne (by omega)
      · refine ⟨0, by omega, ?_⟩
        unfold colorClass; simp [beq_false_of_ne ha]
    have hle : sumNat r (fun c => countNat N (colorClass col c)) ≤ sumNat r (fun _ => R) :=
      sumNat_le_sumNat (fun c hc => hR (colorClass col c) (hclass_free c hc))
    rw [sum_colorClasses_eq_N hrange, sumNat_const] at hle
    exact hle
  exact ⟨hmain, fun hlt col hcol => by have := hmain col hcol; omega⟩

/-! ### Part 2: Erdős #160 (≥ 3 Colors per 4-AP) Exact Transfers & Anti-Substitution Separation -/

/-- Exact literal predicate for Erdős Problem #160 (`h(N)`):
    a `c`-coloring `col` of `[0, N)` such that EVERY nontrivial 4-AP `(a, a+d, a+2d, a+3d)`
    inside `[0, N)` contains **at least 3 pairwise distinct colors**! -/
def IsErdos160Coloring (N c : Nat) (col : Nat → Nat) : Prop :=
  (∀ x, x < N → col x < c) ∧
  (∀ a d : Nat, 0 < d → a + 3 * d < N →
    ∃ i j k : Nat, i < 4 ∧ j < 4 ∧ k < 4 ∧
      col (a + i * d) ≠ col (a + j * d) ∧
      col (a + i * d) ≠ col (a + k * d) ∧
      col (a + j * d) ≠ col (a + k * d))

/-- **Theorem 6.2 (Exact Erdős #160 Pairwise-Union (`2N ≤ c · r_4(N)`) & `r_3` (`M ≤ c · r_3(M)`) Transfers):**
    For EVERY `N ≥ 1`, `c ≥ 2`, and EVERY Erdős #160 `c`-coloring `col` of `[0, N)`:
    1. **Subsumes ordinary `χ_4`:** `col` is automatically an ordinary 4-AP coloring (`χ_4(N) ≤ h(N)`).
    2. **Sharp Factor-of-2 Pairwise-Union Upgrade (`2 * N ≤ c * r_4(N)`):** Every union of two distinct
       color classes `C_{c1} ∪ C_{c2}` is strictly 4-AP-free on `[0, N)` (since any 4-AP inside it would
       use at most 2 colors!), hence if `∀ A, IsKApFreeOn 4 N A → |A| ≤ R4`, then **`2 * N ≤ c * R4`**!
    3. **Exact `r_3` Transfer (`M ≤ c * r_3(M)` whenever `3 * M ≤ 2 * N + 1`):** Every single color class
       `C_x` is strictly **3-AP-free** on `[0, M)` (because any 3-AP `a, a+d, a+2d < M` automatically satisfies
       `a + 3d < N`, forcing `(a, a+d, a+2d, a+3d)` to use `≤ 2` colors, contradiction!), hence if
       `∀ A, IsKApFreeOn 3 M A → |A| ≤ R3`, then **`M ≤ c * R3`**! -/
theorem erdos160_exact_transfers {N c : Nat} {col : Nat → Nat}
    (hc : 2 ≤ c) (h160 : IsErdos160Coloring N c col) :
    IsOrdinaryKApColoring 4 N c col ∧
    (∀ R4 : Nat, (∀ A, IsKApFreeOn 4 N A → countNat N A ≤ R4) → 2 * N ≤ c * R4) ∧
    (∀ M R3 : Nat, M ≤ N → 3 * M ≤ 2 * N + 1 →
      (∀ A, IsKApFreeOn 3 M A → countNat M A ≤ R3) → M ≤ c * R3) := by
  obtain ⟨hrange, h3col⟩ := h160
  refine ⟨⟨hrange, ?_⟩, ?_, ?_⟩
  · intro a d hd hlt
    obtain ⟨i, j, k, hi, hj, hk, hij, _, _⟩ := h3col a d hd hlt
    by_cases hia : col (a + i * d) = col a
    · exact ⟨j, hj, fun hja => hij (by omega)⟩
    · exact ⟨i, hi, hia⟩
  · intro R4 hR4
    -- Every union C_{c1} ∪ C_{c2} (c1 ≠ c2) is 4-AP-free on [0, N)!
    have hunion_free : ∀ c1 c2 : Nat, c1 < c → c2 < c → c1 ≠ c2 →
        IsKApFreeOn 4 N (fun x => colorClass col c1 x || colorClass col c2 x) := by
      intro c1 c2 _ _ _ a d hd hlt
      obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := h3col a d hd hlt
      -- Among 3 pairwise distinct values col(a+i*d), col(a+j*d), col(a+k*d), at least one is neither c1 nor c2!
      by_cases hi12 : col (a + i * d) = c1 ∨ col (a + i * d) = c2
      · by_cases hj12 : col (a + j * d) = c1 ∨ col (a + j * d) = c2
        · refine ⟨k, hk, ?_⟩
          have hk1 : col (a + k * d) ≠ c1 := by omega
          have hk2 : col (a + k * d) ≠ c2 := by omega
          unfold colorClass; simp [beq_false_of_ne hk1, beq_false_of_ne hk2]
        · refine ⟨j, hj, ?_⟩
          have hj1 : col (a + j * d) ≠ c1 := fun h => hj12 (Or.inl h)
          have hj2 : col (a + j * d) ≠ c2 := fun h => hj12 (Or.inr h)
          unfold colorClass; simp [beq_false_of_ne hj1, beq_false_of_ne hj2]
      · refine ⟨i, hi, ?_⟩
        have hi1 : col (a + i * d) ≠ c1 := fun h => hi12 (Or.inl h)
        have hi2 : col (a + i * d) ≠ c2 := fun h => hi12 (Or.inr h)
        unfold colorClass; simp [beq_false_of_ne hi1, beq_false_of_ne hi2]
    -- For c1 ≠ c2, |C_{c1}| + |C_{c2}| = |C_{c1} ∪ C_{c2}| ≤ R4!
    have hpair_le : ∀ c1 c2 : Nat, c1 < c → c2 < c → c1 ≠ c2 →
        countNat N (colorClass col c1) + countNat N (colorClass col c2) ≤ R4 := by
      intro c1 c2 hc1 hc2 hne
      have hdisj : countNat N (colorClass col c1) + countNat N (colorClass col c2) =
          countNat N (fun x => colorClass col c1 x || colorClass col c2 x) := by
        unfold countNat colorClass
        rw [← sumNat_add]
        apply sumNat_congr; intro x _
        by_cases h1 : col x = c1
        · simp [h1, hne]
        · have h1f : (col x == c1) = false := beq_false_of_ne h1
          by_cases h2 : col x = c2
          · simp [h2, hne.symm]
          · have h2f : (col x == c2) = false := beq_false_of_ne h2
            simp [h1f, h2f]
      rw [hdisj]
      exact hR4 _ (hunion_free c1 c2 hc1 hc2 hne)
    -- Sum (|C_{c1}| + |C_{c2}|) over all c1 ≠ c2 < c:
    -- LHS = 2 * (c - 1) * N, RHS ≤ c * (c - 1) * R4!
    have hdouble_le : sumNat c (fun c1 => sumNat c (fun c2 =>
        if c1 ≠ c2 then countNat N (colorClass col c1) + countNat N (colorClass col c2) else 0)) ≤
        sumNat c (fun c1 => sumNat c (fun c2 => if c1 ≠ c2 then R4 else 0)) := by
      apply sumNat_le_sumNat; intro c1 hc1
      apply sumNat_le_sumNat; intro c2 hc2
      split
      · exact hpair_le c1 c2 hc1 hc2 ‹_›
      · exact Nat.le_refl 0
    have hcount_offdiag : ∀ (m val : Nat),
        sumNat m (fun i => sumNat m (fun j => if i ≠ j then val else 0)) = m * ((m - 1) * val) := by
      intro m val
      have hrow : ∀ i, i < m → sumNat m (fun j => if i ≠ j then val else 0) = (m - 1) * val := by
        intro i hi
        have htot : sumNat m (fun j => if i ≠ j then val else 0) +
            sumNat m (fun j => if j = i then val else 0) = m * val := by
          rw [← sumNat_add]
          have hc : sumNat m (fun j => (if i ≠ j then val else 0) + (if j = i then val else 0)) =
              sumNat m (fun _ => val) := by
            apply sumNat_congr; intro j _
            by_cases hji : j = i
            · subst hji; simp
            · have hne : i ≠ j := fun e => hji e.symm
              simp [hji, hne]
          rw [hc, sumNat_const]
        have hdelta : ∀ (k target : Nat), target < k →
            sumNat k (fun j => if j = target then val else 0) = val := by
          intro k target ht; induction k with
          | zero => omega
          | succ r ihr =>
            simp only [sumNat]
            by_cases htr : target = r
            · subst htr
              have hz : sumNat target (fun j => if j = target then val else 0) = 0 := by
                have hc : sumNat target (fun j => if j = target then val else 0) = sumNat target (fun _ => 0) := by
                  apply sumNat_congr; intro j hj; simp [show ¬ (j = target) by omega]
                rw [hc, sumNat_const, Nat.mul_zero]
              rw [hz]; simp
            · rw [ihr (by omega)]; simp [show ¬ (r = target) by omega]
        rw [hdelta m i hi] at htot
        have hmul : (m - 1) * val + val = m * val := by
          cases m with
          | zero => omega
          | succ m' => rw [Nat.add_sub_cancel, Nat.succ_mul]
        omega
      rw [sumNat_congr hrow, sumNat_const]
    have hLHS : sumNat c (fun c1 => sumNat c (fun c2 =>
        if c1 ≠ c2 then countNat N (colorClass col c1) + countNat N (colorClass col c2) else 0)) =
        2 * ((c - 1) * N) := by
      have hsplit : sumNat c (fun c1 => sumNat c (fun c2 =>
          if c1 ≠ c2 then countNat N (colorClass col c1) + countNat N (colorClass col c2) else 0)) =
          sumNat c (fun c1 => sumNat c (fun c2 => if c1 ≠ c2 then countNat N (colorClass col c1) else 0)) +
          sumNat c (fun c1 => sumNat c (fun c2 => if c1 ≠ c2 then countNat N (colorClass col c2) else 0)) := by
        rw [← sumNat_add]; apply sumNat_congr; intro c1 _
        rw [← sumNat_add]; apply sumNat_congr; intro c2 _
        by_cases h : c1 ≠ c2 <;> simp [h]
      have hpart1 : sumNat c (fun c1 => sumNat c (fun c2 => if c1 ≠ c2 then countNat N (colorClass col c1) else 0)) =
          (c - 1) * N := by
        have hrow : ∀ c1, c1 < c →
            sumNat c (fun c2 => if c1 ≠ c2 then countNat N (colorClass col c1) else 0) =
            (c - 1) * countNat N (colorClass col c1) := by
          intro c1 hc1
          have htot : sumNat c (fun c2 => if c1 ≠ c2 then countNat N (colorClass col c1) else 0) +
              sumNat c (fun c2 => if c2 = c1 then countNat N (colorClass col c1) else 0) =
              c * countNat N (colorClass col c1) := by
            rw [← sumNat_add]
            have hcc : sumNat c (fun c2 => (if c1 ≠ c2 then countNat N (colorClass col c1) else 0) +
                (if c2 = c1 then countNat N (colorClass col c1) else 0)) =
                sumNat c (fun _ => countNat N (colorClass col c1)) := by
              apply sumNat_congr; intro c2 _
              by_cases h21 : c2 = c1
              · subst h21; simp
              · have hne : c1 ≠ c2 := fun e => h21 e.symm; simp [h21, hne]
            rw [hcc, sumNat_const]
          have hd : ∀ (k target val : Nat), target < k →
              sumNat k (fun j => if j = target then val else 0) = val := by
            intro k target val ht; induction k with
            | zero => omega
            | succ r ihr =>
              simp only [sumNat]
              by_cases htr : target = r
              · subst htr
                have hz : sumNat target (fun j => if j = target then val else 0) = 0 := by
                  have hc' : sumNat target (fun j => if j = target then val else 0) = sumNat target (fun _ => 0) := by
                    apply sumNat_congr; intro j hj; simp [show ¬ (j = target) by omega]
                  rw [hc', sumNat_const, Nat.mul_zero]
                rw [hz]; simp
              · rw [ihr (by omega)]; simp [show ¬ (r = target) by omega]
          rw [hd c c1 _ hc1] at htot
          have hmul : (c - 1) * countNat N (colorClass col c1) + countNat N (colorClass col c1) =
              c * countNat N (colorClass col c1) := by
            cases c with | zero => omega | succ c' => rw [Nat.add_sub_cancel, Nat.succ_mul]
          omega
        rw [sumNat_congr hrow, sumNat_mul_left, sum_colorClasses_eq_N hrange]
      have hpart2 : sumNat c (fun c1 => sumNat c (fun c2 => if c1 ≠ c2 then countNat N (colorClass col c2) else 0)) =
          (c - 1) * N := by
        rw [sumNat_swap]
        have hsym : sumNat c (fun c2 => sumNat c (fun c1 => if c1 ≠ c2 then countNat N (colorClass col c2) else 0)) =
            sumNat c (fun c2 => sumNat c (fun c1 => if c2 ≠ c1 then countNat N (colorClass col c2) else 0)) := by
          apply sumNat_congr; intro c2 _; apply sumNat_congr; intro c1 _
          by_cases h : c1 = c2
          · subst h; simp
          · have h1 : c1 ≠ c2 := h; have h2 : c2 ≠ c1 := fun e => h e.symm; simp [h1, h2]
        rw [hsym]; exact hpart1
      rw [hsplit, hpart1, hpart2, Nat.two_mul]
    rw [hLHS, hcount_offdiag c R4] at hdouble_le
    have hc1_pos : 0 < c - 1 := by omega
    have hL : (c - 1) * (2 * N) = 2 * ((c - 1) * N) := by ac_rfl
    have hR : (c - 1) * (c * R4) = c * ((c - 1) * R4) := by ac_rfl
    rw [← hL, ← hR] at hdouble_le
    exact Nat.le_of_mul_le_mul_left hdouble_le hc1_pos
  · intro M R3 hMN h3M hR3
    -- Every color class C_x is strictly 3-AP-free on [0, M)!
    have hclass3 : ∀ x, x < c → IsKApFreeOn 3 M (colorClass col x) := by
      intro x _ a d hd hltM
      have ha3d : a + 3 * d < N := by omega
      obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := h3col a d hd ha3d
      -- Among {i, j, k} ⊂ {0, 1, 2, 3} with pairwise distinct colors, at least TWO lie in {0, 1, 2},
      -- and at least ONE of those two has color ≠ x!
      have hex_lt3 : ∃ t, t < 3 ∧ col (a + t * d) ≠ x := by
        by_cases h0 : col (a + 0 * d) = x
        · by_cases h1 : col (a + 1 * d) = x
          · by_cases h2 : col (a + 2 * d) = x
            · exfalso
              -- All of t=0,1,2 have color x, so among i,j,k ∈ {0,1,2,3} at least two are in {0,1,2} -> same color x!
              have hval : ∀ t, t < 4 → t ≠ 3 → col (a + t * d) = x := by
                intro t ht4 ht3
                have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
                rcases hcases with rfl | rfl | rfl <;> assumption
              by_cases hi3 : i = 3
              · subst hi3
                have hj3 : j ≠ 3 := fun e => by subst e; exact hij rfl
                have hk3 : k ≠ 3 := fun e => by subst e; exact hik rfl
                exact hjk (by rw [hval j hj hj3, hval k hk hk3])
              · by_cases hj3 : j = 3
                · subst hj3
                  have hk3 : k ≠ 3 := fun e => by subst e; exact hjk rfl
                  exact hik (by rw [hval i hi hi3, hval k hk hk3])
                · exact hij (by rw [hval i hi hi3, hval j hj hj3])
            · exact ⟨2, by omega, h2⟩
          · exact ⟨1, by omega, h1⟩
        · exact ⟨0, by omega, h0⟩
      obtain ⟨t, ht3, hne⟩ := hex_lt3
      exact ⟨t, ht3, by unfold colorClass; exact beq_false_of_ne hne⟩
    have hle : sumNat c (fun x => countNat M (colorClass col x)) ≤ sumNat c (fun _ => R3) :=
      sumNat_le_sumNat (fun x hx => hR3 (colorClass col x) (hclass3 x hx))
    have hsumM := sum_colorClasses_eq_N (N := M) (r := c) (col := col) (fun y hy => hrange y (by omega))
    rw [hsumM, sumNat_const] at hle
    exact hle

/-! ### Part 3: Exact Finite Anti-Substitution Separation (`χ_4(4..34) = 2` vs `h(4..12) = 3`) -/

/-- Exact `W(4, 2) - 1 = 34` 2-coloring bitmask avoiding monochromatic 4-APs on `[0, 34)`. -/
def vdw4_2_wit34 : Nat := 0x3712e25c4

/-- Explicit 12-element Erdős #160 3-coloring on `[0, 12)` (`[0,0,1,2,1,0,2,1,0,1,2,2]`). -/
def erdos160_wit12 (i : Nat) : Nat :=
  match i with
  | 0 | 1 | 5 | 8 => 0
  | 2 | 4 | 7 | 9 => 1
  | _ => 2

/-- **Theorem 6.3 (Exact Pure-Kernel Erdős #160 vs Ordinary `χ_4` Anti-Substitution Separation):**
    Establishes formally that ordinary 4-AP chromatic number `χ_4` CANNOT substitute for Erdős #160 `h(N)`:
    1. **Ordinary `χ_4(N) ≤ 2` for ALL `N ≤ 34`:** `vdw4_2_wit34` is a valid 2-coloring of `[0, 34)`
       avoiding monochromatic 4-APs (sharp at Van der Waerden `W(4, 2) - 1 = 34`!).
    2. **Erdős #160 `h(N) ≥ 3` ALREADY for ALL `N ≥ 4`:** No 2-coloring of `[0, N)` (`N ≥ 4`)
       can satisfy Erdős #160 (pigeonhole on the 4-AP `(0, 1, 2, 3)`!).
    3. **Erdős #160 `h(N) ≤ 3` for ALL `N ≤ 12`:** `erdos160_wit12` is a verified 3-coloring of `[0, 12)`
       where EVERY nontrivial 4-AP uses all 3 colors `{0, 1, 2}`!
    Together, `χ_4(N) = 2 < 3 = h(N)` for ALL `N ∈ [4, 12]`! -/
theorem erdos160_anti_substitution_separation :
    (∀ N, N ≤ 34 → IsOrdinaryKApColoring 4 N 2 (fun i => if vdw4_2_wit34.testBit i then 1 else 0)) ∧
    (∀ N, 4 ≤ N → ∀ col : Nat → Nat, ¬ IsErdos160Coloring N 2 col) ∧
    (∀ N, N ≤ 12 → IsErdos160Coloring N 3 erdos160_wit12) := by
  have hchk34 : ((List.range 34).all fun a => (List.range 12).all fun d0 =>
      let d := d0 + 1
      if a + 3 * d < 34 then
        let c0 := vdw4_2_wit34.testBit a
        !(vdw4_2_wit34.testBit (a + d) == c0 &&
          vdw4_2_wit34.testBit (a + 2 * d) == c0 &&
          vdw4_2_wit34.testBit (a + 3 * d) == c0)
      else true) = true := by decide
  have hchk12 : ((List.range 12).all fun a => (List.range 4).all fun d0 =>
      let d := d0 + 1
      if a + 3 * d < 12 then
        let c0 := erdos160_wit12 a
        let c1 := erdos160_wit12 (a + d)
        let c2 := erdos160_wit12 (a + 2 * d)
        let c3 := erdos160_wit12 (a + 3 * d)
        let hit0 := (c0 == 0) || (c1 == 0) || (c2 == 0) || (c3 == 0)
        let hit1 := (c0 == 1) || (c1 == 1) || (c2 == 1) || (c3 == 1)
        let hit2 := (c0 == 2) || (c1 == 2) || (c2 == 2) || (c3 == 2)
        hit0 && hit1 && hit2
      else true) = true := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro N hN34
    refine ⟨fun x _ => by dsimp only; split <;> omega, ?_⟩
    intro a d hd hlt
    have ha34 : a < 34 := by omega
    have hd12 : d - 1 < 12 := by omega
    have hp := ((List.all_eq_true.mp hchk34) a (List.mem_range.mpr ha34)
      |> List.all_eq_true.mp) (d - 1) (List.mem_range.mpr hd12)
    have hdeq : d - 1 + 1 = d := by omega
    have hlt34 : a + 3 * d < 34 := by omega
    dsimp only at hp
    rw [hdeq] at hp
    simp only [hlt34, ↓reduceIte, Bool.not_eq_true'] at hp
    by_cases h1 : vdw4_2_wit34.testBit (a + d) = vdw4_2_wit34.testBit a
    · by_cases h2 : vdw4_2_wit34.testBit (a + 2 * d) = vdw4_2_wit34.testBit a
      · by_cases h3 : vdw4_2_wit34.testBit (a + 3 * d) = vdw4_2_wit34.testBit a
        · simp [h1, h2, h3] at hp
        · exact ⟨3, by omega, by cases ha : vdw4_2_wit34.testBit a <;> cases hb : vdw4_2_wit34.testBit (a + 3 * d) <;> simp_all⟩
      · exact ⟨2, by omega, by cases ha : vdw4_2_wit34.testBit a <;> cases hb : vdw4_2_wit34.testBit (a + 2 * d) <;> simp_all⟩
    · exact ⟨1, by omega, by
        have h1' : a + 1 * d = a + d := by omega
        rw [h1']; cases ha : vdw4_2_wit34.testBit a <;> cases hb : vdw4_2_wit34.testBit (a + d) <;> simp_all⟩
  · intro N hN4 col ⟨hrange, h3col⟩
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := h3col 0 1 (by omega) (by omega)
    have hi2 := hrange (0 + i * 1) (by omega)
    have hj2 := hrange (0 + j * 1) (by omega)
    have hk2 := hrange (0 + k * 1) (by omega)
    omega
  · intro N hN12
    refine ⟨fun x _ => by unfold erdos160_wit12; split <;> omega, ?_⟩
    intro a d hd hlt
    have ha12 : a < 12 := by omega
    have hd4 : d - 1 < 4 := by omega
    have hp := ((List.all_eq_true.mp hchk12) a (List.mem_range.mpr ha12)
      |> List.all_eq_true.mp) (d - 1) (List.mem_range.mpr hd4)
    have hdeq : d - 1 + 1 = d := by omega
    have hlt12 : a + 3 * d < 12 := by omega
    dsimp only at hp
    rw [hdeq] at hp
    simp only [hlt12, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨h0, h1⟩, h2⟩ := hp
    have hex : ∀ c : Nat,
        (((erdos160_wit12 a = c ∨ erdos160_wit12 (a + d) = c) ∨ erdos160_wit12 (a + 2 * d) = c) ∨
          erdos160_wit12 (a + 3 * d) = c) →
        ∃ idx, idx < 4 ∧ erdos160_wit12 (a + idx * d) = c := by
      intro c hor
      rcases hor with ((e | e) | e) | e
      · exact ⟨0, by omega, by simpa using e⟩
      · exact ⟨1, by omega, by simpa using e⟩
      · exact ⟨2, by omega, e⟩
      · exact ⟨3, by omega, e⟩
    obtain ⟨i, hi, hci⟩ := hex 0 h0
    obtain ⟨j, hj, hcj⟩ := hex 1 h1
    obtain ⟨k, hk, hck⟩ := hex 2 h2
    exact ⟨i, j, k, hi, hj, hk, by omega, by omega, by omega⟩

/-! ### Part 4: Comprehensive Non-Vacuity & Adversarial Controls across All 6 Modules -/

/-- **Theorem 6.4 (Non-Vacuity & Adversarial Negative Controls across All 6 Modules):**
    Confirms every major predicate is simultaneously:
    1. **Non-vacuous** (witnessed by concrete valid mathematical objects), AND
    2. **Adversarially sound** (rejects tampered/invalid objects with formal `false` / `¬` proofs):
       - Module 1: Rejects tighter fake potential dual `4/10` on `pot_3_4` (`checkPotentialDual 3 4 4 10 pot_3_4 = false`).
       - Module 2: Rejects sub-2 claim at `λ = 707106/1000000` (`¬ (1000000^2 < 2 * 707106^2)`).
       - Module 3: Rejects collinear line `{0, 1, 2}` as a cap set (`checkF3CapMask 2 0x7 = false`).
       - Module 4: Rejects `{0, 1}` as square-difference-free mod 5 (`checkModSqFree 5 0x3 = false`, diff `1^2`).
       - Module 5: Rejects a 4-point line `{0, 1, 2, 3}` in `F_5^3` (`checkCubeLines 5 3 0xf = false`).
       - Module 6: Rejects monochromatic 2-coloring of `[0, 4)` as Erdős #160 (`¬ IsErdos160Coloring 4 2 (fun _ => 0)`). -/
theorem nonvacuity_and_adversarial_controls :
    (checkPotentialDual 3 4 4 9 pot_3_4 = true ∧ checkPotentialDual 3 4 4 10 pot_3_4 = false) ∧
    (2 * 707107 ^ 2 > 1000000 ^ 2 ∧ ¬ (2 * 707106 ^ 2 > 1000000 ^ 2)) ∧
    (checkF3CapMask 4 pellegrino20Mask = true ∧ checkF3CapMask 2 0x7 = false) ∧
    (checkModSqFree 5 0x5 = true ∧ checkModSqFree 5 0x3 = false) ∧
    (checkCubeLines 5 3 witF5Cube42 = true ∧ checkCubeLines 5 3 0xf = false) ∧
    (IsErdos160Coloring 12 3 erdos160_wit12 ∧ ¬ IsErdos160Coloring 4 2 (fun _ => 0)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    erdos160_anti_substitution_separation.2.2 12 (Nat.le_refl 12),
    erdos160_anti_substitution_separation.2.1 4 (Nat.le_refl 4) (fun _ => 0)⟩

end TripleCrown.Erdos160AndControls
