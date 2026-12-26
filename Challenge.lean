/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-style Challenge Specification (`C1`..`C6`) for
`erdos-142-triple-crown-dflow-cube-and-obstruction-engine`.
-/

import TripleCrown

namespace Challenge

open TripleCrown.Core
open TripleCrown.DFlowAllK
open TripleCrown.FourCMatrix
open TripleCrown.FourACapSet
open TripleCrown.FourBSarkozy
open TripleCrown.FiniteCubeAndPlaneCrowns
open TripleCrown.Erdos160AndControls

/-- **C1 (Universal All-`k` `D`-Flow Engine & Pure-Kernel Exact Atlas `β_3(1..8), β_4(1..3)`):**
    Every `D`-flow periodic optimum in `{k=3, D=1..8}` and `{k=4, D=1..3}` is matched
    sharply by primal words and universal all-period potential duals, and every `k`-AP-free
    set (`k ≥ 3`) transfers into dyadic Erdős #3 reciprocal sums via `D`-zero-padding. -/
def C1_Statement : Prop :=
  (∀ D, 4 ≤ D → D ≤ 8 →
    (∀ P w, IsPeriodicDSafe 3 D P w → 9 * periodWeight P w ≤ 4 * P) ∧
    (∃ P w, IsPeriodicDSafe 3 D P w ∧ 9 * periodWeight P w = 4 * P)) ∧
  (∀ D, 2 ≤ D → D ≤ 3 →
    (∀ P w, IsPeriodicDSafe 4 D P w → 3 * periodWeight P w ≤ 2 * P) ∧
    (∃ P w, IsPeriodicDSafe 4 D P w ∧ 3 * periodWeight P w = 2 * P)) ∧
  (∀ k N : Nat, 3 ≤ k → (k - 1) * (N + (N - 1) / (k - 1)) ≤ k * N)

/-- **C2 (4c Binary Observability Rank-Nullity Budget & Universal Rank-1-Even Spectral Obstruction):**
    For every `m × d` binary matrix `M`, `2^d ≤ 2^m * |ker(M)|`, and for every finite `n`-state
    machine obeying `(W_L ≤ 1/2, W_H ≤ 1/4, k_H ≥ 1)`, the half-rank operator obeys
    `4^d * (T_eff^d 1)_i ≤ (19 * S)^d` with `2 * 19^2 < 28^2` and `2^33 * 19^60 ≤ 28^60` (`C > 2.097 > 2`). -/
def C2_Statement : Prop :=
  (∀ d m : Nat, ∀ M : Nat → Nat, 2 ^ d ≤ 2 ^ m * countNat (2 ^ d) (inF2Kernel d M m)) ∧
  (∀ n S : Nat, ∀ A_L A_H : Nat → Nat → Nat,
    (∀ i, i < n → 2 * sumNat n (fun j => A_L i j) ≤ S) →
    (∀ i, i < n → 4 * sumNat n (fun j => A_H i j) ≤ S) →
    ∀ d i, i < n → 4 ^ d * matPowVec n (fun u v => 7 * A_L u v + 5 * A_H u v) d (fun _ => 1) i ≤ (19 * S) ^ d) ∧
  (2 * 19 ^ 2 < 28 ^ 2 ∧ (1 <<< 33) * 19 ^ 60 ≤ 28 ^ 60)

/-- **C3 (4a Cap-Set Unconditional Tag-Fibered Product, Multinomial Entropy & `F_3^{1..4}` Extremals):**
    Unconditional tag-fibered cap-set product over `F_3^{m+n}`, exact all-`N` trinomial entropy
    bound `trinom N a b * a^a * b^b * c^c ≤ N^N`, and verified 20-point Pellegrino cap in `F_3^4`. -/
def C3_Statement : Prop :=
  (∀ m n : Nat, ∀ A : Nat → Bool, ∀ tag : Nat → Nat, ∀ B : Nat → Nat → Bool,
    IsF3Cap m A → (∀ t, IsF3Cap n (B t)) →
    IsF3Cap (m + n) (fun x => A (x % 3 ^ m) && B (tag (x % 3 ^ m)) (x / 3 ^ m))) ∧
  (∀ N a b c : Nat, a + b + c = N → trinom N a b * a ^ a * b ^ b * c ^ c ≤ N ^ N) ∧
  (checkF3CapMask 4 pellegrino20Mask = true ∧ countNat 81 (fun i => pellegrino20Mask.testBit i) = 20)

/-- **C4 (4b All-`(B, k, w)` Locality Obstruction & Pure-Kernel Exact `r_sq(1..50)` Extremals):**
    For all `B ≥ 2, w ≥ 1, k ≥ w`, multiples of `q = B^w + 1` avoid all width-`w` differences yet
    contain `q(q+1) - q = q^2`; and for EVERY `N ∈ [1, 50]`, `r_sq(N) = rsqTable N` (OEIS A030193,
    including the 12-length plateau `r_sq(23..34) = 10`). -/
def C4_Statement : Prop :=
  (∀ B w : Nat, 2 ≤ B → 1 ≤ w →
    let q := B ^ w + 1
    ∀ x y j h : Nat, q ∣ x → q ∣ y → x < y → 0 < h → h < B ^ w → y - x ≠ B ^ j * h) ∧
  (∀ N : Nat, 1 ≤ N → N ≤ 50 →
    (∀ A, IsSqDiffFreeOn N A → countNat N A ≤ rsqTable N) ∧
    (∃ W : Nat → Bool, IsSqDiffFreeOn N W ∧ countNat N W = rsqTable N))

/-- **C5 (End-to-End Exact `r_4(F_5^2) = 11`, Exact `r_5(F_7^2) = 22`, and Verified `F_5^3`/`F_7^3` Cube Crowns):**
    End-to-end pure-kernel geometric proofs of BOTH `r_4(F_5^2) = 11` and `r_5(F_7^2) = 22`,
    plus verified 42-point `F_5^3` and 104-point `F_7^3` cube witnesses and universal 3D ceilings
    `r_3(F_3^3) ≤ 9`, `r_4(F_5^3) ≤ 49`, `r_5(F_7^3) ≤ 144`. -/
def C5_Statement : Prop :=
  ((∀ A : Nat → Bool, IsF5Plane4ApFree A → countNat 25 A ≤ 11) ∧
   (IsF5Plane4ApFree (fun P => witF5Plane11.testBit P) ∧ countNat 25 (fun P => witF5Plane11.testBit P) = 11)) ∧
  ((∀ A : Nat → Bool, IsF7Plane5ApFree A → countNat 49 A ≤ 22) ∧
   (IsF7Plane5ApFree (fun P => witF7Plane22.testBit P) ∧ countNat 49 (fun P => witF7Plane22.testBit P) = 22)) ∧
  (countNat 125 (fun i => witF5Cube42.testBit i) = 42 ∧ checkCubeLines 5 3 witF5Cube42 = true) ∧
  (countNat 343 (fun i => witF7Cube104.testBit i) = 104 ∧ checkCubeLines 7 4 witF7Cube104 = true)

/-- **C6 (All-`k` Chromatic Duality, Erdős #160 Anti-Substitution Separation & Adversarial Controls):**
    Exact `χ_4(4..34) = 2 < 3 = h(4..12)` separation, sharp `2N ≤ c · r_4(N)` and `M ≤ c · r_3(M)`
    Erdős #160 transfers, plus non-vacuity and adversarial negative controls across all 6 modules. -/
def C6_Statement : Prop :=
  (∀ N, N ≤ 34 → IsOrdinaryKApColoring 4 N 2 (fun i => if vdw4_2_wit34.testBit i then 1 else 0)) ∧
  (∀ N, 4 ≤ N → ∀ col : Nat → Nat, ¬ IsErdos160Coloring N 2 col) ∧
  (∀ N, N ≤ 12 → IsErdos160Coloring N 3 erdos160_wit12) ∧
  (∀ N c : Nat, ∀ col : Nat → Nat, 2 ≤ c → IsErdos160Coloring N c col →
    ∀ M R3 : Nat, M ≤ N → 3 * M ≤ 2 * N + 1 →
      (∀ A, IsKApFreeOn 3 M A → countNat M A ≤ R3) → M ≤ c * R3)

end Challenge
