/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Core exact arithmetic, finite summation, and bitmask utilities for
`erdos-142-triple-crown-dflow-cube-and-obstruction-engine` (zero Mathlib, Lean 4.36.0).
-/

namespace TripleCrown.Core

/-- Exact finite sum `∑_{i=0}^{n-1} f i` over `Nat`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_zero (f : Nat → Nat) : sumNat 0 f = 0 := rfl

theorem sumNat_succ (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_le_sumNat {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat, ih]
    omega

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.add_mul]

theorem sumNat_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [← Nat.add_assoc, sumNat, ih, sumNat]
    omega

theorem sumNat_shift_succ (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ (k + 1), ih, sumNat_succ k (fun i => f (i + 1))]
    omega

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat]
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumNat]
      rw [← ih]
  | succ k ih =>
    simp only [sumNat, ih]
    rw [← sumNat_add]

theorem sumNat_le_of_mem {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    f i ≤ sumNat n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases h : i = k
    · subst h; omega
    · have hk : i < k := by omega
      have h1 := ih hk
      omega

/-- Discrete pigeonhole / averaging principle over `sumNat`:
    if `n > 0`, there exists `i < n` with `n * f i ≥ sumNat n f`. -/
theorem exists_ge_avg_nat (n : Nat) (hn : 0 < n) (f : Nat → Nat) :
    ∃ i, i < n ∧ sumNat n f ≤ n * f i := by
  have hmax : ∀ m, 0 < m → ∃ i, i < m ∧ ∀ j, j < m → f j ≤ f i := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        refine ⟨0, Nat.zero_lt_one, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        rw [hj0]
        exact Nat.le_refl _
      · obtain ⟨i, hi, hmax_k⟩ := ih (by omega)
        by_cases hcmp : f i ≤ f k
        · refine ⟨k, Nat.lt_succ_self k, fun j hj => ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact Nat.le_refl _
          · exact Nat.le_trans (hmax_k j (by omega)) hcmp
        · refine ⟨i, Nat.lt_succ_of_lt hi, fun j hj => ?_⟩
          by_cases hjk : j = k
          · subst hjk; omega
          · exact hmax_k j (by omega)
  obtain ⟨i, hi, hge⟩ := hmax n hn
  refine ⟨i, hi, ?_⟩
  have hle : sumNat n f ≤ sumNat n (fun _ => f i) := sumNat_le_sumNat (fun j hj => hge j hj)
  rwa [sumNat_const] at hle

/-- Sum of squares of nonnegative integers is bounded by the square of their sum. -/
theorem sumNat_sq_le_sq_sumNat (n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f i * f i) ≤ sumNat n f * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat]
    have h1 : (sumNat k f + f k) * (sumNat k f + f k) =
        sumNat k f * sumNat k f + (sumNat k f * f k + sumNat k f * f k) + f k * f k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (f k) (sumNat k f)]
      omega
    rw [h1]
    omega

/-- Exact Nat Cauchy-Schwarz: `(∑ a_i b_i)^2 ≤ (∑ a_i^2) * (∑ b_i^2)`. -/
theorem cauchy_schwarz_nat (n : Nat) (a b : Nat → Nat) :
    sumNat n (fun i => a i * b i) * sumNat n (fun i => a i * b i) ≤
    sumNat n (fun i => a i * a i) * sumNat n (fun i => b i * b i) := by
  have hpair : ∀ x y u v : Nat, 2 * (x * u) * (y * v) ≤ x * x * (v * v) + y * y * (u * u) := by
    intro x y u v
    have h : 0 ≤ ((x * v : Int) - (y * u : Int)) * ((x * v : Int) - (y * u : Int)) := by
      by_cases hs : (0 : Int) ≤ (x * v : Int) - (y * u : Int)
      · exact Int.mul_nonneg hs hs
      · have hs' : (x * v : Int) - (y * u : Int) ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos hs' hs'
    have e1 : ((x * v : Int) - (y * u : Int)) * ((x * v : Int) - (y * u : Int)) =
        (x * v : Int) * (x * v) - (x * v) * (y * u) - ((y * u) * (x * v) - (y * u) * (y * u)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e2 : (x * v : Int) * (x * v) = (x : Int) * x * ((v : Int) * v) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (v : Int) x v, Int.mul_comm (v : Int) x, Int.mul_assoc, Int.mul_assoc]
    have e3 : (y * u : Int) * (y * u) = (y : Int) * y * ((u : Int) * u) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (u : Int) y u, Int.mul_comm (u : Int) y, Int.mul_assoc, Int.mul_assoc]
    have e4 : (x * v : Int) * (y * u) = ((x : Int) * u) * ((y : Int) * v) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (v : Int) y u, Int.mul_comm (v : Int) y,
          Int.mul_assoc (y : Int) v u, Int.mul_comm (v : Int) u, ← Int.mul_assoc (y : Int) u v,
          Int.mul_comm (y : Int) u, Int.mul_assoc, Int.mul_assoc]
    have e5 : (y * u : Int) * (x * v) = ((x : Int) * u) * ((y : Int) * v) := by
      rw [Int.mul_comm, e4]
    rw [e1, e2, e3, e4, e5] at h
    have hint : ((2 * (x * u) * (y * v) : Nat) : Int) ≤
        ((x * x * (v * v) + y * y * (u * u) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      change (2 : Int) * ((x : Int) * u) * ((y : Int) * v) ≤ _
      have h2 : (2 : Int) * ((x : Int) * u) * ((y : Int) * v) =
          ((x : Int) * u) * ((y : Int) * v) + ((x : Int) * u) * ((y : Int) * v) := by
        rw [Int.mul_assoc]; omega
      rw [h2]; omega
    exact Int.ofNat_le.mp hint
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat]
    let S := sumNat k (fun i => a i * b i)
    let A := sumNat k (fun i => a i * a i)
    let B := sumNat k (fun i => b i * b i)
    let ak := a k
    let bk := b k
    have hcross : 2 * S * (ak * bk) ≤ A * (bk * bk) + B * (ak * ak) := by
      have h1 : 2 * S * (ak * bk) = sumNat k (fun i => 2 * (a i * b i) * (ak * bk)) := by
        dsimp only [S]; rw [sumNat_mul_right, sumNat_mul_left]
      have h2 : A * (bk * bk) + B * (ak * ak) =
          sumNat k (fun i => a i * a i * (bk * bk) + b i * b i * (ak * ak)) := by
        dsimp only [A, B]; rw [sumNat_add, sumNat_mul_right, sumNat_mul_right]
      rw [h1, h2]
      refine sumNat_le_sumNat fun i _ => ?_
      have hp := hpair (a i) ak (b i) bk
      have hcomm1 : b i * b i * (ak * ak) = ak * ak * (b i * b i) := Nat.mul_comm _ _
      rw [hcomm1]
      exact hp
    have hL : (S + ak * bk) * (S + ak * bk) = S * S + 2 * S * (ak * bk) + ak * bk * (ak * bk) := by
      have h2s : 2 * S * (ak * bk) = S * (ak * bk) + S * (ak * bk) := by
        rw [Nat.two_mul, Nat.add_mul]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (ak * bk) S, h2s]; omega
    have hR : (A + ak * ak) * (B + bk * bk) = A * B + A * (bk * bk) + ak * ak * B + ak * ak * (bk * bk) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hsq : ak * bk * (ak * bk) = ak * ak * (bk * bk) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc bk ak bk, Nat.mul_comm bk ak, Nat.mul_assoc, Nat.mul_assoc]
    have hcommB : ak * ak * B = B * (ak * ak) := Nat.mul_comm _ _
    change (S + ak * bk) * (S + ak * bk) ≤ (A + ak * ak) * (B + bk * bk)
    rw [hL, hR, hsq, hcommB]
    have hih : S * S ≤ A * B := ih
    omega

/-- Exact finite-count predicate `countP n p = ∑_{i<n} (if p i then 1 else 0)`. -/
def countNat (n : Nat) (p : Nat → Bool) : Nat :=
  sumNat n (fun i => if p i then 1 else 0)

theorem countNat_le (n : Nat) (p : Nat → Bool) : countNat n p ≤ n := by
  have h := sumNat_le_sumNat (n := n) (f := fun i => if p i then 1 else 0) (g := fun _ => 1)
    (fun i _ => by cases p i <;> simp)
  rwa [sumNat_const, Nat.mul_one] at h

/-- Pure-integer bit-shift powering certificate: `2^p = 1 <<< p`. -/
theorem shiftLeft_one_eq_pow2 (p : Nat) : 1 <<< p = 2 ^ p := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- Pure-integer upper log2 bracket: `b^q ≤ 2^p * a^q` (zero floats, zero `Real`). -/
def Log2UpperCert (b a p q : Nat) : Prop :=
  0 < a ∧ 0 < q ∧ b ^ q ≤ (1 <<< p) * a ^ q

/-- Exact `QRat` (nonnegative rational `num / den` with `den > 0`). -/
structure QRat where
  num : Nat
  den : Nat
  hden : 0 < den

def QRat.le (x y : QRat) : Prop := x.num * y.den ≤ y.num * x.den
def QRat.lt (x y : QRat) : Prop := x.num * y.den < y.num * x.den

def QRat.add (x y : QRat) : QRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

def QRat.mul (x y : QRat) : QRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

theorem QRat.le_trans {x y z : QRat} (h1 : x.le y) (h2 : y.le z) : x.le z := by
  unfold QRat.le at *
  have hmul : x.num * y.den * z.den ≤ y.num * x.den * z.den := Nat.mul_le_mul_right z.den h1
  have hmul2 : y.num * z.den * x.den ≤ z.num * y.den * x.den := Nat.mul_le_mul_right x.den h2
  have eq1 : y.num * x.den * z.den = y.num * z.den * x.den := by
    rw [Nat.mul_assoc, Nat.mul_comm x.den z.den, ← Nat.mul_assoc]
  have eq2 : x.num * y.den * z.den = x.num * z.den * y.den := by
    rw [Nat.mul_assoc, Nat.mul_comm y.den z.den, ← Nat.mul_assoc]
  have eq3 : z.num * y.den * x.den = z.num * x.den * y.den := by
    rw [Nat.mul_assoc, Nat.mul_comm y.den x.den, ← Nat.mul_assoc]
  rw [eq1] at hmul
  have htr := Nat.le_trans hmul hmul2
  rw [eq2, eq3] at htr
  exact Nat.le_of_mul_le_mul_right htr y.hden

theorem QRat.add_le_add {x1 x2 y1 y2 : QRat} (hx : x1.le x2) (hy : y1.le y2) :
    (x1.add y1).le (x2.add y2) := by
  unfold QRat.le QRat.add at *
  simp only []
  have h1 : x1.num * y1.den * (x2.den * y2.den) ≤ x2.num * y2.den * (x1.den * y1.den) := by
    have ha : x1.num * x2.den * (y1.den * y2.den) ≤ x2.num * x1.den * (y1.den * y2.den) :=
      Nat.mul_le_mul_right _ hx
    have eL : x1.num * y1.den * (x2.den * y2.den) = x1.num * x2.den * (y1.den * y2.den) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc y1.den x2.den y2.den, Nat.mul_comm y1.den x2.den,
          Nat.mul_assoc x2.den y1.den y2.den, ← Nat.mul_assoc]
    have eR : x2.num * y2.den * (x1.den * y1.den) = x2.num * x1.den * (y1.den * y2.den) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc y2.den x1.den y1.den, Nat.mul_comm y2.den x1.den,
          Nat.mul_assoc x1.den y2.den y1.den, Nat.mul_comm y2.den y1.den, ← Nat.mul_assoc]
    rw [eL, eR]; exact ha
  have h2 : y1.num * x1.den * (x2.den * y2.den) ≤ y2.num * x2.den * (x1.den * y1.den) := by
    have hb : y1.num * y2.den * (x1.den * x2.den) ≤ y2.num * y1.den * (x1.den * x2.den) :=
      Nat.mul_le_mul_right _ hy
    have eL : y1.num * x1.den * (x2.den * y2.den) = y1.num * y2.den * (x1.den * x2.den) := by
      rw [Nat.mul_assoc, Nat.mul_comm x2.den y2.den, ← Nat.mul_assoc x1.den y2.den x2.den,
          Nat.mul_comm x1.den y2.den, Nat.mul_assoc y2.den x1.den x2.den, ← Nat.mul_assoc]
    have eR : y2.num * x2.den * (x1.den * y1.den) = y2.num * y1.den * (x1.den * x2.den) := by
      rw [Nat.mul_assoc, Nat.mul_comm x1.den y1.den, ← Nat.mul_assoc x2.den y1.den x1.den,
          Nat.mul_comm x2.den y1.den, Nat.mul_assoc y1.den x2.den x1.den,
          Nat.mul_comm x2.den x1.den, ← Nat.mul_assoc]
    rw [eL, eR]; exact hb
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h1 h2

end TripleCrown.Core
