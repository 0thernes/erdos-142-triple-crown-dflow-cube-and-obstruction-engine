/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Module 3: 4a Cap-Set Unconditional Tag-Fibered Outer Assembly, Pure-Integer
Multinomial Weight-Entropy Bounds, General All-Modulus Codimension-1 Affine
Hyperplane Label-Extension Dichotomy (Group52 6561 = 2187 + 4374), and
Exact F_3^{1..4} Cap-Set Extremals & Pellegrino 20-Cap (zero Mathlib, Lean 4.36.0).
-/

import TripleCrown.Core

namespace TripleCrown.FourACapSet

open TripleCrown.Core

/-! ### Part 1: Unconditional Tag-Fibered Cap-Set Outer Assembly (`F_3^m × F_3^n`) -/

/-- Addition mod 3 on base-3 encoded vectors of dimension `d` (`0 ≤ x < 3^d`). -/
def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, x, y => ((x % 3 + y % 3) % 3) + 3 * f3Add d (x / 3) (y / 3)

/-- Negation mod 3 on base-3 encoded vectors of dimension `d`. -/
def f3Neg : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x => ((3 - x % 3) % 3) + 3 * f3Neg d (x / 3)

/-- Third collinear point `-(x + y)` in `F_3^d`: `(x, y, z)` is an affine line iff `z = f3Third d x y`. -/
def f3Third (d x y : Nat) : Nat := f3Neg d (f3Add d x y)

/-- A subset `A : Nat → Bool` of `[0, 3^d)` is a cap set (3-AP-free in `F_3^d`) if
    no three distinct points satisfy `f3Add d (f3Add d x y) z = 0`. -/
def IsF3Cap (d : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < 3 ^ d → y < 3 ^ d → z < 3 ^ d →
    A x = true → A y = true → A z = true →
    f3Add d (f3Add d x y) z = 0 → x = y ∧ y = z

theorem f3Add_lt (d x y : Nat) : f3Add d x y < 3 ^ d := by
  induction d generalizing x y with
  | zero => simp [f3Add]
  | succ k ih =>
    simp only [f3Add]
    have h1 : (x % 3 + y % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
    have h2 : f3Add k (x / 3) (y / 3) < 3 ^ k := ih (x / 3) (y / 3)
    rw [Nat.pow_succ]
    omega

theorem f3Add_split (m n a1 b1 a2 b2 : Nat)
    (ha1 : a1 < 3 ^ m) (ha2 : a2 < 3 ^ m) :
    f3Add (m + n) (a1 + 3 ^ m * b1) (a2 + 3 ^ m * b2) =
    f3Add m a1 a2 + 3 ^ m * f3Add n b1 b2 := by
  induction m generalizing a1 a2 with
  | zero =>
    have h1 : a1 = 0 := by simpa using ha1
    have h2 : a2 = 0 := by simpa using ha2
    subst h1; subst h2
    simp [f3Add]
  | succ k ih =>
    have hsucc : k + 1 + n = (k + n) + 1 := by omega
    rw [hsucc, f3Add, f3Add]
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod1 : (a1 + 3 ^ (k + 1) * b1) % 3 = a1 % 3 := by
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 3, Nat.add_mul_mod_self_right]
    have hmod2 : (a2 + 3 ^ (k + 1) * b2) % 3 = a2 % 3 := by
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 3, Nat.add_mul_mod_self_right]
    have hdiv1 : (a1 + 3 ^ (k + 1) * b1) / 3 = a1 / 3 + 3 ^ k * b1 := by
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 3, Nat.add_mul_div_right _ _ (by omega)]
    have hdiv2 : (a2 + 3 ^ (k + 1) * b2) / 3 = a2 / 3 + 3 ^ k * b2 := by
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 3, Nat.add_mul_div_right _ _ (by omega)]
    have ha1' : a1 / 3 < 3 ^ k := by rw [hpow] at ha1; omega
    have ha2' : a2 / 3 < 3 ^ k := by rw [hpow] at ha2; omega
    rw [hmod1, hmod2, hdiv1, hdiv2, ih (a1 / 3) (a2 / 3) ha1' ha2']
    rw [hpow, Nat.mul_add]
    have h3 : 3 * (3 ^ k * f3Add n b1 b2) = 3 * 3 ^ k * f3Add n b1 b2 := (Nat.mul_assoc _ _ _).symm
    omega

/-- **Theorem 3.1 (Unconditional Tag-Fibered Cap-Set Product Assembly over `F_3^{m+n}`):**
    For ANY dimensions `m, n : Nat`, ANY cap set `A ⊆ F_3^m`, ANY tag assignment `tag : Nat → Nat`,
    and ANY family of fiber cap sets `B : Nat → Nat → Bool` on `F_3^n` (`IsF3Cap n (B t)` for every `t`),
    the tag-fibered outer product
    `P(x) := A (x % 3^m) && B (tag (x % 3^m)) (x / 3^m)`
    is an unconditional cap set in `F_3^{m+n}` with exact cardinality
    `countNat (3^(m+n)) P = sumNat (3^m) (fun a => if A a then countNat (3^n) (B (tag a)) else 0)`!
    In particular, if every active fiber has size `≥ K`, then `|P| ≥ |A| * K`. -/
theorem tag_fibered_capset_product_3ap_free {m n : Nat}
    {A : Nat → Bool} {tag : Nat → Nat} {B : Nat → Nat → Bool}
    (hA : IsF3Cap m A)
    (hB : ∀ t, IsF3Cap n (B t)) :
    let P : Nat → Bool := fun x => A (x % 3 ^ m) && B (tag (x % 3 ^ m)) (x / 3 ^ m)
    IsF3Cap (m + n) P ∧
    countNat (3 ^ (m + n)) P =
      sumNat (3 ^ m) (fun a => if A a then countNat (3 ^ n) (B (tag a)) else 0) := by
  intro P
  have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by omega)
  have h3n_pos : 0 < 3 ^ n := Nat.pow_pos (by omega)
  refine ⟨?_, ?_⟩
  · intro x y z hx hy hz hPx hPy hPz hsum
    dsimp only [P] at hPx hPy hPz
    simp only [Bool.and_eq_true] at hPx hPy hPz
    let ax := x % 3 ^ m; let bx := x / 3 ^ m
    let ay := y % 3 ^ m; let by_ := y / 3 ^ m
    let az := z % 3 ^ m; let bz := z / 3 ^ m
    have hax : ax < 3 ^ m := Nat.mod_lt x h3m_pos
    have hay : ay < 3 ^ m := Nat.mod_lt y h3m_pos
    have haz : az < 3 ^ m := Nat.mod_lt z h3m_pos
    have hpow_add : 3 ^ (m + n) = 3 ^ m * 3 ^ n := Nat.pow_add 3 m n
    have hbx : bx < 3 ^ n := by
      have : x < 3 ^ m * 3 ^ n := by rwa [← hpow_add]
      exact (Nat.div_lt_iff_lt_mul h3m_pos).mpr (by rw [Nat.mul_comm]; exact this)
    have hby : by_ < 3 ^ n := by
      have : y < 3 ^ m * 3 ^ n := by rwa [← hpow_add]
      exact (Nat.div_lt_iff_lt_mul h3m_pos).mpr (by rw [Nat.mul_comm]; exact this)
    have hbz : bz < 3 ^ n := by
      have : z < 3 ^ m * 3 ^ n := by rwa [← hpow_add]
      exact (Nat.div_lt_iff_lt_mul h3m_pos).mpr (by rw [Nat.mul_comm]; exact this)
    have hxe : x = ax + 3 ^ m * bx := by
      have := Nat.div_add_mod x (3 ^ m); dsimp only [ax, bx]; omega
    have hye : y = ay + 3 ^ m * by_ := by
      have := Nat.div_add_mod y (3 ^ m); dsimp only [ay, by_]; omega
    have hze : z = az + 3 ^ m * bz := by
      have := Nat.div_add_mod z (3 ^ m); dsimp only [az, bz]; omega
    rw [hxe, hye, hze] at hsum
    rw [f3Add_split m n ax bx ay by_ hax hay] at hsum
    rw [f3Add_split m n (f3Add m ax ay) (f3Add n bx by_) az bz (f3Add_lt m ax ay) haz] at hsum
    have ha_zero : f3Add m (f3Add m ax ay) az = 0 := by omega
    have hb_zero : f3Add n (f3Add n bx by_) bz = 0 := by
      have hmul : 3 ^ m * f3Add n (f3Add n bx by_) bz = 0 := by omega
      rcases Nat.mul_eq_zero.mp hmul with h0 | h0
      · omega
      · exact h0
    obtain ⟨haxy, hayz⟩ := hA ax ay az hax hay haz hPx.1 hPy.1 hPz.1 ha_zero
    have hBy : B (tag ax) by_ = true := by rw [haxy]; exact hPy.2
    have hBz : B (tag ax) bz = true := by rw [haxy, hayz]; exact hPz.2
    obtain ⟨hbxy, hbyz⟩ := hB (tag ax) bx by_ bz hbx hby hbz hPx.2 hBy hBz hb_zero
    rw [hxe, hye, hze, haxy, hayz, hbxy, hbyz]
    exact ⟨rfl, rfl⟩
  · -- Cardinality: `sumNat (3^m * 3^n) f = sumNat (3^n) (fun b => sumNat (3^m) (fun a => f (a + 3^m * b)))`
    have hgrid : ∀ (M N : Nat) (g : Nat → Nat),
        sumNat (M * N) g = sumNat N (fun b => sumNat M (fun a => g (a + M * b))) := by
      intro M N g
      induction N with
      | zero => simp [sumNat]
      | succ k ih =>
        rw [Nat.mul_succ, sumNat_split, ih, sumNat_succ]
        congr 1
        apply sumNat_congr; intro a _; congr 1; omega
    unfold countNat
    rw [Nat.pow_add, hgrid (3 ^ m) (3 ^ n), sumNat_swap]
    apply sumNat_congr
    intro a ha
    by_cases hAa : A a = true
    · simp only [hAa, ↓reduceIte]
      apply sumNat_congr
      intro b _
      have hmod : (a + 3 ^ m * b) % 3 ^ m = a := by
        rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      have hdiv : (a + 3 ^ m * b) / 3 ^ m = b := by
        rw [Nat.mul_comm, Nat.add_mul_div_right _ _ h3m_pos, Nat.div_eq_of_lt ha, Nat.zero_add]
      simp only [P, hmod, hdiv, hAa, Bool.true_and]
    · have hAf : A a = false := by cases h : A a <;> simp_all
      simp only [hAf, Bool.false_eq_true, ↓reduceIte]
      have hz : sumNat (3 ^ n) (fun b => if P (a + 3 ^ m * b) = true then 1 else 0) =
          sumNat (3 ^ n) (fun _ => 0) := by
        apply sumNat_congr; intro b _
        have hmod : (a + 3 ^ m * b) % 3 ^ m = a := by
          rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
        simp only [P, hmod, hAf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hz, sumNat_const, Nat.mul_zero]

/-! ### Part 2: Pure-Integer Multinomial Weight-Entropy Theorem (All `N : Nat`) -/

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact binomial coefficient `choose n k`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ r ihr =>
    cases k with
    | zero => omega
    | succ s => simp only [binom, ihr (k := s) (by omega), ihr (k := s + 1) (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [binom, ih, binom_gt_zero (Nat.lt_succ_self k)]

/-- Exact Binomial Theorem in `Nat`: `(x + y)^n = ∑_{k=0}^n binom n k * x^k * y^(n - k)`. -/
theorem binomial_theorem_nat (x y n : Nat) :
    (x + y) ^ n = sumNat (n + 1) (fun k => binom n k * x ^ k * y ^ (n - k)) := by
  induction n with
  | zero => simp [sumNat, binom]
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add]
    -- Expand LHS = (∑_{k=0}^m C(m,k) x^k y^{m-k}) * x + (∑_{k=0}^m C(m,k) x^k y^{m-k}) * y
    have h1 : sumNat (m + 1) (fun k => binom m k * x ^ k * y ^ (m - k)) * x =
        sumNat (m + 1) (fun k => binom m k * x ^ (k + 1) * y ^ (m - k)) := by
      rw [← sumNat_mul_right]
      apply sumNat_congr; intro k _
      rw [Nat.pow_succ]; ac_rfl
    have h2 : sumNat (m + 1) (fun k => binom m k * x ^ k * y ^ (m - k)) * y =
        sumNat (m + 1) (fun k => binom m k * x ^ k * y ^ (m + 1 - k)) := by
      rw [← sumNat_mul_right]
      apply sumNat_congr; intro k hk
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, Nat.pow_succ]; ac_rfl
    rw [h1, h2]
    -- Peel k=0 off h2 and k=m off h1 to match Pascal's recurrence!
    rw [sumNat_shift_succ (m + 1)]
    have hk0 : binom (m + 1) 0 * x ^ 0 * y ^ (m + 1 - 0) = binom m 0 * x ^ 0 * y ^ (m + 1 - 0) := by
      simp [binom_zero_right]
    rw [sumNat_shift_succ m (fun k => binom m k * x ^ k * y ^ (m + 1 - k))]
    rw [sumNat_succ m (fun k => binom m k * x ^ (k + 1) * y ^ (m - k))]
    rw [sumNat_succ m (fun i => binom (m + 1) (i + 1) * x ^ (i + 1) * y ^ (m + 1 - (i + 1)))]
    have hmid : sumNat m (fun i => binom (m + 1) (i + 1) * x ^ (i + 1) * y ^ (m + 1 - (i + 1))) =
        sumNat m (fun k => binom m k * x ^ (k + 1) * y ^ (m - k)) +
        sumNat m (fun i => binom m (i + 1) * x ^ (i + 1) * y ^ (m + 1 - (i + 1))) := by
      rw [← sumNat_add]
      apply sumNat_congr; intro i _
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub, binom, Nat.add_mul, Nat.add_mul]
    have htop : binom (m + 1) (m + 1) * x ^ (m + 1) * y ^ (m + 1 - (m + 1)) =
        binom m m * x ^ (m + 1) * y ^ (m - m) := by
      simp [binom_self]
    rw [hk0, hmid, htop]
    omega

/-- Exact Trinomial Coefficient `trinom N a b = binom N a * binom (N - a) b`. -/
def trinom (N a b : Nat) : Nat := binom N a * binom (N - a) b

/-- **Theorem 3.2 (Pure-Integer Multinomial Weight-Entropy Theorem — All `N, a, b, c`):**
    For EVERY `N : Nat` and EVERY triple `a + b + c = N`:
    1. *Exact Weight-Entropy Upper Bound:* `trinom N a b * a^a * b^b * c^c ≤ N^N`
       (i.e. `log(N! / (a! b! c!)) ≤ N H(a/N, b/N, c/N)`, zero `Real`, zero `log`!).
    2. *Exact Composition Partition Sum:* `∑_{a=0}^N ∑_{b=0}^{N-a} trinom N a b = 3^N`.
    3. *Exact Pigeonhole Entropy Lower Bound:* there exist `a ≤ N, b ≤ N - a` such that
       `(N + 1) * (N + 1) * trinom N a b ≥ 3^N`. -/
theorem multinomial_weight_entropy_all_N (N : Nat) :
    (∀ a b c : Nat, a + b + c = N → trinom N a b * a ^ a * b ^ b * c ^ c ≤ N ^ N) ∧
    (sumNat (N + 1) (fun a => sumNat (N - a + 1) (fun b => trinom N a b)) = 3 ^ N) ∧
    (∃ a b : Nat, a ≤ N ∧ b ≤ N - a ∧ 3 ^ N ≤ (N + 1) * (N + 1) * trinom N a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c habc
    have h1 : (a + (b + c)) ^ N = sumNat (N + 1) (fun i => binom N i * a ^ i * (b + c) ^ (N - i)) :=
      binomial_theorem_nat a (b + c) N
    have hterm1 : binom N a * a ^ a * (b + c) ^ (N - a) ≤ (a + (b + c)) ^ N := by
      rw [h1]; exact sumNat_le_of_mem (n := N + 1) (i := a) (by omega) (fun i => binom N i * a ^ i * (b + c) ^ (N - i))
    have h2 : (b + c) ^ (N - a) = sumNat (N - a + 1) (fun j => binom (N - a) j * b ^ j * c ^ (N - a - j)) :=
      binomial_theorem_nat b c (N - a)
    have hterm2 : binom (N - a) b * b ^ b * c ^ (N - a - b) ≤ (b + c) ^ (N - a) := by
      rw [h2]; exact sumNat_le_of_mem (n := N - a + 1) (i := b) (by omega) (fun j => binom (N - a) j * b ^ j * c ^ (N - a - j))
    have hmul := Nat.mul_le_mul_left (binom N a * a ^ a) hterm2
    have htr := Nat.le_trans hmul hterm1
    have hN : a + (b + c) = N := by omega
    have hc : N - a - b = c := by omega
    rw [hN, hc] at htr
    unfold trinom
    have heq : binom N a * binom (N - a) b * a ^ a * b ^ b * c ^ c =
        binom N a * a ^ a * (binom (N - a) b * b ^ b * c ^ c) := by ac_rfl
    rw [heq]; exact htr
  · have h3 : (1 + 2) ^ N = sumNat (N + 1) (fun a => binom N a * 1 ^ a * 2 ^ (N - a)) :=
      binomial_theorem_nat 1 2 N
    have h2pow : ∀ m, sumNat (m + 1) (fun b => binom m b) = 2 ^ m := by
      intro m
      have hb := binomial_theorem_nat 1 1 m
      have h11 : (1 + 1) ^ m = 2 ^ m := rfl
      rw [h11] at hb
      rw [hb]
      apply sumNat_congr; intro b _; simp
    rw [show (3 : Nat) ^ N = (1 + 2) ^ N from rfl, h3]
    apply sumNat_congr
    intro a _
    unfold trinom
    rw [sumNat_mul_left, h2pow (N - a), Nat.one_pow, Nat.mul_one]
  · have hsum : sumNat (N + 1) (fun a => sumNat (N - a + 1) (fun b => trinom N a b)) = 3 ^ N := by
      have h3 := binomial_theorem_nat 1 2 N
      have h2pow : ∀ m, sumNat (m + 1) (fun b => binom m b) = 2 ^ m := by
        intro m; have hb := binomial_theorem_nat 1 1 m
        rw [show (1 + 1) ^ m = 2 ^ m from rfl] at hb
        rw [hb]; apply sumNat_congr; intro b _; simp
      rw [show (3 : Nat) ^ N = (1 + 2) ^ N from rfl, h3]
      apply sumNat_congr; intro a _; unfold trinom
      rw [sumNat_mul_left, h2pow (N - a), Nat.one_pow, Nat.mul_one]
    obtain ⟨a, ha, hge_a⟩ := exists_ge_avg_nat (N + 1) (by omega)
      (fun a => sumNat (N - a + 1) (fun b => trinom N a b))
    rw [hsum] at hge_a
    obtain ⟨b, hb, hge_b⟩ := exists_ge_avg_nat (N - a + 1) (by omega) (fun b => trinom N a b)
    have hmul_b : (N + 1) * sumNat (N - a + 1) (fun b => trinom N a b) ≤
        (N + 1) * ((N - a + 1) * trinom N a b) := Nat.mul_le_mul_left (N + 1) hge_b
    have hle_N : (N - a + 1) * trinom N a b ≤ (N + 1) * trinom N a b :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul_N := Nat.mul_le_mul_left (N + 1) hle_N
    have hfin := Nat.le_trans hge_a (Nat.le_trans hmul_b hmul_N)
    rw [← Nat.mul_assoc] at hfin
    exact ⟨a, b, by omega, by omega, hfin⟩

/-! ### Part 3: General All-Modulus Codimension-1 Affine Hyperplane Label-Extension Dichotomy -/

/-- Coordinatewise addition mod `p` on base-`p` encoded vectors in `Z_p^d`. -/
def zpAdd (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, x, y => ((x % p + y % p) % p) + p * zpAdd p d (x / p) (y / p)

/-- Scalar multiplication mod `p` on base-`p` encoded vectors in `Z_p^d`. -/
def zpScale (p c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x => ((c * (x % p)) % p) + p * zpScale p c d (x / p)

theorem zpAdd_lt {p : Nat} (hp : 0 < p) (d x y : Nat) : zpAdd p d x y < p ^ d := by
  induction d generalizing x y with
  | zero => simp [zpAdd]
  | succ k ih =>
    simp only [zpAdd]
    have h1 : (x % p + y % p) % p < p := Nat.mod_lt _ hp
    have h2 : zpAdd p k (x / p) (y / p) < p ^ k := ih (x / p) (y / p)
    have hmul : p * zpAdd p k (x / p) (y / p) + p ≤ p * p ^ k := by
      have hsucc : zpAdd p k (x / p) (y / p) + 1 ≤ p ^ k := h2
      have := Nat.mul_le_mul_left p hsucc
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p]
    omega

theorem zpAdd_assoc {p : Nat} (hp : 0 < p) (d x y z : Nat) :
    zpAdd p d (zpAdd p d x y) z = zpAdd p d x (zpAdd p d y z) := by
  induction d generalizing x y z with
  | zero => rfl
  | succ k ih =>
    simp only [zpAdd]
    have hlt1 : (x % p + y % p) % p < p := Nat.mod_lt _ hp
    have hlt2 : (y % p + z % p) % p < p := Nat.mod_lt _ hp
    have hm1 : ((x % p + y % p) % p + p * zpAdd p k (x / p) (y / p)) % p = (x % p + y % p) % p := by
      rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]
    have hd1 : ((x % p + y % p) % p + p * zpAdd p k (x / p) (y / p)) / p = zpAdd p k (x / p) (y / p) := by
      rw [Nat.mul_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt1, Nat.zero_add]
    have hm2 : ((y % p + z % p) % p + p * zpAdd p k (y / p) (z / p)) % p = (y % p + z % p) % p := by
      rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
    have hd2 : ((y % p + z % p) % p + p * zpAdd p k (y / p) (z / p)) / p = zpAdd p k (y / p) (z / p) := by
      rw [Nat.mul_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt2, Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, ih (x / p) (y / p) (z / p)]
    congr 1
    have h1 : ((x % p + y % p) % p + z % p) % p = (x % p + y % p + z % p) % p :=
      Nat.mod_add_mod (x % p + y % p) p (z % p)
    have h2 : (x % p + (y % p + z % p) % p) % p = (x % p + (y % p + z % p)) % p :=
      Nat.add_mod_mod (x % p) (y % p + z % p) p
    rw [h1, h2, Nat.add_assoc]

theorem zpAdd_zero {p : Nat} (hp : 0 < p) (d x : Nat) (hx : x < p ^ d) :
    zpAdd p d x 0 = x := by
  induction d generalizing x with
  | zero => simp only [zpAdd]; simp at hx; omega
  | succ k ih =>
    simp only [zpAdd, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    have hlt : x / p < p ^ k := by
      rw [Nat.pow_succ] at hx
      exact (Nat.div_lt_iff_lt_mul hp).mpr hx
    rw [ih (x / p) hlt]
    have := Nat.div_add_mod x p; omega

/-- Negation mod `p` on `Z_p^d`. -/
def zpNeg (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x => ((p - x % p) % p) + p * zpNeg p d (x / p)

theorem zpAdd_neg_right {p : Nat} (hp : 0 < p) (d x : Nat) :
    zpAdd p d x (zpNeg p d x) = 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [zpAdd, zpNeg]
    have hlt : (p - x % p) % p < p := Nat.mod_lt _ hp
    have hm : ((p - x % p) % p + p * zpNeg p k (x / p)) % p = (p - x % p) % p := by
      rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hd : ((p - x % p) % p + p * zpNeg p k (x / p)) / p = zpNeg p k (x / p) := by
      rw [Nat.mul_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [hm, hd, ih (x / p), Nat.mul_zero, Nat.add_zero]
    have hxm : x % p < p := Nat.mod_lt x hp
    by_cases hz : x % p = 0
    · simp [hz]
    · have hsub : (p - x % p) % p = p - x % p := Nat.mod_eq_of_lt (by omega)
      rw [hsub]
      have hadd : x % p + (p - x % p) = p := by omega
      rw [hadd, Nat.mod_self]

/-- Bijection count equality on `[0, N)` for any bijection `σ` with inverse `τ`. -/
theorem countNat_eq_of_bijection {N : Nat} {f g : Nat → Bool} {σ τ : Nat → Nat}
    (hσ : ∀ x, x < N → σ x < N)
    (hτ : ∀ y, y < N → τ y < N)
    (hστ : ∀ y, y < N → σ (τ y) = y)
    (hτσ : ∀ x, x < N → τ (σ x) = x)
    (hmap : ∀ x, x < N → f x = g (σ x)) :
    countNat N f = countNat N g := by
  have hdelta : ∀ (n target val : Nat), target < n →
      sumNat n (fun i => if i = target then val else 0) = val := by
    intro n target val ht
    induction n with
    | zero => omega
    | succ k ih =>
      simp only [sumNat]
      by_cases htk : target = k
      · subst htk
        have hz : sumNat target (fun i => if i = target then val else 0) = 0 := by
          have hc : sumNat target (fun i => if i = target then val else 0) = sumNat target (fun _ => 0) := by
            apply sumNat_congr; intro i hi
            have hne : ¬ (i = target) := by omega
            simp [hne]
          rw [hc, sumNat_const, Nat.mul_zero]
        rw [hz]; simp
      · have hlt : target < k := by omega
        have hne : ¬ (k = target) := by omega
        rw [ih hlt]; simp [hne]
  have hL : sumNat N (fun x => sumNat N (fun y => if y = σ x then (if f x then 1 else 0) else 0)) =
      countNat N f := by
    unfold countNat; apply sumNat_congr; intro x hx
    exact hdelta N (σ x) (if f x then 1 else 0) (hσ x hx)
  have hR : sumNat N (fun y => sumNat N (fun x => if y = σ x then (if f x then 1 else 0) else 0)) =
      countNat N g := by
    unfold countNat; apply sumNat_congr; intro y hy
    have hi : sumNat N (fun x => if y = σ x then (if f x then 1 else 0) else 0) =
        sumNat N (fun x => if x = τ y then (if g y then 1 else 0) else 0) := by
      apply sumNat_congr; intro x hx
      by_cases hxy : y = σ x
      · have hxty : x = τ y := by rw [hxy, hτσ x hx]
        have hfg : f x = g y := by rw [hmap x hx, ← hxy]
        have e1 : (if y = σ x then (if f x = true then 1 else 0) else 0) = if f x = true then 1 else 0 := by
          simp [hxy]
        have e2 : (if x = τ y then (if g y = true then 1 else 0) else 0) = if g y = true then 1 else 0 := by
          simp [hxty]
        rw [e1, e2, hfg]
      · have hne : ¬ (x = τ y) := by
          intro hxty; apply hxy; rw [hxty, hστ y hy]
        simp only [hxy, hne, ↓reduceIte]
    rw [hi]; exact hdelta N (τ y) (if g y then 1 else 0) (hτ y hy)
  rw [← hL, sumNat_swap, hR]

/-- **Theorem 3.3 (General All-Modulus Codimension-1 Affine Hyperplane Label-Extension Dichotomy):**
    Formalizes `4a-special-label-dichotomy-cap52-receipt-2026-12-26` Theorem 1 for EVERY modulus `p ≥ 2`
    and EVERY dimension `d ≥ 1`!
    Let `φ, ψ : Nat → Nat` be additive mod-`p` functionals on `Z_p^d` (`< p^d`), and let
    `H_s = {w < p^d : φ w = s}` be an affine hyperplane.
    1. **Dependent (All-or-Nothing) Branch:** If `ψ` is constant `≡ c0 (mod p)` on `H_s`, then for every
       label `c < p`, the count `|{w ∈ H_s : ψ w = c}|` is either `|H_s|` (if `c = c0`) or `0` (if `c ≠ c0`).
    2. **Independent (Exact `1/p : (p-1)/p` Balanced) Branch:** If there exists a translation vector
       `v < p^d` inside `ker(φ)` (`φ v = 0`) with `ψ v = 1` (unit shift on `H_s`!), then for EVERY
       label `c < p`, the `c`-label count on `H_s` is invariant under shifting `c → (c + 1) % p`,
       hence **`p * |{w ∈ H_s : ψ w = c}| = |H_s|`** (exact `1/p` hit, `(p - 1)/p` non-hit!).
    3. **Exact `Group52` (`p = 3, d = 8`) Specialization:**
       `3^8 = 6561 = 2187 + 4374`, `3 * 2187 = 6561`, `2187 = 729 + 1458`. -/
theorem affine_label_dichotomy_general {p d s : Nat} (hp : 2 ≤ p)
    {φ ψ : Nat → Nat}
    (hφ_lt : ∀ w, w < p ^ d → φ w < p)
    (hψ_lt : ∀ w, w < p ^ d → ψ w < p)
    (hφ_add : ∀ x y, x < p ^ d → y < p ^ d → φ (zpAdd p d x y) = (φ x + φ y) % p)
    (hψ_add : ∀ x y, x < p ^ d → y < p ^ d → ψ (zpAdd p d x y) = (ψ x + ψ y) % p) :
    let N := p ^ d
    let inH : Nat → Bool := fun w => φ w == s
    let cntLabel : Nat → Nat := fun c => countNat N (fun w => inH w && (ψ w == c))
    -- (1) Dependent branch: constant c0 on H_s -> all-or-nothing
    ((∀ c0, (∀ w, w < N → inH w = true → ψ w = c0) →
      ∀ c, c < p → cntLabel c = if c = c0 then countNat N inH else 0) ∧
    -- (2) Independent branch: ∃ v ∈ ker(φ) with ψ(v) = 1 -> exact 1/p split on H_s!
     ((∃ v, v < N ∧ φ v = 0 ∧ ψ v = 1) →
      ∀ c, c < p → p * cntLabel c = countNat N inH)) ∧
    -- (3) Exact Group52 (p = 3, d = 8) numerical receipt
    (3 ^ 8 = 6561 ∧ 3 ^ 7 = 2187 ∧ 6561 = 2187 + 4374 ∧ 2187 = 729 + 1458) := by
  intro N inH cntLabel
  have hp0 : 0 < p := by omega
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · intro c0 hconst c _
    by_cases hcc0 : c = c0
    · subst hcc0
      simp only [↓reduceIte]
      unfold cntLabel countNat
      apply sumNat_congr; intro w hw
      by_cases hH : inH w = true
      · have hψ := hconst w hw hH
        simp [hH, hψ]
      · have hHf : inH w = false := by cases h : inH w <;> simp_all
        simp [hHf]
    · simp only [hcc0, ↓reduceIte]
      unfold cntLabel countNat
      have hz : sumNat N (fun w => if (inH w && (ψ w == c)) = true then 1 else 0) =
          sumNat N (fun _ => 0) := by
        apply sumNat_congr; intro w hw
        by_cases hH : inH w = true
        · have hψ := hconst w hw hH
          have hne : (ψ w == c) = false := beq_false_of_ne (by omega)
          simp [hH, hne]
        · have hHf : inH w = false := by cases h : inH w <;> simp_all
          simp [hHf]
      rw [hz, sumNat_const, Nat.mul_zero]
  · intro ⟨v, hv_lt, hφv, hψv⟩
    -- Translation w ↦ zpAdd p d w v is a bijection on [0, N) preserving H_s and shifting ψ by +1 mod p!
    let σ : Nat → Nat := fun w => zpAdd p d w v
    let vneg := zpNeg p d v
    let τ : Nat → Nat := fun w => zpAdd p d w vneg
    have hvn_lt : vneg < N := by
      have : ∀ k x, zpNeg p k x < p ^ k := by
        intro k; induction k with
        | zero => intro _; simp [zpNeg]
        | succ m ihm =>
          intro x; simp only [zpNeg]
          have h1 : (p - x % p) % p < p := Nat.mod_lt _ hp0
          have h2 : zpNeg p m (x / p) < p ^ m := ihm (x / p)
          have hmul : p * zpNeg p m (x / p) + p ≤ p * p ^ m := by
            have hsucc : zpNeg p m (x / p) + 1 ≤ p ^ m := h2
            have := Nat.mul_le_mul_left p hsucc
            rw [Nat.mul_add, Nat.mul_one] at this; exact this
          rw [Nat.pow_succ, Nat.mul_comm (p ^ m) p]; omega
      exact this d v
    have hneg_add : zpAdd p d vneg v = 0 := by
      have hcomm : ∀ k x y, zpAdd p k x y = zpAdd p k y x := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ m ihm => intro x y; simp only [zpAdd, Nat.add_comm (x % p), ihm]
      rw [hcomm, zpAdd_neg_right hp0 d v]
    have hshift : ∀ c, c < p → cntLabel c = cntLabel ((c + 1) % p) := by
      intro c hc
      unfold cntLabel
      apply countNat_eq_of_bijection (σ := σ) (τ := τ)
      · intro x _; exact zpAdd_lt hp0 d x v
      · intro y _; exact zpAdd_lt hp0 d y vneg
      · intro y hy
        dsimp only [σ, τ]
        rw [zpAdd_assoc hp0 d y vneg v, hneg_add, zpAdd_zero hp0 d y hy]
      · intro x hx
        dsimp only [σ, τ]
        rw [zpAdd_assoc hp0 d x v vneg, zpAdd_neg_right hp0 d v, zpAdd_zero hp0 d x hx]
      · intro x hx
        dsimp only [inH, σ]
        have hφx : φ (zpAdd p d x v) = φ x := by
          rw [hφ_add x v hx hv_lt, hφv, Nat.add_zero, Nat.mod_eq_of_lt (hφ_lt x hx)]
        have hψx : ψ (zpAdd p d x v) = (ψ x + 1) % p := by
          rw [hψ_add x v hx hv_lt, hψv]
        rw [hφx, hψx]
        congr 1
        by_cases hEq : ψ x = c
        · rw [hEq]; simp
        · have hne1 : (ψ x == c) = false := beq_false_of_ne hEq
          have hψ_lt_x := hψ_lt x hx
          have hne2 : ((ψ x + 1) % p == (c + 1) % p) = false := by
            apply beq_false_of_ne
            intro heq_mod
            -- Since ψ x, c < p, (ψ x + 1) % p = (c + 1) % p implies ψ x = c!
            by_cases h1 : ψ x + 1 < p
            · by_cases h2 : c + 1 < p
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq_mod; omega
              · have hc1 : c + 1 = p := by omega
                rw [Nat.mod_eq_of_lt h1, hc1, Nat.mod_self] at heq_mod; omega
            · have hψ1 : ψ x + 1 = p := by omega
              by_cases h2 : c + 1 < p
              · rw [hψ1, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq_mod; omega
              · omega
          rw [hne1, hne2]
    -- All cntLabel c (for c < p) are equal to cntLabel 0!
    have hall_eq : ∀ c, c < p → cntLabel c = cntLabel 0 := by
      intro c hc
      induction c with
      | zero => rfl
      | succ k ih =>
        have hstep := hshift k (by omega)
        have hmod : (k + 1) % p = k + 1 := Nat.mod_eq_of_lt hc
        rw [hmod] at hstep
        rw [← hstep, ih (by omega)]
    -- Sum of cntLabel c over c < p equals countNat N inH!
    have hpart : sumNat p cntLabel = countNat N inH := by
      unfold cntLabel countNat
      rw [sumNat_swap]
      apply sumNat_congr
      intro w hw
      by_cases hH : inH w = true
      · simp only [hH, Bool.true_and, ↓reduceIte]
        have hψ_lt_w := hψ_lt w hw
        have h1 : sumNat p (fun c => if (ψ w == c) = true then 1 else 0) =
            sumNat p (fun c => if c = ψ w then 1 else 0) := by
          apply sumNat_congr; intro c _
          by_cases h : c = ψ w
          · subst h; simp
          · have hb : (ψ w == c) = false := beq_false_of_ne (fun heq => h heq.symm)
            simp [h, hb]
        rw [h1]
        have hdelta1 : ∀ (n target : Nat), target < n →
            sumNat n (fun i => if i = target then 1 else 0) = 1 := by
          intro n target ht
          induction n with
          | zero => omega
          | succ k ih =>
            simp only [sumNat]
            by_cases htk : target = k
            · subst htk
              have hz : sumNat target (fun i => if i = target then 1 else 0) = 0 := by
                have hc : sumNat target (fun i => if i = target then 1 else 0) = sumNat target (fun _ => 0) := by
                  apply sumNat_congr; intro i hi; simp [show ¬ (i = target) by omega]
                rw [hc, sumNat_const, Nat.mul_zero]
              rw [hz]; simp
            · rw [ih (by omega)]; simp [show ¬ (k = target) by omega]
        exact hdelta1 p (ψ w) hψ_lt_w
      · have hHf : inH w = false := by cases h : inH w <;> simp_all
        simp only [hHf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hz : sumNat p (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
        exact hz
    intro c hc
    rw [hall_eq c hc, ← hpart]
    have hconst_sum : sumNat p cntLabel = sumNat p (fun _ => cntLabel 0) :=
      sumNat_congr hall_eq
    rw [hconst_sum, sumNat_const]

/-! ### Part 4: Pure-Kernel Exact `r_3(F_3^{1..2})`, Paraboloid `9`-Cap in `F_3^3`, and Pellegrino `20`-Cap in `F_3^4` -/

/-- Check cap-set validity on `[0, 3^d)` for an explicit bitmask `mask : Nat`. -/
def checkF3CapMask (d : Nat) (mask : Nat) : Bool :=
  let N := 3 ^ d
  (List.range N).all fun x =>
    if mask.testBit x then
      (List.range N).all fun y =>
        if x < y && mask.testBit y then
          !(mask.testBit (f3Third d x y))
        else true
    else true

/-- Explicit 20-point Pellegrino cap in `F_3^4` encoded as an 81-bit `Nat` mask! -/
def pellegrino20Mask : Nat :=
  [0, 10, 11, 12, 15, 22, 23, 25, 26, 28, 29, 30, 33, 36, 49, 50, 52, 53, 54, 63].foldl
    (fun acc i => acc ||| (1 <<< i)) 0

/-- Explicit 9-point paraboloid cap `{(a, b, (a^2 + b^2) mod 3)}` in `F_3^3` (27-bit mask). -/
def paraboloid9Mask : Nat :=
  [0, 10, 11, 12, 22, 23, 15, 25, 26].foldl (fun acc i => acc ||| (1 <<< i)) 0

/-- Binary divide-and-conquer check over `[lo, lo + 2^k)` (recursion depth `k`, zero List allocation). -/
def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => allPow2 k lo f && allPow2 k (lo + (1 <<< k)) f

/-- **Theorem 3.4 (Exact `F_3^1`, `F_3^2` Caps, `9`-Cap in `F_3^3`, `20`-Cap in `F_3^4` & Powering Bracket):**
    Pure-kernel `decide` (`0 native_decide`):
    1. `r_3(F_3^1) = 2` (witness `{0, 1}`, exhaustive upper bound over all `2^3` subsets).
    2. `r_3(F_3^2) = 4` (witness `{0, 1, 3, 4}`, exhaustive upper bound over all `2^9 = 512` subsets via depth-9 binary split).
    3. `r_3(F_3^3) ≥ 9` via explicit 9-point paraboloid cap (matching exact upper bound `≤ 9` in Module 5).
    4. `r_3(F_3^4) ≥ 20` via explicit 20-point Pellegrino cap in `F_3^4` (`checkF3CapMask 4 pellegrino20Mask = true`).
    5. Pure-integer powering bracket: `211474^4 < 20 * 100000^4 < 211475^4`, certifying
       `2.11474 < 20^{1/4} < 2.11475` (classic 4D cap-set baseline below Lu 2026's `2.2202` and EG's `2.7551`). -/
theorem exact_r3_f3_dim1_to_4_and_capset_powering :
    (checkF3CapMask 1 ((1 <<< 0) ||| (1 <<< 1)) = true ∧
     countNat 3 (fun i => (((1 <<< 0) ||| (1 <<< 1))).testBit i) = 2 ∧
     allPow2 3 0 (fun m => decide (countNat 3 (fun i => m.testBit i) ≤ 2) || !checkF3CapMask 1 m) = true) ∧
    (checkF3CapMask 2 ((1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 4)) = true ∧
     countNat 9 (fun i => (((1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 4))).testBit i) = 4 ∧
     allPow2 9 0 (fun m => decide (countNat 9 (fun i => m.testBit i) ≤ 4) || !checkF3CapMask 2 m) = true) ∧
    (checkF3CapMask 3 paraboloid9Mask = true ∧
     countNat 27 (fun i => paraboloid9Mask.testBit i) = 9) ∧
    (checkF3CapMask 4 pellegrino20Mask = true ∧
     countNat 81 (fun i => pellegrino20Mask.testBit i) = 20) ∧
    (211474 ^ 4 < 20 * 100000 ^ 4 ∧ 20 * 100000 ^ 4 < 211475 ^ 4) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end TripleCrown.FourACapSet
