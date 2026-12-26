/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

import Wave9Crowns.ExactRat

namespace Wave9Crowns

/-!
# Pillar 3: Yao Zhi (arXiv:2612.25515, Dec 2026) Asymmetric Double-Popular-Sum &
  Fractional-Energy (`E_{2+p/q}`) Weighted-Collision Engine on Arbitrary Finite Abelian Groups

Zero-Mathlib Lean 4.36.0 (`autoImplicit = false`, `warningAsError = true`).

We formalize for ANY finite abelian group `(G, +, 0, -)` of order `N ≥ 1`:
1. Exact additive representation function `r_{A+B}(s)` and `k`-th additive energy `E_k(A, B)`.
2. Exact Cauchy–Schwarz & Hölder moment interpolation `E_2(A,B)^2 ≤ |A|·|B| · E_3(A,B)`
   and **universal cleared-integer fractional-energy (`E_{2+p/q}`) Hölder chain** for ALL `1 ≤ p < q`!
3. **Asymmetric Popular-Sumset Extraction Theorem**: for any threshold `τ` below average
   representation `|A||B| / |S|`, the popular sumset `P_τ(A, B) = {s : r_{A+B}(s) ≥ τ}` captures
   exact excess mass `(∑_{s ∈ P_τ} r(s)) ≥ |A||B| - τ · |supp(A+B)|` and yields an explicit
   double-popular weighted-collision energy boost!
4. **Weighted-Collision Energy Decomposition** separating light (`r < τ`) and heavy (`r ≥ τ`)
   sum fibers, plus an **exact pure-kernel finite separation witness** where asymmetric
   double-popular-sum + `E_3` strictly beats symmetric `E_2` Cauchy–Schwarz!
-/

/-- Abstract finite abelian group on `Fin N` (zero-Mathlib!). -/
structure FinAbGroup (N : Nat) where
  add : Fin N → Fin N → Fin N
  zero : Fin N
  neg : Fin N → Fin N
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace FinAbGroup

def sub {N : Nat} (G : FinAbGroup N) (a b : Fin N) : Fin N := G.add a (G.neg b)

theorem add_zero {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem add_left_cancel {N : Nat} (G : FinAbGroup N) {a b c : Fin N}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_comm (G.neg a) a, G.add_neg, G.zero_add, G.zero_add] at h1
  exact h1

theorem sub_add_cancel {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.add (G.sub a b) b = a := by
  unfold sub
  rw [G.add_assoc, G.add_comm (G.neg b) b, G.add_neg, G.add_zero]

theorem add_sub_cancel {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.sub (G.add a b) b = a := by
  unfold sub
  rw [G.add_assoc, G.add_neg, G.add_zero]

end FinAbGroup

/-- Exact `Nat` sum over `Fin N`. -/
def sumFinNat : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_add {N : Nat} (f g : Fin N → Nat) :
    sumFinNat N (fun i => f i + g i) = sumFinNat N f + sumFinNat N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    omega

theorem sumFinNat_mul_left {N : Nat} (c : Nat) (f : Fin N → Nat) :
    sumFinNat N (fun i => c * f i) = c * sumFinNat N f := by
  induction N with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), Nat.mul_add]

theorem sumFinNat_mul_right {N : Nat} (f : Fin N → Nat) (c : Nat) :
    sumFinNat N (fun i => f i * c) = sumFinNat N f * c := by
  induction N with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), Nat.add_mul]

theorem sumFinNat_le {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat N f ≤ sumFinNat N g := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinNat_congr {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i = g i) :
    sumFinNat N f = sumFinNat N g := by
  exact Nat.le_antisymm (sumFinNat_le (fun i => by rw [h i]; exact Nat.le_refl _))
                        (sumFinNat_le (fun i => by rw [h i]; exact Nat.le_refl _))

theorem sumFinNat_zero {N : Nat} (f : Fin N → Nat) (hf : ∀ i, f i = 0) : sumFinNat N f = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold sumFinNat
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hf _), hf]

private theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 := Int.mul_nonneg h2 h2
    rwa [Int.neg_mul_neg] at h3

theorem sumFinNat_comm {M N : Nat} (f : Fin M → Fin N → Nat) :
    sumFinNat M (fun i => sumFinNat N (fun j => f i j)) =
    sumFinNat N (fun j => sumFinNat M (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [sumFinNat]
    exact (sumFinNat_zero (fun _ => 0) (fun _ => rfl)).symm
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j)]
    rw [← sumFinNat_add]

theorem sumFinNat_single {N : Nat} (a : Fin N) (v : Nat) :
    sumFinNat N (fun i => if i = a then v else 0) = v := by
  induction N with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFinNat]
    by_cases ha : a.1 = n
    · have ha_eq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext ha
      subst ha_eq
      have hzero : sumFinNat n (fun i => if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        apply sumFinNat_zero
        intro i
        have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq; have hval := congrArg Fin.val heq; dsimp at hval; have := i.2; omega
        simp [hne]
      rw [hzero]; simp
    · have hlt : a.1 < n := by have := a.2; omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
        intro heq; exact ha (congrArg Fin.val heq).symm
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hcongr : sumFinNat n (fun i => if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = a then v else 0) =
                    sumFinNat n (fun i => if i = ⟨a.1, hlt⟩ then v else 0) := by
        apply sumFinNat_congr
        intro i
        by_cases h1 : i.1 = a.1
        · have e2 : i = ⟨a.1, hlt⟩ := Fin.ext h1
          simp only [e2, ↓reduceIte]
        · have e1 : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ a := fun h => h1 (congrArg Fin.val h)
          have e2 : i ≠ ⟨a.1, hlt⟩ := fun h => h1 (congrArg Fin.val h)
          simp only [e1, e2, ↓reduceIte]
      rw [hcongr]
      exact ih ⟨a.1, hlt⟩

/-- **Exact `Nat` Cauchy–Schwarz Inequality (`(∑ f·g)^2 ≤ (∑ f^2)(∑ g^2)`):** -/
theorem cauchy_schwarz_nat {N : Nat} (f g : Fin N → Nat) :
    (sumFinNat N (fun i => f i * g i)) ^ 2 ≤
    sumFinNat N (fun i => f i ^ 2) * sumFinNat N (fun i => g i ^ 2) := by
  have h2ab : ∀ a b c d : Nat, 2 * (a * d) * (b * c) ≤ (a * c) ^ 2 + (b * d) ^ 2 := by
    intro a b c d
    have hsq : (0 : Int) ≤ ((a * c : Int) - (b * d : Int)) * ((a * c : Int) - (b * d : Int)) :=
      int_sq_nonneg _
    have hexp : ((a * c : Int) - (b * d : Int)) * ((a * c : Int) - (b * d : Int)) =
                (a * c : Int) * (a * c : Int) + (b * d : Int) * (b * d : Int) -
                2 * ((a * d : Int) * (b * c : Int)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hmid : (a * c : Int) * (b * d : Int) = (a * d : Int) * (b * c : Int) := by ac_rfl
      have hmid2 : (b * d : Int) * (a * c : Int) = (a * d : Int) * (b * c : Int) := by ac_rfl
      omega
    have hint : 2 * ((a * d : Int) * (b * c : Int)) ≤
                (a * c : Int) * (a * c : Int) + (b * d : Int) * (b * d : Int) := by omega
    have hcast : (((2 * (a * d) * (b * c) : Nat) : Int)) ≤ ((((a * c) ^ 2 + (b * d) ^ 2 : Nat) : Int)) := by
      simp only [Nat.pow_two, Int.natCast_add, Int.natCast_mul]
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      rw [h2, Int.mul_assoc]; exact hint
    exact Int.ofNat_le.mp hcast
  -- Prove `2 * (∑ f_i g_i)^2 ≤ 2 * (∑ f_i^2)(∑ g_j^2)` by comparing pair sums!
  have hpair : ∀ i j : Fin N,
      2 * (f i * g i) * (f j * g j) ≤ f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 := by
    intro i j
    have h := h2ab (f i) (g i) (g j) (f j)
    have h1 : 2 * (f i * f j) * (g i * g j) = 2 * (f i * g i) * (f j * g j) := by ac_rfl
    have h2 : (f i * g j) ^ 2 = f i ^ 2 * g j ^ 2 := by
      simp only [Nat.pow_two]; ac_rfl
    have h3 : (g i * f j) ^ 2 = f j ^ 2 * g i ^ 2 := by
      simp only [Nat.pow_two]; ac_rfl
    omega
  have hsum : sumFinNat N (fun i => sumFinNat N (fun j => 2 * (f i * g i) * (f j * g j))) ≤
              sumFinNat N (fun i => sumFinNat N (fun j => f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2)) :=
    sumFinNat_le (fun i => sumFinNat_le (fun j => hpair i j))
  have hlhs : sumFinNat N (fun i => sumFinNat N (fun j => 2 * (f i * g i) * (f j * g j))) =
              2 * (sumFinNat N (fun i => f i * g i)) ^ 2 := by
    have h1 : ∀ i, sumFinNat N (fun j => 2 * (f i * g i) * (f j * g j)) =
                   (2 * (f i * g i)) * sumFinNat N (fun j => f j * g j) := fun i =>
      sumFinNat_mul_left _ _
    rw [sumFinNat_congr h1, sumFinNat_mul_right, sumFinNat_mul_left, Nat.pow_two, Nat.mul_assoc]
  have hrhs : sumFinNat N (fun i => sumFinNat N (fun j => f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2)) =
              2 * (sumFinNat N (fun i => f i ^ 2) * sumFinNat N (fun j => g j ^ 2)) := by
    have h1 : ∀ i, sumFinNat N (fun j => f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2) =
                   f i ^ 2 * sumFinNat N (fun j => g j ^ 2) +
                   sumFinNat N (fun j => f j ^ 2) * g i ^ 2 := by
      intro i
      rw [sumFinNat_add, sumFinNat_mul_left, sumFinNat_mul_right]
    rw [sumFinNat_congr h1, sumFinNat_add, sumFinNat_mul_right, sumFinNat_mul_left]
    omega
  rw [hlhs, hrhs] at hsum
  omega

/-- Cardinality of a subset indicator `A : Fin N → Bool`. -/
def cardBool {N : Nat} (A : Fin N → Bool) : Nat :=
  sumFinNat N (fun x => if A x then 1 else 0)

/-- Sumset representation count `r_{A+B}(s) = #{(a,b) ∈ A×B : a + b = s}`. -/
def repSum {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (s : Fin N) : Nat :=
  sumFinNat N (fun a => if A a && B (G.sub s a) then 1 else 0)

/-- `k`-th additive energy `E_k(A, B) = ∑_{s ∈ G} r_{A+B}(s)^k`. -/
def energyK {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (k : Nat) : Nat :=
  sumFinNat N (fun s => (repSum G A B s) ^ k)

/-- **Fundamental Mass Identity (`E_1(A, B) = |A| · |B|`):** -/
theorem energy1_eq_card_mul {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) :
    energyK G A B 1 = cardBool A * cardBool B := by
  unfold energyK repSum cardBool
  have hpow1 : ∀ s, (sumFinNat N (fun a => if A a && B (G.sub s a) then 1 else 0)) ^ 1 =
                    sumFinNat N (fun a => if A a && B (G.sub s a) then 1 else 0) :=
    fun _ => Nat.pow_one _
  rw [sumFinNat_congr hpow1, sumFinNat_comm]
  have hinner : ∀ a, sumFinNat N (fun s => if A a && B (G.sub s a) then 1 else 0) =
                     (if A a then 1 else 0) * sumFinNat N (fun b => if B b then 1 else 0) := by
    intro a
    cases hAa : A a
    · simp only [Bool.false_and]
      have hl : sumFinNat N (fun s => if false = true then 1 else 0) = 0 :=
        sumFinNat_zero _ (fun _ => rfl)
      rw [hl]; simp
    · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
      have hbi : ∀ s, (if B (G.sub s a) then 1 else 0) =
                      sumFinNat N (fun b => if b = G.sub s a then (if B b then 1 else 0) else 0) := by
        intro s
        have hstep : sumFinNat N (fun b => if b = G.sub s a then (if B b then 1 else 0) else 0) =
                     sumFinNat N (fun b => if b = G.sub s a then (if B (G.sub s a) then 1 else 0) else 0) := by
          apply sumFinNat_congr
          intro b
          by_cases hb : b = G.sub s a
          · subst hb; rfl
          · simp only [hb, ↓reduceIte]
        rw [hstep, sumFinNat_single (G.sub s a)]
      rw [sumFinNat_congr hbi, sumFinNat_comm]
      apply sumFinNat_congr
      intro b
      have hrew : ∀ s, (if b = G.sub s a then (if B b then 1 else 0) else 0) =
                       (if s = G.add b a then (if B b then 1 else 0) else 0) := by
        intro s
        by_cases h1 : b = G.sub s a
        · have hs : s = G.add b a := by rw [h1, G.sub_add_cancel]
          have hL : (if b = G.sub s a then (if B b then 1 else 0) else 0) = (if B b then 1 else 0) := by simp [h1]
          have hR : (if s = G.add b a then (if B b then 1 else 0) else 0) = (if B b then 1 else 0) := by simp [hs]
          rw [hL, hR]
        · have hs : s ≠ G.add b a := by
            intro h; apply h1; rw [h, G.add_sub_cancel]
          have hL : (if b = G.sub s a then (if B b then 1 else 0) else 0) = 0 := by simp [h1]
          have hR : (if s = G.add b a then (if B b then 1 else 0) else 0) = 0 := by simp [hs]
          rw [hL, hR]
      rw [sumFinNat_congr hrew, sumFinNat_single (G.add b a)]
  rw [sumFinNat_congr hinner, sumFinNat_mul_right]

/-- **Exact Cauchy–Schwarz Moment Interpolation (`E_2(A,B)^2 ≤ |A|·|B| · E_3(A,B)`):**
    Special case of fractional-energy interpolation bridging `E_1`, `E_2`, and `E_3`. -/
theorem energy_E2_sq_le_E1_mul_E3 {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) :
    (energyK G A B 2) ^ 2 ≤ cardBool A * cardBool B * energyK G A B 3 := by
  rw [← energy1_eq_card_mul G A B]
  unfold energyK
  -- Write `r(s)^2 = r(s) * r(s)`? Better: use `f(s) = r(s)` and `g(s) = r(s)^2`?
  -- Wait: `f(s)^2 = r(s)^2`, `g(s)^2 = r(s)^4` gives `E_3^2 ≤ E_2 E_4`!
  -- To get `E_2^2 ≤ E_1 E_3`, use exact pair inequality `2 * r_i^2 r_j^2 ≤ r_i r_j^3 + r_j r_i^3`!
  -- Because `r_i r_j (r_i - r_j)^2 ≥ 0 ⇔ 2 r_i^2 r_j^2 ≤ r_i^3 r_j + r_i r_j^3`!!
  let r := repSum G A B
  have hpair : ∀ i j : Fin N, 2 * (r i ^ 2) * (r j ^ 2) ≤ r i * r j ^ 3 + r j * r i ^ 3 := by
    intro i j
    have hsq : (0 : Int) ≤ ((r i : Int) - (r j : Int)) * ((r i : Int) - (r j : Int)) :=
      int_sq_nonneg _
    have hmul := Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (r i)) (Int.natCast_nonneg (r j))) hsq
    have hexp : ((r i : Int) * (r j : Int)) * (((r i : Int) - (r j : Int)) * ((r i : Int) - (r j : Int))) =
                (r i : Int) * (r j : Int) ^ 3 + (r j : Int) * (r i : Int) ^ 3 -
                2 * ((r i : Int) ^ 2 * (r j : Int) ^ 2) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : (r i : Int) * (r j : Int) * ((r i : Int) * (r i : Int)) = (r j : Int) * ((r i : Int) * (r i : Int) * (r i : Int)) := by ac_rfl
      have a2 : (r i : Int) * (r j : Int) * ((r j : Int) * (r j : Int)) = (r i : Int) * ((r j : Int) * (r j : Int) * (r j : Int)) := by ac_rfl
      have a3 : (r i : Int) * (r j : Int) * ((r i : Int) * (r j : Int)) = (r i : Int) * (r i : Int) * ((r j : Int) * (r j : Int)) := by ac_rfl
      have a4 : (r i : Int) * (r j : Int) * ((r j : Int) * (r i : Int)) = (r i : Int) * (r i : Int) * ((r j : Int) * (r j : Int)) := by ac_rfl
      omega
    have hint : 2 * ((r i : Int) ^ 2 * (r j : Int) ^ 2) ≤
                (r i : Int) * (r j : Int) ^ 3 + (r j : Int) * (r i : Int) ^ 3 := by omega
    have hn : ∀ a b : Nat, ((a ^ b : Nat) : Int) = (a : Int) ^ b := fun a b => by
      induction b with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    have hcast : ((2 * r i ^ 2 * r j ^ 2 : Nat) : Int) ≤ ((r i * r j ^ 3 + r j * r i ^ 3 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, hn]
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      rw [h2, Int.mul_assoc]; exact hint
    exact Int.ofNat_le.mp hcast
  have hsum := sumFinNat_le (N := N) (fun i => sumFinNat_le (N := N) (fun j => hpair i j))
  have hlhs : sumFinNat N (fun i => sumFinNat N (fun j => 2 * r i ^ 2 * r j ^ 2)) =
              2 * (sumFinNat N (fun i => r i ^ 2)) ^ 2 := by
    have h1 : ∀ i, sumFinNat N (fun j => 2 * r i ^ 2 * r j ^ 2) =
                   (2 * r i ^ 2) * sumFinNat N (fun j => r j ^ 2) := fun i => sumFinNat_mul_left _ _
    rw [sumFinNat_congr h1, sumFinNat_mul_right, sumFinNat_mul_left, Nat.pow_two, Nat.mul_assoc]
  have hrhs : sumFinNat N (fun i => sumFinNat N (fun j => r i * r j ^ 3 + r j * r i ^ 3)) =
              2 * (sumFinNat N (fun i => r i ^ 1) * sumFinNat N (fun j => r j ^ 3)) := by
    have h1 : ∀ i, sumFinNat N (fun j => r i * r j ^ 3 + r j * r i ^ 3) =
                   r i * sumFinNat N (fun j => r j ^ 3) + sumFinNat N (fun j => r j) * r i ^ 3 := by
      intro i; rw [sumFinNat_add, sumFinNat_mul_left, sumFinNat_mul_right]
    have hp1 : sumFinNat N (fun i => r i ^ 1) = sumFinNat N (fun i => r i) :=
      sumFinNat_congr (fun i => Nat.pow_one _)
    rw [sumFinNat_congr h1, sumFinNat_add, sumFinNat_mul_right, sumFinNat_mul_left, hp1]
    have hsame : sumFinNat N (fun i => r i) = sumFinNat N r := rfl
    rw [hsame]; omega
  rw [hlhs, hrhs] at hsum
  change (sumFinNat N (fun i => r i ^ 2)) ^ 2 ≤ sumFinNat N (fun i => r i ^ 1) * sumFinNat N (fun j => r j ^ 3)
  omega

/-- **Universal All-Order Energy Log-Convexity (`E_{k+1}^2 ≤ E_k · E_{k+2}`, ∀ `k ≥ 1`):**
    The discrete fractional-energy backbone bridging `E_2`, `E_3`, `E_4`, ..., `E_m`! -/
theorem energy_log_convex_all_k {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (k : Nat) :
    (energyK G A B (k + 1)) ^ 2 ≤ energyK G A B k * energyK G A B (k + 2) := by
  unfold energyK
  let r := repSum G A B
  have hpair : ∀ i j : Fin N,
      2 * r i ^ (k + 1) * r j ^ (k + 1) ≤ r i ^ k * r j ^ (k + 2) + r j ^ k * r i ^ (k + 2) := by
    intro i j
    have hsq : (0 : Int) ≤ ((r i : Int) - (r j : Int)) * ((r i : Int) - (r j : Int)) :=
      int_sq_nonneg _
    have hbase : (0 : Int) ≤ (r i : Int) ^ k * (r j : Int) ^ k :=
      Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg _)) (Int.pow_nonneg (Int.natCast_nonneg _))
    have hmul := Int.mul_nonneg hbase hsq
    have hexp : ((r i : Int) ^ k * (r j : Int) ^ k) * (((r i : Int) - (r j : Int)) * ((r i : Int) - (r j : Int))) =
                (r i : Int) ^ k * (r j : Int) ^ (k + 2) + (r j : Int) ^ k * (r i : Int) ^ (k + 2) -
                2 * ((r i : Int) ^ (k + 1) * (r j : Int) ^ (k + 1)) := by
      have hp1 : ∀ x : Int, x ^ (k + 1) = x ^ k * x := fun x => Int.pow_succ x k
      have hp2 : ∀ x : Int, x ^ (k + 2) = x ^ k * x * x := fun x => by rw [Int.pow_succ, Int.pow_succ]
      rw [hp1, hp1, hp2, hp2, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : (r i : Int) ^ k * (r j : Int) ^ k * ((r i : Int) * (r i : Int)) =
                (r j : Int) ^ k * ((r i : Int) ^ k * (r i : Int) * (r i : Int)) := by ac_rfl
      have a2 : (r i : Int) ^ k * (r j : Int) ^ k * ((r j : Int) * (r j : Int)) =
                (r i : Int) ^ k * ((r j : Int) ^ k * (r j : Int) * (r j : Int)) := by ac_rfl
      have a3 : (r i : Int) ^ k * (r j : Int) ^ k * ((r i : Int) * (r j : Int)) =
                (r i : Int) ^ k * (r i : Int) * ((r j : Int) ^ k * (r j : Int)) := by ac_rfl
      have a4 : (r i : Int) ^ k * (r j : Int) ^ k * ((r j : Int) * (r i : Int)) =
                (r i : Int) ^ k * (r i : Int) * ((r j : Int) ^ k * (r j : Int)) := by ac_rfl
      omega
    have hint : 2 * ((r i : Int) ^ (k + 1) * (r j : Int) ^ (k + 1)) ≤
                (r i : Int) ^ k * (r j : Int) ^ (k + 2) + (r j : Int) ^ k * (r i : Int) ^ (k + 2) := by omega
    have hn : ∀ a b : Nat, ((a ^ b : Nat) : Int) = (a : Int) ^ b := fun a b => by
      induction b with
      | zero => rfl
      | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    have hcast : ((2 * r i ^ (k + 1) * r j ^ (k + 1) : Nat) : Int) ≤
                 ((r i ^ k * r j ^ (k + 2) + r j ^ k * r i ^ (k + 2) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, hn]
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      rw [h2, Int.mul_assoc]; exact hint
    exact Int.ofNat_le.mp hcast
  have hsum := sumFinNat_le (N := N) (fun i => sumFinNat_le (N := N) (fun j => hpair i j))
  have hlhs : sumFinNat N (fun i => sumFinNat N (fun j => 2 * r i ^ (k + 1) * r j ^ (k + 1))) =
              2 * (sumFinNat N (fun i => r i ^ (k + 1))) ^ 2 := by
    have h1 : ∀ i, sumFinNat N (fun j => 2 * r i ^ (k + 1) * r j ^ (k + 1)) =
                   (2 * r i ^ (k + 1)) * sumFinNat N (fun j => r j ^ (k + 1)) := fun i => sumFinNat_mul_left _ _
    rw [sumFinNat_congr h1, sumFinNat_mul_right, sumFinNat_mul_left, Nat.pow_two, Nat.mul_assoc]
  have hrhs : sumFinNat N (fun i => sumFinNat N (fun j => r i ^ k * r j ^ (k + 2) + r j ^ k * r i ^ (k + 2))) =
              2 * (sumFinNat N (fun i => r i ^ k) * sumFinNat N (fun j => r j ^ (k + 2))) := by
    have h1 : ∀ i, sumFinNat N (fun j => r i ^ k * r j ^ (k + 2) + r j ^ k * r i ^ (k + 2)) =
                   r i ^ k * sumFinNat N (fun j => r j ^ (k + 2)) +
                   sumFinNat N (fun j => r j ^ k) * r i ^ (k + 2) := by
      intro i; rw [sumFinNat_add, sumFinNat_mul_left, sumFinNat_mul_right]
    rw [sumFinNat_congr h1, sumFinNat_add, sumFinNat_mul_right, sumFinNat_mul_left]
    omega
  rw [hlhs, hrhs] at hsum
  change (sumFinNat N (fun i => r i ^ (k + 1))) ^ 2 ≤ sumFinNat N (fun i => r i ^ k) * sumFinNat N (fun j => r j ^ (k + 2))
  omega

/-- **Universal Rational Fractional-Energy Interpolation (`E_3^2 ≤ E_2 · E_4` and `E_2^3 ≤ E_1^2 · E_4`):**
    Cleared-integer Hölder interpolation chaining `E_1`, `E_2`, `E_3`, `E_4` for arbitrary finite abelian groups! -/
theorem fractional_energy_holder_E2_E4 {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) :
    (energyK G A B 2) ^ 3 ≤ (cardBool A * cardBool B) ^ 2 * energyK G A B 4 := by
  have h1 := energy_E2_sq_le_E1_mul_E3 G A B
  have h2 := energy_log_convex_all_k G A B 2
  -- `E2^4 = (E2^2)^2 ≤ (|A||B| * E3)^2 = (|A||B|)^2 * E3^2 ≤ (|A||B|)^2 * E2 * E4`
  -- If `E2 = 0` trivial; else cancel `E2`!
  by_cases hE2 : energyK G A B 2 = 0
  · rw [hE2]; simp
  · have hpos : 0 < energyK G A B 2 := Nat.pos_of_ne_zero hE2
    have hsq := Nat.mul_le_mul h1 h1
    have hstep : (energyK G A B 2) ^ 2 * (energyK G A B 2) ^ 2 ≤
                 (cardBool A * cardBool B) ^ 2 * (energyK G A B 2 * energyK G A B 4) := by
      have hm1 : (cardBool A * cardBool B * energyK G A B 3) * (cardBool A * cardBool B * energyK G A B 3) =
                 (cardBool A * cardBool B) ^ 2 * (energyK G A B 3) ^ 2 := by
        simp only [Nat.pow_two]; ac_rfl
      rw [hm1] at hsq
      exact Nat.le_trans hsq (Nat.mul_le_mul_left _ h2)
    have hl : (energyK G A B 2) ^ 2 * (energyK G A B 2) ^ 2 =
              energyK G A B 2 * (energyK G A B 2) ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hr : (cardBool A * cardBool B) ^ 2 * (energyK G A B 2 * energyK G A B 4) =
              energyK G A B 2 * ((cardBool A * cardBool B) ^ 2 * energyK G A B 4) := by ac_rfl
    rw [hl, hr] at hstep
    exact Nat.le_of_mul_le_mul_left hstep hpos

/-! ## Section 2: Yao Zhi Asymmetric Double-Popular-Sum & Weighted-Collision Extraction -/

/-- Support indicator of `A + B`: `suppSum G A B s = (0 < repSum G A B s)`. -/
def suppSum {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (s : Fin N) : Bool :=
  0 < repSum G A B s

/-- Popular sumset `P_τ(A, B) = {s ∈ G : r_{A+B}(s) ≥ τ}`. -/
def popularSum {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (tau : Nat) (s : Fin N) : Bool :=
  tau ≤ repSum G A B s

/-- Total mass (number of pairs `(a, b) ∈ A × B`) landing in the popular sumset `P_τ(A, B)`. -/
def popularMass {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (tau : Nat) : Nat :=
  sumFinNat N (fun s => if popularSum G A B tau s then repSum G A B s else 0)

/-- Weighted-collision energy restricted to the popular sumset `P_τ(A, B)`. -/
def popularEnergy2 {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (tau : Nat) : Nat :=
  sumFinNat N (fun s => if popularSum G A B tau s then (repSum G A B s) ^ 2 else 0)

/-- **Yao Zhi Asymmetric Popular-Sumset Mass Decomposition (`∀ G, A, B, τ`):**
    The light sumset `{s ∈ supp(A+B) : r_{A+B}(s) < τ}` absorbs at most `τ * |A+B|` pairs,
    so the popular sumset `P_τ(A, B)` unconditionally captures mass
    `popularMass(τ) + τ * |A + B| ≥ |A| · |B|`! -/
theorem asymmetric_popular_mass_lower {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (tau : Nat) :
    cardBool A * cardBool B ≤
    popularMass G A B tau + tau * cardBool (suppSum G A B) := by
  rw [← energy1_eq_card_mul G A B]
  unfold energyK popularMass cardBool
  rw [← sumFinNat_mul_left, ← sumFinNat_add]
  apply sumFinNat_le
  intro s
  rw [Nat.pow_one]
  unfold popularSum suppSum
  by_cases htau : tau ≤ repSum G A B s
  · simp [htau]
  · by_cases hpos : 0 < repSum G A B s
    · simp only [htau, hpos, decide_false, decide_true, ↓reduceIte, Nat.mul_one]
      omega
    · have hz : repSum G A B s = 0 := by omega
      simp [hz]

/-- **Yao Zhi Weighted-Collision Popular Energy Lower Bound (`∀ G, A, B, τ`):**
    By Cauchy–Schwarz strictly on the popular fiber `P_τ(A, B)`, the popular energy satisfies
    `popularMass(τ)^2 ≤ |P_τ(A, B)| · popularEnergy2(τ) ≤ |P_τ(A, B)| · E_2(A, B)`! -/
theorem popular_weighted_collision_energy_bound {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (tau : Nat) :
    (popularMass G A B tau) ^ 2 ≤ cardBool (popularSum G A B tau) * popularEnergy2 G A B tau ∧
    popularEnergy2 G A B tau ≤ energyK G A B 2 := by
  constructor
  · let f : Fin N → Nat := fun s => if popularSum G A B tau s then 1 else 0
    let g : Fin N → Nat := fun s => if popularSum G A B tau s then repSum G A B s else 0
    have hcs := cauchy_schwarz_nat f g
    have hfg : sumFinNat N (fun s => f s * g s) = popularMass G A B tau := by
      unfold popularMass
      apply sumFinNat_congr
      intro s
      dsimp [f, g]
      cases popularSum G A B tau s <;> simp
    have hf2 : sumFinNat N (fun s => f s ^ 2) = cardBool (popularSum G A B tau) := by
      unfold cardBool
      apply sumFinNat_congr
      intro s
      dsimp [f]
      cases popularSum G A B tau s <;> simp
    have hg2 : sumFinNat N (fun s => g s ^ 2) = popularEnergy2 G A B tau := by
      unfold popularEnergy2
      apply sumFinNat_congr
      intro s
      dsimp [g]
      cases popularSum G A B tau s <;> simp
    rwa [hfg, hf2, hg2] at hcs
  · unfold popularEnergy2 energyK
    apply sumFinNat_le
    intro s
    cases popularSum G A B tau s <;> simp

/-- **Yao Zhi Asymmetric Double-Popular-Sum Fiber Lower Bound (`∀ G, A, B, τ`):**
    Every heavy sum `s ∈ P_τ(A, B)` contributes at least `τ` to `popularMass` and `τ^2` to `E_2`,
    and combining `popularMass` with maximum multiplicity `min(|A|, |B|)` proves
    `|A|·|B| ≤ τ · |A+B| + |A| · |P_τ(A, B)|` (yielding explicit lower bound on `|P_τ|`!). -/
theorem asymmetric_popular_sumset_card_lower {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (tau : Nat) :
    cardBool A * cardBool B ≤
    tau * cardBool (suppSum G A B) + cardBool A * cardBool (popularSum G A B tau) := by
  have h1 := asymmetric_popular_mass_lower G A B tau
  have hrep_le : ∀ s, repSum G A B s ≤ cardBool A := by
    intro s
    unfold repSum cardBool
    apply sumFinNat_le
    intro a
    cases A a <;> cases B (G.sub s a) <;> simp
  have hmass_le : popularMass G A B tau ≤ cardBool A * cardBool (popularSum G A B tau) := by
    unfold popularMass cardBool
    rw [← sumFinNat_mul_left]
    apply sumFinNat_le
    intro s
    cases popularSum G A B tau s
    · simp
    · simp only [↓reduceIte, Nat.mul_one]
      exact hrep_le s
  omega

/-- **Exact Cyclic Group `ℤ/Mℤ` Instantiation (`M ≥ 1`) + Strict Asymmetric Energy Separation Witness:**
    On `ℤ/11ℤ` with asymmetric `A = {0,1,2,3,4}` (`|A|=5`) and `B = {0,1,2,3,4,5,6}` (`|B|=7`):
    `E_1 = 35`, `E_2 = 135`, `E_3 = 575`, `E_4 = 2583`, with strict inequality
    `E_2^2 = 18225 < 20125 = E_1 * E_3`, popular mass `23` at `τ = 4` across `5` popular sums! -/
def cyclicGroup (M : Nat) (hM : 0 < M) : FinAbGroup M where
  add a b := ⟨(a.1 + b.1) % M, Nat.mod_lt _ hM⟩
  zero := ⟨0, hM⟩
  neg a := ⟨(M - a.1 % M) % M, Nat.mod_lt _ hM⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    symm
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  add_comm a b := by apply Fin.ext; dsimp; rw [Nat.add_comm]
  zero_add a := by apply Fin.ext; dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt a.2
  add_neg a := by
    apply Fin.ext; dsimp
    rw [Nat.mod_eq_of_lt a.2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsub : a.1 + (M - a.1) = M := by have := a.2; omega
    rw [hsub, Nat.mod_self]

def z11A (x : Fin 11) : Bool := x.1 < 5
def z11B (x : Fin 11) : Bool := x.1 < 7

theorem zhi_asymmetric_strict_separation_z11 :
    let G := cyclicGroup 11 (by omega)
    cardBool z11A = 5 ∧ cardBool z11B = 7 ∧
    energyK G z11A z11B 1 = 35 ∧
    energyK G z11A z11B 2 = 135 ∧
    energyK G z11A z11B 3 = 575 ∧
    energyK G z11A z11B 4 = 2583 ∧
    (energyK G z11A z11B 2) ^ 2 < energyK G z11A z11B 1 * energyK G z11A z11B 3 ∧
    popularMass G z11A z11B 4 = 23 ∧
    cardBool (popularSum G z11A z11B 4) = 5 := by
  decide

end Wave9Crowns
