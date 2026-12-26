/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

namespace Wave9Crowns

/-!
# ExactRat & Pure-Kernel Balanced Binary Lookup Trees

Zero-Mathlib exact rational arithmetic (`QRat`) and balanced binary trees (`NatTree`)
for `O(log |V|)` kernel-checked lookup without `native_decide` or floating-point rounding.
-/

/-- Exact rational number represented as `num / den` with `den > 0`. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq, Repr

namespace QRat

def ofInt (z : Int) : QRat := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩

def mkNorm (num : Int) (den : Nat) (hden : 0 < den) : QRat :=
  let g := Nat.gcd num.natAbs den
  if hg : 0 < g then
    ⟨num / (g : Int), den / g, Nat.div_pos (Nat.le_of_dvd hden (Nat.gcd_dvd_right _ _)) hg⟩
  else
    ⟨num, den, hden⟩

def zero : QRat := ofNat 0
def one : QRat := ofNat 1

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : QRat) : QRat := add a (neg b)

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : QRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def eqv (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

instance : Add QRat := ⟨add⟩
instance : Neg QRat := ⟨neg⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

instance (a b : QRat) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (a < b) := inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (eqv a b) := inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

theorem le_refl (a : QRat) : a ≤ a := Int.le_refl _

theorem le_trans {a b c : QRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have h1' : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have h2' : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [h1', h2']
    exact Int.le_trans h1 (hmid ▸ h2)
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_le_of_lt {a b c : QRat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) < c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have h1' : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have h2' : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [h1', h2']
    exact Int.lt_of_le_of_lt h1 (hmid ▸ h2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem add_le_add {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change c.num * (d.den : Int) ≤ d.num * (c.den : Int) at h2
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
         (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have ha : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg _
  have hb : (0 : Int) ≤ (b.den : Int) := Int.natCast_nonneg _
  have hc : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg _
  have hd : (0 : Int) ≤ (d.den : Int) := Int.natCast_nonneg _
  have hcd : (0 : Int) ≤ (c.den : Int) * (d.den : Int) := Int.mul_nonneg hc hd
  have hab : (0 : Int) ≤ (a.den : Int) * (b.den : Int) := Int.mul_nonneg ha hb
  have p1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 hcd
  have p2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 hab
  have hbd : ((b.den * d.den : Nat) : Int) = (b.den : Int) * (d.den : Int) := Int.natCast_mul _ _
  have hac : ((a.den * c.den : Nat) : Int) = (a.den : Int) * (c.den : Int) := Int.natCast_mul _ _
  rw [hbd, hac]
  have e1 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  have e2 : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  rw [e1, e2]
  exact Int.add_le_add p1 p2

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (hc : zero ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  change (0 : Int) * (c.den : Int) ≤ c.num * (1 : Int) at hc
  have hcn : (0 : Int) ≤ c.num := by omega
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
         (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  have hcb : ((c.den * b.den : Nat) : Int) = (c.den : Int) * (b.den : Int) := Int.natCast_mul _ _
  have hca : ((c.den * a.den : Nat) : Int) = (c.den : Int) * (a.den : Int) := Int.natCast_mul _ _
  rw [hcb, hca]
  have hcc : (0 : Int) ≤ c.num * (c.den : Int) := Int.mul_nonneg hcn (Int.natCast_nonneg _)
  have h := Int.mul_le_mul_of_nonneg_left hab hcc
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact h

theorem mul_comm (a b : QRat) : a * b = b * a := by
  cases a with | mk an ad ha =>
  cases b with | mk bn bd hb =>
  change QRat.mk (an * bn) (ad * bd) _ = QRat.mk (bn * an) (bd * ad) _
  congr 1
  · exact Int.mul_comm an bn
  · exact Nat.mul_comm ad bd

theorem mul_le_mul_of_nonneg_right {a b c : QRat} (hab : a ≤ b) (hc : zero ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem nonneg_of_nat (n : Nat) : zero ≤ ofNat n := by
  change (0 : Int) * (1 : Int) ≤ (n : Int) * (1 : Int)
  omega

def pow (a : QRat) : Nat → QRat
  | 0 => one
  | n + 1 => a * pow a n

theorem pow_nonneg {a : QRat} (ha : zero ≤ a) : ∀ n, zero ≤ pow a n
  | 0 => by change (0 : Int) * 1 ≤ 1 * 1; omega
  | n + 1 => by
      have ih := pow_nonneg ha n
      have h0 : a * zero ≤ a * pow a n := mul_le_mul_of_nonneg_left ha ih
      have hz : zero ≤ a * zero := by
        change (0 : Int) * ((a.den * 1 : Nat) : Int) ≤ (a.num * 0) * (1 : Int)
        simp
      exact le_trans hz h0

theorem pow_le_pow {a b : QRat} (ha : zero ≤ a) (hab : a ≤ b) : ∀ n, pow a n ≤ pow b n
  | 0 => le_refl _
  | n + 1 => by
      have ih := pow_le_pow ha hab n
      have hb : zero ≤ b := le_trans ha hab
      have h1 : a * pow a n ≤ b * pow a n := mul_le_mul_of_nonneg_right hab (pow_nonneg ha n)
      have h2 : b * pow a n ≤ b * pow b n := mul_le_mul_of_nonneg_left hb ih
      exact le_trans h1 h2

end QRat

/-- Complete binary lookup tree of fixed depth for `O(depth)` pure-kernel access. -/
inductive NatTree where
  | leaf (v : Nat) : NatTree
  | node (l r : NatTree) : NatTree
deriving DecidableEq, Repr

namespace NatTree

/-- Lookup entry at index `idx` in a tree of depth `d` using LSB-first binary branching. -/
def get : Nat → NatTree → Nat → Nat
  | 0, leaf v, _ => v
  | 0, node l _, _ => get 0 l 0
  | _ + 1, leaf v, _ => v
  | d + 1, node l r, idx =>
      if idx % 2 == 0 then get d l (idx / 2) else get d r (idx / 2)

end NatTree

/-- Generic `Nat` range universal check (`∀ i < n, P i`), pure-kernel decidable. -/
def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allBelow k f && f k

theorem allBelow_true_iff (n : Nat) (f : Nat → Bool) :
    allBelow n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hk : i = k
      · subst hk; exact h2
      · exact h1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-- Structurally recursive range check over `[lo, lo + len)` — reduces natively in `decide`! -/
def allRange (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allRange lo n f && f (lo + n)

theorem allRange_true_iff (lo len : Nat) (f : Nat → Bool) :
    allRange lo len f = true ↔ ∀ i, lo ≤ i → i < lo + len → f i = true := by
  induction len with
  | zero =>
    simp only [allRange]
    constructor
    · intro _ i h1 h2; omega
    · intro _; trivial
  | succ n ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hlo hhi
      by_cases heq : i = lo + n
      · subst heq; exact h2
      · exact h1 i hlo (by omega)
    · intro h
      exact ⟨fun i hlo hhi => h i hlo (by omega), h (lo + n) (by omega) (by omega)⟩

/-- Structurally recursive binary-tree range check over `[lo, lo + 2^d)` (stack depth `d`!). -/
def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allPow2 d lo f && allPow2 d (lo + 2 ^ d) f

theorem allPow2_true_iff (d : Nat) :
    ∀ lo f, allPow2 d lo f = true ↔ ∀ i, lo ≤ i → i < lo + 2 ^ d → f i = true := by
  induction d with
  | zero =>
    intro lo f
    simp only [allPow2, Nat.pow_zero]
    constructor
    · intro h i h1 h2
      have : i = lo := by omega
      subst this; exact h
    · intro h; exact h lo (Nat.le_refl _) (by omega)
  | succ d ih =>
    intro lo f
    simp only [allPow2, Bool.and_eq_true, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [hpow]
    constructor
    · rintro ⟨hL, hR⟩ i h1 h2
      by_cases hmid : i < lo + 2 ^ d
      · exact hL i h1 hmid
      · exact hR i (by omega) (by omega)
    · intro h
      exact ⟨fun i h1 h2 => h i h1 (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

end Wave9Crowns
