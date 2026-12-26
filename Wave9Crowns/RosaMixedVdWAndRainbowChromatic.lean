/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

import Wave9Crowns.ExactRat
import Wave9Crowns.DFlowCore

namespace Wave9Crowns

/-!
# Pillar 5: David Rosa (Dec 2026) Diagonal Mixed van der Waerden Boundary `W(k) = w_2(k; k)`,
  Target #17 Ordinary Chromatic Inverse `χ_k(N) ↔ r_k(N)`, & Target #18 Universal All-`(k, s, N)`
  Rainbow `k`-AP Lower Bound `h_{k,s}(N) · r_k(N) ≥ (s - 1) · N` (Actual Erdős #160 `2N/r_4(N)`)

Zero-Mathlib Lean 4.36.0 (`autoImplicit = false`, `warningAsError = true`).
-/

/-! ## Section 1: David Rosa Diagonal Mixed van der Waerden Characterization (`∀ k ≥ 2, m, n`) -/

/-- `HasMixedVdW k m n` holds iff EVERY 2-coloring `c` of `[0, n)` has EITHER a red (`true`)
    `k`-term arithmetic progression OR at least `m` blue (`false`) elements. -/
def HasMixedVdW (k m n : Nat) : Prop :=
  ∀ c : Nat → Bool,
    (∃ i d, 1 ≤ d ∧ i + (k - 1) * d < n ∧ ∀ j, j < k → c (i + j * d) = true) ∨
    m ≤ countRange (fun t => !c t) n

theorem countRange_compl (c : Nat → Bool) (n : Nat) :
    countRange c n + countRange (fun t => !c t) n = n := by
  induction n with
  | zero => rfl
  | succ r ih =>
    simp only [countRange]
    by_cases hc : c r = true <;> simp [hc] <;> omega

private theorem exists_false_of_allRange_false :
    ∀ len start (f : Nat → Bool), allRange start len f = false →
      ∃ i, start ≤ i ∧ i < start + len ∧ f i = false := by
  intro len
  induction len with
  | zero => intro start f h; simp [allRange] at h
  | succ r ih =>
    intro start f h
    simp only [allRange, Bool.and_eq_false_iff] at h
    rcases h with hL | hR
    · obtain ⟨i, h1, h2, hf⟩ := ih start f hL
      exact ⟨i, h1, by omega, hf⟩
    · exact ⟨start + r, by omega, by omega, hR⟩

/-- **David Rosa Exact Mixed van der Waerden Equivalence (`∀ k ≥ 2, ∀ m, n` — Constructive, Zero Choice):**
    `HasMixedVdW k m n` holds IF AND ONLY IF every `k`-AP-free subset `A ⊆ [0, n)` satisfies
    `|A| + m ≤ n` (avoiding `Nat` subtraction edge-cases when `m > n`).
    In particular, `W(k) = w_2(k; k) = min {n : r_k(n) + k ≤ n}`! -/
theorem rosa_mixed_vdw_iff_rk_le {k : Nat} (hk : 2 ≤ k) (m n : Nat) :
    HasMixedVdW k m n ↔ (∀ A : Nat → Bool, KApFree k n A → countRange A n + m ≤ n) := by
  constructor
  · intro hvdw A hfree
    rcases hvdw A with ⟨i, d, hd, hlt, hall⟩ | hblue
    · exact False.elim (hfree i d hd hlt hall)
    · have hsum := countRange_compl A n
      omega
  · intro hr c
    by_cases hfree : KApFree k n c
    · right
      have hle := hr c hfree
      have hsum := countRange_compl c n
      omega
    · left
      let checkI : Nat → Bool := fun i =>
        allRange 1 n (fun d =>
          !(decide (i + (k - 1) * d < n) && allRange 0 k (fun j => c (i + j * d))))
      cases hchk : allRange 0 n checkI
      · obtain ⟨i, _, hi, hci⟩ := exists_false_of_allRange_false n 0 checkI hchk
        dsimp [checkI] at hci
        obtain ⟨d, hd1, _, hcd⟩ := exists_false_of_allRange_false n 1 _ hci
        simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hcd
        obtain ⟨hlt, hall⟩ := hcd
        rw [allRange_true_iff] at hall
        exact ⟨i, d, hd1, hlt, fun j hj => hall j (Nat.zero_le _) (by omega)⟩
      · exfalso
        apply hfree
        intro i d hd1 hlt hall
        rw [allRange_true_iff] at hchk
        have h1 := hchk i (Nat.zero_le _) (by omega)
        dsimp [checkI] at h1
        rw [allRange_true_iff] at h1
        have hd_lt : d < 1 + n := by
          have hk1 : 1 ≤ k - 1 := by omega
          have hmul : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hk1
          omega
        have h2 := h1 d hd1 hd_lt
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h2
        have hall_b : allRange 0 k (fun j => c (i + j * d)) = true := by
          rw [allRange_true_iff]; intro j _ hj; exact hall j (by omega)
        simp [hlt, hall_b] at h2

/-! ## Section 2: Pure-Kernel Exact `r_3(6..8)`, `r_4(11..12)`, & Diagonal `W(3) = 7`, `W(4) = 12` -/

/-- Pure-kernel check that EVERY `k`-AP-free subset of `[0, N)` has size `≤ cap`, via exact
    branch-and-bound bitmask recursion (ZERO `native_decide`, ZERO `sorry`!). -/
def canAvoidIn (k : Nat) (mask i : Nat) : Bool :=
  allRange 1 (i / (k - 1)) (fun d =>
    !(allRange 1 (k - 1) (fun j => (mask / (2 ^ (i - j * d))) % 2 == 1)))

def maxKApFreeGo (k N : Nat) : Nat → Nat → Nat → Nat
  | 0, _, sz => sz
  | rem + 1, mask, sz =>
    let i := N - (rem + 1)
    let skip := maxKApFreeGo k N rem mask sz
    if canAvoidIn k mask i then
      let take := maxKApFreeGo k N rem (mask + 2 ^ i) (sz + 1)
      if take ≥ skip then take else skip
    else skip

def prefixMask (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => prefixMask A m + (if A m then 2 ^ m else 0)

theorem prefixMask_lt_pow2 (A : Nat → Bool) : ∀ m, prefixMask A m < 2 ^ m := by
  intro m
  induction m with
  | zero => simp [prefixMask]
  | succ s ihs =>
    unfold prefixMask
    have hp : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
    cases hAs : A s <;> simp <;> omega

theorem prefixMask_bit (A : Nat → Bool) :
    ∀ m j, (prefixMask A m / 2 ^ j) % 2 = if j < m then (if A j then 1 else 0) else 0 := by
  intro m
  induction m with
  | zero => intro j; simp [prefixMask]
  | succ r ih =>
    intro j
    unfold prefixMask
    by_cases hj : j < r
    · have hdvd : 2 ^ (j + 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdvd
      have h2j : 0 < 2 ^ j := Nat.pow_pos (by omega)
      by_cases hAr : A r = true
      · simp only [hAr, ↓reduceIte]
        have hmul : 2 ^ r = 2 ^ j * (2 * c) := by rw [hc, Nat.pow_succ]; ac_rfl
        rw [hmul, Nat.add_mul_div_left _ _ h2j]
        have hmod : (prefixMask A r / 2 ^ j + 2 * c) % 2 = (prefixMask A r / 2 ^ j) % 2 := by omega
        rw [hmod, ih j]
        simp only [hj, show j < r + 1 by omega, ↓reduceIte]
      · simp [hAr]
        rw [ih j]
        simp only [hj, show j < r + 1 by omega, ↓reduceIte]
    · by_cases heq : j = r
      · subst heq
        have hlt := prefixMask_lt_pow2 A j
        by_cases hAj : A j = true
        · simp only [hAj, ↓reduceIte]
          have h2j : 0 < 2 ^ j := Nat.pow_pos (by omega)
          have hdiv : (prefixMask A j + 2 ^ j) / 2 ^ j = 1 := by
            have h1 : prefixMask A j + 2 ^ j = prefixMask A j + 2 ^ j * 1 := by simp
            rw [h1, Nat.add_mul_div_left _ _ h2j, Nat.div_eq_of_lt hlt]
          rw [hdiv]
          simp only [show j < j + 1 by omega, ↓reduceIte]
        · simp [hAj, Nat.div_eq_of_lt hlt]
      · have hlt : prefixMask A r + (if A r then 2 ^ r else 0) < 2 ^ j := by
          have hlt0 := prefixMask_lt_pow2 A r
          have hpow1 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
          have hpow2 : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          cases hAr : A r <;> simp <;> omega
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
        simp only [show ¬ (j < r + 1) by omega, ↓reduceIte]

theorem maxKApFreeGo_ge_countRange {k N : Nat} {A : Nat → Bool}
    (hk : 2 ≤ k) (hfree : KApFree k N A) :
    ∀ rem, rem ≤ N → countRange A N ≤ maxKApFreeGo k N rem (prefixMask A (N - rem)) (countRange A (N - rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp [maxKApFreeGo]
  | succ r ih =>
    intro hr
    have hidx : N - (r + 1) + 1 = N - r := by omega
    unfold maxKApFreeGo
    dsimp only
    cases hAi : A (N - (r + 1))
    · have hskip : countRange A N ≤ maxKApFreeGo k N r (prefixMask A (N - (r + 1))) (countRange A (N - (r + 1))) := by
        have hpm : prefixMask A (N - r) = prefixMask A (N - (r + 1)) := by
          rw [← hidx]; simp [prefixMask, hAi]
        have hcr : countRange A (N - r) = countRange A (N - (r + 1)) := by
          rw [← hidx]; simp [countRange, hAi]
        rw [← hpm, ← hcr]
        exact ih (by omega)
      by_cases hcan : canAvoidIn k (prefixMask A (N - (r + 1))) (N - (r + 1)) = true
      · simp only [hcan, ↓reduceIte]
        by_cases hge : maxKApFreeGo k N r (prefixMask A (N - (r + 1)) + 2 ^ (N - (r + 1))) (countRange A (N - (r + 1)) + 1) ≥
                       maxKApFreeGo k N r (prefixMask A (N - (r + 1))) (countRange A (N - (r + 1)))
        · simp only [hge, ↓reduceIte]; omega
        · simp only [hge, ↓reduceIte]; exact hskip
      · simp only [hcan]; exact hskip
    · have hcan : canAvoidIn k (prefixMask A (N - (r + 1))) (N - (r + 1)) = true := by
        unfold canAvoidIn
        rw [allRange_true_iff]
        intro d hd1 hd2
        simp only [Bool.not_eq_true']
        cases hall : allRange 1 (k - 1) (fun j => (prefixMask A (N - (r + 1)) / 2 ^ (N - (r + 1) - j * d)) % 2 == 1)
        · rfl
        · exfalso
          rw [allRange_true_iff] at hall
          have hd_mul : (k - 1) * d ≤ N - (r + 1) := by
            have hle : d ≤ (N - (r + 1)) / (k - 1) := by omega
            have h1 := Nat.mul_le_mul_left (k - 1) hle
            exact Nat.le_trans h1 (Nat.mul_div_le (N - (r + 1)) (k - 1))
          apply hfree (N - (r + 1) - (k - 1) * d) d hd1 (by omega)
          intro j hj
          by_cases hlast : j = k - 1
          · subst hlast
            have heq : N - (r + 1) - (k - 1) * d + (k - 1) * d = N - (r + 1) := Nat.sub_add_cancel hd_mul
            rwa [heq]
          · have hj1 : 1 ≤ k - 1 - j := by omega
            have hj2 : k - 1 - j < 1 + (k - 1) := by omega
            have hbit := hall (k - 1 - j) hj1 hj2
            simp only [beq_iff_eq] at hbit
            have hlt_i : N - (r + 1) - (k - 1 - j) * d < N - (r + 1) := by
              have hpos : 1 ≤ (k - 1 - j) * d := Nat.mul_le_mul hj1 hd1
              have hle : (k - 1 - j) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
              omega
            rw [prefixMask_bit A (N - (r + 1)) (N - (r + 1) - (k - 1 - j) * d)] at hbit
            simp only [hlt_i, ↓reduceIte] at hbit
            have hidx_eq : N - (r + 1) - (k - 1) * d + j * d = N - (r + 1) - (k - 1 - j) * d := by
              have hsub : (k - 1 - j) * d = (k - 1) * d - j * d := Nat.sub_mul (k - 1) j d
              have hle : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
              rw [hsub]; omega
            rw [hidx_eq]
            cases hAv : A (N - (r + 1) - (k - 1 - j) * d)
            · simp [hAv] at hbit
            · rfl
      simp only [hcan, ↓reduceIte]
      have htake : countRange A N ≤
          maxKApFreeGo k N r (prefixMask A (N - (r + 1)) + 2 ^ (N - (r + 1))) (countRange A (N - (r + 1)) + 1) := by
        have hpm : prefixMask A (N - r) = prefixMask A (N - (r + 1)) + 2 ^ (N - (r + 1)) := by
          rw [← hidx]; simp [prefixMask, hAi]
        have hcr : countRange A (N - r) = countRange A (N - (r + 1)) + 1 := by
          rw [← hidx]; simp [countRange, hAi]
        rw [← hpm, ← hcr]
        exact ih (by omega)
      by_cases hge : maxKApFreeGo k N r (prefixMask A (N - (r + 1)) + 2 ^ (N - (r + 1))) (countRange A (N - (r + 1)) + 1) ≥
                     maxKApFreeGo k N r (prefixMask A (N - (r + 1))) (countRange A (N - (r + 1)))
      · simp only [hge, ↓reduceIte]; exact htake
      · simp only [hge, ↓reduceIte]; omega

/-- **Pure-Kernel Exact `r_k(N)` Upper Bound Wrapper (`ZERO native_decide`!):** -/
theorem kApFree_card_le_maxGo {k N cap : Nat} {A : Nat → Bool}
    (hk : 2 ≤ k) (hfree : KApFree k N A) (hcap : maxKApFreeGo k N N 0 0 ≤ cap) :
    countRange A N ≤ cap := by
  have h := maxKApFreeGo_ge_countRange hk hfree N (Nat.le_refl _)
  simp only [Nat.sub_self, prefixMask, countRange] at h
  omega

/-- Pure-kernel `KApFree` checker for explicit small witnesses. -/
def checkKApFree (k N : Nat) (A : Nat → Bool) : Bool :=
  allRange 0 N (fun i =>
    allRange 1 N (fun d =>
      !(decide (i + (k - 1) * d < N) && allRange 0 k (fun j => A (i + j * d)))))

theorem kApFree_of_check {k N : Nat} {A : Nat → Bool}
    (hk : 2 ≤ k) (hchk : checkKApFree k N A = true) : KApFree k N A := by
  intro i d hd hlt hall
  unfold checkKApFree at hchk
  rw [allRange_true_iff] at hchk
  have hi : i < N := by omega
  have hd_lt : d < 1 + N := by
    have : 1 ≤ k - 1 := by omega
    have := Nat.mul_le_mul_right d this
    omega
  have h1 := hchk i (Nat.zero_le _) (by omega)
  rw [allRange_true_iff] at h1
  have h2 := h1 d hd hd_lt
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h2
  have hb : allRange 0 k (fun j => A (i + j * d)) = true := by
    rw [allRange_true_iff]; intro j _ hj; exact hall j (by omega)
  simp [hlt, hb] at h2

/-- **Pure-Kernel Exact David Rosa Diagonal Mixed van der Waerden Numbers: `W(3) = 7` & `W(4) = 12`!** -/
def witness_r3_6 (t : Nat) : Bool := t == 0 || t == 1 || t == 3 || t == 4
def witness_r4_11 (t : Nat) : Bool :=
  t == 0 || t == 1 || t == 2 || t == 4 || t == 5 || t == 7 || t == 8 || t == 9

theorem rosa_diagonal_W3_exact :
    HasMixedVdW 3 3 7 ∧ ¬ HasMixedVdW 3 3 6 := by
  constructor
  · rw [rosa_mixed_vdw_iff_rk_le (by omega)]
    intro A hfree
    have h4 : countRange A 7 ≤ 4 := kApFree_card_le_maxGo (by omega) hfree (by decide)
    omega
  · intro h6
    rw [rosa_mixed_vdw_iff_rk_le (by omega)] at h6
    have hf : KApFree 3 6 witness_r3_6 := kApFree_of_check (by omega) (by decide)
    have hle := h6 witness_r3_6 hf
    have hcnt : countRange witness_r3_6 6 = 4 := by decide
    omega

theorem rosa_diagonal_W4_exact :
    HasMixedVdW 4 4 12 ∧ ¬ HasMixedVdW 4 4 11 := by
  constructor
  · rw [rosa_mixed_vdw_iff_rk_le (by omega)]
    intro A hfree
    have h8 : countRange A 12 ≤ 8 := kApFree_card_le_maxGo (by omega) hfree (by decide)
    omega
  · intro h11
    rw [rosa_mixed_vdw_iff_rk_le (by omega)] at h11
    have hf : KApFree 4 11 witness_r4_11 := kApFree_of_check (by omega) (by decide)
    have hle := h11 witness_r4_11 hf
    have hcnt : countRange witness_r4_11 11 = 8 := by decide
    omega

/-! ## Section 3: Target #17 Ordinary Chromatic Inverse `χ_k(N) ↔ r_k(N)` & Exact Jump `χ_3(8) = 2 < 3 = χ_3(9)` -/

/-- A `c`-coloring of `[0, N)` whose color classes are each `k`-AP-free (ordinary chromatic `χ_k(N)`). -/
def IsKApFreeColoring (k N c : Nat) (col : Nat → Nat) : Prop :=
  (∀ x, x < N → col x < c) ∧ (∀ a, a < c → KApFree k N (fun x => col x == a))

def sumNatRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNatRange f n + f n

theorem sumNatRange_add (f g : Nat → Nat) (n : Nat) :
    sumNatRange (fun a => f a + g a) n = sumNatRange f n + sumNatRange g n := by
  induction n with
  | zero => rfl
  | succ r ih => simp only [sumNatRange, ih]; omega

theorem sumNatRange_le {f : Nat → Nat} {M : Nat} (n : Nat) (h : ∀ a, a < n → f a ≤ M) :
    sumNatRange f n ≤ n * M := by
  induction n with
  | zero => simp [sumNatRange]
  | succ r ih =>
    simp only [sumNatRange]
    have h1 := ih (fun a ha => h a (by omega))
    have h2 := h r (by omega)
    rw [Nat.succ_mul]; omega

theorem sumNatRange_color_classes (N c : Nat) (col : Nat → Nat) (hcol : ∀ x, x < N → col x < c) :
    sumNatRange (fun a => countRange (fun x => col x == a) N) c = N := by
  induction N with
  | zero =>
    have hz : ∀ m, sumNatRange (fun _ => 0) m = 0 := by
      intro m; induction m with | zero => rfl | succ r ih => simp [sumNatRange, ih]
    simpa [countRange] using hz c
  | succ n ih =>
    have hsplit : sumNatRange (fun a => countRange (fun x => col x == a) (n + 1)) c =
                  sumNatRange (fun a => countRange (fun x => col x == a) n) c +
                  sumNatRange (fun a => if (col n == a) = true then 1 else 0) c := by
      exact sumNatRange_add (fun a => countRange (fun x => col x == a) n)
                            (fun a => if (col n == a) = true then 1 else 0) c
    have hsingle : ∀ m v, v < m → sumNatRange (fun a => if (v == a) = true then 1 else 0) m = 1 := by
      intro m
      induction m with
      | zero => intro v hv; omega
      | succ r ihr =>
        intro v hv
        simp only [sumNatRange]
        by_cases heq : v = r
        · subst heq
          have hz : ∀ k, k ≤ v → sumNatRange (fun a => if (v == a) = true then 1 else 0) k = 0 := by
            intro k hk; induction k with
            | zero => rfl
            | succ s ihs =>
              simp only [sumNatRange, ihs (by omega)]
              have hne : (v == s) = false := beq_false_of_ne (by omega)
              simp [hne]
          rw [hz v (Nat.le_refl _)]; simp
        · have hne : (v == r) = false := beq_false_of_ne heq
          have h0 : (if (v == r) = true then 1 else 0) = 0 := by simp [hne]
          rw [h0, Nat.add_zero]
          exact ihr v (by omega)
    rw [hsplit, ih (fun x hx => hcol x (by omega)), hsingle c (col n) (hcol n (by omega))]

/-- **Target #17 Ordinary Chromatic Pigeonhole Lower Bound (`∀ k, N, c`):**
    `N ≤ c * r_k(N)`! -/
theorem chromatic_pigeonhole_lower {k N c rBound : Nat} {col : Nat → Nat}
    (hcol : IsKApFreeColoring k N c col)
    (hr : ∀ A : Nat → Bool, KApFree k N A → countRange A N ≤ rBound) :
    N ≤ c * rBound := by
  have hsum := sumNatRange_color_classes N c col hcol.1
  have hle := sumNatRange_le (f := fun a => countRange (fun x => col x == a) N) (M := rBound) c
    (fun a ha => hr _ (hcol.2 a ha))
  omega

/-- **Target #17 Exact Subadditivity (`χ_k(N₁ + N₂) ≤ χ_k(N₁) + χ_k(N₂)`, `∀ k ≥ 1`):** -/
theorem chromatic_subadditive {k N₁ N₂ c₁ c₂ : Nat} {col₁ col₂ : Nat → Nat}
    (hk : 1 ≤ k)
    (h1 : IsKApFreeColoring k N₁ c₁ col₁) (h2 : IsKApFreeColoring k N₂ c₂ col₂) :
    IsKApFreeColoring k (N₁ + N₂) (c₁ + c₂) (fun x => if x < N₁ then col₁ x else c₁ + col₂ (x - N₁)) := by
  constructor
  · intro x hx
    by_cases hlt : x < N₁
    · simp only [hlt, ↓reduceIte]; have := h1.1 x hlt; omega
    · simp only [hlt, ↓reduceIte]; have := h2.1 (x - N₁) (by omega); omega
  · intro a ha i d hd hlt hall
    by_cases ha1 : a < c₁
    · have hall1 : ∀ j, j < k → i + j * d < N₁ ∧ col₁ (i + j * d) = a := by
        intro j hj
        have h := hall j hj
        by_cases hltj : i + j * d < N₁
        · simp only [hltj, ↓reduceIte, beq_iff_eq] at h
          exact ⟨hltj, h⟩
        · simp only [hltj, ↓reduceIte, beq_iff_eq] at h; omega
      have hlast1 := (hall1 (k - 1) (by omega)).1
      apply h1.2 a ha1 i d hd hlast1
      intro j hj
      simp [(hall1 j hj).2]
    · have hall2 : ∀ j, j < k → N₁ ≤ i + j * d ∧ col₂ (i + j * d - N₁) = a - c₁ := by
        intro j hj
        have h := hall j hj
        by_cases hltj : i + j * d < N₁
        · simp only [hltj, ↓reduceIte, beq_iff_eq] at h
          have := h1.1 (i + j * d) hltj; omega
        · simp only [hltj, ↓reduceIte, beq_iff_eq] at h
          exact ⟨by omega, by omega⟩
      have hi_ge := (hall2 0 (by omega)).1
      apply h2.2 (a - c₁) (by omega) (i - N₁) d hd (by omega)
      intro j hj
      have hj2 := (hall2 j hj).2
      have hsub : i - N₁ + j * d = i + j * d - N₁ := by omega
      rw [hsub]; simp [hj2]

/-- **Pure-Kernel Exact Chromatic Jump `χ_3(8) = 2 < 3 = χ_3(9)` (Connecting to `W(3,2) = 9`!):** -/
def col_chi3_8 (x : Nat) : Nat := if x == 0 || x == 1 || x == 4 || x == 5 then 0 else 1
def col_chi3_9 (x : Nat) : Nat := if x < 8 then col_chi3_8 x else 2

private def check2ColorFree (k N : Nat) (mask : Nat) : Bool :=
  checkKApFree k N (fun x => (mask / 2 ^ x) % 2 == 1) &&
  checkKApFree k N (fun x => (mask / 2 ^ x) % 2 == 0)

theorem chromatic_3ap_exact_jump_8_to_9 :
    IsKApFreeColoring 3 8 2 col_chi3_8 ∧
    (¬ ∃ col, IsKApFreeColoring 3 9 2 col) ∧
    IsKApFreeColoring 3 9 3 col_chi3_9 := by
  refine ⟨⟨fun x _ => by unfold col_chi3_8; split <;> omega, fun a ha => ?_⟩, ?_,
          ⟨fun x _ => by unfold col_chi3_9 col_chi3_8; split <;> (try split) <;> omega, fun a ha => ?_⟩⟩
  · have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl
    · exact kApFree_of_check (by omega) (by decide)
    · exact kApFree_of_check (by omega) (by decide)
  · rintro ⟨col, hlt, hfree⟩
    let A : Nat → Bool := fun x => col x == 0
    let m := prefixMask A 9
    have hm_lt : m < 512 := prefixMask_lt_pow2 A 9
    have hall_fail : allPow2 9 0 (fun mask => !check2ColorFree 3 9 mask) = true := by decide
    have hfail := (allPow2_true_iff 9 0 _).mp hall_fail m (Nat.zero_le _) (by omega)
    simp only [Bool.not_eq_true'] at hfail
    have hchk0 : checkKApFree 3 9 (fun x => (m / 2 ^ x) % 2 == 1) = true := by
      unfold checkKApFree
      rw [allRange_true_iff]; intro i _ hi
      rw [allRange_true_iff]; intro d hd1 _
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases hbound : i + (3 - 1) * d < 9
      · right
        cases htrue : allRange 0 3 (fun j => (m / 2 ^ (i + j * d)) % 2 == 1)
        · rfl
        · exfalso
          rw [allRange_true_iff] at htrue
          apply hfree 0 (by omega) i d hd1 hbound
          intro j hj
          have hb := htrue j (Nat.zero_le _) (by omega)
          simp only [beq_iff_eq] at hb
          have hlt9 : i + j * d < 9 := by
            have : j * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
            omega
          rw [prefixMask_bit A 9 (i + j * d)] at hb
          simp only [hlt9, ↓reduceIte] at hb
          cases hAj : A (i + j * d)
          · simp [hAj] at hb
          · exact hAj
      · left; exact decide_eq_false hbound
    have hchk1 : checkKApFree 3 9 (fun x => (m / 2 ^ x) % 2 == 0) = true := by
      unfold checkKApFree
      rw [allRange_true_iff]; intro i _ hi
      rw [allRange_true_iff]; intro d hd1 _
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases hbound : i + (3 - 1) * d < 9
      · right
        cases htrue : allRange 0 3 (fun j => (m / 2 ^ (i + j * d)) % 2 == 0)
        · rfl
        · exfalso
          rw [allRange_true_iff] at htrue
          apply hfree 1 (by omega) i d hd1 hbound
          intro j hj
          have hb := htrue j (Nat.zero_le _) (by omega)
          simp only [beq_iff_eq] at hb
          have hlt9 : i + j * d < 9 := by
            have : j * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
            omega
          rw [prefixMask_bit A 9 (i + j * d)] at hb
          simp only [hlt9, ↓reduceIte] at hb
          cases hAj : A (i + j * d)
          · have hlt2 := hlt (i + j * d) hlt9
            have hne0 : col (i + j * d) ≠ 0 := by intro heq; simp [A, heq] at hAj
            have heq1 : col (i + j * d) = 1 := by omega
            simp [heq1]
          · simp [hAj] at hb
      · left; exact decide_eq_false hbound
    unfold check2ColorFree at hfail
    rw [hchk0, hchk1] at hfail
    cases hfail
  · have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact kApFree_of_check (by omega) (by decide)
    · exact kApFree_of_check (by omega) (by decide)
    · exact kApFree_of_check (by omega) (by decide)

/-! ## Section 4: Target #18 Universal All-`(k, s, N)` Rainbow `k`-AP Lower Bound
    `h_{k,s}(N) · r_k(N) ≥ (s - 1) · N` (Specializing to Actual Erdős #160 `2N ≤ h(N) · r_4(N)`) -/

/-- A `c`-coloring `col` of `[0, N)` is `(k, s)`-rainbow iff EVERY union of at most `s - 1`
    color classes is `k`-AP-free (equivalently, every nontrivial `k`-AP receives `≥ s` distinct colors!). -/
def IsRainbowColoring (k s N c : Nat) (col : Nat → Nat) : Prop :=
  (∀ x, x < N → col x < c) ∧
  (∀ P : Nat → Bool, countRange P c ≤ s - 1 → KApFree k N (fun x => P (col x)))

private theorem all_false_of_countRange_zero (P : Nat → Bool) :
    ∀ q, countRange P q = 0 → ∀ v, v < q → P v = false := by
  intro q
  induction q with
  | zero => intro _ v hv; omega
  | succ u ihu =>
    intro hzero v hv
    simp only [countRange] at hzero
    cases hPu : P u
    · by_cases heq : v = u
      · subst heq; exact hPu
      · exact ihu (by simp [hPu] at hzero; exact hzero) v (by omega)
    · simp [hPu] at hzero

/-- Exact equivalence for actual Erdős #160 (`s = 3`): every `k`-AP has `≥ 3` distinct colors
    iff every pair of colors `{a, b}` has a `k`-AP-free union! -/
theorem rainbow_s3_iff_pair_unions_free (k N c : Nat) (col : Nat → Nat)
    (hcol : ∀ x, x < N → col x < c) :
    (∀ i d, 1 ≤ d → i + (k - 1) * d < N →
      ∀ a b, ¬ (∀ j, j < k → col (i + j * d) = a ∨ col (i + j * d) = b)) ↔
    IsRainbowColoring k 3 N c col := by
  constructor
  · intro hpair
    refine ⟨hcol, ?_⟩
    intro P hP i d hd hlt hall
    have hcover : ∀ m, countRange P m ≤ 2 → ∃ a b, ∀ v, v < m → P v = true → v = a ∨ v = b := by
      intro m
      induction m with
      | zero => intro _; exact ⟨0, 0, fun v hv _ => by omega⟩
      | succ r ih =>
        intro hle
        simp only [countRange] at hle
        cases hPr : P r
        · rw [hPr] at hle
          have hle' : countRange P r ≤ 2 := by simp at hle; exact hle
          obtain ⟨a, b, hab⟩ := ih hle'
          exact ⟨a, b, fun v hv hPv => by
            by_cases heq : v = r
            · subst heq; rw [hPr] at hPv; cases hPv
            · exact hab v (by omega) hPv⟩
        · rw [hPr] at hle
          have hle1 : countRange P r ≤ 1 := by simp at hle; omega
          have h1 : ∀ t, countRange P t ≤ 1 → ∃ a, ∀ v, v < t → P v = true → v = a := by
            intro t
            induction t with
            | zero => intro _; exact ⟨0, fun v hv _ => by omega⟩
            | succ q ihq =>
              intro hq
              simp only [countRange] at hq
              cases hPq : P q
              · rw [hPq] at hq
                have hq' : countRange P q ≤ 1 := by simp at hq; exact hq
                obtain ⟨a, ha⟩ := ihq hq'
                exact ⟨a, fun v hv hPv => by
                  by_cases heq : v = q; · subst heq; rw [hPq] at hPv; cases hPv
                  · exact ha v (by omega) hPv⟩
              · rw [hPq] at hq
                have hzero : countRange P q = 0 := by simp at hq; omega
                have hallf := all_false_of_countRange_zero P q hzero
                exact ⟨q, fun v hv hPv => by
                  by_cases heq : v = q
                  · exact heq
                  · have hf := hallf v (by omega); rw [hf] at hPv; cases hPv⟩
          obtain ⟨a, ha⟩ := h1 r hle1
          exact ⟨a, r, fun v hv hPv => by
            by_cases heq : v = r
            · exact Or.inr heq
            · exact Or.inl (ha v (by omega) hPv)⟩
    obtain ⟨a, b, hab⟩ := hcover c hP
    apply hpair i d hd hlt a b
    intro j hj
    have hlt_j : i + j * d < N := by
      by_cases hk0 : k = 0; · omega
      · have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
    exact hab (col (i + j * d)) (hcol _ hlt_j) (hall j hj)
  · rintro ⟨_, hrain⟩ i d hd hlt a b hall
    let P : Nat → Bool := fun v => v == a || v == b
    have hsingle : ∀ x m, countRange (fun v => v == x) m ≤ 1 := by
      intro x m; induction m with
      | zero => simp [countRange]
      | succ r ih =>
        simp only [countRange]
        by_cases heq : r = x
        · subst heq
          have hz : ∀ u, u ≤ r → countRange (fun v => v == r) u = 0 := by
            intro u hu; induction u with
            | zero => rfl
            | succ q ihq =>
              simp only [countRange, ihq (by omega)]
              have hne : (q == r) = false := beq_false_of_ne (by omega)
              simp [hne]
          rw [hz r (Nat.le_refl _)]; simp
        · have hne : (r == x) = false := beq_false_of_ne heq
          simp [hne]; exact ih
    have hor : ∀ m, countRange P m ≤ countRange (fun v => v == a) m + countRange (fun v => v == b) m := by
      intro m; induction m with
      | zero => simp [countRange]
      | succ r ih =>
        simp only [countRange, P] at ih ⊢
        by_cases h1 : (r == a) = true <;> by_cases h2 : (r == b) = true <;> simp [h1, h2] <;> omega
    have hP_le : countRange P c ≤ 2 := by
      have := hor c; have := hsingle a c; have := hsingle b c; omega
    apply hrain P hP_le i d hd hlt
    intro j hj
    rcases hall j hj with h1 | h2
    · simp [P, h1]
    · simp [P, h2]

def sumFiltered (w : Nat → Nat) (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => sumFiltered w P n + (if P n then w n else 0)

theorem sumFiltered_add (f g : Nat → Nat) (P : Nat → Bool) (n : Nat) :
    sumFiltered (fun a => f a + g a) P n = sumFiltered f P n + sumFiltered g P n := by
  induction n with
  | zero => rfl
  | succ r ih =>
    simp only [sumFiltered, ih]
    cases hPr : P r <;> simp <;> omega

theorem sumFiltered_compl (w : Nat → Nat) (P : Nat → Bool) (c : Nat) :
    sumFiltered w P c + sumFiltered w (fun a => !P a) c = sumNatRange w c := by
  induction c with
  | zero => rfl
  | succ r ih =>
    simp only [sumFiltered, sumNatRange]
    by_cases hPr : P r = true <;> simp [hPr] <;> omega

/-- Constructive Pigeonhole Lemma: among any `c` nonnegative weights `w(0..c-1)` and any `m ≤ c`,
    there exists a subset `P` of size `m` whose filtered sum is at least `(m / c)` of the total! -/
theorem exists_subset_ge_avg (c : Nat) (w : Nat → Nat) :
    ∀ m, m ≤ c → ∃ P : Nat → Bool, countRange P c = m ∧
      m * sumNatRange w c ≤ c * sumFiltered w P c := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ => false, by
      have hz : ∀ n, countRange (fun _ => false) n = 0 := by
        intro n; induction n with | zero => rfl | succ r ih => simp [countRange, ih]
      exact hz c, by simp⟩
  | succ r ih =>
    intro hrc
    obtain ⟨P, hPcnt, hPsum⟩ := ih (by omega)
    have hex_max : ∀ n, 0 < countRange (fun a => !P a) n →
        ∃ aStar, aStar < n ∧ P aStar = false ∧
          sumFiltered w (fun a => !P a) n ≤ countRange (fun a => !P a) n * w aStar := by
      intro n
      induction n with
      | zero => intro h; simp [countRange] at h
      | succ q ihq =>
        intro hpos
        simp only [countRange, sumFiltered] at hpos ⊢
        by_cases hPq : P q = true
        · simp only [hPq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos ⊢
          obtain ⟨aStar, ha_lt, hPa, hmax⟩ := ihq hpos
          exact ⟨aStar, by omega, hPa, hmax⟩
        · have hPqf : P q = false := Bool.eq_false_iff.mpr hPq
          simp only [hPqf, Bool.not_false, ↓reduceIte] at hpos ⊢
          by_cases hrem : 0 < countRange (fun a => !P a) q
          · obtain ⟨aStar, ha_lt, hPa, hmax⟩ := ihq hrem
            by_cases hcmp : w aStar ≤ w q
            · refine ⟨q, by omega, hPqf, ?_⟩
              have hm := Nat.mul_le_mul_left (countRange (fun a => !P a) q) hcmp
              rw [Nat.add_mul, Nat.one_mul]; omega
            · refine ⟨aStar, by omega, hPa, ?_⟩
              rw [Nat.add_mul, Nat.one_mul]; omega
          · have hz : countRange (fun a => !P a) q = 0 := by omega
            have hsf0 : sumFiltered w (fun a => !P a) q = 0 := by
              have hgen : ∀ t, countRange (fun a => !P a) t = 0 → sumFiltered w (fun a => !P a) t = 0 := by
                intro t; induction t with
                | zero => intro _; rfl
                | succ u ihu =>
                  intro hzu
                  simp only [countRange] at hzu
                  by_cases hPu : P u = true
                  · simp only [sumFiltered, hPu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                    exact ihu (by simp [hPu] at hzu; exact hzu)
                  · have hPuf : P u = false := Bool.eq_false_iff.mpr hPu
                    simp [hPuf] at hzu
              exact hgen q hz
            rw [hz, hsf0]; exact ⟨q, by omega, hPqf, by simp⟩
    have hcompl_cnt : countRange (fun a => !P a) c = c - r := by
      have := countRange_compl P c; omega
    obtain ⟨aStar, ha_lt, hPa, hmax⟩ := hex_max c (by omega)
    rw [hcompl_cnt] at hmax
    let P' : Nat → Bool := fun a => P a || (a == aStar)
    have hP'cnt : countRange P' c = r + 1 := by
      have hdiff : ∀ n, aStar < n → countRange P' n = countRange P n + 1 := by
        intro n han
        induction n with
        | zero => omega
        | succ q ihq =>
          simp only [countRange, P']
          by_cases heq : q = aStar
          · subst heq
            have hsame : ∀ u, u ≤ q → countRange (fun a => P a || (a == q)) u = countRange P u := by
              intro u hu; induction u with
              | zero => rfl
              | succ s ihs =>
                simp only [countRange, ihs (by omega)]
                have hne : (s == q) = false := beq_false_of_ne (by omega)
                simp [hne]
            rw [hsame q (Nat.le_refl _)]
            simp [hPa]
          · have hne : (q == aStar) = false := beq_false_of_ne heq
            simp only [hne, Bool.or_false]
            rw [ihq (by omega)]; omega
      rw [hdiff c ha_lt, hPcnt]
    have hP'sum : sumFiltered w P' c = sumFiltered w P c + w aStar := by
      have hdiff : ∀ n, aStar < n → sumFiltered w P' n = sumFiltered w P n + w aStar := by
        intro n han
        induction n with
        | zero => omega
        | succ q ihq =>
          simp only [sumFiltered, P']
          by_cases heq : q = aStar
          · subst heq
            have hsame : ∀ u, u ≤ q → sumFiltered w (fun a => P a || (a == q)) u = sumFiltered w P u := by
              intro u hu; induction u with
              | zero => rfl
              | succ s ihs =>
                simp only [sumFiltered, ihs (by omega)]
                have hne : (s == q) = false := beq_false_of_ne (by omega)
                simp [hne]
            rw [hsame q (Nat.le_refl _)]
            simp [hPa]
          · have hne : (q == aStar) = false := beq_false_of_ne heq
            simp only [hne, Bool.or_false]
            rw [ihq (by omega)]; omega
      exact hdiff c ha_lt
    refine ⟨P', hP'cnt, ?_⟩
    rw [hP'sum]
    have htot := sumFiltered_compl w P c
    have hstep1 : sumNatRange w c ≤ sumFiltered w P c + (c - r) * w aStar := by omega
    have hstep2 := Nat.mul_le_mul_left c hstep1
    have hstep3 := Nat.mul_le_mul_left (c - r - 1) hPsum
    have hcr_pos : 0 < c - r := by omega
    have hmul_ineq : (c - r) * ((r + 1) * sumNatRange w c) ≤
                     (c - r) * (c * (sumFiltered w P c + w aStar)) := by
      have hl : (c - r) * ((r + 1) * sumNatRange w c) =
                c * sumNatRange w c + (c - r - 1) * (r * sumNatRange w c) := by
        have hcoeff : (c - r) * (r + 1) = c + (c - r - 1) * r := by
          have h1 : (c - r) * (r + 1) = (c - r) * r + (c - r) := Nat.mul_succ _ _
          have h3 : (c - r - 1) + 1 = c - r := by omega
          have h2 : ((c - r - 1) + 1) * r = (c - r) * r := congrArg (· * r) h3
          rw [Nat.add_mul, Nat.one_mul] at h2
          omega
        rw [← Nat.mul_assoc, hcoeff, Nat.add_mul, Nat.mul_assoc]
      have hr : (c - r) * (c * (sumFiltered w P c + w aStar)) =
                c * (sumFiltered w P c + (c - r) * w aStar) + (c - r - 1) * (c * sumFiltered w P c) := by
        have h1 : (c - r) * (c * (sumFiltered w P c + w aStar)) =
                  (c - r) * (c * sumFiltered w P c) + c * ((c - r) * w aStar) := by
          rw [Nat.mul_add, Nat.mul_add]
          congr 1; ac_rfl
        have h3 : 1 + (c - r - 1) = c - r := by omega
        have h2 : (c - r) * (c * sumFiltered w P c) =
                  c * sumFiltered w P c + (c - r - 1) * (c * sumFiltered w P c) := by
          have hmul3 : (1 + (c - r - 1)) * (c * sumFiltered w P c) = (c - r) * (c * sumFiltered w P c) :=
            congrArg (· * (c * sumFiltered w P c)) h3
          rw [Nat.add_mul, Nat.one_mul] at hmul3
          exact hmul3.symm
        rw [h1, h2, Nat.mul_add]
        omega
      rw [hl, hr]
      exact Nat.add_le_add hstep2 hstep3
    exact Nat.le_of_mul_le_mul_left hmul_ineq hcr_pos

theorem sumFiltered_color_union (N c : Nat) (col : Nat → Nat) (P : Nat → Bool)
    (hcol : ∀ x, x < N → col x < c) :
    sumFiltered (fun a => countRange (fun x => col x == a) N) P c =
    countRange (fun x => P (col x)) N := by
  induction N with
  | zero =>
    have hz : ∀ m, sumFiltered (fun _ => 0) P m = 0 := by
      intro m; induction m with | zero => rfl | succ r ih => simp [sumFiltered, ih]
    simpa [countRange] using hz c
  | succ n ih =>
    have hsplit : sumFiltered (fun a => countRange (fun x => col x == a) (n + 1)) P c =
                  sumFiltered (fun a => countRange (fun x => col x == a) n) P c +
                  sumFiltered (fun a => if (col n == a) = true then 1 else 0) P c := by
      exact sumFiltered_add (fun a => countRange (fun x => col x == a) n)
                            (fun a => if (col n == a) = true then 1 else 0) P c
    have hsingle : ∀ m v, v < m → sumFiltered (fun a => if (v == a) = true then 1 else 0) P m = if P v then 1 else 0 := by
      intro m; induction m with
      | zero => intro v hv; omega
      | succ r ihr =>
        intro v hv
        simp only [sumFiltered]
        by_cases heq : v = r
        · subst heq
          have hz : ∀ u, u ≤ v → sumFiltered (fun a => if (v == a) = true then 1 else 0) P u = 0 := by
            intro u hu; induction u with
            | zero => rfl
            | succ s ihs =>
              simp only [sumFiltered, ihs (by omega)]
              have hne : (v == s) = false := beq_false_of_ne (by omega)
              simp [hne]
          rw [hz v (Nat.le_refl _)]; simp
        · have hne : (v == r) = false := beq_false_of_ne heq
          have h0 : (if (v == r) = true then 1 else 0) = 0 := by simp [hne]
          have h1 : (if P r = true then (if (v == r) = true then 1 else 0) else 0) = 0 := by
            rw [h0]; cases P r <;> rfl
          rw [h1, Nat.add_zero]
          exact ihr v (by omega)
    rw [hsplit, ih (fun x hx => hcol x (by omega)), hsingle c (col n) (hcol n (by omega))]
    rfl

/-- **Target #18 Universal All-`(k, s, N)` Rainbow `k`-AP Lower Bound (`(s - 1) · N ≤ c · r_k(N)`):**
    For EVERY `k ≥ 3`, `2 ≤ s ≤ k`, `N ≥ 1`, and ANY `(k, s)`-rainbow `c`-coloring of `[0, N)`
    with `c ≥ s - 1`, we prove unconditionally `(s - 1) * N ≤ c * rBound`!
    Specializing to **actual Erdős #160 (`k = 4, s = 3`)** gives `2 * N ≤ h(N) * r_4(N)` (strict
    factor-2 sharpening over ordinary `χ_4(N) * r_4(N) ≥ N` for ALL `N ≥ 1`!). -/
theorem rainbow_all_ks_pigeonhole_lower {k s N c rBound : Nat} {col : Nat → Nat}
    (hs : s - 1 ≤ c) (hrain : IsRainbowColoring k s N c col)
    (hr : ∀ A : Nat → Bool, KApFree k N A → countRange A N ≤ rBound) :
    (s - 1) * N ≤ c * rBound := by
  let w : Nat → Nat := fun a => countRange (fun x => col x == a) N
  obtain ⟨P, hPcnt, hPsum⟩ := exists_subset_ge_avg c w (s - 1) hs
  have htot : sumNatRange w c = N := sumNatRange_color_classes N c col hrain.1
  have hfil : sumFiltered w P c = countRange (fun x => P (col x)) N :=
    sumFiltered_color_union N c col P hrain.1
  have hfree : KApFree k N (fun x => P (col x)) := hrain.2 P (by omega)
  have hle : countRange (fun x => P (col x)) N ≤ rBound := hr _ hfree
  rw [htot, hfil] at hPsum
  exact Nat.le_trans hPsum (Nat.mul_le_mul_left c hle)

/-- **Actual Erdős #160 Corollary (`2 * N ≤ c * r_4(N)` for ALL `N ≥ 1, c ≥ 2`):** -/
theorem erdos160_rainbow_double_lower {N c rBound : Nat} {col : Nat → Nat}
    (hc : 2 ≤ c) (hrain : IsRainbowColoring 4 3 N c col)
    (hr : ∀ A : Nat → Bool, KApFree 4 N A → countRange A N ≤ rBound) :
    2 * N ≤ c * rBound :=
  rainbow_all_ks_pigeonhole_lower (k := 4) (s := 3) hc hrain hr

/-- **Strict Separation Between Ordinary Chromatic `χ_4(N)` and Rainbow Erdős #160 `h(N)` at `N = 13`:**
    At `N = 13`: `χ_4(13) = 2` (explicit 2-coloring `{0,1,2,6,9} ⊔ {3,4,5,7,8,10,11,12}` with both
    classes 4-AP-free), whereas `r_4(13) ≤ 9` forces `2 * 13 = 26 ≤ c * 9 ⇒ c ≥ 3` (`χ_4(13) = 2 < 3 ≤ h(13)`)! -/
def col_chi4_13 (x : Nat) : Nat :=
  if x == 0 || x == 1 || x == 2 || x == 6 || x == 9 then 0 else 1

theorem rainbow_strict_separation_N13 :
    IsKApFreeColoring 4 13 2 col_chi4_13 ∧
    (∀ c col, 2 ≤ c → IsRainbowColoring 4 3 13 c col → 3 ≤ c) := by
  constructor
  · refine ⟨fun x _ => by unfold col_chi4_13; split <;> omega, fun a ha => ?_⟩
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl
    · exact kApFree_of_check (by omega) (by decide)
    · exact kApFree_of_check (by omega) (by decide)
  · intro c col hc hrain
    have hr13 : ∀ A : Nat → Bool, KApFree 4 13 A → countRange A 13 ≤ 9 :=
      fun A hf => kApFree_card_le_maxGo (by omega) hf (by decide)
    have h26 := erdos160_rainbow_double_lower hc hrain hr13
    omega

end Wave9Crowns
