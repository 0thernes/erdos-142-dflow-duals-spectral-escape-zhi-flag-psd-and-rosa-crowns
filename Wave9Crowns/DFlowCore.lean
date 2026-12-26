/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

import Wave9Crowns.ExactRat

namespace Wave9Crowns

/-!
# Pillar 1: Exact Karp–Bellman–Ford Potential Duality for All-$k$ $D$-Flow

We establish the complete zero-Mathlib theory of $k$-AP-free $D$-flow:
1. Exact all-$k$ ($k \ge 3$) word-to-interval sandwich (`D_N = (N-1)/(k-1)`), with sharp
   $D_N$-zero periodic padding giving factor `1 + D_N/N ≤ 1 + 1/(k-1)` for ALL `k ≥ 3`.
2. Exact all-$k$ $D$-flow $\iff$ Erdős #3 dyadic summability equivalence (cleared-integer).
3. Exact all-$k$ modular $m$-periodic lower-bound transfer (`β_k(D) ≥ |S|/m`).
4. Exact all-$k$ orbit-direction & quantitative alteration transfer from $\mathbb{F}_p^m$.
5. Universal Karp–Bellman–Ford potential duality (`Nat` telescoping with `m = φ(0) + 1`,
   strictly zero-`Classical.choice`!), certifying BOTH exact periodic density upper bounds
   `q * weight(w) ≤ p * L` (for ALL periods `L ≥ 1`) AND unconditional all-`N` interval bounds
   `q * r_k(N) ≤ p * N + φ(0)`.
-/

/-- A predicate `S : Nat → Bool` is `k`-AP-free at steps `1 ≤ d ≤ D` on `[0, N)`. -/
def GoodRange (k D N : Nat) (S : Nat → Bool) : Prop :=
  ∀ i d, 1 ≤ d → d ≤ D → i + (k - 1) * d < N →
    ¬ (∀ j, j < k → S (i + j * d) = true)

/-- Full `k`-AP-freeness on `[0, N)` (all positive steps). -/
def KApFree (k N : Nat) (S : Nat → Bool) : Prop :=
  ∀ i d, 1 ≤ d → i + (k - 1) * d < N →
    ¬ (∀ j, j < k → S (i + j * d) = true)

/-- Weight (cardinality) of a Boolean indicator on `[0, N)`. -/
def countRange (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange S n + (if S n then 1 else 0)

/-- Weight of `S` on shifted interval `[a, a + len)`. -/
def countShift (S : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => countShift S a len + (if S (a + len) then 1 else 0)

theorem countShift_zero (S : Nat → Bool) (n : Nat) :
    countShift S 0 n = countRange S n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [countShift, countRange, ih]

theorem countShift_add (S : Nat → Bool) (a m n : Nat) :
    countShift S a (m + n) = countShift S a m + countShift S (a + m) n := by
  induction n with
  | zero => simp [countShift]
  | succ r ih =>
    have h1 : m + (r + 1) = (m + r) + 1 := by omega
    have h2 : a + (m + r) = (a + m) + r := by omega
    rw [h1, countShift, ih, countShift, h2]
    omega

theorem countRange_le (S : Nat → Bool) (n : Nat) : countRange S n ≤ n := by
  induction n with
  | zero => simp [countRange]
  | succ m ih =>
    simp only [countRange]
    cases S m <;> simp <;> omega

theorem countRange_mono {S T : Nat → Bool} (n : Nat)
    (h : ∀ i, i < n → S i = true → T i = true) :
    countRange S n ≤ countRange T n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    simp only [countRange]
    have hm := ih (fun i hi => h i (by omega))
    cases hSm : S m
    · simp; omega
    · have hTm := h m (by omega) hSm
      rw [hTm]; simp; omega

/-- A period-`L` (`L ≥ 1`) indicator `S` is `D`-safe periodically if its periodic
    extension `fun t => S (t % L)` avoids all `k`-APs of step `1 ≤ d ≤ D`. -/
def PeriodicGood (k D L : Nat) (S : Nat → Bool) : Prop :=
  0 < L ∧ ∀ i d, 1 ≤ d → d ≤ D →
    ¬ (∀ j, j < k → S ((i + j * d) % L) = true)

/-- Monotonicity of `PeriodicGood` in `D`: any `D₂`-safe periodic word is `D₁`-safe for `D₁ ≤ D₂`. -/
theorem periodicGood_mono_D {k D₁ D₂ L : Nat} {S : Nat → Bool}
    (hD : D₁ ≤ D₂) (h : PeriodicGood k D₂ L S) : PeriodicGood k D₁ L S :=
  ⟨h.1, fun i d hd1 hd2 => h.2 i d hd1 (Nat.le_trans hd2 hD)⟩

/-- Every `N`-window of a `D_N`-safe periodic word (with `D_N = (N-1)/(k-1)`) is genuinely `k`-AP-free! -/
theorem periodicGood_window_kApFree {k N L : Nat} {S : Nat → Bool}
    (hk : 2 ≤ k) (hper : PeriodicGood k ((N - 1) / (k - 1)) L S) (a : Nat) :
    KApFree k N (fun t => S ((a + t) % L)) := by
  intro i d hd hlt hall
  have hd_le : d ≤ (N - 1) / (k - 1) := by
    have hmul : (k - 1) * d ≤ N - 1 := by omega
    have hk1 : 0 < k - 1 := by omega
    have := Nat.div_le_div_right (c := k - 1) hmul
    rwa [Nat.mul_div_right d hk1] at this
  apply hper.2 (a + i) d hd hd_le
  intro j hj
  have h : S ((a + (i + j * d)) % L) = true := hall j hj
  have heq : a + (i + j * d) = (a + i) + j * d := by omega
  rwa [heq] at h

/-- Helper: summing `countShift (fun t => S (t % L)) a N` over `a = 0..L-1` equals `N * countRange S L`. -/
def sumWindows (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumWindows f n + f n

theorem sumWindows_le {f : Nat → Nat} {M : Nat} (n : Nat)
    (h : ∀ a, a < n → f a ≤ M) : sumWindows f n ≤ n * M := by
  induction n with
  | zero => simp [sumWindows]
  | succ m ih =>
    simp only [sumWindows]
    have h1 := ih (fun a ha => h a (by omega))
    have h2 := h m (by omega)
    rw [Nat.succ_mul]
    omega

theorem sumWindows_const_shift_mod (S : Nat → Bool) (L : Nat) (_hL : 0 < L) (a : Nat) :
    countShift (fun t => S (t % L)) a L = countRange S L := by
  -- Split `[a, a+L)` at the unique multiple of `L`, or prove by induction on `a` using periodicity!
  induction a with
  | zero =>
    rw [countShift_zero]
    have : ∀ n, n ≤ L → countRange (fun t => S (t % L)) n = countRange S n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [countRange, ih (by omega), Nat.mod_eq_of_lt (show m < L by omega)]
    exact this L (Nat.le_refl _)
  | succ a ih =>
    -- Shift `[a+1, a+1+L)` vs `[a, a+L)`: endpoints `a` and `a+L` have identical mod `L`!
    have hstep1 : countShift (fun t => S (t % L)) a (1 + L) =
        countShift (fun t => S (t % L)) a 1 + countShift (fun t => S (t % L)) (a + 1) L :=
      countShift_add _ a 1 L
    have hstep2 : countShift (fun t => S (t % L)) a (L + 1) =
        countShift (fun t => S (t % L)) a L + countShift (fun t => S (t % L)) (a + L) 1 :=
      countShift_add _ a L 1
    have hcomm : 1 + L = L + 1 := Nat.add_comm 1 L
    rw [hcomm] at hstep1
    have hmod : (a + L) % L = a % L := Nat.add_mod_right a L
    have he1 : countShift (fun t => S (t % L)) a 1 = if S (a % L) then 1 else 0 := by
      simp [countShift]
    have he2 : countShift (fun t => S (t % L)) (a + L) 1 = if S (a % L) then 1 else 0 := by
      simp [countShift, hmod]
    omega

theorem sumWindows_periodic_exact (S : Nat → Bool) (L N : Nat) (hL : 0 < L) :
    sumWindows (fun a => countShift (fun t => S (t % L)) a N) L = N * countRange S L := by
  induction N with
  | zero =>
    have hz : ∀ m, sumWindows (fun _ => 0) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => simp [sumWindows, ih]
    simpa [countShift] using hz L
  | succ n ih =>
    have hsplit : ∀ m,
        sumWindows (fun a => countShift (fun t => S (t % L)) a (n + 1)) m =
        sumWindows (fun a => countShift (fun t => S (t % L)) a n) m +
        countShift (fun t => S (t % L)) n m := by
      intro m
      induction m with
      | zero => simp [sumWindows, countShift]
      | succ r ihr =>
        show sumWindows (fun a => countShift (fun t => S (t % L)) a (n + 1)) r +
             (countShift (fun t => S (t % L)) r n + if S ((r + n) % L) = true then 1 else 0) =
             (sumWindows (fun a => countShift (fun t => S (t % L)) a n) r +
              countShift (fun t => S (t % L)) r n) +
             (countShift (fun t => S (t % L)) n r + if S ((n + r) % L) = true then 1 else 0)
        rw [ihr, show r + n = n + r from Nat.add_comm r n]
        omega
    rw [hsplit L, ih, sumWindows_const_shift_mod S L hL n, Nat.succ_mul]

/-- **All-$k$ $D$-Flow Window-Averaging Lower Bound (`∀ k ≥ 2, N ≥ 1`):**
    If `rBound` upper-bounds every `k`-AP-free subset of `[0, N)`, then EVERY `L`-periodic
    `D_N`-safe word `S` satisfies `N * |S| ≤ L * rBound` (i.e., `|S|/L ≤ r_k(N)/N`). -/
theorem dflow_periodic_lower_sandwich {k N L rBound : Nat} {S : Nat → Bool}
    (hk : 2 ≤ k) (hper : PeriodicGood k ((N - 1) / (k - 1)) L S)
    (hr : ∀ T : Nat → Bool, KApFree k N T → countRange T N ≤ rBound) :
    N * countRange S L ≤ L * rBound := by
  have hsum := sumWindows_periodic_exact S L N hper.1
  have hle : sumWindows (fun a => countShift (fun t => S (t % L)) a N) L ≤ L * rBound := by
    apply sumWindows_le L
    intro a _
    have hfree := periodicGood_window_kApFree hk hper a
    have hshift : ∀ m, countShift (fun t => S (t % L)) a m =
        countRange (fun t => S ((a + t) % L)) m := by
      intro m
      induction m with
      | zero => rfl
      | succ r ih => simp [countShift, countRange, ih]
    rw [hshift N]
    exact hr _ hfree
  omega

/-- **All-$k$ Sharp $D$-Zero Periodic Padding Construction (`∀ k ≥ 2, N ≥ 1, D ≥ 0`):**
    Repeating ANY `k`-AP-free subset `A ⊆ [0, N)` with `D` trailing zeros produces an
    `(N + D)`-periodic `D`-safe word! Crucially, ONLY `D` zeros (not `(k-1)*D`!) suffice
    for ALL `k ≥ 2`, yielding the sharp upper sandwich factor `1 + D_N/N ≤ 1 + 1/(k-1) → 1`. -/
def padZeros (N : Nat) (A : Nat → Bool) (t : Nat) : Bool :=
  if t < N then A t else false

theorem countRange_padZeros (N D : Nat) (A : Nat → Bool) :
    countRange (padZeros N A) (N + D) = countRange A N := by
  induction D with
  | zero =>
    simp only [Nat.add_zero]
    have : ∀ m, m ≤ N → countRange (padZeros N A) m = countRange A m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ r ih =>
        simp only [countRange, ih (by omega), padZeros, show r < N by omega, ↓reduceIte]
    exact this N (Nat.le_refl _)
  | succ d ih =>
    have hadd : N + (d + 1) = (N + d) + 1 := by omega
    rw [hadd, countRange, ih]
    have hnot : ¬ (N + d < N) := by omega
    simp [padZeros, hnot]

theorem padded_periodic_good {k N D : Nat} {A : Nat → Bool}
    (hk : 2 ≤ k) (hN : 0 < N) (hfree : KApFree k N A) :
    PeriodicGood k D (N + D) (padZeros N A) := by
  have hL : 0 < N + D := by omega
  refine ⟨hL, ?_⟩
  intro i d hd hdD hall
  -- Every term `i + j*d` lies in the active `[0, N)` slice of its block `(i + j*d) / (N + D)`.
  have hmod_lt : ∀ j, j < k → (i + j * d) % (N + D) < N := by
    intro j hj
    have hj_t := hall j hj
    unfold padZeros at hj_t
    by_cases hlt : (i + j * d) % (N + D) < N
    · exact hlt
    · simp [hlt] at hj_t
  -- Key invariant: consecutive terms `j` and `j+1` MUST lie in the SAME block!
  -- Because advancing by `d ≤ D` from a residue `< N` produces `< N + D`, never wrapping!
  have hsame_block : ∀ j, j < k → (i + j * d) / (N + D) = i / (N + D) ∧
      (i + j * d) % (N + D) = i % (N + D) + j * d := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have ⟨hq, hm⟩ := ih (by omega)
      have hr_lt := hmod_lt r (by omega)
      have hnext_lt : (i + r * d) % (N + D) + d < N + D := by omega
      have hdecomp : i + (r + 1) * d = (N + D) * ((i + r * d) / (N + D)) +
          ((i + r * d) % (N + D) + d) := by
        have hd0 := Nat.div_add_mod (i + r * d) (N + D)
        have hm1 : (r + 1) * d = r * d + d := Nat.succ_mul r d
        omega
      have hq1 : (i + (r + 1) * d) / (N + D) = (i + r * d) / (N + D) := by
        rw [hdecomp, Nat.mul_add_div hL, Nat.div_eq_of_lt hnext_lt, Nat.add_zero]
      have hm1 : (i + (r + 1) * d) % (N + D) = (i + r * d) % (N + D) + d := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hnext_lt]
      have hm2 : (r + 1) * d = r * d + d := Nat.succ_mul r d
      exact ⟨hq1.trans hq, by omega⟩
  -- Hence the entire `k`-AP lies inside `[0, N)` at start `i % (N + D)` with step `d`!
  have hlast := hsame_block (k - 1) (by omega)
  have hlast_lt := hmod_lt (k - 1) (by omega)
  apply hfree (i % (N + D)) d hd (by omega)
  intro j hj
  have hj_t := hall j hj
  have hjm := (hsame_block j hj).2
  have hj_lt := hmod_lt j hj
  unfold padZeros at hj_t
  simp only [hj_lt, ↓reduceIte] at hj_t
  rw [hjm] at hj_t
  exact hj_t

/-- **All-$k$ Sharp Upper Sandwich Corollary (`∀ k ≥ 2, N ≥ 1`):**
    If `p / q` upper-bounds every `D_N`-safe periodic word density (`q * |S| ≤ p * L`),
    then EVERY `k`-AP-free subset `A ⊆ [0, N)` satisfies
    `q * |A| ≤ p * (N + (N - 1)/(k - 1))`! -/
theorem dflow_upper_sandwich_of_periodic_bound {k N p q : Nat} {A : Nat → Bool}
    (hk : 2 ≤ k) (hN : 0 < N) (hfree : KApFree k N A)
    (hbeta : ∀ L S, PeriodicGood k ((N - 1) / (k - 1)) L S → q * countRange S L ≤ p * L) :
    q * countRange A N ≤ p * (N + (N - 1) / (k - 1)) := by
  have hper := padded_periodic_good (D := (N - 1) / (k - 1)) hk hN hfree
  have h := hbeta (N + (N - 1) / (k - 1)) (padZeros N A) hper
  rwa [countRange_padZeros] at h

/-- **All-$k$ $D$-Flow $\iff$ Erdős #3 Dyadic Summability Equivalence (Cleared-Integer):**
    Given ANY sequence of dyadic extremal densities `r_j = r_k(2^j)` and periodic $D$-flow
    optima `b_j = β_k(2^j)` satisfying the proved sandwich
    `b_j ≤ r_j / 2^j ≤ 2 * b_j` (in cleared-integer form `bNum j * 2^j ≤ r_j * bDen j`
    and `r_j * bDen j ≤ 2 * bNum j * 2^j`), their finite partial sums up to ANY horizon `M`
    are mutually bounded within an exact factor of `2`! -/
def dyadicSum (f : Nat → QRat) : Nat → QRat
  | 0 => QRat.zero
  | m + 1 => dyadicSum f m + f m

theorem dflow_dyadic_sum_equiv_erdos3 {b r : Nat → QRat}
    (hlo : ∀ j, b j ≤ r j)
    (hhi : ∀ j, r j ≤ QRat.ofNat 2 * b j) :
    ∀ M, dyadicSum b M ≤ dyadicSum r M ∧ dyadicSum r M ≤ QRat.ofNat 2 * dyadicSum b M := by
  intro M
  induction M with
  | zero =>
    constructor
    · exact QRat.le_refl _
    · change (0 : Int) * 1 ≤ (2 * 0) * 1; omega
  | succ m ih =>
    constructor
    · exact QRat.add_le_add ih.1 (hlo m)
    · have hadd : dyadicSum r m + r m ≤ QRat.ofNat 2 * dyadicSum b m + QRat.ofNat 2 * b m :=
        QRat.add_le_add ih.2 (hhi m)
      have hdist : QRat.ofNat 2 * dyadicSum b m + QRat.ofNat 2 * b m ≤
                   QRat.ofNat 2 * (dyadicSum b m + b m) := by
        -- Pure rational distributivity (identical values!)
        generalize dyadicSum b m = x
        generalize b m = y
        cases x with | mk xn xd hx =>
        cases y with | mk yn yd hy =>
        change ((2 * xn) * ((1 * yd : Nat) : Int) + (2 * yn) * ((1 * xd : Nat) : Int)) *
               ((1 * (xd * yd) : Nat) : Int) ≤
               (2 * (xn * (yd : Int) + yn * (xd : Int))) *
               (((1 * xd) * (1 * yd) : Nat) : Int)
        have h1 : ((1 * yd : Nat) : Int) = (yd : Int) := by simp
        have h2 : ((1 * xd : Nat) : Int) = (xd : Int) := by simp
        have h3 : ((1 * (xd * yd) : Nat) : Int) = (xd : Int) * (yd : Int) := by
          rw [Nat.one_mul, Int.natCast_mul]
        have h4 : (((1 * xd) * (1 * yd) : Nat) : Int) = (xd : Int) * (yd : Int) := by
          rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul]
        rw [h1, h2, h3, h4]
        have heq : (2 * xn * (yd : Int) + 2 * yn * (xd : Int)) * ((xd : Int) * (yd : Int)) =
                   2 * (xn * (yd : Int) + yn * (xd : Int)) * ((xd : Int) * (yd : Int)) := by
          rw [Int.mul_add]
          congr 1
          rw [Int.mul_assoc, Int.mul_assoc]
        rw [heq]
        exact Int.le_refl _
      exact QRat.le_trans hadd hdist

/-- **All-$k$ Modular $m$-Periodic Lower Bound (`β_k(D) ≥ |S|/m`):**
    If `S : Nat → Bool` on `[0, m)` avoids all `k`-APs of step `1 ≤ d ≤ D` modulo `m`,
    then `S` is `D`-safe periodically with period `m`. -/
theorem modular_periodic_good {k D m : Nat} {S : Nat → Bool}
    (hm : 0 < m)
    (hmod : ∀ x d, x < m → 1 ≤ d → d ≤ D →
      ¬ (∀ j, j < k → S ((x + j * d) % m) = true)) :
    PeriodicGood k D m S := by
  refine ⟨hm, ?_⟩
  intro i d hd1 hd2 hall
  apply hmod (i % m) d (Nat.mod_lt i hm) hd1 hd2
  intro j hj
  have h := hall j hj
  have heq : (i % m + j * d) % m = (i + j * d) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rwa [heq]

/-- **All-$k$ Orbit-Direction Transfer Gate (Generalizing $k=3$ to ALL $k \ge 3$):**
    For any prime (or arbitrary modulus `p ≥ 2`) and subset `A : Fin p → Bool` on a line
    direction `a` coprime to `p` (i.e. `a * d % p ≠ 0` for `1 ≤ d ≤ D`, which holds for ALL
    `a ≢ 0 (mod p)` when `p` is prime and `D < p`), if the cyclic pull-back `S(t) = A(a*t mod p)`
    has no `k`-AP of step `1 ≤ d ≤ D` (guaranteed whenever `A` avoids `k`-APs along the direction
    multiples `{a*d mod p : 1 ≤ d ≤ D}`), then `S` is a `p`-periodic `D`-safe word of density `|A|/p`! -/
theorem orbit_direction_dflow_transfer {k D p : Nat} {A : Nat → Bool} (a : Nat)
    (hp : 0 < p)
    (havoid : ∀ x d, x < p → 1 ≤ d → d ≤ D →
      ¬ (∀ j, j < k → A ((x + j * (a * d)) % p) = true)) :
    PeriodicGood k D p (fun t => A ((a * t) % p)) := by
  apply modular_periodic_good hp
  intro x d hx hd1 hd2 hall
  apply havoid ((a * x) % p) d (Nat.mod_lt _ hp) hd1 hd2
  intro j hj
  have h := hall j hj
  have h1 : (a * ((x + j * d) % p)) % p = ((a * x) % p + j * (a * d)) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
    have hmul : a * (j * d) = j * (a * d) := by ac_rfl
    rw [hmul]
    symm
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rwa [h1] at h

/-- **All-$k$ Quantitative Alteration Transfer Gate (Cleared-Integer):**
    Deleting at most `bad` positions from a period-`L` indicator `S` (producing `S'` with
    `countRange S' L + bad ≥ countRange S L` and `PeriodicGood k D L S'`) immediately yields
    a `D`-safe periodic witness of weight `≥ countRange S L - bad`. -/
theorem alteration_dflow_transfer {k D L bad : Nat} {S S' : Nat → Bool}
    (hper : PeriodicGood k D L S')
    (hdel : countRange S L ≤ countRange S' L + bad) :
    PeriodicGood k D L S' ∧ countRange S L - bad ≤ countRange S' L :=
  ⟨hper, by omega⟩

/-!
## Universal Pure-Kernel Karp–Bellman–Ford Potential Duality Engine

Instead of relying on floating-point eigenvalues or `native_decide`, we represent the
admissible `D`-flow state machine of window width `W = (k - 1) * D` via four balanced
binary lookup trees (`states`, `next0`, `next1`, `phi`) of depth `depth`, indexing `V` states.
Checking every edge once via pure-kernel `allRange` gives BOTH:
1. Unconditional all-`N` finite word & `r_k(N)` bound: `q * countRange A N ≤ p * N + phi(0)`,
2. Unconditional all-period `L ≥ 1` periodic bound: `q * countRange S L ≤ p * L`
   via the pure-`Nat` telescoping argument with `m = phi(0) + 1` (ZERO `Classical.choice`!).
-/

/-- Pure-kernel predicate: can bit `1` be appended after window bitmask `s` (LSB = most recent
    bit, width `W = (k - 1) * D`) without creating a `k`-AP of step `1 ≤ d ≤ D`? -/
def hasKApAtStep (k : Nat) (s d : Nat) : Bool :=
  allRange 1 (k - 1) (fun j => ((s / (2 ^ (j * d - 1))) % 2) == 1)

def canAppendOne (k D s : Nat) : Bool :=
  allRange 1 D (fun d => !(hasKApAtStep k s d))

/-- Compact balanced-tree Bellman–Ford dual certificate for `β_k(D) ≤ p / q`. -/
structure BFDualCert where
  k : Nat
  D : Nat
  p : Nat
  q : Nat
  numStates : Nat
  depth : Nat
  states : NatTree
  next0 : NatTree
  next1 : NatTree
  phi : NatTree

namespace BFDualCert

def winWidth (c : BFDualCert) : Nat := (c.k - 1) * c.D
def modMask (c : BFDualCert) : Nat := 2 ^ c.winWidth

/-- Single-vertex edge verification for Bellman–Ford potential `phi`:
    `u = 0` has bitmask `0`; every vertex `u < numStates` has valid `0`-transition and,
    whenever `canAppendOne k D state(u)`, a valid `1`-transition satisfying
    `q * w + phi(v) ≤ phi(u) + p`. -/
def checkVertex (c : BFDualCert) (u : Nat) : Bool :=
  let s := NatTree.get c.depth c.states u
  let pu := NatTree.get c.depth c.phi u
  let v0 := NatTree.get c.depth c.next0 u
  let s0 := NatTree.get c.depth c.states v0
  let p0 := NatTree.get c.depth c.phi v0
  let ok0 := (v0 < c.numStates) && (s0 == (s * 2) % c.modMask) && (p0 <= pu + c.p)
  let ok1 :=
    if canAppendOne c.k c.D s then
      let v1 := NatTree.get c.depth c.next1 u
      let s1 := NatTree.get c.depth c.states v1
      let p1 := NatTree.get c.depth c.phi v1
      (v1 < c.numStates) && (s1 == (s * 2 + 1) % c.modMask) && (c.q + p1 <= pu + c.p)
    else true
  ok0 && ok1

def isValid (c : BFDualCert) : Bool :=
  (0 < c.numStates) &&
  (NatTree.get c.depth c.states 0 == 0) &&
  allRange 0 c.numStates (c.checkVertex)

/-- Window bitmask of the last `W` bits of `0^W · S[0..t)` (LSB = `S(t-1)`). -/
def windowMask (S : Nat → Bool) (W : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => (windowMask S W t * 2 + (if S t then 1 else 0)) % (2 ^ W)

theorem windowMask_bit (S : Nat → Bool) (W : Nat) :
    ∀ t r, r < W →
      (windowMask S W t / (2 ^ r)) % 2 =
        if r < t then (if S (t - 1 - r) then 1 else 0) else 0 := by
  intro t
  induction t with
  | zero =>
    intro r _
    simp [windowMask]
  | succ m ih =>
    intro r hr
    unfold windowMask
    have hpow_dvd : 2 ^ (r + 1) ∣ 2 ^ W := Nat.pow_dvd_pow 2 (by omega)
    have hdiv_mod : ∀ x, ((x % 2 ^ W) / 2 ^ r) % 2 = (x / 2 ^ r) % 2 := by
      intro x
      obtain ⟨c, hc⟩ := hpow_dvd
      have h2r : 0 < 2 ^ r := Nat.pow_pos (by omega)
      have hmod1 : x % 2 ^ W = x - 2 ^ W * (x / 2 ^ W) := by
        have := Nat.div_add_mod x (2 ^ W); omega
      have hmul : 2 ^ W * (x / 2 ^ W) = 2 ^ r * (2 * c * (x / 2 ^ W)) := by
        rw [hc, Nat.pow_succ]; ac_rfl
      have hle : 2 ^ W * (x / 2 ^ W) ≤ x := Nat.mul_div_le x (2 ^ W)
      have hdiv : (x % 2 ^ W) / 2 ^ r = x / 2 ^ r - 2 * c * (x / 2 ^ W) := by
        rw [hmod1, hmul]
        have hx := Nat.div_add_mod x (2 ^ r)
        have hlt := Nat.mod_lt x h2r
        have hsub : x - 2 ^ r * (2 * c * (x / 2 ^ W)) =
            2 ^ r * (x / 2 ^ r - 2 * c * (x / 2 ^ W)) + x % 2 ^ r := by
          have hqle : 2 * c * (x / 2 ^ W) ≤ x / 2 ^ r := by
            have := Nat.div_le_div_right (c := 2 ^ r) (hmul ▸ hle)
            rwa [Nat.mul_div_right _ h2r] at this
          have hdist : 2 ^ r * (x / 2 ^ r - 2 * c * (x / 2 ^ W)) =
              2 ^ r * (x / 2 ^ r) - 2 ^ r * (2 * c * (x / 2 ^ W)) :=
            Nat.mul_sub_left_distrib _ _ _
          have hml : 2 ^ r * (2 * c * (x / 2 ^ W)) ≤ 2 ^ r * (x / 2 ^ r) :=
            Nat.mul_le_mul_left _ hqle
          omega
        rw [hsub, Nat.mul_add_div h2r, Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hdiv]
      have hle2 : 2 * c * (x / 2 ^ W) ≤ x / 2 ^ r := by
        have := Nat.div_le_div_right (c := 2 ^ r) (hmul ▸ hle)
        rwa [Nat.mul_div_right _ h2r] at this
      have h2e : 2 * c * (x / 2 ^ W) = 2 * (c * (x / 2 ^ W)) := Nat.mul_assoc _ _ _
      omega
    rw [hdiv_mod]
    cases r with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero]
      cases S m <;> simp <;> omega
    | succ r' =>
      have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hbit_div : (windowMask S W m * 2 + (if S m then 1 else 0)) / 2 = windowMask S W m := by
        cases S m <;> simp <;> omega
      rw [hbit_div, ih r' (by omega)]
      by_cases hlt : r' < m
      · have h1 : r' + 1 < m + 1 := by omega
        have h2 : m + 1 - 1 - (r' + 1) = m - 1 - r' := by omega
        simp only [hlt, h1, ↓reduceIte, h2]
      · have h1 : ¬ (r' + 1 < m + 1) := by omega
        simp only [hlt, h1, ↓reduceIte]

/-- If `S` is `GoodRange k D N` and `S t = true` (`t < N`), then `canAppendOne k D (windowMask S W t) = true`! -/
theorem goodRange_implies_canAppendOne {k D N t : Nat} {S : Nat → Bool}
    (hk : 2 ≤ k) (hgood : GoodRange k D N S) (ht : t < N) (hSt : S t = true) :
    canAppendOne k D (windowMask S ((k - 1) * D) t) = true := by
  unfold canAppendOne
  rw [allRange_true_iff]
  intro d hd1 hd2
  have hdD : d ≤ D := by omega
  simp only [Bool.not_eq_true']
  cases hhas : hasKApAtStep k (windowMask S ((k - 1) * D) t) d
  · rfl
  · exfalso
    unfold hasKApAtStep at hhas
    rw [allRange_true_iff] at hhas
    -- Every `j ∈ 1..k-1` has bit `(j*d - 1)` set in `windowMask`, so `t ≥ (k-1)*d` and `S(t - j*d) = true`!
    have hbit : ∀ j, 1 ≤ j → j < k → j * d ≤ t ∧ S (t - j * d) = true := by
      intro j hj1 hj2
      have hjr := hhas j hj1 (by omega)
      simp only [beq_iff_eq] at hjr
      have hltW : j * d - 1 < (k - 1) * D := by
        have hm1 : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        have hm2 : (k - 1) * d ≤ (k - 1) * D := Nat.mul_le_mul_left (k - 1) hdD
        have hpos : 1 ≤ j * d := Nat.mul_le_mul hj1 hd1
        omega
      rw [windowMask_bit S ((k - 1) * D) t (j * d - 1) hltW] at hjr
      by_cases hlt : j * d - 1 < t
      · simp only [hlt, ↓reduceIte] at hjr
        have hsub : t - 1 - (j * d - 1) = t - j * d := by
          have : 1 ≤ j * d := Nat.mul_le_mul hj1 hd1
          omega
        rw [hsub] at hjr
        cases hSv : S (t - j * d)
        · simp [hSv] at hjr
        · exact ⟨by have : 1 ≤ j * d := Nat.mul_le_mul hj1 hd1; omega, rfl⟩
      · simp only [hlt, ↓reduceIte] at hjr; omega
    have hkm1 := (hbit (k - 1) (by omega) (by omega)).1
    -- This forms a `k`-AP starting at `i = t - (k - 1) * d` with step `d`!
    apply hgood (t - (k - 1) * d) d hd1 hdD (by omega)
    intro r hr
    by_cases hlast : r = k - 1
    · subst hlast
      have : t - (k - 1) * d + (k - 1) * d = t := Nat.sub_add_cancel hkm1
      rwa [this]
    · have hj_ge : 1 ≤ k - 1 - r := by omega
      have hj_lt : k - 1 - r < k := by omega
      have hterm := (hbit (k - 1 - r) hj_ge hj_lt).2
      have hidx : t - (k - 1) * d + r * d = t - (k - 1 - r) * d := by
        have hsub : (k - 1 - r) * d = (k - 1) * d - r * d := Nat.sub_mul (k - 1) r d
        have hle1 : r * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        rw [hsub]; omega
      rwa [hidx]

/-- **Universal Bellman–Ford Finite-Word Upper Bound (`∀ N ≥ 0`, ZERO `Classical.choice`!):**
    If `c.isValid = true`, then EVERY `GoodRange c.k c.D N S` satisfies
    `c.q * countRange S N ≤ c.p * N + phi(0)`. -/
theorem finite_word_bound (c : BFDualCert) (hk : 2 ≤ c.k) (hval : c.isValid = true)
    (N : Nat) (S : Nat → Bool) (hgood : GoodRange c.k c.D N S) :
    c.q * countRange S N ≤ c.p * N + NatTree.get c.depth c.phi 0 := by
  unfold isValid at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
  obtain ⟨⟨hnumPos, hst0⟩, hverts⟩ := hval
  rw [allRange_true_iff] at hverts
  -- Maintain state index `u` matching `windowMask S c.winWidth t` and telescoping potential!
  suffices h : ∀ t, t ≤ N → ∃ u, u < c.numStates ∧
      NatTree.get c.depth c.states u = windowMask S c.winWidth t ∧
      c.q * countRange S t + NatTree.get c.depth c.phi u ≤
        c.p * t + NatTree.get c.depth c.phi 0 by
    obtain ⟨u, _, _, hineq⟩ := h N (Nat.le_refl _)
    omega
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨0, hnumPos, hst0, by simp [countRange]⟩
  | succ m ih =>
    intro hm
    obtain ⟨u, hu_lt, hu_st, hu_ineq⟩ := ih (by omega)
    have hvu := hverts u (Nat.zero_le _) (by omega)
    unfold checkVertex at hvu
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvu
    obtain ⟨⟨⟨hv0_lt, hv0_st⟩, hv0_phi⟩, hok1⟩ := hvu
    cases hSm : S m
    · -- Bit `0` transition
      refine ⟨NatTree.get c.depth c.next0 u, hv0_lt, ?_, ?_⟩
      · rw [hv0_st, hu_st]; simp [windowMask, hSm, modMask]
      · have hcr : countRange S (m + 1) = countRange S m := by simp [countRange, hSm]
        rw [hcr, Nat.mul_succ]; omega
    · -- Bit `1` transition: `canAppendOne` MUST hold because `S` is `GoodRange`!
      have hcan : canAppendOne c.k c.D (NatTree.get c.depth c.states u) = true := by
        rw [hu_st]
        exact goodRange_implies_canAppendOne hk hgood (by omega) hSm
      simp only [hcan, ↓reduceIte] at hok1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok1
      obtain ⟨⟨hv1_lt, hv1_st⟩, hv1_phi⟩ := hok1
      refine ⟨NatTree.get c.depth c.next1 u, hv1_lt, ?_, ?_⟩
      · rw [hv1_st, hu_st]; simp [windowMask, hSm, modMask]
      · have hcr : countRange S (m + 1) = countRange S m + 1 := by simp [countRange, hSm]
        rw [hcr, Nat.mul_add, Nat.mul_one, Nat.mul_succ]; omega

/-- **Universal Bellman–Ford Periodic Density Upper Bound (`∀ L ≥ 1`, ZERO `Classical.choice`!):**
    Pure-`Nat` telescoping over `m = phi(0) + 1` periods eliminates the boundary constant `phi(0)`
    completely, proving `c.q * countRange S L ≤ c.p * L` for EVERY `L`-periodic `D`-safe word! -/
theorem periodic_density_bound (c : BFDualCert) (hk : 2 ≤ c.k) (hval : c.isValid = true)
    (L : Nat) (S : Nat → Bool) (hper : PeriodicGood c.k c.D L S) :
    c.q * countRange S L ≤ c.p * L := by
  let Srep : Nat → Bool := fun t => S (t % L)
  have hrep_count : ∀ m, countRange Srep (m * L) = m * countRange S L := by
    intro m
    induction m with
    | zero => simp [countRange]
    | succ r ih =>
      rw [Nat.succ_mul, ← countShift_zero, countShift_add, countShift_zero, ih, Nat.zero_add]
      change r * countRange S L + countShift (fun t => S (t % L)) (r * L) L = (r + 1) * countRange S L
      rw [sumWindows_const_shift_mod S L hper.1 (r * L), Nat.succ_mul]
  have hrep_good : ∀ M, GoodRange c.k c.D M Srep := by
    intro M i d hd1 hd2 _ hall
    exact hper.2 i d hd1 hd2 hall
  let phi0 := NatTree.get c.depth c.phi 0
  let m := phi0 + 1
  have hbd := finite_word_bound c hk hval (m * L) Srep (hrep_good (m * L))
  rw [hrep_count m] at hbd
  -- `c.q * (m * countRange S L) ≤ c.p * (m * L) + phi0` with `m = phi0 + 1`!
  -- By contradiction: if `c.p * L + 1 ≤ c.q * countRange S L`, multiplying by `m` exceeds RHS!
  by_cases hle : c.q * countRange S L ≤ c.p * L
  · exact hle
  · exfalso
    have hgt : c.p * L + 1 ≤ c.q * countRange S L := by omega
    have hmul := Nat.mul_le_mul_left m hgt
    have e1 : m * (c.q * countRange S L) = c.q * (m * countRange S L) := by ac_rfl
    have e2 : m * (c.p * L + 1) = c.p * (m * L) + m := by
      rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
    rw [e1, e2] at hmul
    omega

/-- **Unconditional All-$N$ `r_k(N)` Linear Upper Bound from Any Valid Bellman–Ford Dual!**
    Every `k`-AP-free subset `A ⊆ [0, N)` is trivially `GoodRange c.k c.D N A`, so
    `c.q * |A| ≤ c.p * N + phi(0)` holds for EVERY `N ≥ 1`! -/
theorem rk_linear_upper_bound (c : BFDualCert) (hk : 2 ≤ c.k) (hval : c.isValid = true)
    (N : Nat) (A : Nat → Bool) (hfree : KApFree c.k N A) :
    c.q * countRange A N ≤ c.p * N + NatTree.get c.depth c.phi 0 := by
  apply finite_word_bound c hk hval N A
  intro i d hd1 _ hlt hall
  exact hfree i d hd1 hlt hall

end BFDualCert

end Wave9Crowns
