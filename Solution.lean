/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

import Wave9Crowns

/-!
# Palomar Comparator Solution (`Solution.lean`)

Discharges all 12 headline theorems of `Challenge.lean` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, and strictly standard Lean axioms.
-/

namespace Wave9CrownsChallenge

open Wave9Crowns

theorem dflow_all_k_upper_sandwich :
    (∀ (k N p q : Nat) (A : Nat → Bool),
      2 ≤ k → 0 < N → KApFree k N A →
      (∀ L S, PeriodicGood k ((N - 1) / (k - 1)) L S → q * countRange S L ≤ p * L) →
      q * countRange A N ≤ p * (N + (N - 1) / (k - 1))) ∧
    (∀ (b r : Nat → QRat),
      (∀ j, b j ≤ r j) → (∀ j, r j ≤ QRat.ofNat 2 * b j) →
      ∀ M, dyadicSum b M ≤ dyadicSum r M ∧ dyadicSum r M ≤ QRat.ofNat 2 * dyadicSum b M) :=
  ⟨fun _ _ _ _ _ hk hN hfree hbeta => dflow_upper_sandwich_of_periodic_bound hk hN hfree hbeta,
   fun _ _ hlo hhi => dflow_dyadic_sum_equiv_erdos3 hlo hhi⟩

theorem dflow_beta3_cantor_plateau_exact :
    (∀ D, 4 ≤ D → D ≤ 8 →
      (∀ L S, PeriodicGood 3 D L S → 9 * countRange S L ≤ 4 * L) ∧
      (∃ L S, PeriodicGood 3 D L S ∧ 9 * countRange S L = 4 * L)) ∧
    (∀ N A, KApFree 3 N A → 9 * countRange A N ≤ 4 * N + 16) :=
  ⟨beta3_cantor_plateau_exact, r3_all_N_bound_from_D4⟩

theorem dflow_beta3_D9_exact_and_allN :
    (∀ L S, PeriodicGood 3 9 L S → 5 * countRange S L ≤ 2 * L) ∧
    (∃ L S, PeriodicGood 3 9 L S ∧ 5 * countRange S L = 2 * L) ∧
    (∀ N A, KApFree 3 N A → 5 * countRange A N ≤ 2 * N + 12) :=
  ⟨beta3_D9_exact.1, beta3_D9_exact.2, r3_all_N_bound_from_D9⟩

theorem dflow_beta4_plateau_and_D4_drop :
    (∀ D, 2 ≤ D → D ≤ 3 →
      (∀ L S, PeriodicGood 4 D L S → 3 * countRange S L ≤ 2 * L) ∧
      (∃ L S, PeriodicGood 4 D L S ∧ 3 * countRange S L = 2 * L)) ∧
    (∀ L S, PeriodicGood 4 4 L S → 5 * countRange S L ≤ 3 * L) ∧
    (∃ L S, PeriodicGood 4 4 L S ∧ 5 * countRange S L = 3 * L) ∧
    (∀ N A, KApFree 4 N A → 5 * countRange A N ≤ 3 * N + 10) :=
  ⟨beta4_plateau_2_3_exact, beta4_D4_exact.1, beta4_D4_exact.2, r4_all_N_bound_from_D4⟩

theorem correlated_tribonacci_escapes_rectangular_B2_to_4 :
    (∀ n,
      QRat.pow lam_trib n * QRat.ofNat 26 ≤
        QRat.ofNat 11 * sumFinQ 3 (matPowVec L_tribonacci n (fun _ => QRat.one)) ∧
      QRat.ofNat 100 * sumFinQ 3 (matPowVec L_tribonacci n (fun _ => QRat.one)) ≤
        QRat.pow mu_trib n * QRat.ofNat 438) ∧
    (∀ L T, L + T ≤ 2 → countSafeRect 2 L T ^ 2 ≤ 3 ^ 2) ∧
    (∀ L T, L + T ≤ 2 → countSafeRect 3 L T ^ 2 ≤ 3 ^ 3) ∧
    (∀ L T, L + T ≤ 2 → countSafeRect 4 L T ^ 2 ≤ 3 ^ 4) ∧
    (QRat.ofNat 3 < lam_trib * lam_trib) :=
  ⟨correlated_tribonacci_spectral_sandwich,
   safe_rectangular_ceiling_B2_to_4.1,
   safe_rectangular_ceiling_B2_to_4.2.1,
   safe_rectangular_ceiling_B2_to_4.2.2.1,
   safe_rectangular_ceiling_B2_to_4.2.2.2⟩

theorem all_power_baseB_widthW_locality_barrier :
    ∀ B w d j h : Nat, 2 ≤ B → 1 ≤ w → 2 ≤ d → 0 < h → h < B ^ w →
      let q := B ^ w + 1
      (¬ q ∣ B ^ j * h) ∧ (q ∣ q ∧ q ∣ (q ^ d + q) ∧ (q ^ d + q) - q = q ^ d) :=
  generalized_all_power_locality_barrier

theorem geometric_grid_scale_transfer :
    ∀ (q m₀ : Nat) (r G : Nat → Nat),
      2 ≤ q → (∀ a b, a ≤ b → r a ≤ r b) →
      (∀ k, m₀ ≤ k → q ^ k ≤ r (q ^ k) * G k) →
      ∀ N, q ^ m₀ ≤ N → ∃ k, m₀ ≤ k ∧ q ^ k ≤ N ∧ N < q ^ (k + 1) ∧ N ≤ q * (r N * G k) :=
  fun _ _ _ _ hq hmono hgrid => Wave9Crowns.geometric_grid_scale_transfer hq hmono hgrid

theorem zhi_asymmetric_energy_and_popular_sum_crowns :
    (∀ (N : Nat) (G : FinAbGroup N) (A B : Fin N → Bool) (k : Nat),
      (energyK G A B (k + 1)) ^ 2 ≤ energyK G A B k * energyK G A B (k + 2)) ∧
    (∀ (N : Nat) (G : FinAbGroup N) (A B : Fin N → Bool),
      (energyK G A B 2) ^ 3 ≤ (cardBool A * cardBool B) ^ 2 * energyK G A B 4) ∧
    (∀ (N : Nat) (G : FinAbGroup N) (A B : Fin N → Bool) (tau : Nat),
      cardBool A * cardBool B ≤ tau * cardBool (suppSum G A B) + cardBool A * cardBool (popularSum G A B tau)) :=
  ⟨fun _ G A B k => energy_log_convex_all_k G A B k,
   fun _ G A B => fractional_energy_holder_E2_E4 G A B,
   fun _ G A B tau => asymmetric_popular_sumset_card_lower G A B tau⟩

theorem cholesky_psd_and_all_group_goodman_schur :
    (∀ (m r : Nat) (L : Fin m → Fin r → Int) (D : Fin r → Int),
      (∀ k, 0 ≤ D k) → ∀ v, 0 ≤ quadForm (choleskyMat L D) v) ∧
    (∀ (N : Nat) (G : FinGroup N) (A : Fin N → Bool),
      4 * (monoSchurCount G A : Int) =
      (N : Int) * (N : Int) + 3 * (2 * (cardBool A : Int) - (N : Int)) * (2 * (cardBool A : Int) - (N : Int)) ∧
      N * N ≤ 4 * monoSchurCount G A) :=
  ⟨fun _ _ L D hD v => cholesky_psd_nonneg L D hD v,
   fun _ G A => goodman_schur_all_groups G A⟩

theorem korsky_harmonic_transfer_and_exact_table :
    (∀ (L : Nat) (A : Nat → Bool), 0 < L →
      (∀ x y z, 0 < x → x < y → y < z → x + z = 2 * y → ¬ (A x = true ∧ A y = true ∧ A z = true)) →
      HarmonicFree L (fun y => decide (0 < y ∧ y ∣ L ∧ A (L / y) = true))) ∧
    (∀ N A, 18 ≤ N → HarmonicFree N A → count1To A N ≤ N - 3) ∧
    (HarmonicFree 25 harmWitness25 ∧ count1To harmWitness25 25 = 22) :=
  ⟨fun _ _ hL h3 => behrend_to_harmonic_transfer hL h3,
   fun N A hN hf => harm_upper_18_to_25 N hN A hf,
   ⟨r_harm_exact_table_6_to_25.2.2.1, r_harm_exact_table_6_to_25.2.2.2.2.2.2⟩⟩

theorem rosa_mixed_vdw_equivalence_and_W3_W4 :
    (∀ k m n, 2 ≤ k →
      (HasMixedVdW k m n ↔ ∀ A : Nat → Bool, KApFree k n A → countRange A n + m ≤ n)) ∧
    (HasMixedVdW 3 3 7 ∧ ¬ HasMixedVdW 3 3 6) ∧
    (HasMixedVdW 4 4 12 ∧ ¬ HasMixedVdW 4 4 11) :=
  ⟨fun _ m n hk => rosa_mixed_vdw_iff_rk_le hk m n,
   rosa_diagonal_W3_exact,
   rosa_diagonal_W4_exact⟩

theorem rainbow_all_ks_and_erdos160_separation :
    (∀ (k s N c rBound : Nat) (col : Nat → Nat),
      s - 1 ≤ c → IsRainbowColoring k s N c col →
      (∀ A : Nat → Bool, KApFree k N A → countRange A N ≤ rBound) →
      (s - 1) * N ≤ c * rBound) ∧
    IsKApFreeColoring 4 13 2 col_chi4_13 ∧
    (∀ c col, 2 ≤ c → IsRainbowColoring 4 3 13 c col → 3 ≤ c) :=
  ⟨fun _ _ _ _ _ _ hs hr hbd => rainbow_all_ks_pigeonhole_lower hs hr hbd,
   rainbow_strict_separation_N13.1,
   rainbow_strict_separation_N13.2⟩

end Wave9CrownsChallenge
