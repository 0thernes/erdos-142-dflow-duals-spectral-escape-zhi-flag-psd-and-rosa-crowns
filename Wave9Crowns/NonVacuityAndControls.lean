/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

import Wave9Crowns.DFlowCore
import Wave9Crowns.DFlowExactSmall
import Wave9Crowns.DFlowExactK4D4
import Wave9Crowns.DFlowExactD9
import Wave9Crowns.SpectralEscapeAndScopeGates
import Wave9Crowns.ZhiFractionalEnergyAndPopularSum
import Wave9Crowns.AdditiveFlagPSDAndKorskyHarmonic
import Wave9Crowns.RosaMixedVdWAndRainbowChromatic

namespace Wave9Crowns

/-!
# Non-Vacuity Witnesses & Adversarial Negative Controls (All 5 Wave-9 Pillars)

Proves that every hypothesis bundle in `Wave9Crowns` is concretely inhabited AND that
strictly tightened/weakened adversarial variants are formally refuted in Lean 4's kernel
(ZERO `sorry`, ZERO `native_decide`).
-/

/-- **Negative Control 1 (Sharpness of `D = 8 → 9` Cantor Plateau Break):**
    The Cantor periodic witness `{0,1,3,4} mod 9` IS `8`-safe (`witness_k3_cantor9_good`),
    but FAILS `PeriodicGood 3 9 9` (the wrap-around `3`-AP `0, 9, 18 ≡ 0 (mod 9)` of step `d = 9`)! -/
theorem neg_control_cantor9_not_D9_safe : ¬ PeriodicGood 3 9 9 witness_k3_cantor9 := by
  intro h
  apply h.2 0 9 (by omega) (by omega)
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-- **Negative Control 2 (Sharpness of `k = 4, D = 3 → 4` Phase Drop):**
    The period-12 witness `witness_k4_mod12` (density `2/3`) IS `3`-safe (`witness_k4_mod12_good`),
    but FAILS `PeriodicGood 4 4 12` (at `i = 1, d = 4`: `1, 5, 9, 13 ≡ 1 (mod 12)` are all in `S`!) -/
theorem neg_control_k4_mod12_not_D4_safe : ¬ PeriodicGood 4 4 12 witness_k4_mod12 := by
  intro h
  apply h.2 1 4 (by omega) (by omega)
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- **Negative Control 3 (Spectral Barrier Sharpness for `L_tribonacci`):**
    The lower bound `lam_trib = 20/11` IS a valid Collatz–Wielandt sub-eigenvalue,
    whereas an overly optimistic `λ_bad = 19/10` (`> ρ ≈ 1.83929`) FAILS the sub-eigenvector
    check on `v_trib_lower` at state `i = 0` (`19/10 * 11 = 209/10 > 20 = 11 + 9`)! -/
theorem neg_control_tribonacci_overshoot_fails :
    let lamBad : QRat := ⟨19, 10, by omega⟩
    ¬ (lamBad * v_trib_lower ⟨0, by omega⟩ ≤ matVec L_tribonacci v_trib_lower ⟨0, by omega⟩) := by
  decide

/-- **Negative Control 4 (All-Power Locality Barrier Non-Vacuity & Sharpness):**
    For `B = 2, w = 2, d = 3` (`q = 5`), multiples of `5` avoid every base-2 width-2
    window difference `2^j * h` (`1 ≤ h ≤ 3`), yet `5` and `130 = 5^3 + 5` both lie in `5ℤ`
    with exact cube difference `130 - 5 = 5^3 = 125`! -/
theorem nonvacuity_all_power_barrier_B2_w2_d3 :
    (¬ 5 ∣ 2 ^ 3 * 3) ∧ (5 ∣ 5 ∧ 5 ∣ (5 ^ 3 + 5) ∧ (5 ^ 3 + 5) - 5 = 5 ^ 3) :=
  generalized_all_power_locality_barrier 2 2 3 3 3 (by omega) (by omega) (by omega) (by omega) (by decide)

/-- **Negative Control 5 (Korsky Harmonic Extremal Sharpness at `N = 15`):**
    Removing `{6}` (`harmWitness12`) IS `HarmonicFree 12`, but FAILS `HarmonicFree 15`
    because `(3, 5, 15)` is an exact harmonic triple (`5 * (3 + 15) = 90 = 2 * 3 * 15`)! -/
theorem neg_control_harm12_fails_at_15 : ¬ HarmonicFree 15 harmWitness12 := by
  intro hf
  exact hf 3 5 15 (by omega) (by omega) ⟨by omega, by omega, by omega, by decide⟩
    ⟨by decide, by decide, by decide⟩

/-- **Negative Control 6 (Non-Abelian Group Instantiation for Goodman–Schur):**
    The symmetric group `S_3` (order `6`, NON-ABELIAN!) concretely instantiates `FinGroup 6`
    and satisfies `4 * #MonoSchur(S_3; A) = 36 + 3 * (2|A| - 6)^2 ≥ 36`! -/
def mulS3 (a b : Fin 6) : Fin 6 :=
  -- Elements: 0=e, 1=(123), 2=(132), 3=(12), 4=(23), 5=(13)
  let t : Nat :=
    match a.1, b.1 with
    | 0, x => x
    | x, 0 => x
    | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 4
    | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 3
    | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
    | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 1
    | _, 1 => 3 | _, 2 => 4 | _, 3 => 1 | _, 4 => 2 | _, _ => 0
  ⟨t % 6, Nat.mod_lt _ (by omega)⟩

def invS3 (a : Fin 6) : Fin 6 :=
  match a.1 with
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | _ => a

private theorem fin6_forall {P : Fin 6 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩) : ∀ i, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2
  | 3, _ => exact h3 | 4, _ => exact h4 | 5, _ => exact h5

def groupS3 : FinGroup 6 where
  mul := mulS3
  one := ⟨0, by omega⟩
  inv := invS3
  mul_assoc a b c := by
    revert a b c
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  one_mul a := by revert a; exact fin6_forall (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  mul_one a := by revert a; exact fin6_forall (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  mul_inv a := by revert a; exact fin6_forall (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  inv_mul a := by revert a; exact fin6_forall (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nonvacuity_S3_nonabelian_and_goodman :
    groupS3.mul ⟨3, by omega⟩ ⟨4, by omega⟩ ≠ groupS3.mul ⟨4, by omega⟩ ⟨3, by omega⟩ ∧
    monoSchurCount groupS3 (fun x => x.1 < 3) = 9 := by
  decide

/-- **Negative Control 7 (Strict Rainbow Separation Witness at `N = 13`):**
    The explicit 2-coloring `col_chi4_13` IS an ordinary `4`-AP-free 2-coloring (`IsKApFreeColoring 4 13 2`),
    yet FAILS `IsRainbowColoring 4 3 13 2 col_chi4_13`! -/
theorem neg_control_chi4_13_not_rainbow : ¬ IsRainbowColoring 4 3 13 2 col_chi4_13 := by
  intro hrain
  have hge := rainbow_strict_separation_N13.2 2 col_chi4_13 (by omega) hrain
  omega

end Wave9Crowns
