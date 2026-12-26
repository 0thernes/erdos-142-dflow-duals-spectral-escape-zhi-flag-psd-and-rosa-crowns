# Wave-9 Zero-Mathlib Sovereign Crowns: Exact $D$-Flow Phase Duals, Correlated Spectral Escape, Fractional Additive Energy, Cholesky Flag-PSD, Korsky Harmonic Transfer, & Diagonal Mixed van der Waerden / Rainbow Chromatic Crowns

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Repository:** `0thernes/erdos-142-dflow-duals-spectral-escape-zhi-flag-psd-and-rosa-crowns` (`v1.0.0`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · **Zero Mathlib** · `autoImplicit = false` · `warningAsError = true` · **Zero `sorry` / Zero `admit` / Zero `native_decide`**  
**Licenses:** `Apache-2.0` (Lean code, Python oracle, CI) · `CC-BY-4.0` (manuscript, PDF, docs)

> **Honest Open-Problem, Peer-Review & AI-Assistance Disclosure:** This repository and companion monograph are **unrefereed independent preprints** created with AI-assisted formalization and verification tooling under human direction. **Erdős Problem #142 (\$10,000), Erdős Problem #3 (\$5,000), Erdős Problem #160, and the exact asymptotic constants $C_{4a}, C_{4b}, C_{4c}$ remain OPEN worldwide.**

---

## Five Zero-Mathlib Wave-9 Pillars (10 Lean Modules · 12 Palomar Targets · 36 Audited Theorems)

1. **Pillar 1 — All-$k$ $D$-Flow Sandwich & Pure-Kernel Bellman–Ford Phase Duals (`DFlowCore`, `DFlowExactSmall`, `DFlowExactK4D4`, `DFlowExactD9`):**
   - Sharp all-$k$ $D$-zero periodic padding sandwich `q * r_k(N) ≤ p * (N + (N-1)/(k-1))`, window-averaging lower sandwich, factor-2 dyadic equivalence to Erdős #3, orbit-direction & alteration transfer gates, and a universal zero-choice Karp–Bellman–Ford potential duality engine (`BFDualCert`).
   - Pure-kernel certified exact phase diagram (**ZERO `native_decide`**):
     - `β_3(1) = β_3(2) = 2/3` (`4`/`13` states), `β_3(3) = 1/2` (`40` states),
     - **5-step Cantor plateau** `β_3(4) = β_3(5) = β_3(6) = β_3(7) = β_3(8) = 4/9` (`106` states, `{0,1,3,4} mod 9`),
     - **Sharp plateau break** `β_3(9) = 2/5` (**`9,526` states**, `{0,1,3,4} mod 10`),
     - `β_4(1) = 3/4` (`8` states), `β_4(2) = β_4(3) = 2/3` (`56` states, period 12), **sharp drop** `β_4(4) = 3/5` (**`2,233` states**, `{0,1,2} mod 5`),
     - Unconditional all-$N$ linear bounds: `9 * r_3(N) ≤ 4N + 16`, `5 * r_3(N) ≤ 2N + 12`, `5 * r_4(N) ≤ 3N + 10` (`∀ N ≥ 1`).
   - *(Computational note: Python oracle additionally finds `β_3(10) = 4/11` at `20,944` states with `{0,1,3,4} mod 11`, clearly labeled computational rather than Lean-certified.)*
2. **Pillar 2 — Bilateral Collatz–Wielandt Spectral Escape & Generalized Scope Gates (`SpectralEscapeAndScopeGates`):**
   - Bilateral all-$n$ rational Collatz–Wielandt spectral sandwich; correlated 3-state Tribonacci operator (`λ = 20/11`, `λ² = 400/121 > 3`, `μ = 37/20`) unconditionally escaping EVERY safe rectangular block code `B ∈ {2,3,4}` (`|C|² ≤ 3^B`).
   - Generalized all-$d$-power base-$B$ width-$w$ locality barrier (`∀ B ≥ 2, d ≥ 2, w ≥ 1`, via `q = B^w + 1`) and multiplicative geometric-grid scale transfer (`∀ q ≥ 2`).
3. **Pillar 3 — Yao Zhi Fractional Additive Energy & Popular-Sumset Extraction (`ZhiFractionalEnergyAndPopularSum`):**
   - Universal finite abelian group energy log-convexity `E_{k+1}² ≤ E_k E_{k+2}`, Hölder chaining `E_2³ ≤ (|A||B|)² E_4`, asymmetric popular-sumset mass/cardinality lower bounds `|A||B| ≤ τ|A+B| + |A||P_τ|`, weighted-collision Cauchy–Schwarz, and strict `ℤ/11ℤ` witness (`E_1=35, E_2=135, E_3=575, E_4=2583`).
4. **Pillar 4 — Exact Integer Cholesky Flag-PSD, Non-Abelian Goodman–Schur, & Korsky Harmonics (`AdditiveFlagPSDAndKorskyHarmonic`):**
   - Exact integer Cholesky PSD engine `vᵀ(L D Lᵀ)v = ∑ D_k (Lᵀv)_k² ≥ 0` + 3×3 non-diagonal flag-algebra quadratic bound.
   - Universal **all-group (abelian or non-abelian, instantiated on $S_3$)** Goodman–Schur identity `4 #MonoSchur(G; A) = |G|² + 3(2|A| - |G|)² ≥ |G|²`.
   - Exact harmonic-triple inversion bijection `a + c = 2b ↔ b'(a' + c') = 2a'c'`, Behrend-to-harmonic & geometric-3-AP exponent transfers, and pure-kernel exact table `r_harm(6)=5, r_harm(12)=11, r_harm(15)=13, r_harm(18)=15, r_harm(20)=17, r_harm(24)=21, r_harm(25)=22`.
5. **Pillar 5 — Constructive Mixed van der Waerden & Universal Rainbow Chromatic Crowns (`RosaMixedVdWAndRainbowChromatic`):**
   - Constructive zero-choice David Rosa equivalence `HasMixedVdW k m n ↔ (∀ A k-AP-free, |A| + m ≤ n)` and exact pure-kernel `W(3) = 7`, `W(4) = 12`.
   - Ordinary chromatic `N ≤ c r_k(N)`, subadditivity, exact jump `χ_3(8) = 2 < 3 = χ_3(9)`.
   - Constructive all-`(k,s,N)` rainbow lower bound `(s-1)N ≤ c r_k(N)` specializing to actual **Erdős #160** (`2N ≤ h(N) r_4(N)`) with strict separation `χ_4(13) = 2 < 3 ≤ h(13)`.

---

## Independent Replay & Verification

```bash
lake build
lake env leanchecker --fresh VerifyAxioms
python3 scripts/check_readme_axioms.py
python3 scripts/verify_wave9_crowns.py --tamper-test
sha256sum -c CHECKSUMS.sha256
```

---

## Verbatim `#print axioms` Audit (`lake env lean VerifyAxioms.lean`)

Every headline theorem across `Solution.lean` and `Wave9Crowns` depends strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms):

```text
'Wave9CrownsChallenge.dflow_all_k_upper_sandwich' depends on axioms: [propext, Quot.sound]
'Wave9CrownsChallenge.dflow_beta3_cantor_plateau_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9CrownsChallenge.dflow_beta3_D9_exact_and_allN' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9CrownsChallenge.dflow_beta4_plateau_and_D4_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9CrownsChallenge.correlated_tribonacci_escapes_rectangular_B2_to_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9CrownsChallenge.all_power_baseB_widthW_locality_barrier' depends on axioms: [propext, Quot.sound]
'Wave9CrownsChallenge.geometric_grid_scale_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9CrownsChallenge.zhi_asymmetric_energy_and_popular_sum_crowns' depends on axioms: [propext, Quot.sound]
'Wave9CrownsChallenge.cholesky_psd_and_all_group_goodman_schur' depends on axioms: [propext, Quot.sound]
'Wave9CrownsChallenge.korsky_harmonic_transfer_and_exact_table' depends on axioms: [propext, Quot.sound]
'Wave9CrownsChallenge.rosa_mixed_vdw_equivalence_and_W3_W4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9CrownsChallenge.rainbow_all_ks_and_erdos160_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.dflow_periodic_lower_sandwich' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.orbit_direction_dflow_transfer' depends on axioms: [propext]
'Wave9Crowns.alteration_dflow_transfer' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.BFDualCert.periodic_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.BFDualCert.rk_linear_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.collatz_wielandt_total_mass_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.popular_weighted_collision_energy_bound' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.zhi_asymmetric_strict_separation_z11' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.flag_psd_3color_quadratic_bound' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.inv_maps_3ap_to_harmonic' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.geom3ap_free_from_3ap_free_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.r_harm_exact_table_6_to_25' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.chromatic_pigeonhole_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.chromatic_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.chromatic_3ap_exact_jump_8_to_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.rainbow_s3_iff_pair_unions_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.erdos160_rainbow_double_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.neg_control_cantor9_not_D9_safe' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.neg_control_k4_mod12_not_D4_safe' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.neg_control_tribonacci_overshoot_fails' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.nonvacuity_all_power_barrier_B2_w2_d3' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.neg_control_harm12_fails_at_15' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.nonvacuity_S3_nonabelian_and_goodman' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.neg_control_chi4_13_not_rainbow' depends on axioms: [propext, Classical.choice, Quot.sound]
```
