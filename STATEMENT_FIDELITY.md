# Statement Fidelity & Anti-Vacuity Audit (`STATEMENT_FIDELITY.md`)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID `0009-0006-8168-9648`)  
**Toolchain:** `leanprover/lean4:v4.36.0` (zero-Mathlib, `autoImplicit = false`, `warningAsError = true`, ZERO `native_decide`, ZERO `sorry` in proof modules)

## 1. Line-by-Line Fidelity Map (`Challenge.lean` ↔ Literature Statements)

| Palomar Challenge Theorem | Mathematical Target | Scope & Caveats (Honest Boundaries) |
| :--- | :--- | :--- |
| `dflow_all_k_upper_sandwich` | Sharp $D$-zero periodic padding for $k$-AP-free sets on $[0,N)$ and dyadic factor-2 equivalence to Erdős #3 summability | Exact cleared-integer form over `Nat` and `QRat`; proves the structural bridge between $D$-flow and Erdős #3 without resolving whether $\sum r_k(2^j)/2^j < \infty$ (Erdős #3/#142 remain OPEN). |
| `dflow_beta3_cantor_plateau_exact` | Exact $\beta_3(D) = 4/9$ for all $4 \le D \le 8$ and unconditional $9 r_3(N) \le 4N + 16$ | Pure-kernel `decide` verification of the `106`-state Bellman–Ford dual at $D=4$ + monotonicity in $D$ + `{0,1,3,4} mod 9` $8$-safe periodic witness. |
| `dflow_beta3_D9_exact_and_allN` | Exact $\beta_3(9) = 2/5$ (breaking the 5-step Cantor plateau) and unconditional $5 r_3(N) \le 2N + 12$ | Pure-kernel `decide` verification of all `9,526` reachable states in `cert_k3_D9` (zero `native_decide`) + `{0,1,3,4} mod 10` witness. Note `β_3(10)=4/11` is reported as a Python-oracle computational finding, not yet in Lean. |
| `dflow_beta4_plateau_and_D4_drop` | Exact $\beta_4(2)=\beta_4(3)=2/3 > 3/5=\beta_4(4)$ and unconditional $5 r_4(N) \le 3N + 10$ | Pure-kernel `decide` verification of `56`-state (`D=2`) and `2,233`-state (`D=4`) duals + matching period-12 and period-5 witnesses. |
| `correlated_tribonacci_escapes_rectangular_B2_to_4` | Correlated 3-state transfer operator beats all safe rectangular block codes of length $B \in \{2,3,4\}$ for forbidden `111` | Exact rational Collatz–Wielandt lower bound $\lambda = 20/11$ ($\lambda^2 = 400/121 > 3$) vs exhaustive safe-rectangular upper ceiling $|C|^2 \le 3^B$ for $B \in \{2,3,4\}$ (explicitly scoped to $B \le 4$, matching the finite block-width model). |
| `all_power_baseB_widthW_locality_barrier` | Base-$B$ width-$w$ local-window avoidance cannot rule out $d$-th power differences for any $B \ge 2, w \ge 1, d \ge 2$ | Exact divisibility proof via $q = B^w + 1$ with $\gcd(B, q) = 1$ and $(q^d + q) - q = q^d$. |
| `geometric_grid_scale_transfer` | Interpolating a nondecreasing density loss bound from a geometric grid $\{q^k\}$ to all $N \ge q^{m_0}$ loses at most factor $q$ | Pure cleared-integer `Nat` statement avoiding real logarithms; additive $\log_2 q$ log-loss is an immediate real-analysis corollary. |
| `zhi_asymmetric_energy_and_popular_sum_crowns` | All-order additive energy log-convexity $E_{k+1}^2 \le E_k E_{k+2}$, Hölder $E_2^3 \le (|A||B|)^2 E_4$, and asymmetric popular-sumset extraction | Exact finite-abelian-group combinatorics (`FinAbGroup N`), avoiding division-by-zero junk values via cleared-integer inequalities. |
| `cholesky_psd_and_all_group_goodman_schur` | Exact integer Cholesky $Q = L D L^\top \succeq 0$ and universal all-group (including non-abelian) Goodman–Schur identity | Exact over `Int` (`FinGroup N` does NOT require commutativity; instantiated on non-abelian $S_3$ in `NonVacuityAndControls.lean`). |
| `korsky_harmonic_transfer_and_exact_table` | Inversion bijection $x \mapsto L/x$ mapping 3-APs to harmonic triples, Behrend transfer, and exact $r_{\mathrm{harm}}(6..25)$ | Proves the discrete algebraic transfer and finite extremals up to $N=25$; asymptotic density constants for harmonic-triple-free sets remain open. |
| `rosa_mixed_vdw_equivalence_and_W3_W4` | Constructive equivalence $\mathrm{HasMixedVdW}(k,m,n) \iff (\forall A\ \text{$k$-AP-free}, |A| + m \le n)$ and exact $W(3)=7, W(4)=12$ | Uses $|A| + m \le n$ rather than `Nat` truncated subtraction $n - m$ to eliminate the $m > n$ edge-case loophole! |
| `rainbow_all_ks_and_erdos160_separation` | Constructive all-$(k,s,N)$ rainbow lower bound $(s-1)N \le c \cdot r_k(N)$ and strict Erdős #160 separation $\chi_4(13)=2 < 3 \le h(13)$ | Exact Erdős #160 equivalence at $s=3$ verified in `rainbow_s3_iff_pair_unions_free`; asymptotic growth of $h(N)$ (Erdős #160) remains OPEN. |

## 2. Anti-Vacuity & Negative Control Checklist
Every hypothesis bundle is inhabited and sharp boundaries are formally refuted in `Wave9Crowns/NonVacuityAndControls.lean` (7 negative/non-vacuity theorems) and tested by live Lean 4.36.0 kernel rejection in `scripts/verify_wave9_crowns.py --tamper-test`.
