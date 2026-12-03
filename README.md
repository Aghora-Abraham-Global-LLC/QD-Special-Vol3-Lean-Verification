# Quantum Dilaton Special Series Vol. III - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0.0 (`QdVol3Core` + `QdVol3Audit`) standalone formal verification archive for **Quantum Dilaton Special Series - Volume III** (*Trans-Planckian Dispersion, Bogoliubov S-Matrices, and Analog Sonic Horizons*, `v1.1-Dilaton-Cleared`):

- **Preprint DOI:** `10.5281/zenodo.24769131`
- **Companion Software DOI:** `10.5281/zenodo.24774147`
- **Archive Role:** Standalone Lean 4.36.0 verification repository (100% standalone; minted as its own Zenodo archive alongside Applied Purist Vols. I--VIII and QD Special Vols. I--II).
- **Kernel Audit:** `15 / 15` exported `QdVol3Core` theorems + `qd_vol3_master_certificate` (`KERNEL_ONLY`, `0 sorry`, `0 SAT_LRAT_CERT`, `0 native_decide`).

## Modules

- `QdVol3Core.BogoliubovSymplectic` (`IVV-QD3-01`): Exact hyperbolic Bogoliubov identity `(u^2 + v^2)^2 - (2uv)^2 = (u^2 - v^2)^2`, $2\times 2$ symplectic scattering composition conservation, exact Planck occupation derivation $B(E - dE) = D \cdot dE$ from unitarity + detailed balance, greybody flux positivity/suppression ($0 \le n_{\mathrm{obs}} \le n_{\mathrm{Planck}}$), and $T_H = 1/(2\pi) \approx 0.1592$ discrete unitarity checks.
- `QdVol3Core.SchwarzianPolyakov` (`IVV-QD3-02`): Exact cleared-denominator Schwarzian derivative polynomial for $p_{\mathrm{DF}}(u) = -\kappa^{-1}\ln(1 + e^{-\kappa u})$, strict positivity/ceiling $0 < \langle T_{uu}\rangle < \kappa^2/(48\pi)$, Good--Anderson--Wilczek mirror vanishing at peak acceleration $t = 0$, Walker--Davies monotonic velocity relaxation $0 < p'(u) \le 1$, Stefan--Boltzmann plateau enclosure ($0.006631 < \frac{1}{48\pi} < 0.006632$), and Bondi evaporation checks ($15.00 > 14.43 > 0.25$).
- `QdVol3Core.SonicHorizonCutoff` (`IVV-QD3-03` & `IVV-QD3-04`): Painlev\'e--Gullstrand acoustic metric signature reversal at $\mathcal{M}(x_H) = 1$, exact Bogoliubov supersonic group-velocity excess $v_g - v > c_s$ for all $k > 0$, formal contradiction bound proving every positive root of the quartic horizon dispersion $\xi^2 c_s^2 k^4 = 4\omega^2 + 8\omega c_s k$ is uniformly bounded above ($k < \infty$), and Gate 3 (`0.347 nK` @ `285.4 s^-1`) + Gate 4 (`kappa_s = 2500 s^-1`, `c_s = 2.5 mm/s`, `xi = 1.2 um`, `chi_UV = 1.20`, `T_reg = 1.946 < 3.039 nK`) checks.
- `QdVol3Audit`: Lake executable writing `generated/proof-manifest.json` (`KERNEL_ONLY`, `0 sorry`, `0 SAT_LRAT_CERT`, `0 native_decide`).

## Formal Scope (Strict Scope Boundary)

- **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** Discrete, cleared-denominator algebraic identities, hyperbolic Bogoliubov $2\times 2$ symplectic composition, exact detailed-balance Planck equation, greybody bounding, exact rational Schwarzian polynomial identity for $p_{\mathrm{DF}}$, GAW $t = 0$ flux cancellation, Walker--Davies monotonicity, Painlev\'e--Gullstrand metric sign flip, quartic Bogoliubov supersonic group-velocity excess, uniform upper bound on quartic horizon roots, and rational CODATA / IV\&V gate enclosures.
- **Outside Lean Scope (Verified Classically & Numerically):** Continuum Klein--Gordon inner-product distributions and complex-$u$ branch-cut contour continuations, 2D FFT Polyakov Green-kernel PDEs, continuous WKB turning-point connection matrices, off-diagonal BEC $G^{(2)}(x,x')$ spatial correlation arrays, and Dilaton Studio TypeScript IV\&V runtime gates (`4/4` GREEN).

> **OPSEC / IP Governance:** Public CC-BY-4.0 formal verification artifacts only; proprietary production applets and TMD-Hash permutation/NUMS scripts remain strictly excluded.

## Build & Verify

```bash
lake build && lake exe qd_vol3_audit
```
# QD-Special-Vol3-Lean-Verification
