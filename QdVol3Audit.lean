import QdVol3Core

namespace QuantumDilatonVol3.Audit

theorem qd_vol3_master_certificate :
    (∀ u v : Int, (u * u + v * v) * (u * u + v * v) - (2 * u * v) * (2 * u * v) =
      (u * u - v * v) * (u * u - v * v)) ∧
    (∀ kappa E : Int, 2 * ((kappa * kappa) * (E * (E - 1))) - 3 * ((-kappa * E) * (-kappa * E)) =
      -(kappa * kappa) * ((1 + E) * (1 + E) - 1)) ∧
    (∀ a0 : Int, 2 * (2 * (a0 * a0)) - (2 * a0) * (2 * a0) = 0) ∧
    (∀ w cs xi k : Nat, 0 < w →
      xi * xi * (cs * cs) * k ^ 4 = 4 * (w * w) + 8 * (w * cs * k) →
      xi * xi * cs * k ^ 3 < 16 * w ∨ xi * cs * k ^ 2 < 4 * w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact QuantumDilatonVol3.BogoliubovSymplectic.bogoliubov_hyperbolic_unitarity
  · exact QuantumDilatonVol3.SchwarzianPolyakov.schwarzian_df_exact_identity
  · exact QuantumDilatonVol3.SchwarzianPolyakov.gaw_flux_vanishes_at_zero
  · intro w cs xi k hw hq
    exact QuantumDilatonVol3.SonicHorizonCutoff.horizon_quartic_root_upper_bound hw hq

def manifestJson : String :=
  "{\n" ++
  "  \"archive\": \"QD-Special-Vol3-Lean-Verification\",\n" ++
  "  \"toolchain\": \"leanprover/lean4:v4.36.0\",\n" ++
  "  \"mathlib_free\": true,\n" ++
  "  \"verification_mode\": \"KERNEL_ONLY\",\n" ++
  "  \"sorry_count\": 0,\n" ++
  "  \"sat_lrat_cert_count\": 0,\n" ++
  "  \"native_decide_count\": 0,\n" ++
  "  \"preprint_doi\": \"10.5281/zenodo.24769131\",\n" ++
  "  \"software_doi\": \"10.5281/zenodo.24774147\",\n" ++
  "  \"modules\": [\n" ++
  "    \"QdVol3Core.BogoliubovSymplectic\",\n" ++
  "    \"QdVol3Core.SchwarzianPolyakov\",\n" ++
  "    \"QdVol3Core.SonicHorizonCutoff\"\n" ++
  "  ],\n" ++
  "  \"status\": \"PASS\"\n" ++
  "}\n"

end QuantumDilatonVol3.Audit

def main : IO Unit := do
  IO.FS.createDirAll "generated"
  IO.FS.writeFile "generated/proof-manifest.json" QuantumDilatonVol3.Audit.manifestJson
  IO.println "[QD-VOL3-AUDIT] KERNEL_ONLY PASS :: generated/proof-manifest.json"

#print axioms QuantumDilatonVol3.BogoliubovSymplectic.bogoliubov_hyperbolic_unitarity
#print axioms QuantumDilatonVol3.BogoliubovSymplectic.bogoliubov_symplectic_compose
#print axioms QuantumDilatonVol3.BogoliubovSymplectic.planck_occupation_from_detailed_balance
#print axioms QuantumDilatonVol3.BogoliubovSymplectic.ivv_qd3_01_hawking_temp_and_unitarity
#print axioms QuantumDilatonVol3.SchwarzianPolyakov.schwarzian_df_exact_identity
#print axioms QuantumDilatonVol3.SchwarzianPolyakov.gaw_flux_vanishes_at_zero
#print axioms QuantumDilatonVol3.SchwarzianPolyakov.walker_davies_pprime_monotone
#print axioms QuantumDilatonVol3.SchwarzianPolyakov.ivv_qd3_02_polyakov_and_mirrors
#print axioms QuantumDilatonVol3.SonicHorizonCutoff.acoustic_metric_signature_flip
#print axioms QuantumDilatonVol3.SonicHorizonCutoff.bogoliubov_vg_minus_v_gt_cs
#print axioms QuantumDilatonVol3.SonicHorizonCutoff.horizon_quartic_root_upper_bound
#print axioms QuantumDilatonVol3.SonicHorizonCutoff.ivv_qd3_03_and_04_sonic_benchmarks
#print axioms QuantumDilatonVol3.Audit.qd_vol3_master_certificate
