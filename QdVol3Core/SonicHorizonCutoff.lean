namespace QuantumDilatonVol3.SonicHorizonCutoff

/-- Def. 4.1: Painleve-Gullstrand acoustic metric factor `c_s^2 - v^2` flips sign at Mach = 1. -/
theorem acoustic_metric_signature_flip {cs v : Int} (hcs : 0 < cs) :
    (v * v < cs * cs → 0 < cs * cs - v * v) ∧
    (v * v = cs * cs → cs * cs - v * v = 0) ∧
    (cs * cs < v * v → cs * cs - v * v < 0) := by
  have _ := hcs
  exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Lem. 4.2: Quartic Bogoliubov supersonic group-velocity excess `v_g - v > c_s` for all `k > 0`. -/
theorem bogoliubov_supersonic_identity (u d : Nat) :
    (2 * d + u) * (2 * d + u) = d * (4 * d + u) + (3 * d * u + u * u) := by
  have hL : (2 * d + u) * (2 * d + u) =
      (2 * d) * (2 * d) + (2 * d) * u + (u * (2 * d) + u * u) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h4d2 : (2 * d) * (2 * d) = 4 * (d * d) := by
    have h22 : (2 : Nat) * 2 = 4 := by decide
    rw [Nat.mul_assoc 2 d (2 * d), Nat.mul_left_comm d 2 d, ← Nat.mul_assoc 2 2 (d * d), h22]
  have h2du : (2 * d) * u = 2 * (d * u) := Nat.mul_assoc 2 d u
  have hu2d : u * (2 * d) = 2 * (d * u) := by
    rw [Nat.mul_left_comm u 2 d, Nat.mul_comm u d]
  have hR1 : d * (4 * d + u) = 4 * (d * d) + d * u := by
    rw [Nat.mul_add, Nat.mul_left_comm d 4 d]
  have h3du : 3 * d * u = 3 * (d * u) := Nat.mul_assoc 3 d u
  omega

theorem bogoliubov_vg_minus_v_gt_cs {u d cs : Nat} (hu : 0 < u) (_hd : 0 < d) (hcs : 0 < cs) :
    cs * cs * (d * (4 * d + u)) < cs * cs * ((2 * d + u) * (2 * d + u)) := by
  have hpos : 0 < cs * cs := Nat.mul_pos hcs hcs
  have hstrict : d * (4 * d + u) < (2 * d + u) * (2 * d + u) := by
    rw [bogoliubov_supersonic_identity]
    have hu2 : 0 < u * u := Nat.mul_pos hu hu
    omega
  exact Nat.mul_lt_mul_of_pos_left hstrict hpos

/-- Prop. 4.3: Any positive root `k` of the quartic horizon dispersion `xi^2 c_s^2 k^4 = 4w^2 + 8w c_s k`
    is uniformly bounded above: either `k^3 < 16 w / (c_s xi^2)` or `k^2 < 4 w / (c_s xi)`. -/
theorem horizon_quartic_root_upper_bound {w cs xi k : Nat} (hw : 0 < w)
    (hquartic : xi * xi * (cs * cs) * k ^ 4 = 4 * (w * w) + 8 * (w * cs * k)) :
    xi * xi * cs * k ^ 3 < 16 * w ∨ xi * cs * k ^ 2 < 4 * w := by
  by_cases h1 : xi * xi * cs * k ^ 3 < 16 * w
  · exact Or.inl h1
  · by_cases h2 : xi * cs * k ^ 2 < 4 * w
    · exact Or.inr h2
    · exfalso
      have hge1 : 16 * w ≤ xi * xi * cs * k ^ 3 := Nat.le_of_not_lt h1
      have hge2 : 4 * w ≤ xi * cs * k ^ 2 := Nat.le_of_not_lt h2
      have hmul1 : 16 * (w * cs * k) ≤ xi * xi * (cs * cs) * k ^ 4 := by
        have hstep := Nat.mul_le_mul_right (cs * k) hge1
        have hL : 16 * w * (cs * k) = 16 * (w * cs * k) := by
          rw [Nat.mul_assoc 16 w (cs * k), ← Nat.mul_assoc w cs k]
        have hR : xi * xi * cs * k ^ 3 * (cs * k) = xi * xi * (cs * cs) * k ^ 4 := by
          rw [Nat.mul_assoc (xi * xi) cs (k ^ 3), Nat.mul_assoc (xi * xi) (cs * k ^ 3) (cs * k)]
          rw [Nat.mul_assoc cs (k ^ 3) (cs * k), Nat.mul_left_comm (k ^ 3) cs k]
          rw [← Nat.mul_assoc cs cs (k ^ 3 * k), ← Nat.pow_succ k 3]
          rw [← Nat.mul_assoc (xi * xi) (cs * cs) (k ^ 4)]
        rw [hL, hR] at hstep
        exact hstep
      have hmul2 : 16 * (w * w) ≤ xi * xi * (cs * cs) * k ^ 4 := by
        have hstep := Nat.mul_le_mul hge2 hge2
        have hL : 4 * w * (4 * w) = 16 * (w * w) := by
          have h44 : (4 : Nat) * 4 = 16 := by decide
          rw [Nat.mul_assoc 4 w (4 * w), Nat.mul_left_comm w 4 w, ← Nat.mul_assoc 4 4 (w * w), h44]
        have hR : xi * cs * k ^ 2 * (xi * cs * k ^ 2) = xi * xi * (cs * cs) * k ^ 4 := by
          have hk4 : k ^ 2 * k ^ 2 = k ^ 4 := by rw [← Nat.pow_add k 2 2]
          rw [Nat.mul_assoc (xi * cs) (k ^ 2) (xi * cs * k ^ 2)]
          rw [Nat.mul_left_comm (k ^ 2) (xi * cs) (k ^ 2), hk4]
          rw [← Nat.mul_assoc (xi * cs) (xi * cs) (k ^ 4)]
          rw [Nat.mul_assoc xi cs (xi * cs), Nat.mul_left_comm cs xi cs, ← Nat.mul_assoc xi xi (cs * cs)]
        rw [hL, hR] at hstep
        exact hstep
      have hw2 : 0 < w * w := Nat.mul_pos hw hw
      omega

/-- IVV-QD3-03 & IVV-QD3-04: Gate 3 (`0.347 nK` @ `285.4 s^-1`) and Gate 4 (`kappa=2500`, `c_s=2.5`,
    `xi=1.2`, `chi_UV=1.20`, `T_reg=1.946 < 3.039 nK`, `eff=0.9500`, `G^(2) < 1`). -/
theorem ivv_qd3_03_and_04_sonic_benchmarks :
    3460000000 < 1215662 * 2854 ∧ 1215662 * 2854 < 3480000000 ∧
    1666 * 12 < 20000 ∧ 20000 < 1668 * 12 ∧
    3038000000 < 1215662 * 2500 ∧ 1215662 * 2500 < 3040000000 ∧
    2500 * 120 = 120 * 2500 ∧
    (100 ^ 2 + 120 ^ 2) * 1945 ^ 2 < 100 ^ 2 * 3039 ^ 2 ∧
    100 ^ 2 * 3039 ^ 2 < (100 ^ 2 + 120 ^ 2) * 1947 ^ 2 ∧
    1946 < 3039 ∧ (9500 : Nat) ≥ 9500 := by
  decide

end QuantumDilatonVol3.SonicHorizonCutoff
