import YangMills.Foundations.TorusMetric
import YangMills.Lattice.Coordinates.OddRadixDigits
import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
open Set

namespace YangMills.Construction.PeriodicLattice.RefinedBlockCoordinatesProof
variable {L m : ℕ}
theorem coe_toSublattice {j i : ℤ} (y : Site L m j) (h : (y : FourTorus L m) ∈ sublattice L m i) :
    ((y.toSublattice i : Site L m i) : FourTorus L m) = y :=
  Classical.epsilon_spec (p := fun x : Site L m i => (x : FourTorus L m) = y) ⟨⟨y, h⟩, rfl⟩
end YangMills.Construction.PeriodicLattice.RefinedBlockCoordinatesProof

namespace YangMills.Construction.PeriodicLattice
variable {L m : ℕ} {j : ℤ}
private theorem halfPeriod_cast (hj : -(m : ℤ) ≤ j) : ((halfPeriod L m j : ℕ) : ℝ) = (L : ℝ) ^ ((m : ℤ) + j) := by
  have h : ((((m : ℤ) + j).toNat : ℕ) : ℤ) = (m : ℤ) + j := Int.toNat_of_nonneg (by omega)
  unfold halfPeriod; push_cast; rw [← zpow_natCast, h]
private theorem torusSide_eq (hL : 0 < L) (hj : -(m : ℤ) ≤ j) :
    torusSide L m = ((2 * halfPeriod L m j : ℕ) : ℝ) * meshSize L j := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, halfPeriod_cast hj] using
    (AxialReversal.torusSide_eq_mul_meshSize (m := m) hL j)
private theorem gridCoe_eq_iff (hL : 0 < L) (hj : -(m : ℤ) ≤ j) (t t' : ℤ) :
    (((t : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m)) = (((t' : ℝ) * meshSize L j : ℝ) : _) ↔
      t ≡ t' [ZMOD ((2 * halfPeriod L m j : ℕ) : ℤ)] := TorusMetric.gridCast_eq_iff_modEq (meshSize_pos hL j).ne' (by simpa using torusSide_eq hL hj) t t'
private theorem coe_offsetSite (y : Site L m j) (n : Fin 4 → ℤ) :
    ((offsetSite y n : Site L m j) : FourTorus L m) = (y : FourTorus L m) + gridPoint L m j n :=
  funext (offsetSite_coordinate y n)
private theorem offsetSite_eq_iff (hL : 0 < L) (hj : -(m : ℤ) ≤ j) (y : Site L m j) (n n' : Fin 4 → ℤ) :
    offsetSite y n = offsetSite y n' ↔ ∀ μ, n μ ≡ n' μ [ZMOD ((2 * halfPeriod L m j : ℕ) : ℤ)] := by
  rw [← Subtype.coe_inj, coe_offsetSite, coe_offsetSite, add_right_inj, funext_iff]
  exact forall_congr' fun μ => gridCoe_eq_iff hL hj _ _
private theorem exists_offsetSite_eq (y x : Site L m j) : ∃ n : Fin 4 → ℤ, x = offsetSite y n := by
  obtain ⟨n, hn⟩ := (x - y).2; refine ⟨n, Subtype.ext ?_⟩
  rw [coe_offsetSite, ← sub_eq_iff_eq_add']; exact funext hn
private alias coe_toSublattice := _root_.YangMills.Construction.PeriodicLattice.RefinedBlockCoordinatesProof.coe_toSublattice
theorem zsmul_pointOnAxis (a : ℤ) (μ : Fin 4) (t : ℝ) : a • pointOnAxis L m μ t = pointOnAxis L m μ ((a : ℝ) * t) := by
  rw [pointOnAxis, pointOnAxis, ← Pi.single_smul', ← AddCircle.coe_zsmul, zsmul_eq_mul]
theorem coe_refinedOffsetSite (hL : 0 < L) (n : ℕ) (y : Site L m j) (p : Fin 4 → ℤ) :
    ((refinedOffsetSite n y p : Site L m (j + n)) : FourTorus L m) = (y : FourTorus L m) + gridPoint L m (j + n) p := by
  rw [refinedOffsetSite, coe_offsetSite, coe_toSublattice _ (sublattice_mono hL m (j' := j + n) (by omega) y.2)]
private theorem odd_natCast_pow (hodd : Odd L) (n : ℕ) : Odd ((L : ℤ) ^ n) := (hodd.natCast).pow
private theorem mem_refinedBlock_iff (hL : 0 < L) (n : ℕ) (y : Site L m j) (z : FourTorus L m) :
    z ∈ refinedBlock n y ↔ ∃ p ∈ blockOffsets L n, z = (y : FourTorus L m) + gridPoint L m (j + n) p := by
  constructor
  · rintro ⟨⟨p, hp, h⟩, -⟩; exact ⟨p, hp, sub_eq_iff_eq_add'.mp h⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp, add_sub_cancel_left _ _⟩, (coe_refinedOffsetSite hL n y p) ▸ (refinedOffsetSite n y p).2⟩
private theorem gridPoint_modEq (hL : 0 < L) (hj : -(m : ℤ) ≤ j) (n : ℕ) {p q : Fin 4 → ℤ}
    (h : gridPoint L m (j + n) p = gridPoint L m (j + n) q) (μ : Fin 4) : p μ ≡ q μ [ZMOD (L : ℤ) ^ n] := by
  refine Int.ModEq.of_dvd ?_ ((gridCoe_eq_iff hL (by omega : -(m : ℤ) ≤ j + n) (p μ) (q μ)).1 (congrFun h μ))
  unfold halfPeriod; push_cast; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
private theorem blockOffsets_unique {n : ℕ} {r s : Fin 4 → ℤ} (hr : r ∈ blockOffsets L n) (hs : s ∈ blockOffsets L n)
    (h : ∀ μ, r μ ≡ s μ [ZMOD (L : ℤ) ^ n]) : s = r := funext fun μ => by
  refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (h μ).dvd ?_)
  apply lt_of_le_of_lt (abs_sub (s μ) (r μ)); have := hs μ
  have := hr μ; omega
private theorem ncard_blockOffsets (hodd : Odd L) (n : ℕ) : (blockOffsets L n).ncard = L ^ (4 * n) := by
  obtain ⟨h, hh⟩ := hodd.pow (n := n); have hh' : (L : ℤ) ^ n = 2 * (h : ℤ) + 1 := by exact_mod_cast hh
  have hset : blockOffsets L n = ((Fintype.piFinset fun _ : Fin 4 =>
      Finset.Icc (-(h : ℤ)) h : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
    ext p; simp only [blockOffsets, Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, hh']
    refine forall_congr' fun μ => ?_; rw [← abs_le]; omega
  rw [hset, Set.ncard_coe_finset, TorusMetric.card_symmetricIntegerBox, ← hh, ← pow_mul, mul_comm n]
private theorem refinedBlockCoordinates_holds (hodd : Odd L) (hL : 0 < L) (hj : -(m : ℤ) ≤ j)
    (n : ℕ) : RefinedBlockCoordinates L m j n := fun y => by
  have himg : refinedBlock n y = (fun p => (y : FourTorus L m) + gridPoint L m (j + n) p) '' blockOffsets L n := by
    ext z; simp only [mem_refinedBlock_iff hL, mem_image, eq_comm]
  have hinj : InjOn (fun p => (y : FourTorus L m) + gridPoint L m (j + n) p) (blockOffsets L n) :=
    fun ⦃p⦄ hp ⦃q⦄ hq h => (blockOffsets_unique hp hq (gridPoint_modEq hL hj n (add_left_cancel h))).symm
  rw [himg]
  refine ⟨image_congr fun p _ => (coe_refinedOffsetSite hL n y p).symm, ?_,
    hinj.ncard_image.trans (ncard_blockOffsets hodd n)⟩
  exact @fun p hp q hq e => hinj hp hq (by dsimp only; rw [← coe_refinedOffsetSite hL, ← coe_refinedOffsetSite hL, e])
private theorem gridPoint_add (hL : 0 < L) (J : ℤ) (b : ℕ) (q r : Fin 4 → ℤ) :
    gridPoint L m J q + gridPoint L m (J + b) r =
      gridPoint L m (J + b) (fun μ => (L : ℤ) ^ b * q μ + r μ) := funext fun μ => by
  simp only [gridPoint, Pi.add_apply, ← AddCircle.coe_add]
  apply congrArg (fun x : ℝ => (x : AddCircle (torusSide L m)))
  rw [RefinedBlockCoordinatesProof.meshSize_eq_pow_mul hL J b]; push_cast; ring
private theorem refinedBlock_add (hodd : Odd L) (hL : 0 < L) {J : ℤ} (hJ : -(m : ℤ) ≤ J) (a b : ℕ) (y : Site L m J) :
    refinedBlock (a + b) y = ⋃ x ∈ (sitesIn (refinedBlock a y) : Set (Site L m (J + (a : ℤ)))), refinedBlock b x := by
  have idx : J + ((a + b : ℕ) : ℤ) = J + a + b := by rw [Nat.cast_add, add_assoc]
  have hB0 : (0 : ℤ) < (L : ℤ) ^ b := pow_pos (by exact_mod_cast hL) b
  have memAB (z : FourTorus L m) : z ∈ refinedBlock (a + b) y ↔
      ∃ p ∈ blockOffsets L (a + b), z = (y : FourTorus L m) + gridPoint L m (J + a + b) p := by
    rw [mem_refinedBlock_iff hL, idx]
  have hcomb {q r : Fin 4 → ℤ} : q ∈ blockOffsets L a → r ∈ blockOffsets L b →
      (fun μ => (L : ℤ) ^ b * q μ + r μ) ∈ blockOffsets L (a + b) := fun hq hr μ => by
    show 2 * |(L : ℤ) ^ b * q μ + r μ| ≤ (L : ℤ) ^ (a + b) - 1
    simpa only [pow_add] using! OddRadixDigits.combine hB0 (hq μ) (hr μ)
  ext z; simp only [mem_iUnion, exists_prop]
  refine ⟨fun hz => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (memAB _).1 hz
    have hsplit (μ) : ∃ q r : ℤ, p μ = (L : ℤ) ^ b * q + r ∧ 2 * |q| ≤ (L : ℤ) ^ a - 1 ∧ 2 * |r| ≤ (L : ℤ) ^ b - 1 :=
      OddRadixDigits.split (odd_natCast_pow hodd a) (odd_natCast_pow hodd b) hB0
        (by have h1 : 2 * |p μ| ≤ (L : ℤ) ^ (a + b) - 1 := hp μ
            rwa [pow_add] at h1)
    choose q r hqr hq hr using hsplit
    have hpq : p = fun μ => (L : ℤ) ^ b * q μ + r μ := funext hqr
    refine ⟨refinedOffsetSite a y q, ?_, ?_⟩
    · show ((refinedOffsetSite a y q : Site L m (J + a)) : FourTorus L m) ∈ refinedBlock a y
      rw [mem_refinedBlock_iff hL]; exact ⟨q, hq, coe_refinedOffsetSite hL a y q⟩
    · rw [mem_refinedBlock_iff hL]
      exact ⟨r, hr, by rw [coe_refinedOffsetSite hL, add_assoc (y : FourTorus L m), gridPoint_add hL, hpq]⟩
  · rintro ⟨x, hx, hz⟩; obtain ⟨q, hq, hxq⟩ := (mem_refinedBlock_iff hL a y _).1 hx
    obtain ⟨r, hr, rfl⟩ := (mem_refinedBlock_iff hL b x _).1 hz; refine (memAB _).2 ⟨_, hcomb hq hr, ?_⟩
    rw [hxq, add_assoc (y : FourTorus L m), gridPoint_add hL]
alias refinedBlockCoordinates_of_pos := refinedBlockCoordinates_holds
alias refinedBlock_sum_decomposition := refinedBlock_add

theorem existsUnique_refinedBlock_center (hodd : Odd L) (hL : 0 < L) (hj : -(m : ℤ) ≤ j)
    (n : ℕ) (x : FourTorus L m) (hx : x ∈ sublattice L m (j + n)) : ∃! y : Site L m j, x ∈ refinedBlock n y := by
  obtain ⟨N, hN⟩ := hx
  have e : x = gridPoint L m (j + n) N := funext hN
  choose q r hq hr using fun μ => OddRadixDigits.divide (D := L ^ n) hodd.pow (N μ)
  push_cast at hq hr
  let y : Site L m j := ⟨gridPoint L m j q, q, fun _ => rfl⟩
  have hy : x = (y : FourTorus L m) + gridPoint L m (j + n) r := by
    exact e.trans ((congrArg (gridPoint L m (j + n)) (funext hq)).trans (gridPoint_add hL j n q r).symm)
  refine ⟨y, (mem_refinedBlock_iff hL n y x).2 ⟨r, hr, hy⟩, fun z hz => ?_⟩
  obtain ⟨s, hs, he⟩ := (mem_refinedBlock_iff hL n z x).1 hz; obtain ⟨p, hp⟩ := z.2
  have hz' : (z : FourTorus L m) = gridPoint L m j p := funext hp
  have hh := hy.symm.trans he; have E := hh; change gridPoint L m j q + _ = _ at E
  rw [hz', gridPoint_add hL, gridPoint_add hL] at E
  have eq : s = r := blockOffsets_unique (L := L) (n := n) hr hs fun μ => by
    simpa only [Int.modulus_mul_add_modEq_iff, Int.modEq_modulus_mul_add_iff] using gridPoint_modEq hL hj n E μ
  rw [eq] at hh; exact Subtype.ext (add_right_cancel hh).symm
theorem coordinateDescription_holds : CoordinateDescription := by
  intro L m hodd hL13 _; have hL : 0 < L := by omega
  refine ⟨fun j hj => ⟨exists_offsetSite_eq, offsetSite_eq_iff hL hj⟩,
    fun j n hj => refinedBlockCoordinates_holds hodd hL hj n⟩
end YangMills.Construction.PeriodicLattice
