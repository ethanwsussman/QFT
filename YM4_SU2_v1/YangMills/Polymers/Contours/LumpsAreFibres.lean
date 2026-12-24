import YangMills.Polymers.Bounds.LeastActionOfAFrameOnItsTorus
import YangMills.Polymers.Contours.DistancesAndClasses
noncomputable section
namespace YangMills.Construction.TopLevelSites
open BlockAverages TorusLumps TorusFields FrameTorusAction LumpContours
variable {F : BlockFrame} {j N : ℕ} [NeZero N]
theorem mem_plaquetteCorners_iff_toTorusSite (hp : ∀ i, F.period j i = N) (x : F.Site j) (μ ν : Fin 4) (c : F.Site j) :
    c ∈ plaquetteCorners (x, μ, ν) ↔ toTorusSite N c ∈ TorusFields.plaquetteVertices (toTorusSite N x) μ ν := by
  have convert (q : F.Site j) : c = q ↔ toTorusSite N c = toTorusSite N q :=
    ⟨congrArg _, fun h => Function.LeftInverse.injective (siteOfTorusSite_toTorusSite hp) h⟩
  simp only [plaquetteCorners, Finset.mem_insert, Finset.mem_singleton, TorusFields.plaquetteVertices,
    List.mem_cons, List.not_mem_nil, or_false]
  rw [convert, convert, convert, convert]; simp only [toTorusSite_add hp, toTorusSite_unitStep hp]

/-- A hot lump at a level is determined by a plaquette in the corresponding torus cut.
This works on both a proper cut and the full torus. -/
theorem mem_hotLumps_readAtLevel_iff (hp : ∀ i, F.period j i = N) {X : Finset (F.Site j)} {S : Finset (TorusSite N)}
    (hX : ∀ x, x ∈ X ↔ toTorusSite N x ∈ S) {L : ℕ} (grid : LumpGrid L) (s : ℝ) (W : TorusField N) (l : Finset
    (F.Site j)) : l ∈ hotLumps grid s X (readAtLevel F j W) ↔ ∃ p ∈ plaquettesIn S, s ≤ curvature W p.1 p.2.1 p.2.2 ∧
    ∃ c ∈ plaquetteVertices p.1 p.2.1 p.2.2, l = lumpOf grid (siteOfTorusSite (F := F) j c) := by
  classical
  simp only [hotLumps, cutPlaquettes, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true, Finset.mem_image, plaquettesIn, true_and]
  constructor
  · rintro ⟨⟨x, μ, ν⟩, ⟨⟨_, hμ, hcorners⟩, hs⟩, c, hc, rfl⟩
    refine ⟨(toTorusSite N x, μ, ν), ⟨hμ, ?_⟩, hs.trans_eq (plaquetteDefect_readAtLevel_eq hp W x μ ν),
      toTorusSite N c, (mem_plaquetteCorners_iff_toTorusSite hp x μ ν c).mp hc, ?_⟩
    · intro z hz; rw [← toTorusSite_siteOfTorusSite hp z, ← hX]
      apply hcorners; rwa [mem_plaquetteCorners_iff_toTorusSite hp, toTorusSite_siteOfTorusSite hp]
    · rw [siteOfTorusSite_toTorusSite hp]
  · rintro ⟨⟨x, μ, ν⟩, ⟨hμ, hc⟩, hs, c, hz, rfl⟩
    let f := siteOfTorusSite (F := F) (m := N) j
    refine ⟨(f x, μ, ν), ⟨⟨?_, hμ, @fun z hz => ?_⟩, ?_⟩, f c, ?_, rfl⟩
    · rw [hX, toTorusSite_siteOfTorusSite hp]; exact hc x (by simp [plaquetteVertices])
    · rw [hX]; apply hc
      simpa only [f, mem_plaquetteCorners_iff_toTorusSite hp, toTorusSite_siteOfTorusSite hp] using hz
    · rwa [plaquetteDefect_readAtLevel_eq hp, toTorusSite_siteOfTorusSite hp]
    · rwa [mem_plaquetteCorners_iff_toTorusSite hp, toTorusSite_siteOfTorusSite hp, toTorusSite_siteOfTorusSite hp]
end YangMills.Construction.TopLevelSites

namespace YangMills.Construction.TorusLumps
open BlockAverages LumpContours TorusFields
section Corners
variable {n : ℕ}
def stripStart {L : ℕ} (g : LumpGrid L) (c : ℤ) : ℤ := c - offsetFromCentre L c + g.lower (offsetFromCentre L c)
def lumpCorner (ℓ : StepParameters) (z : TorusSite n) : TorusSite n :=
  fun i => ((stripStart ℓ.grid ((z i).cast : ℤ) : ℤ) : ZMod n)
open Classical in
def torusLumpOf (ℓ : StepParameters) [NeZero n] (z : TorusSite n) : Finset (TorusSite n) :=
  Finset.univ.filter fun x => lumpCorner ℓ x = lumpCorner ℓ z
end Corners
variable {L : ℕ}
theorem offsetFromCentre_spec (hL : 0 < L) (hodd : Odd L) (c : ℤ) :
    (L : ℤ) ∣ c - offsetFromCentre L c ∧ |offsetFromCentre L c| ≤ ((L : ℤ) - 1) / 2 := by
  have hpos : (0 : ℤ) < L := by exact_mod_cast hL
  unfold offsetFromCentre; refine ⟨⟨(c + ((L : ℤ) - 1) / 2) / (L : ℤ), ?_⟩, ?_⟩
  · linarith [Int.emod_add_mul_ediv (c + ((L : ℤ) - 1) / 2) (L : ℤ)]
  · have h1 := Int.emod_nonneg (c + ((L : ℤ) - 1) / 2) hpos.ne'
    have h2 := Int.emod_lt_of_pos (c + ((L : ℤ) - 1) / 2) hpos; obtain ⟨k, hk⟩ := hodd
    rw [abs_le]; omega
theorem offsetFromCentre_add_of_dvd (hL : 0 < L) (hodd : Odd L) (b o : ℤ) (hb : (L : ℤ) ∣ b)
    (ho : |o| ≤ ((L : ℤ) - 1) / 2) : offsetFromCentre L (b + o) = o := by
  obtain ⟨q, rfl⟩ := hb; rw [abs_le] at ho
  have hrem : 0 ≤ o + ((L : ℤ) - 1) / 2 ∧ o + ((L : ℤ) - 1) / 2 < (L : ℤ) := by omega
  unfold offsetFromCentre
  rw [add_assoc, add_comm ((L : ℤ) * q), Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hrem.1 hrem.2, add_sub_cancel_right]
theorem offsetFromCentre_periodic (c b : ℤ) (hb : (L : ℤ) ∣ b) : offsetFromCentre L (c + b) = offsetFromCentre L c := by
  obtain ⟨k, rfl⟩ := hb
  unfold offsetFromCentre; rw [add_right_comm, Int.add_mul_emod_self_left]
theorem stripStart_add_dvd (g : LumpGrid L) (c b : ℤ) (hb : (L : ℤ) ∣ b) :
    stripStart g (c + b) = stripStart g c + b := by
  unfold stripStart; rw [offsetFromCentre_periodic _ _ hb]; ring
theorem stripStart_eq_of_mem (hL : 0 < L) (hodd : Odd L) (g : LumpGrid L) (c h : ℤ)
    (h1 : c - offsetFromCentre L c + g.lower (offsetFromCentre L c) ≤ h)
    (h2 : h ≤ c - offsetFromCentre L c + g.upper (offsetFromCentre L c)) : stripStart g h = stripStart g c := by
  obtain ⟨hb, ho⟩ := offsetFromCentre_spec hL hodd c
  obtain ⟨b1, b2, b3, b4⟩ := g.mem_interval _ ho
  have ho' : |h - (c - offsetFromCentre L c)| ≤ ((L : ℤ) - 1) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hoff : offsetFromCentre L h = h - (c - offsetFromCentre L c) := by
    have := offsetFromCentre_add_of_dvd hL hodd (c - offsetFromCentre L c) (h - (c - offsetFromCentre L c)) hb ho'
    rwa [show c - offsetFromCentre L c + (h - (c - offsetFromCentre L c)) = h by ring] at this
  have hs := (g.interval_eq (offsetFromCentre L c) (h - (c - offsetFromCentre L c)) ho (by linarith) (by linarith)).1
  unfold stripStart; rw [hoff, hs]; ring
theorem mem_of_stripStart_eq (hL : 0 < L) (hodd : Odd L) (g : LumpGrid L) (c h : ℤ)
    (hs : stripStart g h = stripStart g c) : c - offsetFromCentre L c + g.lower (offsetFromCentre L c) ≤ h ∧
      h ≤ c - offsetFromCentre L c + g.upper (offsetFromCentre L c) := by
  have start (z : ℤ) : offsetFromCentre L (stripStart g z) = g.lower (offsetFromCentre L z) := by
    obtain ⟨hb, ho⟩ := offsetFromCentre_spec hL hodd z; obtain ⟨b1, b2, b3, b4⟩ := g.mem_interval _ ho
    exact offsetFromCentre_add_of_dvd hL hodd _ _ hb (abs_le.mpr ⟨b1, b2.trans (b3.trans b4)⟩)
  have he := congrArg (offsetFromCentre L) hs; rw [start, start] at he
  have ho := (offsetFromCentre_spec hL hodd c).2
  have ho' := (offsetFromCentre_spec hL hodd h).2
  obtain ⟨_, b2, b3, _⟩ := g.mem_interval _ ho
  obtain ⟨_, b2', b3', _⟩ := g.mem_interval _ ho'; unfold stripStart at hs
  set f := g.lower (offsetFromCentre L c) with hfdef
  have s1 := g.interval_eq (offsetFromCentre L c) f ho le_rfl (by linarith)
  have s2 := g.interval_eq (offsetFromCentre L h) f ho' (by linarith) (by linarith)
  constructor <;> linarith
theorem stripStart_cast_intCast (ℓ : StepParameters) (hfit : ℓ.Admissible) {n : ℕ} [NeZero n] (hLn : ℓ.side ∣ n)
    (c : ℤ) : ((stripStart ℓ.grid (((c : ZMod n)).cast : ℤ) : ℤ) : ZMod n) = (stripStart ℓ.grid c : ZMod n) := by
  have h1 : (((c : ZMod n)).cast : ℤ) = c + (-(c / n) * n) := by
    rw [ZMod.coe_intCast]; linarith [Int.emod_add_mul_ediv c n]
  have hd : (ℓ.side : ℤ) ∣ -(c / n) * n := Dvd.dvd.mul_left (by exact_mod_cast hLn) _
  rw [h1, stripStart_add_dvd _ _ _ hd]; simp
section Projection
variable {ℓ : StepParameters} {n : ℕ}
theorem period_stepBlockFrame (hLn : ℓ.side ∣ n) (i : Fin 4) : (stepBlockFrame ℓ.side (n / ℓ.side)).period 0 i = n := by
  simp only [stepBlockFrame, BlockFrame.period, BlockFrame.top]; simp [Nat.div_mul_cancel hLn]
theorem neZero_div_side [NeZero n] (hLn : ℓ.side ∣ n) : NeZero (n / ℓ.side) :=
  ⟨left_ne_zero_of_mul ((Nat.div_mul_cancel hLn).trans_ne (NeZero.ne n))⟩
theorem lumpCorner_siteOfInt [NeZero n] (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (h : Fin 4 → ℤ) :
    lumpCorner ℓ (siteOfInt h : TorusSite n) = fun i => (stripStart ℓ.grid (h i) : ZMod n) := funext fun i =>
  stripStart_cast_intCast ℓ hfit hLn (h i)
private theorem lift_in_strip [NeZero n] (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n)
    (x : ZMod n) (c : ℤ) (h : (stripStart ℓ.grid (x.cast : ℤ) : ZMod n) = (stripStart ℓ.grid c : ZMod n)) :
    ∃ t : ℤ, (t : ZMod n) = x ∧ c - offsetFromCentre ℓ.side c + ℓ.grid.lower (offsetFromCentre ℓ.side c) ≤ t ∧
      t ≤ c - offsetFromCentre ℓ.side c + ℓ.grid.upper (offsetFromCentre ℓ.side c) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h; obtain ⟨k, hk⟩ := h
  have hd : (ℓ.side : ℤ) ∣ (n : ℤ) * k := Dvd.dvd.mul_right (by exact_mod_cast hLn) _
  refine ⟨(x.cast : ℤ) + (n : ℤ) * k, by simp, mem_of_stripStart_eq hfit.L_odd.pos hfit.L_odd _ c _ ?_⟩
  rw [stripStart_add_dvd _ _ _ hd]; linarith
theorem image_lumpOf_of_siteOfCoords {F : BlockFrame} {j N : ℕ} [NeZero N] (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ N)
    (hcoords : ∀ h : Fin 4 → ℤ, toTorusSite N (siteOfCoords j h : F.Site j) = siteOfInt h) (x : F.Site j) :
    open Classical in (lumpOf ℓ.grid x).image (toTorusSite N) = torusLumpOf ℓ (toTorusSite N x) := by
  classical
  have hkey := lumpCorner_siteOfInt hfit hLn
  have hx : toTorusSite N x = siteOfInt (siteCoords x) := rfl
  ext z; simp only [Finset.mem_image, torusLumpOf, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨y, hy, rfl⟩; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    rw [hcoords, hx, hkey, hkey]; funext i
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hh i)
    rw [stripStart_eq_of_mem hfit.L_odd.pos hfit.L_odd ℓ.grid (siteCoords x i) (h i) hi.1 hi.2]
  · rw [hx, hkey] at hz
    choose t ht using fun i => lift_in_strip hfit hLn (z i) (siteCoords x i) (congrFun hz i)
    refine ⟨siteOfCoords j t, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨t, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (ht i).2, rfl⟩
    · rw [hcoords]; exact funext fun i => (ht i).1
theorem mem_image_hotLumps_iff [NeZero n] {F : BlockFrame} {j : ℕ}
    (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hp : ∀ i, F.period j i = n)
    {X : Finset (F.Site j)} (S : Finset (TorusSite n)) (hX : ∀ x, x ∈ X ↔ toTorusSite n x ∈ S)
    (W : TorusField n) (l : Finset (TorusSite n)) :
    open Classical in
    l ∈ (hotLumps ℓ.grid ℓ.threshold X (readAtLevel F j W)).image (fun l => l.image (toTorusSite n)) ↔
      ∃ x μ ν, μ < ν ∧ ℓ.threshold ≤ TorusFields.curvature W x μ ν ∧
        (∀ z ∈ plaquetteVertices x μ ν, z ∈ S) ∧ ∃ z ∈ plaquetteVertices x μ ν, l = torusLumpOf ℓ z := by
  classical
  have heq (z : TorusSite n) :
      (lumpOf ℓ.grid (FrameTorusAction.siteOfTorusSite (F := F) j z)).image (toTorusSite n) = torusLumpOf ℓ z := by
    rw [image_lumpOf_of_siteOfCoords hfit hLn (FrameTorusAction.toTorusSite_siteOfCoords hp),
      FrameTorusAction.toTorusSite_siteOfTorusSite hp]
  rw [Finset.mem_image]
  simp only [TopLevelSites.mem_hotLumps_readAtLevel_iff hp hX, plaquettesIn, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l₀, ⟨⟨x, μ, ν⟩, ⟨hμ, hc⟩, hs, z, hz, rfl⟩, rfl⟩; exact ⟨x, μ, ν, hμ, hs, hc, z, hz, heq z⟩
  · rintro ⟨x, μ, ν, hμ, hs, hc, z, hz, rfl⟩; exact ⟨_, ⟨(x, μ, ν), ⟨hμ, hc⟩, hs, z, hz, rfl⟩, heq z⟩
end Projection
theorem mem_torusHotLumps_iff (ℓ : StepParameters) (hfit : ℓ.Admissible) {n : ℕ} [NeZero n]
    (hLn : ℓ.side ∣ n) (W : TorusField n) (l : Finset (TorusSite n)) : l ∈ torusHotLumps ℓ W ↔ ∃ x μ ν,
    μ < ν ∧ ℓ.threshold ≤ TorusFields.curvature W x μ ν ∧ ∃ z ∈ plaquetteVertices x μ ν, l = torusLumpOf ℓ z := by
  have := neZero_div_side hLn
  let F := stepBlockFrame ℓ.side (n / ℓ.side)
  have hX (x : F.Site 0) : x ∈ levelSites F 0 ↔ toTorusSite n x ∈ (Finset.univ : Finset (TorusSite n)) :=
    iff_of_true (mem_levelSites_of_period x) (Finset.mem_univ _)
  simpa only [torusHotLumps, Finset.mem_univ, implies_true, true_and] using!
    mem_image_hotLumps_iff hfit hLn (period_stepBlockFrame hLn) Finset.univ hX W l
section Diameter
variable {ℓ : StepParameters} {n : ℕ} [NeZero n]
theorem mem_torusLumpOf_self (z : TorusSite n) : z ∈ torusLumpOf ℓ z := by
  classical
  simp [torusLumpOf]
theorem eq_siteOfInt_cast (z : TorusSite n) : z = siteOfInt fun i => ((z i).cast : ℤ) := funext fun i => by
  simp [siteOfInt]
theorem lumpCorner_add_side_mul (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (x : TorusSite n) (v : Fin 4 → ℤ) :
    lumpCorner ℓ (x + siteOfInt fun i => (ℓ.side : ℤ) * v i) =
      lumpCorner ℓ x + siteOfInt fun i => (ℓ.side : ℤ) * v i := by
  conv_lhs => rw [eq_siteOfInt_cast x, ← siteOfInt_add, lumpCorner_siteOfInt hfit hLn]
  conv_rhs => rw [eq_siteOfInt_cast x, lumpCorner_siteOfInt hfit hLn]
  funext i; simp only [Pi.add_apply, siteOfInt]
  rw [stripStart_add_dvd ℓ.grid _ _ (Dvd.intro _ rfl)]; simp
private theorem lump_radius_le_pred (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (z : TorusSite n) :
    ∃ m : TorusSite n, ∀ x ∈ torusLumpOf ℓ z, supDist x m ≤ 2 ^ 14 - 1 := by
  classical
  let c : Fin 4 → ℤ := fun i => ((z i).cast : ℤ)
  let lo : Fin 4 → ℤ := fun i => c i - offsetFromCentre ℓ.side (c i) + ℓ.grid.lower (offsetFromCentre ℓ.side (c i))
  let hi : Fin 4 → ℤ := fun i => c i - offsetFromCentre ℓ.side (c i) + ℓ.grid.upper (offsetFromCentre ℓ.side (c i))
  refine ⟨siteOfInt fun i => (lo i + hi i) / 2, fun x hx => ?_⟩
  rw [TorusFields.supDist_le_iff]; intro i
  obtain ⟨t, ht, m1, m2⟩ := lift_in_strip hfit hLn (x i) (c i) (congrFun ((Finset.mem_filter.mp hx).2) i)
  obtain ⟨_, ho⟩ := offsetFromCentre_spec hfit.L_odd.pos hfit.L_odd (c i)
  have hsides := ℓ.grid.interval_length _ ho
  have hdiff : x i - (siteOfInt fun i => (lo i + hi i) / 2 : TorusSite n) i =
      ((t - (lo i + hi i) / 2 : ℤ) : ZMod n) := by simp only [siteOfInt, Int.cast_sub, ht]
  refine hdiff.symm ▸ (natAbs_valMinAbs_intCast_le _).trans ?_
  have hlo : lo i ≤ t := m1; have hhi : t ≤ hi i := m2
  have hw : hi i - lo i + 1 < 2 ^ 15 := by dsimp only [hi, lo]; linarith [hsides.2]
  omega
theorem exists_centre_of_torusLumpOf (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (z : TorusSite n) :
    ∃ m : TorusSite n, ∀ x ∈ torusLumpOf ℓ z, supDist x m ≤ 2 ^ 14 := by
  obtain ⟨m, hm⟩ := lump_radius_le_pred hfit hLn z; exact ⟨m, fun x hx => (hm x hx).trans (Nat.sub_le _ _)⟩
theorem supDist_lt_of_lumpCorner_eq (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) {x z : TorusSite n}
    (h : lumpCorner ℓ z = lumpCorner ℓ x) : supDist x z < 2 ^ 15 := by
  classical
  obtain ⟨m, hm⟩ := lump_radius_le_pred hfit hLn x
  have hx := hm x (mem_torusLumpOf_self x); have hz := hm z (by simp [torusLumpOf, h])
  rw [TorusFields.supDist_comm] at hz; exact (TorusFields.supDist_triangle x m z).trans_lt (by omega)
end Diameter
end YangMills.Construction.TorusLumps
end
