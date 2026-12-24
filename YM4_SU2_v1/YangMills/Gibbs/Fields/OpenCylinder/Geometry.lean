import YangMills.Gibbs.Fields.OpenCylinder.Comparison
import YangMills.Gibbs.Fields.MovesOfBondsSupportsAndPlaquettes

/-! Periodic face representatives, thin shells, and finite Wilson energies. -/
noncomputable section
open scoped Classical Matrix
namespace YangMills.Construction.NormalFamilies.OpenCylinder
open InfiniteLattice
abbrev Site := LatticePoint 1
abbrev Face := ElementaryPlaquette 1

def move (v : Site) (p : Face) : Face := {p with corner := p.corner + v}

theorem move_zero (p : Face) : move 0 p = p := ElementaryPlaquette.ext (add_zero _) rfl rfl

theorem move_add (v w : Site) (p : Face) : move (v+w) p = move w (move v p) := by
  exact ElementaryPlaquette.ext (add_assoc _ _ _).symm rfl rfl

theorem move_corners (v : Site) (p : Face) : (move v p).cornerSet = (· + v) '' p.cornerSet := by
  simp only [move, ElementaryPlaquette.cornerSet, Set.image_insert_eq, Set.image_singleton]
  simp only [add_right_comm _ v]

theorem map_move (h : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1) (v : Site) (p : Face) :
    (shift v).plaquetteMap p = move v p := ((h (shift v)).1 p).1.unique ((h (shift v)).1 p).2 (move_corners _ _)

theorem move_edges (v : Site) (p : Face) : (move v p).linkSet = (fun e : Link 1 => e.translate v) '' p.linkSet := by
  have ht (x : Site) (i) : (Link.forwardFrom x i).translate v = Link.forwardFrom (x+v) i :=
    Link.ext rfl (add_right_comm _ _ _)
  suffices h : (move v p).edges = p.edges.map (fun e => e.translate v) by
    ext e; simp only [ElementaryPlaquette.linkSet, Set.mem_ofPred_eq, h, List.mem_map, Set.mem_image]
  simp only [ElementaryPlaquette.edges, List.map_cons, List.map_nil, ht, move, add_right_comm _ v]

theorem move_energy (h : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1) (v : Site) (p : Face) (U : GaugeField 1) :
    faceEnergy U (move v p) = faceEnergy ((shift v).pullbackField U) p := by
  simpa only [← map_move h] using! (congrFun ((h (shift v)).2.2.2.1 p) U).symm

section
variable {G : AddSubgroup Site} {P : Finset Face}
structure Reps (G : AddSubgroup Site) (P : Finset Face) : Prop where
  cover : ∀ p, ∃ g ∈ G, ∃ q ∈ P, move g q = p
  unique : ∀ g ∈ G, ∀ p ∈ P, move g p ∈ P → g = 0

theorem exists_reps [Finite (Site ⧸ G)] (R : Face → Prop)
    (h : ∀ p, ∃ g ∈ G, R (move g p)) : ∃ P, Reps G P ∧ ∀ p ∈ P, R p := by
  let label (p : Face) : (Site ⧸ G) × Fin 4 × Fin 4 := (QuotientAddGroup.mk p.corner, p.lowAxis, p.highAxis)
  have eq_label (p : Face) {g : Site} (hg : g ∈ G) : label p = label (move g p) := by
    refine Prod.ext (QuotientAddGroup.eq.mpr ?_) rfl
    simpa [move] using (show -p.corner + (p.corner + g) ∈ G by simpa using hg)
  have ht (t : Set.range label) : ∃ p, label p = t.1 ∧ R p := by
    obtain ⟨p,hp⟩ := t.2; obtain ⟨g,hg,hr⟩ := h p; exact ⟨_, (eq_label p hg).symm.trans hp,hr⟩
  choose f hf hr using ht
  let := Fintype.ofFinite (Set.range label)
  refine ⟨Finset.univ.image f, ⟨fun p => ?_, @fun g hg p hp hp' => ?_⟩, @fun p hp => ?_⟩
  · let t : Set.range label := ⟨label p,p,rfl⟩; have he : label (f t) = label p := hf t
    exact ⟨-(f t).corner+p.corner, QuotientAddGroup.eq.mp (congrArg Prod.fst he),
      f t, Finset.mem_image_of_mem f (Finset.mem_univ _),
      ElementaryPlaquette.ext (by simp [move]) (congrArg (fun x => x.2.1) he)
        (congrArg (fun x => x.2.2) he)⟩
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp; obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hp'
    have hxy : x = y := Subtype.ext ((hf x).symm.trans ((eq_label _ hg).trans ((congrArg label hy.symm).trans (hf y))))
    subst y
    exact add_left_cancel (show (f x).corner + g = (f x).corner + 0 by
      rw [add_zero]; exact congrArg ElementaryPlaquette.corner hy.symm)
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp; exact hr x

def bad (B K : Finset Site) := B.filter fun g => ∃ k ∈ K, g+k ∉ B

def tiles (B : Finset Site) (P : Finset Face) := (B ×ˢ P).image fun x => move x.1 x.2

theorem Reps.sum (h : Reps G P) {B : Finset Site} (hB : ∀ g ∈ B, g ∈ G) (f : Face → ℝ) :
    ∑ p ∈ tiles B P, f p = ∑ g ∈ B, ∑ p ∈ P, f (move g p) := by
  unfold tiles; rw [Finset.sum_image,Finset.sum_product]
  rintro ⟨g,p⟩ hgp ⟨k,q⟩ hkq he; obtain ⟨hg,hp⟩ := Finset.mem_product.mp hgp
  obtain ⟨hk,hq⟩ := Finset.mem_product.mp hkq; change move g p = move k q at he
  have h' : move (g + -k) p = q := by rw [move_add, he, ← move_add, add_neg_cancel, move_zero]
  have eg := h.unique _ (add_mem (hB g hg) (neg_mem (hB k hk))) p hp (h' ▸ hq)
  rw [eg, move_zero] at h'; exact Prod.ext (sub_eq_zero.mp (by rwa [sub_eq_add_neg])) h'
end

section
variable (L : MirrorLadder)
def d : Site := ⟨_,evenLattice_le_latticeSubgroup L.two_mul_spacing_smul_dualVector_mem⟩
def parallel := (parallelPeriodLattice L.normal).addSubgroupOf (latticeSubgroup 1)

def height (x : Site) := L.normal ⬝ᵥ (x : AmbientSpace)

theorem hstep : 0 < 2 * (L.spacing : ℝ) := by
  have : (2:ℝ) ≤ L.spacing := by exact_mod_cast L.two_le_spacing
  linarith

theorem h_add (x y : Site) : height L (x+y) = height L x + height L y := dotProduct_add _ _ _

theorem h_smul (k : ℤ) : height L (k • d L) = (k : ℝ) * (2 * (L.spacing : ℝ)) := by
  rw [height, AddSubgroup.coe_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  change L.normal ⬝ᵥ ((k:ℝ) • ((2 * (L.spacing : ℝ)) • dualVector L.normal)) = _
  rw [dotProduct_smul, dotProduct_smul, dotProduct_dualVector L.normal_mem]; simp

theorem period (g : Site) : g ∈ L.normalSublattice ↔ ∃ x ∈ parallel L, ∃ k : ℤ, x + k • d L = g := by
  rw [MirrorLadder.normalSublattice, AddSubgroup.mem_addSubgroupOf, mem_normalPeriodLattice_iff]; constructor
  · exact fun ⟨x,hx,k,hk⟩ => ⟨⟨x,evenLattice_le_latticeSubgroup hx.1⟩,hx,k,Subtype.ext hk⟩
  · rintro ⟨x,hx,k,rfl⟩; exact ⟨x,hx,k,rfl⟩

theorem period_unique {x y : Site} (hx : x ∈ parallel L) (hy : y ∈ parallel L)
    {i j : ℤ} (e : x + i • d L = y + j • d L) : x = y ∧ i = j := by
  have hh := congrArg (height L) e
  rw [h_add,h_add,h_smul,h_smul,show height L x = 0 from hx.2,
    show height L y = 0 from hy.2, zero_add, zero_add] at hh
  have hij : i = j := by exact_mod_cast mul_right_cancel₀ (hstep L).ne' hh
  subst j; exact ⟨add_right_cancel e, rfl⟩

def Layer (p : Face) :=
  (∃ x ∈ p.cornerSet, L.offset < height L x) ∧ ∀ y ∈ p.cornerSet, height L y ≤ L.offset + 2 * L.spacing

theorem layer_section : ∃ P, Reps L.normalSublattice P ∧ ∀ p ∈ P, Layer L p := by
  have := L.finiteIndex_normalSublattice
  apply exists_reps; intro p
  have hf : p.cornerSet.Finite := by simp [ElementaryPlaquette.cornerSet]
  have hn : p.cornerSet.Nonempty := ⟨p.corner,Set.mem_insert _ _⟩
  obtain ⟨x,hx,hm⟩ := Set.exists_max_image _ (height L) hf hn
  let u := (L.offset + 2 * L.spacing - height L x) / (2 * L.spacing); let k := ⌊u⌋
  have hk := (le_div_iff₀ (hstep L)).mp (Int.floor_le u)
  have hk' := (div_lt_iff₀ (hstep L)).mp (Int.lt_floor_add_one u)
  refine ⟨k • d L, (period L _).mpr ⟨0,zero_mem _,k,zero_add _⟩, ?_⟩
  rw [Layer,move_corners]; constructor
  · exact ⟨x+k • d L,⟨x,hx,rfl⟩,by rw [h_add,h_smul]; linarith⟩
  · rintro _ ⟨y,hy,rfl⟩; have hm' : height L y ≤ height L x := hm y hy
    rw [h_add,h_smul]; linarith

theorem layer_split (h : PlaquetteProperties 1) {p : Face} (hp : Layer L p) : IsCutBy p L.normal L.offset ∨
      p.linkSet ⊆ halfSpaceLinks 1 L.normal L.offset 1 := by
  by_cases hs : p.linkSet ⊆ halfSpaceLinks 1 L.normal L.offset 1
  · exact Or.inr hs
  refine Or.inl ⟨hs,fun hb => ?_⟩
  obtain ⟨x,hx,hm⟩ := hp.1; obtain ⟨b,he,hbe⟩ := h.2.2.2.1 p x hx
  have hv := (hb he).2 b (Set.mem_singleton b); rw [closedHalfSpace_neg_one] at hv
  apply hm.not_ge; rcases hbe with rfl | rfl
  · exact hv.1
  · exact hv.2

theorem mirror_step (r : LatticeSymmetry 1) (c : ℝ) (hr : r.toFun = reflectAcross L.normal c)
    {x : Site} (hx : x ∈ parallel L) (k : ℤ) : r.comp (shift (x + k • d L)) = (shift (x + (-k) • d L)).comp r := by
  refine ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext (funext fun y => ?_)
  change r.toFun (y + (↑(x + k • d L) : AmbientSpace)) = r.toFun y + (↑(x + (-k) • d L) : AmbientSpace)
  rw [hr, reflectAcross,reflectAcross,dotProduct_add]
  rw [show L.normal ⬝ᵥ (↑(x + k • d L) : AmbientSpace) =
    (k:ℝ) * (2 * L.spacing) by
      change height L (x+k • d L) = _
      rw [h_add, h_smul, show height L x = 0 from hx.2,zero_add]]
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_neg, d]; module

theorem reflected_section (h : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1)
    (r : LatticeSymmetry 1) (c : ℝ) (hr : r.toFun = reflectAcross L.normal c)
    {P : Finset Face} (hP : Reps L.normalSublattice P) : Reps L.normalSublattice (P.image r.plaquetteMap) := by
  have rot {x : Site} (hx : x ∈ parallel L) (k : ℤ) (p : Face) :
      r.plaquetteMap (move (x+k • d L) p) = move (x+(-k) • d L) (r.plaquetteMap p) := by
    rw [← map_move h, ← map_move h, ← (h r).2.2.1, mirror_step L _ _ hr hx, (h _).2.2.1]
  refine ⟨fun p => ?_, @fun v hv p hp he => ?_⟩
  · obtain ⟨q,rfl⟩ := (h r).2.1.2 p; obtain ⟨v,hv,z,hz,rfl⟩ := hP.cover q
    obtain ⟨x,hx,k,rfl⟩ := (period L v).mp hv
    exact ⟨_,(period L _).mpr ⟨x,hx,-k,rfl⟩,_,Finset.mem_image_of_mem _ hz,(rot hx k z).symm⟩
  · obtain ⟨x,hx,k,rfl⟩ := (period L v).mp hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp; obtain ⟨z,hz,he⟩ := Finset.mem_image.mp he
    have he' := rot hx (-k) q; rw [neg_neg, ← he] at he'
    have ez := hP.unique _ ((period L _).mpr ⟨x,hx,-k,rfl⟩) _ hq (by rwa [(h r).2.1.1 he'])
    obtain ⟨rfl,hi⟩ := period_unique L hx (zero_mem _) (ez.trans (show (0 : Site) = 0 + (0:ℤ) • d L by simp))
    simp [show k = 0 by omega]

def ibox (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)

def site (n : ℕ) (m : Fin 4 → ↥(ibox n)) : Site := ⟨fun i => ((m i).1 : ℝ), fun i => (m i).1, fun i => by simp⟩

def ball (n : ℕ) : Finset Site := (Finset.univ.image (site n)).filter fun x => x ∈ parallel L

theorem mem_ball {n : ℕ} {x : Site} : x ∈ ball L n ↔ x ∈ parallel L ∧ ∀ i, |(x : AmbientSpace) i| ≤ n := by
  rw [ball, Finset.mem_filter, Finset.mem_image]; refine ⟨?_, fun ⟨hx,h⟩ => ?_⟩
  · rintro ⟨⟨m, -, rfl⟩, hx⟩; refine ⟨hx,fun i => abs_le.mpr ?_⟩
    change - (n : ℝ) ≤ ((m i).1:ℝ) ∧ ((m i).1:ℝ) ≤ n; exact_mod_cast (Finset.mem_Icc.mp (m i).2)
  · obtain ⟨m,hm⟩ := x.2; simp only [hm,mul_one] at h
    exact ⟨⟨fun i => ⟨m i, Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp (h i))⟩,
      Finset.mem_univ _, Subtype.ext (funext fun i => by simpa [site] using (hm i).symm)⟩,hx⟩

theorem ball_mono : Monotone (ball L) := by
  intro n m h x hx; obtain ⟨hx,hb⟩ := (mem_ball L).mp hx
  exact (mem_ball L).mpr ⟨hx, fun i => (hb i).trans (Nat.cast_le.mpr h)⟩

theorem ball_nonempty (n : ℕ) : (ball L n).Nonempty := ⟨0,(mem_ball L).mpr ⟨zero_mem _,fun i => by simp⟩⟩

theorem ball_card (n : ℕ) : (ball L n).card ≤ (2*n+1)^4 := by
  have hi : (ibox n).card = 2*n+1 := by rw [ibox,Int.card_Icc]; omega
  calc
    _ ≤ (Finset.univ.image (site n)).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin 4 → ↥(ibox n))).card := Finset.card_image_le
    _ = _ := by simp [hi]

def interval (m : ℕ) := Finset.Ico (-(m:ℤ)) (m:ℤ)

def roots (n m : ℕ) := (ball L n ×ˢ interval m).image fun x => x.1 + x.2 • d L

theorem root_mem {n m : ℕ} {g : Site} : g ∈ roots L n m ↔ ∃ x ∈ ball L n, ∃ i ∈ interval m, x + i • d L = g := by
  simp only [roots, Finset.mem_image, Finset.mem_product, Prod.exists, and_assoc, exists_and_left]

theorem root_period {n m : ℕ} (g : Site) (hg : g ∈ roots L n m) : g ∈ L.normalSublattice := by
  obtain ⟨x,hx,i,_,rfl⟩ := (root_mem L).mp hg; exact (period L _).mpr ⟨_,((mem_ball L).mp hx).1,i,rfl⟩

theorem roots_inj (n m : ℕ) : Set.InjOn (fun x : Site × ℤ => x.1 + x.2 • d L)
    (↑(ball L n ×ˢ interval m) : Set (Site × ℤ)) := by
  rintro ⟨x,i⟩ hi ⟨y,j⟩ hj he
  obtain ⟨h,e⟩ := period_unique L ((mem_ball L).mp (Finset.mem_product.mp hi).1).1
    ((mem_ball L).mp (Finset.mem_product.mp hj).1).1 he
  exact Prod.ext h e

theorem roots_card (n m : ℕ) : (roots L n m).card = (ball L n).card * (2*m) := by
  rw [roots,Finset.card_image_of_injOn (roots_inj L n m),Finset.card_product,interval,Int.card_Ico]
  congr 1; omega

theorem roots_sum (n m : ℕ) {Y : Type} [AddCommMonoid Y] (f : Site → Y) :
    ∑ g ∈ roots L n m, f g = ∑ x ∈ ball L n, ∑ i ∈ interval m, f (x+i • d L) := by
  rw [roots, Finset.sum_image (roots_inj _ _ _), Finset.sum_product]

def neighbors (j : ℕ) := (ball L j ×ˢ ibox j).image fun x => x.1 + x.2 • d L

theorem neighbor_mem {j : ℕ} {g : Site} : g ∈ neighbors L j ↔ ∃ x ∈ ball L j, ∃ i ∈ ibox j, x + i • d L = g := by
  simp only [neighbors, Finset.mem_image, Finset.mem_product, Prod.exists, and_assoc, exists_and_left]

open Filter in
theorem eventually_contains (K : Finset Site) (hK : ∀ k ∈ K, k ∈ L.normalSublattice) :
    ∀ᶠ n in atTop, K ⊆ neighbors L n := by
  refine (eventually_all_finset K (p := fun g n => g ∈ neighbors L n)).2 fun g hg => ?_
  obtain ⟨x, hx, i, rfl⟩ := (period L g).mp (hK g hg); obtain ⟨m, hm⟩ := exists_nat_gt ‖(x : AmbientSpace)‖
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop i.natAbs] with n hn hi
  apply (neighbor_mem L).mpr
  refine ⟨x, (mem_ball L).mpr ⟨hx, fun a => ?_⟩, i, Finset.mem_Icc.mpr (by omega), rfl⟩
  rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (x : AmbientSpace) a).trans (hm.le.trans (Nat.cast_le.mpr hn))

theorem inner {n m j : ℕ} (hn : j ≤ n) (hm : j ≤ m)
    {g k : Site} (hg : g ∈ roots L (n-j) (m-j)) (hk : k ∈ neighbors L j) : g+k ∈ roots L n m := by
  obtain ⟨x,hx,i,hi,rfl⟩ := (root_mem L).mp hg
  obtain ⟨y,hy,l,hl,rfl⟩ := (neighbor_mem L).mp hk
  obtain ⟨hx,hb⟩ := (mem_ball L).mp hx
  obtain ⟨hy,hc⟩ := (mem_ball L).mp hy
  refine (root_mem L).mpr ⟨x+y,(mem_ball L).mpr ⟨add_mem hx hy,fun a => ?_⟩,
    i+l,Finset.mem_Ico.mpr ?_,by rw [add_smul]; abel⟩
  · change |(x:AmbientSpace) a + (y:AmbientSpace) a| ≤ _
    exact (abs_add_le _ _).trans ((add_le_add (hb a) (hc a)).trans_eq (by rw [← Nat.cast_add,Nat.sub_add_cancel hn]))
  · have := Finset.mem_Ico.mp hi
    have h2 := Finset.mem_Icc.mp hl; omega

theorem shell (j : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, 2*j ≤ n ∧ ∀ m : ℕ, j ≤ m → (j:ℝ) ≤ δ*m →
      ∀ K ⊆ neighbors L j, ((bad (roots L n m) K).card:ℝ) ≤ 2 * δ * (roots L n m).card := by
  obtain ⟨n,hn,hc⟩ := small_shell (fun n => (ball L n).card)
    (fun i => by exact_mod_cast Finset.card_pos.mpr (ball_nonempty L i))
    (fun i => by exact_mod_cast ball_card L i) j (show 1 < 1+δ by linarith)
  refine ⟨n,hn,fun m hm hj K hK => ?_⟩
  have h0 : (0:Site) ∈ neighbors L j := (neighbor_mem L).mpr ⟨0,(mem_ball L).mpr ⟨zero_mem _,fun a => by simp⟩,
      0,Finset.mem_Icc.mpr (by omega),by simp⟩
  have hi : roots L (n-j) (m-j) ⊆ roots L n m := fun g hg =>
    by simpa only [add_zero] using (inner L (show j ≤ n by omega) hm hg h0)
  have hs : bad (roots L n m) K ⊆ roots L n m \ roots L (n-j) (m-j) := fun {g} hg => by
    obtain ⟨hg,k,hk,hnk⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_sdiff.mpr ⟨hg,fun hd => hnk (inner L (by omega) hm hd (hK hk))⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [Finset.card_sdiff_of_subset hi,Nat.cast_sub (Finset.card_le_card hi), roots_card, roots_card]
  push_cast [Nat.cast_sub hm]
  have hu := (Nat.cast_le.mpr (Finset.card_le_card (ball_mono L (Nat.le_add_right n j)))).trans hc
  have hv : ((ball L (n-j)).card:ℝ) ≤ (ball L n).card :=
    Nat.cast_le.mpr (Finset.card_le_card (ball_mono L (Nat.sub_le _ _)))
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) (ball L (n-j)).card),
    mul_le_mul_of_nonneg_right hv (show 0 ≤ δ*m by positivity)]
end

def window (B : Finset Site) (W : LinkWindow 1) : LinkWindow 1 where
  links := (B ×ˢ W.links).image (fun x => x.2.translate x.1)
  isPositive := by
    intro b hb; obtain ⟨⟨g,e⟩,he,rfl⟩ := Finset.mem_image.mp hb
    exact Link.translate_positive (W.isPositive e (Finset.mem_product.mp he).2) _

theorem mem_window {B : Finset Site} {W : LinkWindow 1} {e : Link 1} :
    e ∈ (window B W).links ↔ ∃ g ∈ B, ∃ b ∈ W.links, b.translate g = e := by
  simp only [window, Finset.mem_image, Finset.mem_product, Prod.exists]; simp only [← exists_and_left, and_assoc]

def faces (h : PlaquetteProperties 1) (W : LinkWindow 1) : Finset Face := (h.2.2.2.2.2 W).toFinset

theorem mem_faces {h : PlaquetteProperties 1} {W : LinkWindow 1} {p : Face} :
    p ∈ faces h W ↔ ∃ b ∈ p.linkSet, b ∈ W.links := Set.Finite.mem_toFinset _

theorem faces_window (h : PlaquetteProperties 1) (B : Finset Site) (W : LinkWindow 1) :
    faces h (window B W) = tiles B (faces h W) := by
  ext p; rw [mem_faces]
  refine ⟨fun ⟨e,he,hw⟩ => ?_, fun hp => ?_⟩
  · obtain ⟨g,hg,b,hb,rfl⟩ := mem_window.mp hw
    have hp : b ∈ (move (-g) p).linkSet := by
      rw [move_edges]; exact ⟨_,he,Link.ext (by simp [Link.translate]) (by simp [Link.translate])⟩
    refine Finset.mem_image.mpr ⟨(g,move (-g) p),Finset.mem_product.mpr ⟨hg,mem_faces.mpr ⟨b,hp,hb⟩⟩,?_⟩
    change move g (move (-g) p) = p; rw [← move_add, neg_add_cancel, move_zero]
  · obtain ⟨⟨g,q⟩,hgq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hg,hq⟩ := Finset.mem_product.mp hgq; obtain ⟨e,he,hw⟩ := mem_faces.mp hq
    exact ⟨e.translate g, by change _ ∈ (move g q).linkSet; rw [move_edges]; exact ⟨e,he,rfl⟩,
      mem_window.mpr ⟨g,hg,e,hw,rfl⟩⟩

def action (W : LinkWindow 1) (U : GaugeField 1) := ∑ᶠ p ∈ facesMeeting (W.links : Set (Link 1)), faceEnergy U p

def terms (B : Finset Site) (P : Finset Face) (U : GaugeField 1) := ∑ g ∈ B, ∑ p ∈ P, faceEnergy U (move g p)

-- Both boundary estimates use the same finite list of displacements.
-- For an interior root every face meeting the translated window belongs
-- to both tilings, including if the sections differ at a mirror wall.
theorem local_control (h : PlaquetteProperties 1) {G : AddSubgroup Site} {P P' : Finset Face}
    (hr : Reps G P) (hr' : Reps G P') (W : LinkWindow 1) : ∃ K : Finset Site, (∀ k ∈ K, k ∈ G) ∧
    ∀ B, ∀ g ∈ B, g ∉ bad B K → faces h (window {g} W) ⊆ tiles B P ∧ faces h (window {g} W) ⊆ tiles B P' := by
  let K := ((faces h W ×ˢ (P ∪ P')).image fun x => x.1.corner - x.2.corner).filter (· ∈ G)
  refine ⟨K,fun _ hk => (Finset.mem_filter.mp hk).2,fun B g hg hgood => ?_⟩; rw [faces_window]
  have cover {Q : Finset Face} (hq : Reps G Q) (hs : Q ⊆ P ∪ P') : tiles {g} (faces h W) ⊆ tiles B Q := by
    intro p hp; obtain ⟨⟨x,r⟩,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hr⟩ := Finset.mem_product.mp hx; have ex : x = g := Finset.mem_singleton.mp hx
    subst x; obtain ⟨k,hk,q,hq,rfl⟩ := hq.cover r
    have hmem : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(move k q,q),Finset.mem_product.mpr ⟨hr,hs hq⟩,add_sub_cancel_left _ _⟩,hk⟩
    have ht : g+k ∈ B := by by_contra hn; exact hgood (Finset.mem_filter.mpr ⟨hg,k,hmem,hn⟩)
    exact Finset.mem_image.mpr ⟨(g+k,q),Finset.mem_product.mpr ⟨ht,hq⟩,by
      change move (g+k) q = move g (move k q)
      rw [add_comm,move_add]⟩
  exact ⟨cover hr Finset.subset_union_left,cover hr' Finset.subset_union_right⟩

theorem Reps.surface (h : PlaquetteProperties 1) {G : AddSubgroup Site} {P : Finset Face} (hr : Reps G P)
    {W : LinkWindow 1} (hw : P ⊆ faces h W) {K B : Finset Site} (hB : ∀ g ∈ B, g ∈ G) (U : GaugeField 1)
    (near : ∀ g ∈ B, g ∉ bad B K → faces h (window {g} W) ⊆ tiles B P) : action (window B W) U -
    terms B P U ∈ Set.Icc 0 (2 * ((bad B K).card : ℝ) * (faces h W).card) := by
  have hbad : tiles B (faces h W) \ tiles B P ⊆ tiles (bad B K) (faces h W) := fun {p} hp => by
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨⟨g,r⟩,hgr,rfl⟩ := Finset.mem_image.mp hp; obtain ⟨hg,hr⟩ := Finset.mem_product.mp hgr
    suffices hb : g ∈ bad B K from Finset.mem_image.mpr ⟨(g,r),Finset.mem_product.mpr ⟨hb,hr⟩,rfl⟩
    by_contra he; apply hn
    apply near g hg he; rw [faces_window]
    exact Finset.mem_image.mpr ⟨(g,r), Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,hr⟩,rfl⟩
  have hsub : tiles B P ⊆ tiles B (faces h W) := Finset.image_mono _ (Finset.product_subset_product_right hw)
  have ha : action (window B W) U = ∑ p ∈ tiles B (faces h W), faceEnergy U p := by
    rw [← faces_window]; exact finsum_mem_eq_finite_toFinset_sum _ _
  rw [ha, terms, ← hr.sum hB (faceEnergy U), ← Finset.sum_sdiff_eq_sub hsub]
  refine ⟨Finset.sum_nonneg fun p _ => (h.1 p U).1, ?_⟩
  have hc : (tiles B (faces h W) \ tiles B P).card ≤ (bad B K).card * (faces h W).card := by
    simpa only [Finset.card_product] using
      (Finset.card_le_card hbad).trans (Finset.card_image_le (s := bad B K ×ˢ faces h W))
  calc
    _ ≤ ∑ _p ∈ tiles B (faces h W) \ tiles B P, (2:ℝ) := Finset.sum_le_sum fun p _ => (h.1 p U).2
    _ = 2 * ((tiles B (faces h W) \ tiles B P).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact_mod_cast hc

def stack (β t : ℝ) (B : Finset Site) (P P' : Finset Face) (S : GaugeField 1 → ℝ)
    (U : GaugeField 1) := t*S U - β / 2 * (terms B P U + terms B P' U)

theorem surface_pair (h : PlaquetteProperties 1) {G : AddSubgroup Site} {P P' : Finset Face} (hr : Reps G P)
    (hr' : Reps G P') {W : LinkWindow 1} (hw : P ⊆ faces h W) (hw' : P' ⊆ faces h W) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ K : Finset Site, (∀ k ∈ K, k ∈ G) ∧ ∀ B : Finset Site, (∀ g ∈ B, g ∈ G) → ∀ t S U, stack β t B P P' S U +
    β * action (window B W) U ∈ Set.Icc (t*S U) (t*S U + β * (2 * ((bad B K).card : ℝ) * (faces h W).card)) := by
  obtain ⟨K,hK,near⟩ := local_control h hr hr' W; refine ⟨K,hK,fun B hB t S U => ?_⟩
  have hs := hr.surface (K := K) h hw hB U fun g hg he => (near B g hg he).1
  have hs' := hr'.surface (K := K) h hw' hB U fun g hg he => (near B g hg he).2
  unfold stack; constructor
  · linarith [mul_nonneg hβ hs.1,mul_nonneg hβ hs'.1]
  · linarith [mul_le_mul_of_nonneg_left hs.2 hβ,mul_le_mul_of_nonneg_left hs'.2 hβ]
variable {G : AddSubgroup Site} {P P' : Finset Face} {W : LinkWindow 1} {B : Finset Site}
def outside (W : LinkWindow 1) (U V : GaugeField 1) := ∀ e : Link 1, e.IsPositivelyOriented → e ∉ W.links → U e = V e

def source (B : Finset Site) (F : GaugeField 1 → ℂ) (U : GaugeField 1) := ∑ g ∈ B, (F ((shift g).pullbackField U)).re

theorem source_change {F : GaugeField 1 → ℂ} {R : LinkWindow 1} {M : ℝ} (hM : 0 ≤ M)
    (hF : DependsOnlyOn (↑R.links) F) (hf : ∀ U, ‖F U‖ ≤ M) {U V : GaugeField 1} (ho : outside W U V) :
    |source B F U - source B F V| ≤ (W.links.card:ℝ) * R.links.card * (2*M) := by
  let J := (W.links ×ˢ R.links).image fun x => x.1.initial - x.2.initial
  let f (g : Site) := (F ((shift g).pullbackField U)).re - (F ((shift g).pullbackField V)).re
  have he : ∑ g ∈ B, f g = ∑ g ∈ B ∩ J, f g := by
    symm; refine Finset.sum_subset Finset.inter_subset_left (fun g hg hh => ?_)
    apply sub_eq_zero.mpr; apply congrArg Complex.re
    apply hF; intro e he
    apply ho _ (Link.translate_positive (R.isPositive e he) g); intro h; apply hh
    exact Finset.mem_inter.mpr ⟨hg, Finset.mem_image.mpr ⟨(e.translate g,e),
      Finset.mem_product.mpr ⟨h,he⟩,by change e.initial+g-e.initial=g; abel⟩⟩
  have hc : (B ∩ J).card ≤ W.links.card * R.links.card := by
    rw [← Finset.card_product]; exact (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
  unfold source; rw [← Finset.sum_sub_distrib,he]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ B ∩ J, 2*M := by
      refine Finset.sum_le_sum (fun g _ => ?_); unfold f; rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (Complex.abs_re_le_norm _ |>.trans (hf _))
        (Complex.abs_re_le_norm _ |>.trans (hf _)))
    _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast hc

theorem terms_change (h : PlaquetteProperties 1) (hr : Reps G P) (hB : ∀ g ∈ B, g ∈ G) (hw : faces h W ⊆ tiles B P)
    {U V : GaugeField 1} (ho : outside W U V) : terms B P U - terms B P V = action W U - action W V := by
  have aux (X : GaugeField 1) : terms B P X - action W X = ∑ p ∈ tiles B P \ faces h W, faceEnergy X p := by
    rw [Finset.sum_sdiff_eq_sub hw,hr.sum hB]; exact congrArg (_ - ·) (finsum_mem_eq_finite_toFinset_sum _ _)
  suffices he : terms B P U - action W U = terms B P V - action W V by linarith
  rw [aux,aux]; refine Finset.sum_congr rfl (fun p hp => Complex.ofReal_inj.mp ?_)
  refine (h.2.2.2.2.1 p).2 U V (fun e he => ho _ ((h.2.2.1 p e).mp he).1 ?_)
  exact fun h' => (Finset.mem_sdiff.mp hp).2 (mem_faces.mpr ⟨e,he,h'⟩)

theorem stack_change (h : PlaquetteProperties 1) (hr : Reps G P) (hr' : Reps G P')
    (hB : ∀ g ∈ B, g ∈ G) (hw : faces h W ⊆ tiles B P) (hw' : faces h W ⊆ tiles B P')
    {F : GaugeField 1 → ℂ} {R : LinkWindow 1} {M : ℝ} (hM : 0 ≤ M)
    (hF : DependsOnlyOn (↑R.links) F) (hf : ∀ U, ‖F U‖ ≤ M) (β t : ℝ) {U V : GaugeField 1} (ho : outside W U V) :
    |stack β t B P P' (source B F) U + β*action W U - (stack β t B P P' (source B F) V + β*action W V)| ≤
      |t| * ((W.links.card:ℝ) * R.links.card * (2*M)) := by
  have h0 := terms_change h hr hB hw ho
  have h1 := terms_change h hr' hB hw' ho; unfold stack
  have he := mul_le_mul_of_nonneg_left (source_change (B:=B) hM hF hf ho) (abs_nonneg t); rw [← abs_mul] at he
  refine le_trans (le_of_eq (congrArg abs ?_)) he; linear_combination (-β/2) * h0 + (-β/2) * h1
end YangMills.Construction.NormalFamilies.OpenCylinder
end
