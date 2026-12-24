import YangMills.Gibbs.Fields.TorusCover
import YangMills.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimits
import YangMills.Gibbs.GridDataAtEveryExponentProofForm
namespace YangMills.Construction
open MeasureTheory Set InfiniteLattice
namespace PeriodicExtension
open InfiniteLattice.CutoffCoverLift
open TestFunctions (latticeTranslate periodicSum periodize)
open TorusMetric (torusProj)
open CutoffLattice
variable {L m K : ℕ}
theorem barycenter_projectFace (p : ElementaryPlaquette (CutoffLattice.spacingAt L K)) :
    (projectFace L m K p).barycenter = torusCover L m p.center := by
  simp only [ElementaryPlaquette.center, torusCover, TorusCovering.torusProj_add, TorusCovering.torusProj_single]
  rfl
theorem facesCovered_of : FacesCovered L m K := by
  refine ⟨barycenter_projectFace, fun q => ?_, fun p p' => ?_⟩
  · obtain ⟨x, hx⟩ := TorusCovering.exists_projectPoint_eq q.origin
    exact ⟨⟨x, q.firstAxis, q.secondAxis, q.firstAxis_lt_secondAxis⟩, PeriodicLattice.Plaquette.ext hx rfl rfl⟩
  · rw [← TorusCovering.projectPoint_eq_iff (L := L) (m := m) (j := (K : ℤ)) p'.corner p.corner]
    refine ⟨fun h => ?_, ?_⟩
    · exact ⟨Prod.ext (congrArg PeriodicLattice.Plaquette.firstAxis h)
        (congrArg PeriodicLattice.Plaquette.secondAxis h), (congrArg PeriodicLattice.Plaquette.origin h).symm⟩
    · exact fun ⟨hd, hx⟩ => PeriodicLattice.Plaquette.ext hx.symm (congrArg Prod.fst hd) (congrArg Prod.snd hd)
theorem latticeTranslate_injective {ℓ : ℝ} (hℓ : 0 < ℓ) : Function.Injective (latticeTranslate ℓ) := by
  intro k k' h; funext μ
  have e : ℓ * (k μ : ℝ) = ℓ * (k' μ : ℝ) := congrFun h μ; exact_mod_cast mul_left_cancel₀ hℓ.ne' e
theorem latticeTranslate_mem_latticeSubgroup (ℓ : ℝ) (k : Fin 4 → ℤ) : latticeTranslate ℓ k ∈
    InfiniteLattice.latticeSubgroup ℓ := ⟨k, fun _ => mul_comm _ _⟩
theorem finsum_projectFace_eq_finsum_periodize_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : Covering.PeriodLattice_le L m K) (hP : FacesCovered L m K) (hℓ : 0 < PeriodicLattice.torusSide L m)
    (c : PeriodicLattice.Plaquette L m (K : ℤ) → ℝ) (v : AmbientSpace → E)
    (hfin : {p : InfiniteLattice.ElementaryPlaquette (PeriodicLattice.meshSize L (K : ℤ)) |
      v p.center ≠ 0}.Finite) :
    ∑ᶠ p : InfiniteLattice.ElementaryPlaquette (PeriodicLattice.meshSize L (K : ℤ)),
        c (CutoffLattice.projectFace L m K p) • v p.center =
      ∑ᶠ q : PeriodicLattice.Plaquette L m (K : ℤ), c q • periodize (PeriodicLattice.torusSide L m) v q.barycenter := by
  classical
  obtain ⟨hP1, hP2, hP3⟩ := hP
  choose lift hlift using hP2
  let t : (Fin 4 → ℤ) → InfiniteLattice.LatticePoint (PeriodicLattice.meshSize L (K : ℤ)) := fun k =>
    ⟨latticeTranslate (PeriodicLattice.torusSide L m) k, hS (latticeTranslate_mem_latticeSubgroup _ k)⟩
  let Φ : PeriodicLattice.Plaquette L m (K : ℤ) × (Fin 4 → ℤ) →
      InfiniteLattice.ElementaryPlaquette (PeriodicLattice.meshSize L (K : ℤ)) := fun qk =>
    ⟨(lift qk.1).corner + t qk.2, (lift qk.1).lowAxis, (lift qk.1).highAxis, (lift qk.1).lowAxis_lt_highAxis⟩
  have hbary (q) (k) : (Φ (q, k)).center = (lift q).center + latticeTranslate (PeriodicLattice.torusSide L m) k := by
    simp only [InfiniteLattice.ElementaryPlaquette.center, Φ, t, AddSubgroup.coe_add]; abel
  have hcover (q) (k) : CutoffLattice.projectFace L m K (Φ (q, k)) = q := by
    refine ((hP3 (lift q) (Φ (q, k))).2 ⟨rfl, ?_⟩).symm.trans (hlift q)
    simpa only [Φ, t, AddSubgroup.coe_add, add_sub_cancel_left] using
      latticeTranslate_mem_latticeSubgroup (PeriodicLattice.torusSide L m) k
  have hinj : Function.Injective Φ := by
    rintro ⟨q, k⟩ ⟨q', k'⟩ h; have hq : q = q' := by rw [← hcover q k, ← hcover q' k', h]
    subst hq; refine congrArg (Prod.mk q) (latticeTranslate_injective hℓ ?_)
    simpa only [hbary, add_right_inj] using congrArg ElementaryPlaquette.center h
  have hsurj : Function.Surjective Φ := fun p => by
    obtain ⟨hdir, n, hn⟩ := (hP3 (lift (CutoffLattice.projectFace L m K p)) p).1 (hlift _)
    refine ⟨(projectFace L m K p, n), ElementaryPlaquette.ext
      (Subtype.ext (funext fun μ => ?_)) (congrArg Prod.fst hdir) (congrArg Prod.snd hdir)⟩
    show ((lift (projectFace L m K p)).corner : AmbientSpace) μ +
      PeriodicLattice.torusSide L m * (n μ : ℝ) = (p.corner : AmbientSpace) μ
    rw [mul_comm, ← hn μ, Pi.sub_apply, add_sub_cancel]
  let e := Equiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hsupp : (Function.support fun qk : PeriodicLattice.Plaquette L m (K : ℤ) × (Fin 4 → ℤ) =>
      c (CutoffLattice.projectFace L m K (e qk)) • v (e qk).center).Finite := by
    exact (hfin.preimage hinj.injOn).subset (Function.support_smul_subset_right
      (fun qk => c (projectFace L m K (Φ qk))) (fun qk => v (Φ qk).center))
  rw [← finsum_comp_equiv e, finsum_curry _ hsupp]; refine finsum_congr fun q => ?_
  have hq : q.barycenter = torusProj (PeriodicLattice.torusSide L m) (lift q).center := by
    simpa only [hlift] using hP1 (lift q)
  have hi : Function.Injective (fun k => Φ (q, k)) := fun _ _ h => congrArg Prod.snd (hinj h)
  have hk : Function.HasFiniteSupport (fun k => v ((lift q).center + latticeTranslate (PeriodicLattice.torusSide L m) k)) := by
    simpa only [Function.HasFiniteSupport, Function.support, Set.preimage_ofPred_eq, hbary] using hfin.preimage hi.injOn
  rw [hq, TestFunctions.periodize_torusProj, periodicSum, tsum_eq_finsum hk, smul_finsum]
  refine finsum_congr fun k => ?_
  show c (CutoffLattice.projectFace L m K (Φ (q, k))) • v (Φ (q, k)).center = _; rw [hcover, hbary]
end PeriodicExtension
namespace InfiniteLattice.CutoffCoverLift
theorem statement_holds : Statement := fun s => by
  have hL : 0 < s.L := by have := s.isAdmissible.2; omega
  exact ⟨PeriodicExtension.periodLattice_le (m := s.m) (K := s.K) hL, PeriodicExtension.facesCovered_of,
    fun p U => LatticeCovering.faceEnergy_liftCompactField U p⟩
end InfiniteLattice.CutoffCoverLift
end YangMills.Construction
