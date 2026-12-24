import YangMills.Response.MultilinearityAndInversionOfTheConnectedFunctionsProof
import YangMills.Response.Model.TopStatementDefs
import YangMills.Response.Coupling.TrajectoryParameters
import YangMills.Moments.Model.ReflectionPositivityOfComponents
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical
open Topology

namespace YangMills.Construction.AxialTransfer
open LimitTheorem TestSpaces SeparatedTuples
open TestSpaces.CumulantInversion (blockProductSum blockProductSum_empty momentCumulantSum
  blockProductSum_momentCumulantSum cumulant_sepRestrict)
open Cumulants Cumulants.OrderedPartitionRecursion


private theorem partitionCumulant_eq_momentCumulantSum {α : Type} [DecidableEq α]
    (m : Finset α → ℝ) (J : Finset α) : partitionCumulant m J = momentCumulantSum m J := by
  unfold partitionCumulant momentCumulantSum
  rw [sum_finpartition_eq_sum_setPartitions J
    (fun P => TestSpaces.CumulantInversion.signedFactorial P.card * ∏ C ∈ P, m C)]
  rfl

private theorem momentCumulantSum_scale {α : Type} [DecidableEq α] (m : Finset α → ℝ) (b : ℝ) (J : Finset α) :
    momentCumulantSum (fun B => b ^ B.card * m B) J = b ^ J.card * momentCumulantSum m J := by
  unfold momentCumulantSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, π.sum_card_parts]; ring

variable {α β : Type} [DecidableEq α] {l : Filter β}

theorem moment_limit (m : β → Finset α → ℝ) (h0 : ∀ t, m t ∅ = 1)
    (c : Finset α → ℝ) (h : ∀ J : Finset α, J.Nonempty → Tendsto (fun t => momentCumulantSum (m t) J) l (𝓝 (c J)))
    (J : Finset α) : Tendsto (fun t => m t J) l (𝓝 (blockProductSum c J)) := by
  by_cases hJ : J.Nonempty
  · have ht : Tendsto (fun t => blockProductSum (momentCumulantSum (m t)) J) l (𝓝 (blockProductSum c J)) :=
      tendsto_finsetSum _ fun π _ => tendsto_finsetProd _ fun B hB => h B (π.nonempty_of_mem_parts hB)
    exact ht.congr fun t => blockProductSum_momentCumulantSum (m t) J.card J rfl hJ
  simp only [Finset.not_nonempty_iff_eq_empty.mp hJ, blockProductSum_empty, h0]; exact tendsto_const_nhds

theorem cluster (A : Finset α) (m : β → Finset α → ℝ) (h0 : ∀ t, m t ∅ = 1) (h : ∀ J : Finset α, J.Nonempty → ∃ c : ℝ,
    Tendsto (fun t => momentCumulantSum (m t) J) l (𝓝 c) ∧ ((J ∩ A).Nonempty → (J \ A).Nonempty → c = 0))
    (J : Finset α) : Tendsto (fun t => m t J - m t (J ∩ A) * m t (J \ A)) l (𝓝 0) := by
  choose! c hc hmix using h
  let p t B := m t (B ∩ A) * m t (B \ A)
  have hp0 (t) : p t ∅ = 1 := by simp [p,h0]
  have hp (B : Finset α) (hB : B.Nonempty) : Tendsto (fun t => momentCumulantSum (p t) B) l (𝓝 (c B)) := by
    by_cases hb : (B ∩ A).Nonempty ∧ (B \ A).Nonempty
    · have he t : momentCumulantSum (p t) B = 0 := by
        rw [← partitionCumulant_eq_momentCumulantSum]
        exact partitionCumulant_of_independent_groups A _ _ (h0 t) (h0 t) hb.1 hb.2
      simp only [he, hmix B hB hb.1 hb.2]; exact tendsto_const_nhds
    refine (hc B hB).congr fun t => ?_
    refine Finset.sum_congr rfl fun π _ => congrArg (_ * ·) (Finset.prod_congr rfl fun D hD => ?_)
    have hDB : D ⊆ B := π.le hD
    by_cases ha : B ⊆ A
    · have hd := hDB.trans ha
      simp only [p, Finset.inter_eq_left.mpr hd, Finset.sdiff_eq_empty_iff_subset.mpr hd, h0, mul_one]
    · have h : Disjoint B A := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp fun e => hb ⟨e, Finset.sdiff_nonempty.mpr ha⟩)
      have hd := Disjoint.mono_left hDB h
      simp only [p, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.sdiff_eq_self_of_disjoint hd, h0, one_mul]
  simpa only [sub_self] using (moment_limit m h0 c hc J).sub (moment_limit p hp0 c hp J)

theorem scaled_cumulant {n : ℕ} (σ : TupleFunctional) (X : SepTupleOfCard n) (b : ℝ) (J : Finset (Fin n)) :
    momentCumulantSum (fun D => b ^ D.card * evalOnMap σ ⟨D.card,sepRestrict X D⟩) J =
      b ^ J.card * connectedFn σ (sepRestrict X J) := by
  rw [momentCumulantSum_scale]; exact congrArg (_ * ·) (cumulant_sepRestrict (evalOnMap σ) X J).symm

theorem iterated_tendsto {a : β → ℝ} {f : β → ℕ → ℝ} {w : ℝ} (h : Tendsto a l (𝓝 w))
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (a i))) : Tendsto (fun p => f p.1 p.2) (l.curry atTop) (𝓝 w) := by
  refine tendsto_def.mpr fun s hs => mem_curry_iff.mpr ?_
  exact (h.eventually (eventually_mem_nhds_iff.mpr hs)).mono fun i hi => hf i hi

theorem limit_zero_of_iterated_bound {g : ℕ → ℝ} (h0 : ∀ i, 0 ≤ g i)
    {u : ℕ × ℕ → ℝ} (hu : Tendsto u (atTop.curry atTop) (𝓝 0)) (hle : ∀ p, g p.2 ≤ u p) : Tendsto g atTop (𝓝 0) := by
  have ht : Tendsto (fun p : ℕ × ℕ => g p.2) (atTop.curry atTop) (𝓝 0) := squeeze_zero (fun p => h0 p.2) hle hu
  exact fun s hs => (mem_curry_iff.mp (tendsto_def.mp ht s hs)).exists.choose_spec

theorem ae_subsequence [Fintype α] {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) (Z : ℕ → Finset α → Ξ → ℝ)
    (hi : ∀ i J, Integrable (fun ξ => (Z i J ξ)^2) μ) (hz : ∀ J, Tendsto (fun i => ∫ ξ, (Z i J ξ)^2 ∂μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ξ ∂μ, ∀ J, Tendsto (fun i => Z (s i) J ξ) atTop (𝓝 0) := by
  have hb (n : ℕ) : ∀ᶠ i in atTop, ∀ J, (∫ ξ, (Z i J ξ)^2 ∂μ) ≤ (1 / 2 : ℝ)^n :=
    eventually_all.2 fun J => (hz J).eventually (Iic_mem_nhds (by positivity))
  obtain ⟨s, hs, h⟩ := extraction_forall_of_eventually hb; refine ⟨s, hs, ae_all_iff.mpr fun J => ?_⟩
  have hsum := Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i => h i J) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  filter_upwards [decay_of_summable_integrals (fun i ξ => (Z (s i) J ξ)^2)
    (fun i => hi (s i) J) (fun _ _ => sq_nonneg _) hsum] with ξ he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using he.sqrt
end YangMills.Construction.AxialTransfer

namespace YangMills.Construction.AxialTransfer
open TestSpaces (SepTupleOfCard sepRestrict)
open SeparatedTuples LimitTheorem ReflectionPositivity FormProperties TupleForm TupleLists
open InfiniteLattice (AmbientSpace)
open TimeAxis (timeReflection upperHalfSpace)
variable {n : ℕ}
def lift (X : SepTupleOfCard n) (e : AmbientSpace ≃ₜ AmbientSpace) (he : ContDiff ℝ 1 e) : SepTupleOfCard n :=
  ⟨fun i => X.1 i ∘ e, fun i => ⟨(X.2.1 i).1.comp he, (X.2.1 i).2.1.comp_homeomorph e, Set.subset_univ _⟩,
    fun i j hij => Set.disjoint_of_subset (tsupport_comp_subset_preimage _ e.continuous)
    (tsupport_comp_subset_preimage _ e.continuous) ((X.2.2 hij).preimage e)⟩
def dy (X : SepTupleOfCard n) (i : ℕ) : SepTupleOfCard n :=
  lift X (Homeomorph.smulOfNeZero ((2 : ℝ) ^ i) (by positivity)) (by
    change ContDiff ℝ 1 (fun x : AmbientSpace => (2 : ℝ) ^ i • x)
    fun_prop)
def moved (X : SepTupleOfCard n) (v : AmbientSpace) : SepTupleOfCard n :=
  lift X (Homeomorph.subRight v) (by change ContDiff ℝ 1 (fun x : AmbientSpace => x - v); fun_prop)
def mirror (X : SepTupleOfCard n) : SepTupleOfCard n :=
  lift X ⟨⟨timeReflection,timeReflection,LatticeScalarProduct.timeReflection_involutive_apply,
    LatticeScalarProduct.timeReflection_involutive_apply⟩,LatticeScalarProduct.continuous_timeReflection,
    LatticeScalarProduct.continuous_timeReflection⟩ (by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i <;> simp [timeReflection] <;> fun_prop)

def Upper (X : SepTupleOfCard n) : Prop := ∀ i, tsupport (X.1 i) ⊆ upperHalfSpace
def half (X : SepTupleOfCard n) (h : Upper X) : Half :=
  ⟨toList ⟨n,X⟩, fun f hf => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact h i⟩

def up : AmbientSpace := Pi.single (3 : Fin 4) (1 : ℝ)
theorem upper_move (X : SepTupleOfCard n) : ∃ r : ℝ, ∀ t : ℕ, Upper (moved X ((r + t) • up)) := by
  choose R hR using fun i => ((X.2.1 i).2.1.isCompact).exists_bound_of_continuousOn
    (continuous_apply (3 : Fin 4) : Continuous (fun x : AmbientSpace => x 3)).continuousOn
  refine ⟨(∑ i, |R i|) + 1, @fun t i x hx => ?_⟩
  have hy := tsupport_comp_subset_preimage (X.1 i) (Homeomorph.subRight (((∑ i, |R i|) + 1 + t) • up)).continuous hx
  have hy' := hR i _ hy
  have hr := Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  change ‖(x - ((∑ i, |R i|) + 1 + t) • up) 3‖ ≤ R i at hy'; simp [up,Real.norm_eq_abs] at hy'
  change x 3 > 0; linarith [(abs_le.mp hy').1, le_abs_self (R i), Nat.cast_nonneg (α := ℝ) t]

theorem upper_dy {X : SepTupleOfCard n} (hX : Upper X) (i : ℕ) : Upper (dy X i) := by
  intro k x hx
  have hy := hX k (tsupport_comp_subset_preimage (X.1 k)
    (Homeomorph.smulOfNeZero ((2 : ℝ)^i) (by positivity) : AmbientSpace ≃ₜ AmbientSpace).continuous hx)
  change (2 : ℝ)^i * x 3 > 0 at hy; exact pos_of_mul_pos_right hy (by positivity)

theorem mirror_disjoint {X : SepTupleOfCard n} (hX : Upper X) (i j : Fin n) :
    Disjoint (tsupport ((mirror X).1 i)) (tsupport (X.1 j)) := by
  rw [Set.disjoint_left]; intro x hx hy
  have hleft := hX i (tsupport_comp_subset_preimage (X.1 i) LatticeScalarProduct.continuous_timeReflection hx)
  have hright := hX j hy; change timeReflection x 3 > 0 at hleft
  change x 3 > 0 at hright; simp [timeReflection] at hleft; linarith

def pair (X : SepTupleOfCard n) (h : Upper X) : SepTupleOfCard (n+n) :=
  ⟨Fin.append (mirror X).1 X.1, fun a => by
    induction a using Fin.addCases with
    | left i => simpa only [Fin.append_left, Fin.append_right] using (mirror X).2.1 i
    | right j => simpa only [Fin.append_left, Fin.append_right] using X.2.1 j,
    fun a b e => by
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j => simpa only [Fin.append_left, Fin.append_right] using (mirror X).2.2 (show i ≠ j from fun hj => e (by rw [hj]))
      | right j => simpa only [Fin.append_left, Fin.append_right] using mirror_disjoint h i j
    | right i =>
      induction b using Fin.addCases with
      | left j => simpa only [Fin.append_left, Fin.append_right] using (mirror_disjoint h j i).symm
      | right j => simpa only [Fin.append_left, Fin.append_right] using X.2.2 (show i ≠ j from fun hj => e (by rw [hj]))⟩

theorem mirror_push (X : SepTupleOfCard n) : push timeReflection (toList ⟨n,X⟩) = toList ⟨n,mirror X⟩ := by
  have he : pushList timeReflection (toList ⟨n,X⟩).1 = (toList ⟨n,mirror X⟩).1 := by
    change pushList timeReflection (List.ofFn X.1) = List.ofFn (mirror X).1
    rw [pushList,LatticeScalarProduct.invMap_timeReflection,List.map_ofFn]; rfl
  have h : IsDisjointlySupported (pushList timeReflection (toList ⟨n,X⟩).1) := he.symm ▸ (toList ⟨n,mirror X⟩).2
  rw [push,dif_pos h]; exact Subtype.ext he

theorem moved_eval {σ : TupleFunctional} (h : TupleSymmetries σ) (X : SepTupleOfCard n) (v : AmbientSpace) :
    evalOnMap σ ⟨n,moved X v⟩ = evalOnMap σ ⟨n,X⟩ := by
  unfold evalOnMap; rw [← h.translate v (toList ⟨n,X⟩)]; congr 1
  have he : pushList (translate v) (toList ⟨n,X⟩).1 = (toList ⟨n,moved X v⟩).1 := by
    rw [pushList_translate]; change (List.ofFn X.1).map _ = List.ofFn (moved X v).1
    rw [List.map_ofFn]; rfl
  have ht : IsDisjointlySupported (pushList (translate v) (toList ⟨n,X⟩).1) := he.symm ▸ (toList ⟨n,moved X v⟩).2
  rw [push,dif_pos ht]; exact Subtype.ext he.symm

theorem mirror_eval {σ : TupleFunctional} (h : TupleSymmetries σ) (X : SepTupleOfCard n) (hx : Upper X) :
    evalOnMap σ ⟨n,mirror X⟩ = evalOnMap σ ⟨n,X⟩ := by
  have H := h.positive.isHermitianForm (spanBasisIn upperHalfSpace (half X hx))
    (spanBasisIn upperHalfSpace ⟨SepTuple.nil, nil_mem_supportedIn _⟩)
  simp only [reflectionForm_spanBasisIn, push_nil, nil_juxt, juxt_nil, half, mirror_push] at H
  simpa [evalOnMap] using (congrArg Complex.re H).symm

theorem pair_cross (X : SepTupleOfCard n) (hx : Upper X) : cross (half X hx) (half X hx) = toList ⟨_,pair X hx⟩ := by
  have he : (toList ⟨_,pair X hx⟩).1 = (toList ⟨n,mirror X⟩).1 ++ (toList ⟨n,X⟩).1 := List.ofFn_fin_append _ _
  have hdis : IsDisjointlySupported ((toList ⟨n,mirror X⟩).1 ++ (toList ⟨n,X⟩).1) := he ▸ (toList ⟨_,pair X hx⟩).2
  have hc : SepTuple.Composable (toList ⟨n,mirror X⟩) (toList ⟨n,X⟩) := fun f hf g hg =>
    (List.pairwise_append.mp hdis.2).2.2 f hf g hg
  simp only [cross,half,mirror_push]; exact Subtype.ext ((SepTuple.juxt_val hc).trans he.symm)

def leftGroup (n : ℕ) := Finset.univ.map (Fin.castAddEmb n : Fin n ↪ Fin (n+n))
def rightGroup (n : ℕ) := Finset.univ.map (Fin.natAddEmb n : Fin n ↪ Fin (n+n))
theorem left_right (n : ℕ) : Finset.univ \ leftGroup n = rightGroup n := by
  ext i; refine ⟨fun hi => ?_, fun hi => ?_⟩
  · induction i using Fin.addCases with
    | left i => exact ((Finset.mem_sdiff.mp hi).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
    | right i => exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hj => ?_⟩
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hj
    have he : k.val = n + j.val := congrArg Fin.val hk; omega

theorem restrict_eq {m : ℕ} (X : SepTupleOfCard n) (e : Fin m ↪ Fin n) (he : StrictMono e) (Y : SepTupleOfCard m)
    (h : ∀ i, X.1 (e i) = Y.1 i) : (⟨_,sepRestrict X (Finset.univ.map e)⟩ : TestSpaces.SepTuple) = ⟨_,Y⟩ := by
  have hc : (Finset.univ.map e).card = m := by simp
  refine TestSpaces.sepTuple_ext _ _ hc fun k => ?_
  have hk : (Finset.univ.map e).orderEmbOfFin rfl k = e (Fin.cast hc k) :=
    (congrFun (Finset.orderEmbOfFin_unique (s := Finset.univ.map e) rfl
      (f := fun i => e (Fin.cast hc i)) (fun _ => Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (fun _ _ h => he h)) k).symm
  simp only [sepRestrict, SchwingerFunctions.restrictTuple, hk, h]

variable (X : SepTupleOfCard n) (hx : Upper X)
theorem restrict_left : (⟨_,sepRestrict (pair X hx) (leftGroup n)⟩ : TestSpaces.SepTuple) = ⟨_,mirror X⟩ :=
  restrict_eq _ _ (fun _ _ h => h) _ (fun i => by change Fin.append _ _ (Fin.castAdd n i) = _; simp)
theorem restrict_right : (⟨_,sepRestrict (pair X hx) (rightGroup n)⟩ : TestSpaces.SepTuple) = ⟨_,X⟩ :=
  restrict_eq _ _ (fun i j h => by
    change n + i.val < n + j.val
    omega) _ (fun i => by change Fin.append _ _ (Fin.natAdd n i) = _; exact Fin.append_right _ _ _)
end YangMills.Construction.AxialTransfer
