import YangMills.ConstantLinks.ModeCellMotion
import YangMills.ConstantLinks.QuietCellJet

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open scoped Topology Matrix.Norms.L2Operator
open Filter Tower PeriodicLattice Matrices TheStatementsProvedTogether
open RankTransport Choices Helix.Uniform Tube BlockPaths
variable {L n k : ℕ}
local notation "M" => ComplexMatrix2

namespace Action
open YangMills.Construction.RunningCouplingSlope.SmoothChain (Piece value split_action)
open GaugeChangeHessian FibreActionProof CompactPointChain

section
open Quiet.Orbit
open scoped Classical

/-! The physical action Hessian is a sum of second variations of site terms. -/
def site (L k n : ℕ) : Piece L k n → FourTorus L n
  | .inl c => c.origin.val
  | .inr z => z.2.1.source.val

def variation (a : ℝ) (X : ChainPoint L n k) (z : Top.MotionData L n k) (c : Piece L k n) :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => value a (Top.motion X z.1 (s+t : ℝ)) c) 0) 0

theorem split_second [NeZero L] (a : ℝ) {X : ChainPoint L n k} (hX : IsCompactValued X) (ξ : LevelForms L n k) :
    actionPart a X ξ = ∑ᶠ c, variation a X (Top.direction X ξ) c := by
  let _ : Fintype (Piece L k n) := Fintype.ofFinite _
  let F c := pullChart (fun w => value a (ofCoordinates w) c) (toCoordinates X)
  have hf (c) : ContDiffAt ℝ 2 (F c) 0 := contDiffAt_pullChart ((smooth_coordinates hX 2).piece a c)
  have he : pullChart (chainActionCoords a) (toCoordinates X) = fun x => ∑ c, F c x := funext fun x => by
    simp only [F,pullChart,chainActionCoords,split_action,finsum_eq_sum_of_fintype]
  rw [actionPart, leftSecondDeriv_eq_hessian hX, he, LocalDensityCoefficient.secondDeriv_sum Finset.univ F
    (fun c _ => hf c), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [variation,Top.direction,Top.motion_form, ← FibreActionProof.ofCoordinates_expChart,map_add,map_smul]
  exact (Calculus.hasDerivAt_iterated_directional (hf c) (toAlgebraValues ξ) (toAlgebraValues ξ)).deriv.symm
end

section
variable {j : ℕ}

/-! The action and the multiplier read the same finite family of layer motions. -/
def pieces (a : ℝ) (L k : ℕ) (t : Choices (Input L k → M)) : Choices (Input L k × ℂ → ℝ) :=
  let F := Top.layers L k t
  let s := ((F 0).paths 4).map fun f w => 1 - (1/2) * (ComplexMatrix2.fullTrace (f w)).re
  let r := casesOf fun i : Fin k => (meanSet L (F i)).pair (twistSet (noiseSet L k) t)
    (fun f g w => a * ((((f w).det ^ (1/2:ℂ)).re) * traceDefect (g w)))
  ⟨s.vals ∪ r.vals,s.fin.union r.fin⟩

def profiles (a : ℝ) (L k : ℕ) (t : Choices (Input L k → M)) : Choices (Input L k → ℝ) :=
  (pieces a L k t).map fun f w => deriv (fun s : ℝ => deriv (fun r : ℝ => f (w,(s+r : ℝ))) 0) 0

theorem profile (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {t : Choices (Input L k → M)}
    {u : Input L k → Top.MotionData L n k} (hu : Top.Profile u t) (a : ℝ) (c : Piece L k n) :
    (fun w => variation a (cellPoint hL hn w) (u w) c) ∈ profiles a L k t := by
  let Y (p : Input L k × ℂ) := Top.motion (cellPoint hL hn p.1) (u p.1).1 p.2
  have hY (j : ℕ) (hj : j ≤ k) (b : Tower.Edge L n k j) : (fun w => levelField (Y w) j b) ∈ Top.layers L k t j :=
    Top.layer_mem hL hn hu.field hj b
  refine ⟨(fun w => value a (Y w) c), ?_, rfl⟩; rcases c with c|⟨i,c⟩
  · have hm := CellMove.path_mem (s := Top.layers L k t 0) (U := fun w => levelField (Y w) 0)
      (hY 0 (Nat.zero_le k)) c.boundaryBonds (m := 4) le_rfl
    exact Or.inl ⟨_, hm, rfl⟩
  have h : (fun w => (Y w).noise i c) ∈ twistSet (noiseSet L k) t :=
    Or.inl ⟨((fun w => (cellPoint hL hn w).noise i c),(fun w => (u w).1.2 i c.1)),
      ⟨noise_mem hL hn i c,hu.field.noise i c⟩,rfl⟩
  have hm := CellMove.mean_mem (s := Top.layers L k t i) (U := fun w => levelField (Y w) i) hL hn i.isLt
    (hY i i.isLt.le) c
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, (_, _), ⟨hm, h⟩, rfl⟩)

/-! Locality of the nonlinear exponential perturbation. A perturbation
outside the recursively defined cell window leaves the corresponding
positive output unchanged for every value of the perturbation. -/
structure Single (y : FourTorus L n) (ξ η : LevelValues L n k) : Prop where
  fine : ∀ c : PositiveEdge L n k 0, y ≠ c.1.source.val → ξ.1 c.1 = η.1 c.1
  noise : ∀ i : Fin k, ∀ c : PositiveEdge L n k (i+1), y ≠ c.1.source.val → ξ.2 i c.1 = η.2 i c.1

variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
  {X : ChainPoint L n k} {ξ η : LevelValues L n k} {y : FourTorus L n} {t : ℂ}

theorem reversed (X : ChainPoint L n k) (ξ : LevelValues L n k)
    (hj : j ≤ k) (b : Tower.Edge L n k j) (hb : ¬ b.IsPositivelyOriented) :
    levelField (Top.motion X ξ t) j b = (levelField (Top.motion X ξ t) j b.opposite)⁻¹ := by
  cases j with
  | zero =>
    simp only [levelField,Top.motion,expTwist,Pi.smul_apply,if_neg hb,if_pos (Bond.opposite_isPositivelyOriented hb)]
  | succ i => exact ChainActionFibreSmooth.levelField_succ_of_not_pos _ hj hb

def EqualOn (y : FourTorus L n) (X : ChainPoint L n k) (ξ η : LevelValues L n k) (t : ℂ) (j : ℕ) :=
  ∀ c : PositiveEdge L n k j, Away (reach L k j) y c.1.source.val →
    levelField (Top.motion X ξ t) j c.1 = levelField (Top.motion X η t) j c.1

include hL hn

theorem mean_local (hj : j < k) (h : EqualOn y X ξ η t j)
    (c : PositiveEdge L n k (j+1)) (hc : Away (reach L k (j+1)) y c.1.source.val) :
    contourMean (levelField (Top.motion X ξ t) j) c.1 = contourMean (levelField (Top.motion X η t) j) c.1 := by
  obtain ⟨⟨μ,v⟩,rfl⟩ := (axisIndex hL hj).surjective c
  let u := v.toSublattice (levelDepth k j)
  have hp : Paired u u (levelField (Top.motion X ξ t) j) (levelField (Top.motion X η t) j) := by
    refine Paired.of_forward hL hn hj (reversed (t:=t) X ξ hj.le) (reversed (t:=t) X η hj.le) ?_
    exact fun z hz ν => h (axisIndex hL hj.le (ν,_)) (next_away hc hL.pos hz)
  exact hp.mean hL hn hj v v μ

theorem levels_local (h : Single y ξ η) (X : ChainPoint L n k) (t : ℂ) : ∀ j ≤ k, EqualOn y X ξ η t j := by
  intro i
  induction i with
  | zero =>
    intro _ c hc; simp only [levelField,Top.motion,expTwist,Pi.smul_apply,if_pos c.2,h.fine c (reach_ne hc)]
  | succ i ih =>
    intro hi c hc; have he := mean_local hL hn hi (ih (Nat.le_of_succ_le hi)) c hc
    simp only [TransportLocality.levelField_positive _ hi c.2,normalizedMean,meanRadius,he]
    simp only [Top.motion,h.noise ⟨i,hi⟩ c (reach_ne hc : y ≠ c.1.source.val)]
end

/-! One finite set of displacements contains every site that can
contribute to a mixed action variation, in both row and column. -/
def domain (L k : ℕ) : Shifts L :=
  let S := casesOf fun j : Fin (k+1) => reach L k j.val
  let U := allOf fun μ : Fin 4 => fun n : ℕ => (unitStep L n (levelDepth k 0) μ).val
  ⟨S.vals ∪ U.vals,S.fin.union U.fin⟩

theorem range_away {j : ℕ} (hj : j ≤ k) {p x : FourTorus L n} (h : Away (domain L k) p x) : Away (reach L k j) p x :=
  fun g hg => h g (Or.inl (fromCase (fun j : Fin (k+1) => reach L k j.val) ⟨j,Nat.lt_succ_of_le hj⟩ hg))

theorem range_step {x : Vertex L n k 0} {p : FourTorus L n} (h : Away (domain L k) p x.val) (μ : Fin 4) :
    p ≠ (x + unitStep L n (levelDepth k 0) μ).val := fun he => by
  apply h _ (Or.inr (fromAll (fun μ : Fin 4 => fun n : ℕ => (unitStep L n (levelDepth k 0) μ).val) μ))
  rw [he,AddSubgroup.coe_add,add_sub_cancel_left]

theorem face_local (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {y : FourTorus L n} {ξ η : LevelValues L n k} (h : Single y ξ η)
    (X : ChainPoint L n k) (t : ℂ) (c : Tower.Face L n k 0) (hc : Away (domain L k) y c.origin.val) :
    plaquetteCost (Top.motion X ξ t).fine c = plaquetteCost (Top.motion X η t).fine c := by
  have hf (x : Vertex L n k 0) (hx : y ≠ x.val) (μ : Fin 4) : ξ.1 (Bond.forwardFrom x μ) = η.1 (Bond.forwardFrom x μ) :=
    h.fine ⟨Bond.forwardFrom x μ,TrivialFieldSmoothingStep.forwardFrom_pos _ _⟩ hx
  have hy := reach_ne (range_away (Nat.zero_le k) hc)
  simp only [plaquetteCost,Top.motion,Pi.smul_apply,Wilson.twisted_face hL hn,
    hf c.origin hy,hf _ (range_step hc c.firstAxis),hf _ (range_step hc c.secondAxis)]

theorem local_value (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {y : FourTorus L n}
    {ξ η : LevelValues L n k} (h : Single y ξ η) (a : ℝ) (X : ChainPoint L n k) (t : ℂ) (c : Piece L k n)
    (hc : Away (domain L k) y (site L k n c)) : value a (Top.motion X ξ t) c = value a (Top.motion X η t) c := by
  rcases c with c|⟨u,c⟩
  · exact face_local hL hn h X t c hc
  change Away (domain L k) y c.1.source.val at hc
  have ht : Away (reach L k (u.val+1)) y c.1.source.val := range_away (Nat.succ_le_of_lt u.isLt) hc
  have he := mean_local hL hn u.isLt (levels_local hL hn h X t _ u.isLt.le) c ht
  simp only [value,meanRadius,he]; simp only [Top.motion,h.noise u c (reach_ne ht)]

def tag : Piece L k n → (Fin 4 × Fin 4) ⊕ (Fin k × Fin 4)
  | .inl c => .inl (c.firstAxis,c.secondAxis)
  | .inr z => .inr (z.1,z.2.property.choose)

theorem count : CountSite (domain L k) (site L k) := by
  refine ⟨(domain L k).vals.ncard * Fintype.card ((Fin 4 × Fin 4) ⊕ (Fin k × Fin 4)),?_⟩
  intro n _ x; refine index_sparse (domain L k) (fun i => x - site L k n i) tag (@fun i j h ht => ?_)
  have hp : site L k n i = site L k n j := by simpa using congrArg (x-·) h
  rcases i with a|⟨i,a⟩ <;> rcases j with b|⟨j,b⟩ <;>
    simp only [tag,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at ht
  · exact congrArg Sum.inl (Plaquette.ext (Subtype.ext hp) ht.1 ht.2)
  obtain ⟨rfl,he⟩ := ht; rw [edge_tag (a := a) (b := b) hp he]
end Action

namespace Top
open Matrix Quiet

section
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {p : FourTorus L n} (x : ChainPoint L n k)

/-! The motion of a single input spike cannot affect a top link outside
the recursively enlarged contour window. This is an equality of curves,
so both derivatives agree without analytic assumptions. -/
structure AtSite (p : FourTorus L n) (a : MotionData L n k) : Prop where
  field : Action.Single p a.1 0
  drift : ∀ y : Vertex L n k k, Away (reach L k k) p y.val → a.2 y = 0

theorem AtSite.add {a : MotionData L n k} (ha : AtSite p a) (b : MotionData L n k) : Action.Single p (b.1+a.1) b.1 := by
  refine ⟨@fun e he => ?_, @fun i e he => ?_⟩
  · simp only [Prod.fst_add,Pi.add_apply,ha.field.fine e he,Prod.fst_zero,Pi.zero_apply,add_zero]
  · simp only [Prod.snd_add,Pi.add_apply,ha.field.noise i e he,Prod.snd_zero,Pi.zero_apply,add_zero]

include hL hn in
theorem variation_eq {a : MotionData L n k} (ha : AtSite p a)
    (x : ChainPoint L n k) (b : MotionData L n k) (c : PositiveEdge L n k k)
    (hc : Away (totalReach L k k) p c.1.source.val) : variation x (b+a) c = variation x b c := by
  obtain ⟨hs,ht⟩ := away_endpoints hL c hc
  have hm (t : ℂ) := Action.levels_local hL hn (ha.add b) x t k le_rfl c hs
  simp only [variation,Prod.fst_add,Prod.snd_add,Pi.add_apply,ha.drift _ hs,ha.drift _ ht, add_zero,hm]

theorem variation_zero (c : PositiveEdge L n k k) : variation x 0 c = 0 := by
  simp only [variation,relative,motion,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,smul_zero]
  exact deriv_const (0 : ℝ) (_ : M)

/-! Pointwise profile and support of each contribution to the multiplier
Hessian, indexed by one top link. -/
def sources (L k : ℕ) : Choices (Input L k → M) :=
  allOf fun b : Fin 4 × FlatMode.Alias (L^(k-k)) => fun w : Input L k => (w.2.2 b.1 b.2).val

def cost (a b : M) := (ComplexMatrix2.halfTrace (a*b)).re

theorem source_mem (c : PositiveEdge L n k k) :
    (fun w : Input L k => (extendCell hL hn k w.2).2.val c.1) ∈ sources L k := by
  obtain ⟨⟨μ,y⟩,rfl⟩ := (axisIndex hL (le_refl k)).surjective c
  obtain ⟨⟨b,r⟩,rfl⟩ := (cellSite hL hn (le_refl k)).surjective y
  exact ⟨(μ,b),funext fun w => (extend_multiplier hL hn w.2 μ b r).symm⟩
end

section
variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) (i j : LevelFormIndex L n k) (X : ChainPoint L n k)

/-! Realize the multiplier polarization using two Pauli spikes
and their induced top drifts. Drift linearity is only required at the
evaluation point. -/
def directionSet (L k : ℕ) : Choices (Input L k → Matrices.ComplexMatrix2) :=
  let a := spikeSet (Input L k); let b := driftSet L k k
  ⟨a.vals ∪ b.vals,a.fin.union b.fin⟩

theorem direction_profile : Profile (fun w => direction (cellPoint hL hn w) (spike P i)) (directionSet L k) := by
  refine ⟨⟨?_,?_⟩,fun y => Or.inr (drift_mem hL hn P i le_rfl y)⟩
  · exact fun c => Or.inl (tangent_mem hL hn P i (Nat.zero_le _) c)
  · refine @fun r c => Or.inl ?_
    simp only [direction,formValues,spike_part]; exact ⟨(fun a => decide (Sum.inr ⟨r,(a,c)⟩ = i)),rfl⟩

include hL hn in
theorem direction_site : AtSite (inputSite i) (direction X (spike P i)) :=
  ⟨⟨fun c h => base_zero P i c h, fun r c h => part_zero P i r c h⟩,drift_zero hL hn P i X le_rfl⟩
end

open Quiet.Orbit
variable [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)

include hk in
/-- Polarize a sum of local second variations. At a compact point the drift
is linear. Away from a spike the entire motion is unchanged, so the
polarized contribution vanishes even where we do not assume smoothness. -/
theorem bound_of_motion {ι : ℕ → Type} [∀ n, Finite (ι n)]
    {Q : Part L k} {S : Shifts L} {site : ∀ n, ι n → FourTorus L n}
    (hf : ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n, IsCompactValued (cellPoint hL hn w))
    (hr : PolarRegular hL k Q) (hc : CountSite S site)
    (A : ∀ {n}, ChainPoint L n k → edgeFormSpace L n k k → MotionData L n k → ι n → ℝ)
    (B : Choices (Input L k → ComplexMatrix2) → Choices (Input L k → ℝ))
    (heval : ∀ {n} (X : ChainPoint L n k) p, IsCompactValued X →
      IsChainDriftMap X (chainDriftMap X) → ∀ ξ, Q X p ξ = ∑ᶠ c, A X p (direction X ξ) c)
    (hmem : ∀ {n} (hn : 0 < n) {t} {u : Input L k → MotionData L n k}, Profile u t →
      ∀ c, (fun w => A (cellPoint hL hn w) (extendCell hL hn k w.2).2 (u w) c) ∈ B t)
    (hzero : ∀ {n} (X : ChainPoint L n k) p c, A X p 0 c = 0)
    (hstep : ∀ {n} (hn : 0 < n) {x} {u : MotionData L n k}, AtSite x u →
      ∀ X p (v : MotionData L n k) c, Away S x (site n c) → A X p (v+u) c = A X p v c) :
    PolarBound hL k Q := by
  let t := directionSet L k
  let T := ((B (t.pair t (· + ·))).pair (B t) (· - ·)).pair (B t) fun p q w => (p w - q w)/2
  apply polar_bound hr hc (T:=T)
  refine ⟨{w : Input L k | ∀ n, ∀ hn : 0 < n, IsCompactValued (cellPoint hL hn w)},hf,?_⟩
  intro n hn _ _ _ P i j; let X : Input L k → ChainPoint L n k := cellPoint hL hn
  let p := fun w : Input L k => (extendCell hL hn k w.2).2
  let u := fun l w => direction (X w) (spike P l)
  let g (c : ι n) (w : Input L k) :=
    (A (X w) (p w) (u i w + u j w) c - A (X w) (p w) (u i w) c - A (X w) (p w) (u j w) c) / 2
  refine ⟨g,?_,?_,?_⟩
  · intro c; have hi : Profile (u i) t := direction_profile hL hn P i
    have hj : Profile (u j) t := direction_profile hL hn P j
    have h : Profile (fun w => u i w + u j w) (t.pair t (· + ·)) :=
      ⟨⟨fun b => fromPair (· + ·) (hi.field.fine b) (hj.field.fine b),
        fun r b => fromPair (· + ·) (hi.field.noise r b) (hj.field.noise r b)⟩,
        fun y => fromPair (· + ·) (hi.drift y) (hj.drift y)⟩
    exact fromPair (fun a b w => (a w - b w)/2) (fromPair (· - ·) (hmem hn h c) (hmem hn hi c)) (hmem hn hj c)
  · intro c h; funext w
    have erase (l) (h : Away S (inputSite l) (site n c)) (v) : A (X w) (p w) (v+u l w) c = A (X w) (p w) v c :=
      hstep hn (direction_site hL hn P l (X w)) (X w) (p w) v c h
    have hz (l) (h : Away S (inputSite l) (site n c)) : A (X w) (p w) (u l w) c = 0 := by
      simpa only [zero_add,hzero] using erase l h 0
    rcases h with h|h
    · simp only [g,Pi.zero_apply,add_comm (u i w),erase i h,hz i h,sub_zero,sub_self,zero_div]
    · simp only [g,Pi.zero_apply,erase j h,hz j h,sub_self,zero_div]
  · intro w hw; change ∀ m, ∀ hm : 0 < m, IsCompactValued (cellPoint hL hm w) at hw
    have hx : IsCompactValued (X w) := hw n hn
    have hD := (chain_maps_at_compact_point L hL k n hk hn _ hx).drift_spec
    have hs : direction (X w) (spike P i + spike P j) = u i w + u j w := by
      suffices hd : chainDrift (X w) (spike P i + spike P j) k =
          chainDrift (X w) (spike P i) k + chainDrift (X w) (spike P j) k from Prod.ext rfl hd
      rw [← hD (_ + _),← hD (spike P i),← hD (spike P j),map_add,Submodule.coe_add]
    let _ : Fintype (ι n) := Fintype.ofFinite _
    change polar P (Q (X w) (p w)) i j = _
    simp only [polar,Matrix.of_apply,heval (X w) (p w) hx hD,hs,finsum_eq_sum_of_fintype,
      ← Finset.sum_sub_distrib,Finset.sum_div] <;> rfl

def site (L k n : ℕ) (c : PositiveEdge L n k k) := c.1.source.val
end Top

variable [NeZero L]

theorem action_bound_of_facts (a : ℝ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
    (hf : ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n, IsCompactValued (cellPoint hL hn w)) :
    PolarBound hL k (fun {_} X _ => actionPart a X) := by
  refine Top.bound_of_motion hL hk (ι := SmoothChain.Piece L k) hf
    (action_regular hL hk a) (Action.count (k:=k)) (fun {_} X _ => Action.variation a X) (Action.profiles a L k)
    (fun {_} _ _ hx _ => Action.split_second a hx) (fun {_} hn {_} {_} hu => Action.profile hL hn hu a) ?_ ?_
  · intro n X p c; simp only [Action.variation,Top.motion,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,smul_zero]
    exact deriv_const (0 : ℝ) (_ : ℝ)
  · intro n hn x u hu X p v c hc; have he (t : ℂ) := Action.local_value hL hn (hu.add v) a X t c hc
    simp only [Action.variation,Prod.fst_add,he]

theorem top_bound_of_facts (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hf : ∀ᶠ w : Input L k in 𝓝 0,
    ∀ n : ℕ, ∀ hn : 0 < n, IsCompactValued (cellPoint hL hn w)) : PolarBound hL k (fun {_} X p => topPart X p) := by
  let s := totalReach L k k
  have hc : CountSite s (Top.site L k) := ⟨s.vals.ncard * 4,fun _ _ y => top_bare_sparse k s y⟩
  refine Top.bound_of_motion hL hk (ι := fun n => PositiveEdge L n k k) hf
    (top_regular hL hk) hc (fun {_} X p u c => Top.cost (p.val c.1) (Top.variation X u c))
    (fun t => (Top.sources L k).pair (Top.variations L k t) (fun f g w => Top.cost (f w) (g w))) ?_ ?_ ?_ ?_
  · intro n X p _ hD ξ; let _ : Fintype (PositiveEdge L n k k) := Fintype.ofFinite _
    simp only [topPart,traceFinsumPairing,restrictToPositiveEdges,finsum_eq_sum_of_fintype,
      Complex.re_sum,Top.variation_form X hD] <;> rfl
  · exact fun {n} hn {t u} hu c => ⟨(_, _), ⟨Top.source_mem hL hn c, Top.variation_mem hL hn hu c⟩, rfl⟩
  · intro n X p c; simp [Top.variation_zero,Top.cost,ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace]
  · intro n hn x u hu X p v c h; rw [Top.variation_eq hL hn hu X v c h]
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove
end
