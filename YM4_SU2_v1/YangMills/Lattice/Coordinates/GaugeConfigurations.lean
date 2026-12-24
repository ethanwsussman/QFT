import YangMills.Lattice.Coordinates.PeriodicLattices
import YangMills.Lattice.GaugeGroup.SpecialUnitaryTwo
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace YangMills.Construction.PeriodicLattice
open YangMills.Construction.Matrices
variable {L m : ℕ} {j : ℤ}
instance instCountableSite : Countable (Site L m j) := by
  suffices hsurj : Function.Surjective (fun n : Fin 4 → ℤ =>
      (⟨fun μ => (((n μ : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m)), ⟨n, fun _ => rfl⟩⟩ :
        Site L m j)) from hsurj.countable
  rintro ⟨x, n, hn⟩; exact ⟨n, Subtype.ext (funext fun μ => (hn μ).symm)⟩
instance instCountableBond : Countable (Bond L m j) := by
  suffices hinj : Function.Injective (fun e : Bond L m j => (e.source, e.target)) from hinj.countable
  · exact @fun e e' he => Bond.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
def IsReversalClosed (S : Set (Bond L m j)) : Prop := ∀ e ∈ S, e.opposite ∈ S
def IsGaugeField (G : Set ComplexMatrix2) (S : Set (Bond L m j)) (U : Bond L m j → ComplexMatrix2) : Prop :=
  (∀ e ∈ S, U e ∈ G) ∧ ∀ e ∈ S, U e.opposite = (U e)⁻¹
abbrev compactGaugeGroup : Set ComplexMatrix2 := (ComplexMatrix2.specialUnitary : Set ComplexMatrix2)
abbrev complexGaugeGroup : Set ComplexMatrix2 := ComplexMatrix2.unitDeterminant
def compactGaugeFields (L m : ℕ) (j : ℤ) : Set (Bond L m j → ComplexMatrix2) :=
  {U | IsGaugeField compactGaugeGroup univ U}
abbrev gaugeFieldsAtLevel (L m K k : ℕ) : Set (BondAtLevel L m K k → ComplexMatrix2) :=
  compactGaugeFields L m (levelDepth K k)
abbrev PositivelyOrientedBond (L m : ℕ) (j : ℤ) : Type := {e : Bond L m j // e.IsPositivelyOriented}
def gaugeFieldOfPositive (g : PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary)
    (e : Bond L m j) : ComplexMatrix2 :=
  open Classical in
  if he : e.IsPositivelyOriented then (g ⟨e, he⟩ : ComplexMatrix2)
  else if he' : e.opposite.IsPositivelyOriented then ((g ⟨e.opposite, he'⟩ : ComplexMatrix2))⁻¹
  else 1
def gaugeFieldHaar (L m : ℕ) (j : ℤ) : Measure (PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary) :=
  ComplexMatrix2.haarPi (PositivelyOrientedBond L m j)
def trivialGaugeField : Bond L m j → ComplexMatrix2 := fun _ => 1
def pathHolonomy (U : Bond L m j → ComplexMatrix2) (γ : List (Bond L m j)) : ComplexMatrix2 := (γ.map U).prod
theorem pathHolonomy_mem_submonoid (H : Submonoid ComplexMatrix2)
    {U : Bond L m j → ComplexMatrix2} {γ : List (Bond L m j)} (hU : ∀ b ∈ γ, U b ∈ H) : pathHolonomy U γ ∈ H := by
  refine Submonoid.list_prod_mem H fun M hM => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hM; exact hU b hb
theorem pathHolonomy_det_eq_one_of_factors {U : Bond L m j → ComplexMatrix2} {γ : List (Bond L m j)}
    (hU : ∀ b ∈ γ, (U b).det = 1) : (pathHolonomy U γ).det = 1 := by
  let det : ComplexMatrix2 →* ℂ := Matrix.detMonoidHom
  exact (MonoidHom.mem_mker (f := det)).mp (pathHolonomy_mem_submonoid _
    (fun b hb => (MonoidHom.mem_mker (f := det)).mpr (hU b hb)))
def plaquetteHolonomy (U : Bond L m j → ComplexMatrix2) (P : Plaquette L m j) : ComplexMatrix2 :=
  pathHolonomy U P.boundaryBonds
def IsGaugeMap (G : Set ComplexMatrix2) (g : Site L m j → ComplexMatrix2) : Prop := ∀ x, g x ∈ G
def gaugeTransform (g : Site L m j → ComplexMatrix2) (U : Bond L m j → ComplexMatrix2) : Bond L m j → ComplexMatrix2 :=
  fun e => g e.source * U e * (g e.target)⁻¹
theorem pathHolonomy_gaugeTransform_of_isUnit (U : Bond L m j → ComplexMatrix2) (u : Site L m j → ComplexMatrix2)
    (γ : List (Bond L m j)) : ∀ x y, IsBondPathFromTo γ x y → IsUnit (u x).det → (∀ b ∈ γ, IsUnit (u b.target).det) →
      pathHolonomy (gaugeTransform u U) γ = u x * pathHolonomy U γ * (u y)⁻¹ := by
  induction γ with
  | nil =>
    intro x y hpath hx _; obtain rfl : x = y := hpath
    simpa only [pathHolonomy, List.map_nil, List.prod_nil, mul_one] using (Matrix.mul_nonsing_inv (u x) hx).symm
  | cons b γ ih =>
    intro x y hpath hx hb; obtain ⟨rfl, htail⟩ := hpath
    have htarget := hb b (List.mem_cons_self ..)
    change gaugeTransform u U b * pathHolonomy (gaugeTransform u U) γ = u b.source * (U b * pathHolonomy U γ) * (u y)⁻¹
    rw [ih b.target y htail htarget (fun c hc => hb c (List.mem_cons_of_mem _ hc))]
    have cancel (X : ComplexMatrix2) : (u b.target)⁻¹ * (u b.target * X) = X := by
      rw [← mul_assoc, Matrix.nonsing_inv_mul _ htarget, one_mul]
    simp only [gaugeTransform, mul_assoc, cancel]
def Site.toSublattice (y : Site L m j) (j' : ℤ) : Site L m j' :=
  Classical.epsilon fun x : Site L m j' => (x : FourTorus L m) = y
def restrictGaugeMap {K k : ℕ} (n : ℕ) (g : SiteAtLevel L m K k → ComplexMatrix2) :
    SiteAtLevel L m K n → ComplexMatrix2 := fun x => g (x.toSublattice (levelDepth K k))
def IsBondForm (V : Set ComplexMatrix2) (A : Bond L m j → ComplexMatrix2) : Prop :=
  (∀ e : Bond L m j, e.IsPositivelyOriented → A e ∈ V) ∧ ∀ e : Bond L m j, A e.opposite = -A e
def bondFormSumAlong (A : Bond L m j → ComplexMatrix2) (γ : List (Bond L m j)) : ComplexMatrix2 := (γ.map A).sum
abbrev compactLieAlgebra : Set ComplexMatrix2 := (ComplexMatrix2.hermitianTraceless : Set ComplexMatrix2)
def expTwist (A U : Bond L m j → ComplexMatrix2) : Bond L m j → ComplexMatrix2 :=
  open Classical in
  fun e => if e.IsPositivelyOriented then ComplexMatrix2.matExp (Complex.I • A e) * U e
    else (ComplexMatrix2.matExp (Complex.I • A e.opposite) * U e.opposite)⁻¹
namespace OrientedLinks
variable {E : Type*} (P : E → Prop) (rev : E → E) (f : E → ComplexMatrix2)
def extendByInverse (e : E) : ComplexMatrix2 := open Classical in if P e then f e else (f (rev e))⁻¹

theorem mem_of_positive {G : Set ComplexMatrix2} (hinv : ∀ M ∈ G, M⁻¹ ∈ G)
    (hr : ∀ e, ¬ P e → P (rev e)) (h : ∀ e, P e → f e ∈ G) (e : E) : extendByInverse P rev f e ∈ G := by
  by_cases he : P e
  · simpa [extendByInverse, he] using h e he
  · simpa [extendByInverse, he] using hinv _ (h _ (hr e he))

theorem eq_inverse_on_reverse (hinvol : ∀ e, rev (rev e) = e) (hor : ∀ e, P (rev e) ↔ ¬ P e) (hunit : ∀ e,
    P e → IsUnit (f e).det) (e : E) : extendByInverse P rev f (rev e) = (extendByInverse P rev f e)⁻¹ := by
  by_cases he : P e
  · have hn : ¬ P (rev e) := fun hr => (hor e).1 hr he; simp [extendByInverse, he, hn, hinvol]
  · have hr := (hor e).2 he; simp [extendByInverse, he, hr, Matrix.nonsing_inv_nonsing_inv _ (hunit _ hr)]

theorem inv_mem_compact {M : ComplexMatrix2} (h : M ∈ compactGaugeGroup) : M⁻¹ ∈ compactGaugeGroup := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h
  rw [(Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp hu) : M⁻¹ = M.conjTranspose)]
  exact Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Unitary.star_mem hu, by rw [Matrix.det_conjTranspose, hd, star_one]⟩

end OrientedLinks


theorem expTwist_isGaugeField_of_positive {G : Set ComplexMatrix2} {A U : Bond L m j → ComplexMatrix2}
    (hinv : ∀ M ∈ G, M⁻¹ ∈ G) (hdet : ∀ M ∈ G, IsUnit M.det)
    (hor : ∀ b : Bond L m j, b.opposite.IsPositivelyOriented ↔ ¬ b.IsPositivelyOriented)
    (h : ∀ b : Bond L m j, b.IsPositivelyOriented → ComplexMatrix2.matExp (Complex.I • A b) * U b ∈ G) :
    IsGaugeField G univ (expTwist A U) :=
  ⟨fun e _ => OrientedLinks.mem_of_positive Bond.IsPositivelyOriented Bond.opposite _ hinv (fun b => (hor b).2) h e,
    fun e _ => OrientedLinks.eq_inverse_on_reverse Bond.IsPositivelyOriented Bond.opposite _
      (fun _ => rfl) hor (fun b hb => hdet _ (h b hb)) e⟩

theorem expTwist_compact_of_positive {A U : Bond L m j → ComplexMatrix2}
    (hor : ∀ b : Bond L m j, b.opposite.IsPositivelyOriented ↔ ¬ b.IsPositivelyOriented) (h : ∀ b : Bond L m j,
    b.IsPositivelyOriented → ComplexMatrix2.matExp (Complex.I • A b) * U b ∈ compactGaugeGroup) : expTwist A U ∈
    compactGaugeFields L m j := expTwist_isGaugeField_of_positive (fun _ => OrientedLinks.inv_mem_compact)
    (fun _ hM => (Matrix.mem_specialUnitaryGroup_iff.mp hM).2.symm ▸ isUnit_one) hor h



end YangMills.Construction.PeriodicLattice
