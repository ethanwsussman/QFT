import Mathlib.Analysis.Matrix.Order  import YangMills.Polymers.Contours.LabelDataOfAStep
noncomputable section  open scoped Matrix  namespace YangMills.GaugeGroups.ColourJet
@[ext]
structure Coefficients (J I : Type*) where
  constant : Matrix J I ℝ
  linear : Matrix J I ℝ
  quadratic : Matrix J I ℝ
  representation : Matrix J I ℝ
namespace Coefficients  variable {I J K I' J' : Type*}
instance : Add (Coefficients J I) := ⟨fun c d => ⟨c.constant + d.constant, c.linear + d.linear, c.quadratic + d.quadratic, c.representation + d.representation⟩⟩
instance : Neg (Coefficients J I) := ⟨fun c => ⟨-c.constant, -c.linear, -c.quadratic, -c.representation⟩⟩
instance : Sub (Coefficients J I) := ⟨fun c d => ⟨c.constant - d.constant, c.linear - d.linear, c.quadratic - d.quadratic, c.representation - d.representation⟩⟩
instance : SMul ℝ (Coefficients J I) := ⟨fun r c => ⟨r • c.constant, r • c.linear, r • c.quadratic, r • c.representation⟩⟩
@[simp] theorem add_constant (c d : Coefficients J I) : (c + d).constant = c.constant + d.constant := rfl
@[simp] theorem add_linear (c d : Coefficients J I) : (c + d).linear = c.linear + d.linear := rfl
@[simp] theorem add_quadratic (c d : Coefficients J I) : (c + d).quadratic = c.quadratic + d.quadratic := rfl
@[simp] theorem add_representation (c d : Coefficients J I) : (c + d).representation = c.representation + d.representation := rfl
@[simp] theorem neg_constant (c : Coefficients J I) : (-c).constant = -c.constant := rfl
@[simp] theorem neg_linear (c : Coefficients J I) : (-c).linear = -c.linear := rfl
@[simp] theorem neg_quadratic (c : Coefficients J I) : (-c).quadratic = -c.quadratic := rfl
@[simp] theorem neg_representation (c : Coefficients J I) : (-c).representation = -c.representation := rfl
@[simp] theorem sub_constant (c d : Coefficients J I) : (c - d).constant = c.constant - d.constant := rfl
@[simp] theorem sub_linear (c d : Coefficients J I) : (c - d).linear = c.linear - d.linear := rfl
@[simp] theorem sub_quadratic (c d : Coefficients J I) : (c - d).quadratic = c.quadratic - d.quadratic := rfl
@[simp] theorem sub_representation (c d : Coefficients J I) : (c - d).representation = c.representation - d.representation := rfl
@[simp] theorem smul_constant (r : ℝ) (c : Coefficients J I) : (r • c).constant = r • c.constant := rfl
@[simp] theorem smul_linear (r : ℝ) (c : Coefficients J I) : (r • c).linear = r • c.linear := rfl
@[simp] theorem smul_quadratic (r : ℝ) (c : Coefficients J I) : (r • c).quadratic = r • c.quadratic := rfl
@[simp] theorem smul_representation (r : ℝ) (c : Coefficients J I) : (r • c).representation = r • c.representation := rfl
def const (P : Matrix J I ℝ) : Coefficients J I := ⟨P, 0, 0, 0⟩
def mul [Fintype J] (c : Coefficients K J) (d : Coefficients J I) : Coefficients K I := ⟨c.constant * d.constant, c.linear * d.constant + c.constant * d.linear, c.quadratic * d.constant + (2 : ℝ) • (c.linear * d.linear) + c.constant * d.quadratic, c.representation * d.constant + c.constant * d.representation⟩
def transpose (c : Coefficients J I) : Coefficients I J := ⟨c.constantᵀ, -c.linearᵀ, c.quadraticᵀ, c.representationᵀ⟩
def submatrix (c : Coefficients J I) (e : J' → J) (f : I' → I) : Coefficients J' I' := ⟨c.constant.submatrix e f, c.linear.submatrix e f, c.quadratic.submatrix e f, c.representation.submatrix e f⟩
def inv [Fintype I] [DecidableEq I] (c : Coefficients I I) : Coefficients I I := ⟨c.constant⁻¹, -(c.constant⁻¹ * c.linear * c.constant⁻¹), -(c.constant⁻¹ * c.quadratic * c.constant⁻¹) + (2 : ℝ) • (c.constant⁻¹ * c.linear * c.constant⁻¹ * c.linear * c.constant⁻¹), -(c.constant⁻¹ * c.representation * c.constant⁻¹)⟩
def schurComplement [Fintype I] [Fintype J] [DecidableEq J] (a : Coefficients I I) (b : Coefficients I J) (c : Coefficients J I) (d : Coefficients J J) : Coefficients I I := a - (b.mul d.inv).mul c
@[simp] theorem mul_quadratic [Fintype J] (c : Coefficients K J) (d : Coefficients J I) : (c.mul d).quadratic = c.quadratic * d.constant + (2 : ℝ) • (c.linear * d.linear) + c.constant * d.quadratic := rfl
@[simp] theorem mul_representation [Fintype J] (c : Coefficients K J) (d : Coefficients J I) : (c.mul d).representation = c.representation * d.constant + c.constant * d.representation := rfl
@[simp] theorem inv_quadratic [Fintype I] [DecidableEq I] (c : Coefficients I I) : c.inv.quadratic = -(c.constant⁻¹ * c.quadratic * c.constant⁻¹) + (2 : ℝ) • (c.constant⁻¹ * c.linear * c.constant⁻¹ * c.linear * c.constant⁻¹) := rfl
@[simp] theorem inv_representation [Fintype I] [DecidableEq I] (c : Coefficients I I) : c.inv.representation = -(c.constant⁻¹ * c.representation * c.constant⁻¹) := rfl
end Coefficients  end YangMills.GaugeGroups.ColourJet  namespace YangMills.GaugeGroups.ColourRecursion  open ColourJet Matrix
def coefficientSum {κ J I : Type*} (s : Finset κ) (g : κ → Coefficients J I) : Coefficients J I := ⟨∑ k ∈ s, (g k).constant, ∑ k ∈ s, (g k).linear, ∑ k ∈ s, (g k).quadratic, ∑ k ∈ s, (g k).representation⟩
section Loops  variable {ι : Type*}
def signOf (ς : Bool) : ℝ := if ς then 1 else -1
def signedAngle (w : ι → ℝ) (L : List (ι × Bool)) : ℝ := (L.map fun e => signOf e.2 * w e.1).sum
def partialAngle (w : ι → ℝ) (L : List (ι × Bool)) (i : Fin L.length) : ℝ := signedAngle w (L.take i) + if (L.get i).2 then 0 else -w (L.get i).1
variable [DecidableEq ι]
def loopRow (w : ι → ℝ) (L : List (ι × Bool)) (k : ℕ) : ι → ℝ := ∑ i : Fin L.length, (signOf (L.get i).2 * partialAngle w L i ^ k) • Pi.single (L.get i).1 (1 : ℝ)
def signedIndicator (L : List (ι × Bool)) : ι → ℝ := ∑ i : Fin L.length, signOf (L.get i).2 • Pi.single (L.get i).1 (1 : ℝ)
def orderedPairSum (L : List (ι × Bool)) (g : Fin L.length → Fin L.length → Matrix ι ι ℝ) : Matrix ι ι ℝ := ∑ i, ∑ j, if i < j then g i j else 0
def symmetricPart (M : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
def loopCoefficients (w : ι → ℝ) (L : List (ι × Bool)) (f : ℝ) : Coefficients ι ι where
  constant := vecMulVec (loopRow w L 0) (loopRow w L 0)
  linear := vecMulVec (loopRow w L 0) (loopRow w L 1) - vecMulVec (loopRow w L 1) (loopRow w L 0) + (f / 2) • orderedPairSum L fun i j => (signOf (L.get i).2 * signOf (L.get j).2) • (vecMulVec (Pi.single (L.get j).1 (1 : ℝ)) (Pi.single (L.get i).1 (1 : ℝ)) - vecMulVec (Pi.single (L.get i).1 (1 : ℝ)) (Pi.single (L.get j).1 (1 : ℝ)))
  quadratic := vecMulVec (loopRow w L 2) (loopRow w L 0) + vecMulVec (loopRow w L 0) (loopRow w L 2) - (2 : ℝ) • vecMulVec (loopRow w L 1) (loopRow w L 1) + symmetricPart ((2 * f) • orderedPairSum L fun i j => (signOf (L.get i).2 * signOf (L.get j).2 * (partialAngle w L i - partialAngle w L j)) • vecMulVec (Pi.single (L.get i).1 (1 : ℝ)) (Pi.single (L.get j).1 (1 : ℝ)))
  representation := (-f ^ 2) • vecMulVec (loopRow w L 0) (loopRow w L 0)
def loopForm (w : ι → ℝ) (L : List (ι × Bool)) : Coefficients ι ι := loopCoefficients w L (signedAngle w L)
end Loops  section Fits  variable {β γ κ : Type*} [DecidableEq β] [DecidableEq γ] [Fintype κ]
def liftPath (γ : Type*) (L : List (β × Bool)) : List ((β ⊕ γ) × Bool) := L.map fun e => (Sum.inl e.1, e.2)
def pathThroughBond (L : List (β × Bool)) (c : γ) : List ((β ⊕ γ) × Bool) := liftPath γ L ++ [(Sum.inr c, false)]
def contourMean (wt : κ → ℝ) (path : κ → List (β × Bool)) (w : β → ℝ) : ℝ := ∑ e, wt e * signedAngle w (path e)
def contourSpread (wt : κ → ℝ) (path : κ → List (β × Bool)) (w : β → ℝ) : ℝ := ∑ e, wt e * (signedAngle w (path e) - contourMean wt path w) ^ 2
def fitCoefficients (wt : κ → ℝ) (path : κ → List (β × Bool)) (c : γ) (w : β → ℝ) (v : γ → ℝ) : Coefficients (β ⊕ γ) (β ⊕ γ) :=
  let x : β ⊕ γ → ℝ := Sum.elim w v; let φ : κ → ℝ := fun e => signedAngle w (path e) - contourMean wt path w; let l : κ → ℕ → β ⊕ γ → ℝ := fun e k => loopRow x (liftPath γ (path e)) k; let ν₀ : β ⊕ γ → ℝ := ∑ e, wt e • l e 0
  let ν₁ : β ⊕ γ → ℝ := ∑ e, wt e • (l e 1 - (φ e / 2) • l e 0); let ν₂ : β ⊕ γ → ℝ := ∑ e, wt e • (l e 2 - φ e • l e 1); let ν₃ : β ⊕ γ → ℝ := -∑ e, (wt e * φ e ^ 2) • l e 0
  coefficientSum Finset.univ (fun e => wt e • (loopCoefficients x (pathThroughBond (path e) c) (signedAngle w (path e) - v c) - loopCoefficients x (liftPath γ (path e)) (φ e))) + ⟨vecMulVec ν₀ ν₀, vecMulVec ν₀ ν₁ - vecMulVec ν₁ ν₀, vecMulVec ν₂ ν₀ + vecMulVec ν₀ ν₂ - (2 : ℝ) • vecMulVec ν₁ ν₁, vecMulVec ν₃ ν₀ + vecMulVec ν₀ ν₃ + contourSpread wt path w • vecMulVec ν₀ ν₀⟩
end Fits  end YangMills.GaugeGroups.ColourRecursion  namespace YangMills.GaugeGroups.WordsOfTheSlope  open YangMills.Construction.BlockAverages (BlockFrame PathStep siteOfCoords siteCoords unitStep stepDisplacement refineSite centredCube bondContour innerBonds innerPlaquettes)  open YangMills.Construction.ColdStepAtMirrorFrames (finiteCells)  open YangMills.Construction.TorusFields (torusFrame)  open YangMills.GaugeGroups.ColourJet (Coefficients)  section SignedLists  variable {β : Type*}
def signValue (s : Bool) : ℝ := if s then 1 else -1
def listAngle (w : β → ℝ) (l : List (β × Bool)) : ℝ := ∑ i : Fin l.length, signValue (l.get i).2 * w (l.get i).1
def sumCoefficients {J I α : Type*} (s : Finset α) (c : α → Coefficients J I) : Coefficients J I := ⟨∑ x ∈ s, (c x).constant, ∑ x ∈ s, (c x).linear, ∑ x ∈ s, (c x).quadratic, ∑ x ∈ s, (c x).representation⟩
def pairingOn (T : Finset β) (M : Matrix β β ℝ) (x y : β → ℝ) : ℝ := ∑ u ∈ T, ∑ u' ∈ T, M u u' * x u * y u'
variable [DecidableEq β]
def angleRow (w : β → ℝ) (l : List (β × Bool)) (k : ℕ) : β → ℝ := ColourRecursion.loopRow w l k
def loopCoefficients (w : β → ℝ) (l : List (β × Bool)) (f : ℝ) : Coefficients β β := ColourRecursion.loopCoefficients w l f
end SignedLists
def chartBlock {I J : Type*} (c : Coefficients I I) : Coefficients (I ⊕ J) (I ⊕ J) := ⟨Matrix.fromBlocks c.constant 0 0 0, Matrix.fromBlocks c.linear 0 0 0, Matrix.fromBlocks c.quadratic 0 0 0, Matrix.fromBlocks c.representation 0 0 0⟩
def schurOnTheSecondBlock {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] (c : Coefficients (I ⊕ K) (I ⊕ K)) : Coefficients K K := Coefficients.schurComplement (c.submatrix Sum.inr Sum.inr) (c.submatrix Sum.inr Sum.inl) (c.submatrix Sum.inl Sum.inr) (c.submatrix Sum.inl Sum.inl)
section AbelianTower  variable {F : BlockFrame}
abbrev Bond (F : BlockFrame) (j : ℕ) : Type := F.Site j × Fin 4
abbrev RealForm (F : BlockFrame) (j : ℕ) : Type := Bond F j → ℝ
def signedBonds {j : ℕ} : F.Site j → List PathStep → List (Bond F j × Bool)
  | _, [] => []
  | x, st :: r =>
    ((if st.2 then x else x - unitStep j st.1, st.1), st.2) ::
      signedBonds (x + stepDisplacement j st) r
def plaquetteList {j : ℕ} (p : F.Site j × Fin 4 × Fin 4) : List (Bond F j × Bool) := signedBonds p.1 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)]
def contourList {j : ℕ} (c : Bond F (j + 1)) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : List (Bond F j × Bool) := signedBonds (refineSite c.1) (bondContour F.blockSide e.1 e.2 c.2)
variable (F) in
def contourIndices : Finset ((Fin 4 → ℤ) × Equiv.Perm (Fin 4)) := centredCube F.blockSide ×ˢ Finset.univ
variable (F) in
def contourWeight : ℝ := 1 / (24 * (F.blockSide : ℝ) ^ 4)
def contourAngle {j : ℕ} (w : RealForm F j) (c : Bond F (j + 1)) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : ℝ := listAngle w (contourList c e)
def contourMeanAngle {j : ℕ} (w : RealForm F j) (c : Bond F (j + 1)) : ℝ := contourWeight F * ∑ e ∈ contourIndices F, contourAngle w c e
def contourDeviation {j : ℕ} (w : RealForm F j) (c : Bond F (j + 1)) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : ℝ := contourAngle w c e - contourMeanAngle w c
def contourSpread {j : ℕ} (w : RealForm F j) (c : Bond F (j + 1)) : ℝ := contourWeight F * ∑ e ∈ contourIndices F, contourDeviation w c e ^ 2
def liftedContour {j : ℕ} (c : Bond F (j + 1)) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : List ((Bond F j ⊕ Bond F (j + 1)) × Bool) := (contourList c e).map fun p => (Sum.inl p.1, p.2)
def contourThroughBond {j : ℕ} (c : Bond F (j + 1)) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : List ((Bond F j ⊕ Bond F (j + 1)) × Bool) := liftedContour c e ++ [(Sum.inr c, false)]
def fitCoefficients {j : ℕ} (w : RealForm F j) (v : RealForm F (j + 1)) (c : Bond F (j + 1)) : Coefficients (Bond F j ⊕ Bond F (j + 1)) (Bond F j ⊕ Bond F (j + 1)) := ColourRecursion.fitCoefficients (fun _ : ↥(centredCube F.blockSide) × Equiv.Perm (Fin 4) => contourWeight F) (fun k => contourList c (k.1.1, k.2)) c w v
def wilsonLoopCoefficients (S : Finset F.Cell) (w : RealForm F 0) : Coefficients (Bond F 0) (Bond F 0) := sumCoefficients (innerPlaquettes S 0) fun p => loopCoefficients w (plaquetteList p) (listAngle w (plaquetteList p))
def blockOfSite {j : ℕ} (x : F.Site j) : F.Site (j + 1) := siteOfCoords (j + 1) fun i => (siteCoords x i + ((F.blockSide : ℤ) - 1) / 2) / (F.blockSide : ℤ)
def offsetInBlock {j : ℕ} (x : F.Site j) : Fin 4 → ℤ := fun i => ((x - refineSite (blockOfSite x)) i).valMinAbs
def IsTreeBond {j : ℕ} (b : Bond F j) : Prop := blockOfSite (b.1 + unitStep j b.2) = blockOfSite b.1 ∧ ∀ l, b.2 < l → offsetInBlock b.1 l = 0
open scoped Classical in
def sliceBonds (S : Finset F.Cell) (j : ℕ) : Finset (Bond F j) := (innerBonds S j).filter fun b => ¬ IsTreeBond b
abbrev InnerBond (S : Finset F.Cell) (j : ℕ) : Type := ↥(innerBonds S j)
abbrev SliceBond (S : Finset F.Cell) (j : ℕ) : Type := ↥(sliceBonds S j)
open scoped Classical in
def sliceToInner {S : Finset F.Cell} {j : ℕ} (b : SliceBond S j) : InnerBond S j := ⟨b.1, (Finset.mem_filter.mp b.2).1⟩
def IsSliceForm (S : Finset F.Cell) (j : ℕ) (w : RealForm F j) : Prop := ∀ b, b ∉ sliceBonds S j → w b = 0
def responseEnergy (a : ℝ) (S : Finset F.Cell) (j : ℕ) (h : Matrix (InnerBond S j) (InnerBond S j) ℝ) (v : RealForm F (j + 1)) (w : RealForm F j) : ℝ := (1 / 2) * (∑ x, ∑ y, h x y * w x.1 * w y.1) + (1 / 2) * a * ∑ c ∈ innerBonds S (j + 1), (contourMeanAngle w c - v c) ^ 2
def IsResponse (a : ℝ) (S : Finset F.Cell) (j : ℕ) (h : Matrix (InnerBond S j) (InnerBond S j) ℝ) (v : RealForm F (j + 1)) (w : RealForm F j) : Prop := IsSliceForm S j w ∧ ∀ w', IsSliceForm S j w' → responseEnergy a S j h v w ≤ responseEnergy a S j h v w'
def responseForm (a : ℝ) (S : Finset F.Cell) (j : ℕ) (h : Matrix (InnerBond S j) (InnerBond S j) ℝ) (v : RealForm F (j + 1)) : RealForm F j := Classical.epsilon (IsResponse a S j h v)
def jointCoefficients (a : ℝ) (S : Finset F.Cell) (j : ℕ) (A : Coefficients (InnerBond S j) (InnerBond S j)) (w : RealForm F j) (v : RealForm F (j + 1)) : Coefficients (SliceBond S j ⊕ InnerBond S (j + 1)) (SliceBond S j ⊕ InnerBond S (j + 1)) := chartBlock (A.submatrix sliceToInner sliceToInner) + a • (sumCoefficients (innerBonds S (j + 1)) fun c => fitCoefficients w v c).submatrix (Sum.map Subtype.val Subtype.val) (Sum.map Subtype.val Subtype.val)
def leastActionCoefficients (a : ℝ) (S : Finset F.Cell) : (j : ℕ) → RealForm F j → Coefficients (InnerBond S j) (InnerBond S j)
  | 0, w => (wilsonLoopCoefficients S w).submatrix Subtype.val Subtype.val
  | j + 1, v => schurOnTheSecondBlock (jointCoefficients a S j (leastActionCoefficients a S j (responseForm a S j (leastActionCoefficients a S j 0).constant v)) (responseForm a S j (leastActionCoefficients a S j 0).constant v) v)
def flatHessian (a : ℝ) (S : Finset F.Cell) (j : ℕ) : Matrix (InnerBond S j) (InnerBond S j) ℝ := (leastActionCoefficients a S j 0).constant
def flatQuadratic (a : ℝ) (S : Finset F.Cell) (j : ℕ) (θ : RealForm F j) : ℝ := ∑ x, ∑ y, flatHessian a S j x y * θ x.1 * θ y.1
def stepResponse (a : ℝ) (S : Finset F.Cell) (j : ℕ) (v : RealForm F (j + 1)) : RealForm F j := responseForm a S j (flatHessian a S j) v
def chartCoefficients (a : ℝ) (S : Finset F.Cell) (j : ℕ) (v : RealForm F (j + 1)) : Coefficients (SliceBond S j) (SliceBond S j) := (jointCoefficients a S j (leastActionCoefficients a S j (stepResponse a S j v)) (stepResponse a S j v) v).submatrix Sum.inl Sum.inl
def stepCasimirPart (a : ℝ) (S : Finset F.Cell) (j : ℕ) (v : RealForm F (j + 1)) : ℝ := (1 / 2) * (((chartCoefficients a S j v).constant⁻¹ * (chartCoefficients a S j v).quadratic).trace - ((chartCoefficients a S j v).constant⁻¹ * (chartCoefficients a S j v).linear * (chartCoefficients a S j v).constant⁻¹ * (chartCoefficients a S j v).linear).trace)
def stepRepresentationPart (a : ℝ) (S : Finset F.Cell) (j : ℕ) (v : RealForm F (j + 1)) : ℝ := -(1 / 2) * ((chartCoefficients a S j v).constant⁻¹ * (chartCoefficients a S j v).representation).trace - (1 / 2) * ∑ c ∈ innerBonds S (j + 1), contourSpread (stepResponse a S j v) c
def chainRepresentationPart (a : ℝ) (S : Finset F.Cell) : (k : ℕ) → RealForm F k → ℝ
  | 0, _ => 0
  | k + 1, v => stepRepresentationPart a S k v + chainRepresentationPart a S k (stepResponse a S k v)
abbrev ChainIndex (S : Finset F.Cell) (k : ℕ) : Type := (j : Fin k) × SliceBond S j
open scoped Classical in
def chainLevelForm {S : Finset F.Cell} {k : ℕ} (δ : ChainIndex S k → ℝ) (j : ℕ) : RealForm F j := fun b => if h : j < k ∧ b ∈ sliceBonds S j then δ ⟨⟨j, h.1⟩, ⟨b, h.2⟩⟩ else 0
def chainEnergyPairing (a : ℝ) (S : Finset F.Cell) (k : ℕ) (δ δ' : ChainIndex S k → ℝ) : ℝ := (∑ p ∈ innerPlaquettes S 0, listAngle (chainLevelForm δ 0) (plaquetteList p) * listAngle (chainLevelForm δ' 0) (plaquetteList p)) + a * ∑ i ∈ Finset.range k, ∑ c ∈ innerBonds S (i + 1), (contourMeanAngle (chainLevelForm δ i) c - chainLevelForm δ (i + 1) c) * (contourMeanAngle (chainLevelForm δ' i) c - chainLevelForm δ' (i + 1) c)
def chainEnergyMatrix (a : ℝ) (S : Finset F.Cell) (k : ℕ) : Matrix (ChainIndex S k) (ChainIndex S k) ℝ := Matrix.of fun x y => chainEnergyPairing a S k (Pi.single x 1) (Pi.single y 1)
def chainRepresentationVertexPairing (a : ℝ) (S : Finset F.Cell) (k : ℕ) (w : (j : ℕ) → RealForm F j) (δ δ' : ChainIndex S k → ℝ) : ℝ := (∑ p ∈ innerPlaquettes S 0, pairingOn (sliceBonds S 0) (loopCoefficients (w 0) (plaquetteList p) (listAngle (w 0) (plaquetteList p))).representation (chainLevelForm δ 0) (chainLevelForm δ' 0)) + a * ∑ i ∈ Finset.range k, ∑ c ∈ innerBonds S (i + 1), pairingOn ((sliceBonds S i).disjSum (sliceBonds S (i + 1))) (fitCoefficients (w i) (w (i + 1)) c).representation (Sum.elim (chainLevelForm δ i) (chainLevelForm δ (i + 1))) (Sum.elim (chainLevelForm δ' i) (chainLevelForm δ' (i + 1)))
def chainRepresentationVertexMatrix (a : ℝ) (S : Finset F.Cell) (k : ℕ) (w : (j : ℕ) → RealForm F j) : Matrix (ChainIndex S k) (ChainIndex S k) ℝ := Matrix.of fun x y => chainRepresentationVertexPairing a S k w (Pi.single x 1) (Pi.single y 1)
end AbelianTower
def IsRepresentationBound (a : ℝ) (L : ℕ) (C : ℝ) : Prop := ∀ t n k : ℕ, 8 * L ≤ n → k ≤ t + 1 → ∀ θ : RealForm (torusFrame L t n) k, |chainRepresentationPart a (finiteCells (torusFrame L t n)) k θ| ≤ C * flatQuadratic a (finiteCells (torusFrame L t n)) k θ
def representationPartIsBoundedStatement : Prop := ∀ (a : ℝ) (L : ℕ), 0 < a → 3 ≤ L → Odd L → ∃ C : ℝ, IsRepresentationBound a L C
