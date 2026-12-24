import YangMills.ConstantLinks.BlochRow
import YangMills.ConstantLinks.ModeLattice
import YangMills.ConstantLinks.WilsonGrid

noncomputable section

open scoped Real
namespace FlatMode
open Finset YangMills.Construction.PeriodicLattice YangMills.Construction.Matrices

section
open YangMills.Construction YangMills.Construction.Tower
open YangMills.Construction.RunningCouplingSlope.Helix
variable {L n k m : ℕ}

/-! All aliases of an allowed momentum have the same restriction to the coarse torus. -/
theorem level_offset (hL : 0 < L) (j : ℕ) (z : Fin 4 → ℤ) : (offsetSite (0 : Vertex L n k j) z).toSublattice
    (levelDepth k 0) = offsetSite (0 : Vertex L n k 0) (fun μ => ((L^j : ℕ) : ℤ) * z μ) := by
  have he : levelDepth k 0 = levelDepth k j + ↑j := by unfold levelDepth; omega
  apply Subtype.ext
  rw [YangMills.SharedProofs.coe_toSublattice hL (show levelDepth k j ≤ levelDepth k 0 by omega)]
  simp only [offsetSite,zero_add,AddSubgroup.val_finsetSum]; refine sum_congr rfl fun μ _ => ?_
  rw [mul_comm,mul_smul,natCast_zsmul,AddSubgroup.coe_zsmul,AddSubgroup.coe_zsmul,
    CubeAverages.coe_pow_nsmul_unitStep hL j he]

theorem mom_period (N : ℕ) [NeZero N] (p : Momentum (2*N)) (μ : Fin 4) : ph (mom _ p μ) ^ (2*N) = 1 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have he : ((2*N : ℕ):ℝ) * mom _ p μ = (((p μ).val:ℝ) - N) * (2*π) := by
    change ((2*N : ℕ):ℝ) * (-π + ((p μ).val:ℝ) * (2*π/((2*N:ℕ):ℝ))) = _; push_cast
    field_simp; ring
  rw [ph_pow,he,ph]
  have h : Complex.I * (↑((((p μ).val:ℝ)-N)*(2*π)) : ℂ) = ((((p μ).val:ℤ) - N : ℤ):ℂ) * (2*π*Complex.I) := by
    push_cast; ring
  rw [h,Complex.exp_int_mul_two_pi_mul_I]

def gridBranch (m : ℕ) (p : Fin 4 → ℝ) (μ : Fin 4) (i : Fin m) : ℝ := (p μ + ((i.val : ℝ) - ↑(m/2 : ℕ)) * (2*π)) / m

theorem gridBranch_eq (r : ℕ) (p : Fin 4 → ℝ) : gridBranch (2*r+1) p = branch r p := by
  funext μ i; unfold gridBranch branch; rw [show (2*r+1)/2 = r by omega]

theorem grid_frequencies (hL : Conventions.IsAdmissibleBlockingFactor L) (k : ℕ) (p : Momentum (2 * L^n)) :
    let q := gridBranch (L^k) (mom _ p)
    (∃ a : Alias (L^k), Frequencies a q) ∧ ∀ μ b, ph (q μ b) ^ (L^k) = ph (mom _ p μ) := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  have hf (m : ℕ) (hm : Odd m) : (∃ a : Alias m, Frequencies a (gridBranch m (mom _ p))) ∧
      ∀ μ b, ph (gridBranch m (mom _ p) μ b) ^ m = ph (mom _ p μ) := by
    obtain ⟨r,rfl⟩ := hm
    rw [gridBranch_eq]; exact ⟨⟨_,branch_frequencies r (mom_box p)⟩,branch_phase r _⟩
  exact hf (L^k) hL.1.pow
end

open Matrix HelixRank
open scoped Matrix.Norms.L2Operator
variable {b ι : Type} [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι]

/-! A rank-b factorization of the central mass in normalized alias
coordinates and its uniform flat inverse test. -/
def lowInsert (b : Type) [DecidableEq b] (a : ι) : Matrix (b × ι) b ℂ :=
  Matrix.of fun i c => if i = (c,a) then 1 else 0

def lowFactor (b : Type) [DecidableEq b] (d : ι → Edge) (a : ι) : Matrix (b × ι) b ℂ :=
  (scale (d a) : ℂ)⁻¹ • lowInsert b a

theorem lowFactor_bound (d : ι → Edge) (a : ι) : ‖lowFactor b d a‖ ≤ 1 := by
  have hi : (lowInsert b a)ᴴ * lowInsert b a = 1 := by
    ext i j; simp [Matrix.mul_apply,lowInsert,Matrix.one_apply,apply_ite star,eq_comm]
  rw [lowFactor,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]
  exact mul_le_one₀ (inv_le_one_of_one_le₀ (scale_ge _)) (norm_nonneg _) (iso_bound hi)

omit [Fintype ι] in
theorem lowFactor_mass (d : ι → Edge) (a : ι) :
    lowFactor b d a * (lowFactor b d a)ᴴ = diagonal fun i => if i.2 = a then ((scale (d i.2):ℂ)^2)⁻¹ else 0 := by
  ext ⟨i,u⟩ ⟨j,v⟩; by_cases h : u = a
  · subst u; by_cases hv : v = a
    · subst v
      simp [Matrix.mul_apply,lowFactor,lowInsert,diagonal_apply,ite_mul,mul_ite,apply_ite star, eq_comm,sq]
    · simp [Matrix.mul_apply,lowFactor,lowInsert,hv,Ne.symm hv]
  · simp [Matrix.mul_apply,lowFactor,lowInsert,h,diagonal_apply]

def bareDiagonal (b : Type) [DecidableEq b] (d : ι → Edge) : Matrix (b × ι) (b × ι) ℂ :=
  diagonal fun i => (‖weightedD d i.2‖:ℂ)^2

def middle (m : ℕ) [NeZero m] : Alias m := fun _ => ⟨m/2,by have := NeZero.ne m;omega⟩

theorem middle_eq (r : ℕ) : middle (2*r+1) = center r := funext fun μ => by
  apply Fin.ext; change (2*r+1)/2 = r; omega

/-- The central mass turns the weighted Laplacian into the identity on
the low alias. On every other alias the existing lower bound suffices. -/
theorem lowFactor_grid {m : ℕ} [NeZero m] (hm : Odd m) (p : Fin 4 → ℝ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) :
    let d := direction (gridBranch m p); let U := lowFactor b d (middle m)
    let M := bulkBlock (bareDiagonal b d) U Uᴴ
    IsUnit M.det ∧ ‖M⁻¹‖ ≤ 2 := by
  obtain ⟨r,rfl⟩ := hm; rw [gridBranch_eq,middle_eq]
  dsimp only [bulkBlock,bareDiagonal]; rw [lowFactor_mass,diagonal_add,← diagonal_one,fromBlocks_diagonal]
  apply matrix_fields (by norm_num); intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]; refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]; apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simp only [Matrix.toEuclideanLin,Matrix.toLpLin_apply,mulVec_diagonal,norm_mul,← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _); rcases i with ⟨c,i⟩ | c
  · simp only [Sum.elim_inl]; split_ifs with he
    · rw [← Complex.ofReal_pow,normD,← Complex.ofReal_pow,scale_sq,
        ← Complex.ofReal_inv,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
        ← one_div,← add_div,add_comm _ (1:ℝ),div_self (by positivity)]
      norm_num
    · rw [add_zero,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (branch_frequencies r hp).high_norm i he
  · norm_num
end FlatMode

namespace YangMills.Construction.RunningCouplingSlope.Helix
open HelixRank Matrix FlatMode Tower PeriodicLattice TheStatementsProvedTogether
variable {L n k N : ℕ}

/-! Verified Fourier coordinates for the actual top lattice, in the
same centered momenta that enter the determinant sum. -/
theorem mom_separate [NeZero N] {p q : Momentum N} (h : p ≠ q) : ∃ μ, ph (mom N p μ) ≠ ph (mom N q μ) := by
  by_contra! he; apply h; funext μ
  have hv := ph_injective (mom_box p μ) (mom_box q μ) (he μ)
  change -π + (↑(p μ).val : ℝ)*(2*π/N) = -π + (↑(q μ).val : ℝ)*(2*π/N) at hv
  have := NeZero.pos N
  have h' := mul_right_cancel₀ (show 2*π/(N:ℝ) ≠ 0 by positivity) (add_left_cancel hv)
  exact ZMod.val_injective N (by exact_mod_cast h')

noncomputable def topIndex (L n k : ℕ) [NeZero L] : Momentum (2*L^n) ≃ Vertex L n k k := by
  letI := Fintype.ofFinite (Vertex L n k k)
  apply Fintype.equivOfCardEq; rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  change Nat.card (Momentum (2*L^n)) = Nat.card (Site L n (levelDepth k k))
  rw [Counting.card_site_eq (NeZero.pos L) (by unfold levelDepth; omega)]
  simp [Counting.sitesPerAxis, levelDepth, Nat.card_eq_fintype_card,Momentum]

noncomputable abbrev TopLabel (L n : ℕ) := Momentum (2*L^n)

theorem fine_halfPeriod (L n k : ℕ) : halfPeriod L n (levelDepth k 0) = L^n * L^k := by
  unfold halfPeriod
  rw [← pow_add,show (↑n + levelDepth k 0).toNat = n+k by unfold levelDepth; omega]

variable [NeZero L]

structure TopWaves {L n k : ℕ} [NeZero L] (ψ : TopLabel L n → Vertex L n k k → ℂ) : Prop where
  at_zero : ∀ p, ψ p 0 = 1
  shift : ∀ p x z, ψ p (offsetSite x z) = (∏ μ, ph (mom _ p μ) ^ z μ) * ψ p x

theorem top_system (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    ∃ ψ : TopLabel L n → Vertex L n k k → ℂ, TopWaves ψ := by
  have hc := (torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k k) (by unfold levelDepth; omega)
  choose ψ hψ using fun p : TopLabel L n => show ∃ ψ : Vertex L n k k → ℂ,
      ψ 0 = 1 ∧ ∀ y z, ψ (offsetSite y z) = (∏ μ, ph (mom _ p μ) ^ z μ) * ψ y from by
    apply wave_exists hc (fun μ (_ : Fin 1) => mom _ p μ) (fun _ => 0); intro μ
    rw [show halfPeriod L n (levelDepth k k) = L^n by simp [halfPeriod, levelDepth]]; exact mom_period _ _ μ
  exact ⟨ψ,fun p => (hψ p).1,fun p => (hψ p).2⟩

/-- Every fine alias of the chosen top character restricts to that character. -/
theorem TopWaves.aliases {ψ : TopLabel L n → Vertex L n k k → ℂ}
    (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) :
    ∃ φ : Alias (L^k) → Vertex L n k 0 → ℂ, (∀ i, IsWave (gridBranch (L^k) (mom _ p)) i (φ i)) ∧
      ∀ i (y : Vertex L n k k), φ i (y.toSublattice (levelDepth k 0)) = ψ p y := by
  have hq := (grid_frequencies hL k p).2
  have hc := (torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k 0) (by unfold levelDepth; omega)
  have hp (i : Alias (L^k)) (μ : Fin 4) :
      ph (gridBranch (L^k) (mom _ p) μ (i μ)) ^ (2 * halfPeriod L n (levelDepth k 0)) = 1 := by
    rw [fine_halfPeriod, ← mul_assoc, mul_comm (2*L^n),pow_mul,hq,mom_period]
  choose φ hφ using fun i => wave_exists hc _ i (hp i)
  refine ⟨φ,fun i => (hφ i).2,fun i y => ?_⟩
  obtain ⟨z,rfl⟩ := ((torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k k)
    (by unfold levelDepth;omega)).1 0 y
  rw [level_offset hL.pos k,(hφ i).2,(hφ i).1,h.shift,h.at_zero]
  simp only [mul_one]; unfold phaseProd
  exact Finset.prod_congr rfl fun μ _ => by rw [_root_.zpow_mul,zpow_natCast,hq]
end YangMills.Construction.RunningCouplingSlope.Helix
end
