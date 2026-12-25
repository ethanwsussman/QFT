import Mathlib.LinearAlgebra.Matrix.Vec  import Mathlib.Basic.Complex.Basic  import Mathlib.Tactic.FieldSimp  import Mathlib.Tactic.FinCases  import Mathlib.Tactic.NoncommRing  import Mathlib.Data.Matrix.Block  import Mathlib.LinearAlgebra.Matrix.Trace  import Mathlib.Tactic.Ring  import Mathlib.Tactic.NormNum  set_option autoImplicit false
/-! Mixed traces for a pair of active links. A,B denote pure quadratic vertices, C the xy vertex, F,H the cubic vertices and J the quartic. Cross blocks of F,H and off-diagonal entries of J do not contribute. -/  open Matrix  namespace WilsonTrace  variable {R : Type} [CommRing R]
abbrev Color (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev Edge (R : Type) := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R
def P (p : R) : Color R := !![0,0,0; 0,0,p; 0,-p,0]
def Q (r : R) : Color R := !![0,0,-r; 0,0,0; r,0,0]
def A (c : R) : Color R := !![0,0,0; 0,4*c,0; 0,0,4*c]
def B (d : R) : Color R := !![4*d,0,0; 0,0,0; 0,0,4*d]
def Z (a : R) : Color R := !![0,a,0; -a,0,0; 0,0,0]
def sP (a : R) : Color R := !![0,0,0; 0,0,a; 0,a,0]
def sQ (a : R) : Color R := !![0,0,a; 0,0,0; a,0,0]
def dup {ι : Type} (X : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks X 0 0 X
def C (p r m n : R) : Edge R := fromBlocks (Z r) (Z m) (Z (-n)) (Z (-p))
def F (r c : R) (L U : Color R) : Edge R := fromBlocks (Q (-r)) U L (sQ (4*c))
def H (p d : R) (L U : Color R) : Edge R := fromBlocks (sP (-4*d)) U L (P (-p))
structure Jet (R : Type) where
  x : R
  y : R
  xx : R
  yy : R
  xy : R
  xxy : R
  xyy : R
  xxyy : R
variable {ι : Type} [Fintype ι]
/-- The trace words for the mixed term of the logarithm, with equal cyclic words collected. Jacobi’s formula verifies these factors in the logarithm calculation. -/ def word2 (W : Jet (Matrix ι ι R)) : R := 2*(trace (W.x*W.xyy) + trace (W.y*W.xxy) + trace (W.xx*W.yy)) + trace (W.xy*W.xy)
def word3 (W : Jet (Matrix ι ι R)) : R := 3*(trace (W.x*W.x*W.yy) + trace (W.y*W.y*W.xx) + trace (W.x*W.y*W.xy) + trace (W.y*W.x*W.xy))
def word4 (W : Jet (Matrix ι ι R)) : R := 4*trace (W.x*W.x*W.y*W.y) + 2*trace (W.x*W.y*W.x*W.y)
section AdjointTrace  open scoped Kronecker
/-- Cyclicity separates the commutator contribution to the mixed fourth trace. -/ theorem mixed_fourth_comm (A B : Matrix ι ι R) : 4 * trace (A*A*B*B) + 2 * trace (A*B*A*B) = 6 * trace (A*A*B*B) + trace ((A*B-B*A) * (A*B-B*A)) := by have cyc (P Q S T : Matrix ι ι R) : trace (P*Q*(S*T)) = trace (T*P*(Q*S)) := (by rw [← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc T P Q, Matrix.mul_assoc (T*P) Q S]); rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, trace_sub, cyc B A B A, cyc A B B A, cyc B A A B, trace_mul_comm (B*B) (A*A)]; simp only [← Matrix.mul_assoc]; ring
end AdjointTrace  /-! The exact plaquette reduction. U,V include the momentum phases, Ur,Vr are their adjoints, and F is the adjoint (color rotation) of the face holonomy. S is the bilinear insertion at two different slots. -/  section  variable {T : Type} [Ring T] (U Ur V Vr F Fr S Sr a : T)
/-- Row factors of the four left increments are 1, U, -F V, -F. The gauge term adds (U−1)(Ur−1) on direction 0. -/ theorem corner0 (h : S*F = Sr) (hr : Fr*Sr = S) : 2*a + S*(-(F*V)) + (-(Vr*Fr))*Sr + (U-1)*(Ur-1) = (2-V-Vr) + (U-1)*(Ur-1) + 2*(a-1) - (Sr-1)*V - Vr*(S-1) := by
  rw [mul_neg, ← mul_assoc, h, neg_mul, mul_assoc Vr Fr Sr, hr]
  noncomm_ring
  norm_num
theorem corner1 (h : S*F = Sr) (hr : Fr*Sr = S) : 2*a + Ur*S*(-F) + (-Fr)*Sr*U + (V-1)*(Vr-1) = (2-U-Ur) + (V-1)*(Vr-1) + 2*(a-1) - Ur*(Sr-1) - (S-1)*U := by
  rw [mul_neg,mul_assoc Ur S F,h,neg_mul,hr]
  noncomm_ring
  norm_num
theorem cross01 (h : S*F = Sr) (hr : Fr*Sr = S) : S*U + S*(-F) + (-(Vr*Fr))*Sr*U + (-(Vr*Fr))*S*(-F) + (U-1)*(Vr-1) = U*Vr - Vr*U - (Vr-1)*(S-1)*(U-1) + (S-Sr) := by
  rw [mul_neg,h,neg_mul,mul_assoc Vr Fr Sr,hr,mul_neg,neg_mul (Vr*Fr) S,neg_mul (Vr*Fr*S) F, mul_assoc (Vr * Fr) S F,h,mul_assoc Vr Fr Sr,hr]
  noncomm_ring
end  namespace Angular
theorem color_forall {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := ⟨fun h => ⟨h 0,h 1,h 2⟩, fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2⟩
/-! Exact active plaquette for the Pauli adjoint rotations. The scalar variables x,s denote sin(θ)cos(θ), sin²(θ), and y,t the analogous quantities for φ. We only need x²=s−s², y²=t−t² for these matrix identities. -/
def rx (x s : R) : Color R := !![1,0,0; 0,1-2*s,-2*x; 0,2*x,1-2*s]
def ry (y t : R) : Color R := !![1-2*t,0,2*y; 0,1,0; -2*y,0,1-2*t]
def N (x s y t : R) : Color R := !![-2*s*t, 2*x*y, 2*s*y; -2*x*y,-2*s*t,2*x*t; -2*s*y,-2*x*t,-2*s*t]
def diag0 (v vr x s y t : R) : Color R := (-4*s*t) • (1:Color R) - (N x s y t)ᵀ * (v • ry y t) - (vr • ry (-y) t) * N x s y t
def diag1 (u ur x s y t : R) : Color R := (-4*s*t) • (1:Color R) - (ur • rx (-x) s) * (N x s y t)ᵀ - N x s y t * (u • rx x s)
def off (u vr x s y t : R) : Color R := let A := u • rx x s; let B := vr • ry (-y) t; let C := N x s y t
  A*B-B*A-(B-1)*C*(A-1)+(C-Cᵀ)
def cubX (u vr : R) : Color R := !![0,0,-2*(u-1)*(vr+1); 0,0,0; -2*(u+1)*(vr+1),0,0]
def cubY (u vr : R) : Color R := !![0,0,0; 0,0,2*(u+1)*(vr+1); 0,2*(u+1)*(vr-1),0]
def quart (u vr : R) : Color R := !![-2*(u-1)*(vr+1),0,0; 0,-2*(u+1)*(vr-1),0; 0,0,2*(u+1)*(vr+1)]
def fourth0 (a : R) : Color R := !![-4-2*a,0,0; 0,-4+2*a,0; 0,0,-4-2*a]
def fourth1 (a : R) : Color R := !![-4+2*a,0,0; 0,-4-2*a,0; 0,0,-4-2*a]
/-! Full matrix identities for the compact stencil, including the pure covariant Laplacian and the two off-diagonal blocks. -/
def pure0 (u ur x s : R) := u • ((1:Color R)-rx x s) + ur • ((1:Color R)-rx (-x) s)
def pure1 (v vr y t : R) := v • ((1:Color R)-ry y t) + vr • ((1:Color R)-ry (-y) t)
def delta (a u ur v vr x s y t : R) := a • (1:Color R) + pure0 u ur x s + pure1 v vr y t
/-- The unexpanded active part of the massive, gauge-fixed symbol. Here a is the free eigenvalue including the desired mass. -/
def stencil (a u ur v vr x s y t : R) : Edge R := let Δ := delta a u ur v vr x s y t
  fromBlocks (Δ + diag0 v vr x s y t) (off u vr x s y t) (off ur v x s y t)ᵀ (Δ + diag1 u ur x s y t)
def jet (p r c d u ur v vr : R) : Jet (Edge R) := ⟨dup (P p),dup (Q r),dup (A c),dup (B d), C p r (2*(1+u)*(1+vr)) (2*(1+ur)*(1+v)), F r c (cubX ur v)ᵀ (cubX u vr),H p d (cubY ur v)ᵀ (cubY u vr), fromBlocks (fourth0 (v+vr)) (quart u vr) (quart ur v)ᵀ (fourth1 (u+ur))⟩
theorem trace_words (p r c d u ur v vr : R) : let W := jet p r c d u ur v vr
    word2 W = 2*(p^2+r^2)+64*c*d+4*((2*(1+u)*(1+vr)) * (2*(1+ur)*(1+v))) ∧ word3 W = -24*(p^2*d+r^2*c) ∧ word4 W = 8*p^2*r^2 := by
  intro W; rw [word4, mixed_fourth_comm]; refine ⟨?_,?_,?_⟩
  all_goals
    simp only [word2,word3,W,jet,dup,F,H,C,fromBlocks_multiply,trace_fromBlocks, sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero, Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.trace_add]; simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three, P,Q,A,B,Z,sP,sQ,Matrix.cons_val]; ring
theorem transpose_Z (a : R) : (Z a)ᵀ = Z (-a) := Matrix.ext (by simp [color_forall,Z,Matrix.cons_val])
def combination [DecidableEq ι] (a x s y t : R) (j : Jet (Matrix ι ι R)) := a • (1 : Matrix ι ι R) + x • j.x + s • j.xx + (y • j.y + t • j.yy) + ((x*y) • j.xy + (s*y) • j.xxy + (x*t) • j.xyy + (s*t) • j.xxyy)
variable (a p r c d u ur v vr x s y t : R)
/-- Each diagonal block contains the same free covariant Laplace part. The two mixed blocks are transposes with phases exchanged. -/ private theorem off_sum (hx : x^2=s-s^2) (hy : y^2=t-t^2) : off u vr x s y t = (x*y) • Z (2*(1+u)*(1+vr)) + (s*y) • cubX u vr + (x*t) • cubY u vr + (s*t) • quart u vr := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N,rx,ry,off,cubX,cubY,quart,Matrix.mul_apply,Fin.sum_univ_three,Z,Matrix.cons_val, Matrix.vecHead,Matrix.vecTail,Function.swap]
  all_goals ring_nf
  all_goals simp only [hx,hy]; ring
theorem stencil_eq (hp : p = 2*(u-ur)) (hr : r = 2*(v-vr)) (hc : 4*c = 2*(u+ur)) (hd : 4*d = 2*(v+vr)) (hx : x^2=s-s^2) (hy : y^2=t-t^2) : stencil a u ur v vr x s y t = combination a x s y t (jet p r c d u ur v vr) := by
  unfold stencil combination jet; dsimp only; rw [off_sum u vr x s y t hx hy,off_sum ur v x s y t hx hy,← fromBlocks_one (l:=Fin 3) (m:=Fin 3)]; simp only [dup,C,F,H,fromBlocks_smul,fromBlocks_add,smul_zero,add_zero,zero_add, Matrix.transpose_add,Matrix.transpose_smul,transpose_Z,add_assoc,neg_mul,hp,hr]; congr 1
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [delta,pure0,pure1,diag0,diag1,N,rx,ry,fourth0,fourth1,Matrix.mul_apply, Fin.sum_univ_three,P,Q,A,B,Z,sP,sQ,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,Function.swap,hc,hd]
  all_goals ring_nf
  all_goals simp only [hx,hy]; ring
