import YangMills.Response.Bounds.AGapAmongFinitelyManyPointsProof
/-! In the top covariance one integration by parts produces a third cumulant and a covariance of two lower derivatives. Keep the conventions of the partition bounds for both expressions. -/  namespace YangMills.Construction.Cumulants  open Finset OrderedPartitionRecursion  variable {Ω ι : Type} [DecidableEq ι] (E : (Ω → ℝ) → ℝ)
private theorem joint_rec (h : E 1 = 1) {a : ι} {X : Finset ι} (ha : a ∉ X) (f : ι → Ω → ℝ) : E (blockProd f (insert a X)) = ∑ B ∈ X.powerset, jointCumulant E (insert a B) f * E (blockProd f (X \ B)) := by
  let M (S : Finset ι) := E (blockProd f S)
  have e (S) : jointCumulant E S f = partitionCumulant M S := SetPartition.BlockFamilies.sum_finpartition_eq S (fun P => cumulantWeight P.card * ∏ B ∈ P, M B)
  simp_rw [e]; exact moment_eq_sum_partitionCumulant_insert M (show M ∅ = 1 by unfold M;rw [(show blockProd f ∅ = 1 from funext fun x => by simp [blockProd]),h]) ha
theorem joint_pair (h : E 1 = 1) {a b : ι} (ha : a ≠ b) (f : ι → Ω → ℝ) : jointCumulant E {a,b} f = E (fun η => f a η * f b η) - E (f a) * E (f b) := by
  have hr := joint_rec E h (a:=a) (X:={b}) (by simp [ha]) f; have hh : ({b} : Finset ι).powerset = {∅,{b}} := by ext;simp [subset_singleton_iff]
  have e : blockProd f ∅ = 1 := funext fun x => by simp [blockProd]
  have e' : blockProd f {b} = f b := funext fun x => by simp [blockProd]
  have e'' : blockProd f {a,b} = fun η => f a η * f b η :=
    funext fun x => by simp [blockProd,ha]
  rw [hh,sum_insert (by simp),sum_singleton,sdiff_empty,sdiff_self,Finset.bot_eq_empty,show insert a (∅:Finset ι) = {a} from rfl,e,e',e'',h, ScaledMeanBounds.jointCumulant_singleton] at hr; linarith only [hr]
theorem joint_three (h : E 1 = 1) (f : Fin 3 → Ω → ℝ) : jointCumulant E univ f = E (fun η => f 0 η * f 1 η * f 2 η) - E (fun η => f 0 η * f 1 η) * E (f 2) - E (fun η => f 0 η * f 2 η) * E (f 1) - E (fun η => f 1 η * f 2 η) * E (f 0) + 2 * (E (f 0) * E (f 1) * E (f 2)) := by
  have hr := joint_rec E h (a:=0) (X:={1,2}) (by decide) f; have hh : ({1,2} : Finset (Fin 3)).powerset = {∅,{1},{2},{1,2}} := (by decide); have h3 : ({0,1,2} : Finset (Fin 3)) = univ := (by decide); have e : blockProd f ∅ = 1 := funext fun x => by simp [blockProd]
  have e' (b : Fin 3) : blockProd f {b} = f b := funext fun x => by simp [blockProd]
  have e'' : blockProd f {1,2} = fun η => f 1 η * f 2 η :=
    funext fun x => by simp [blockProd]
  have e''' : blockProd f univ = fun η => f 0 η * f 1 η * f 2 η :=
    funext fun x => by rw [← h3];simp [blockProd,mul_assoc]
  rw [hh,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,
    sdiff_empty,sdiff_self,Finset.bot_eq_empty,show insert 0 (∅:Finset (Fin 3)) = {0} from rfl,show ({1,2} : Finset (Fin 3)) \ {1} = {2} by decide,
    show ({1,2} : Finset (Fin 3)) \ {2} = {1} by decide,h3,e,e'',e''',e',e',h,
    ScaledMeanBounds.jointCumulant_singleton,joint_pair E h (by decide : (0:Fin 3) ≠ 1), joint_pair E h (by decide : (0:Fin 3) ≠ 2)] at hr
  linarith only [hr]
