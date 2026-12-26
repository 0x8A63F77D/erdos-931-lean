module
public import Erdos931.Geometry.Strict.StrictOddLinearCaps

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

omit [CharZero K] [DecidableEq K] in
theorem strictOddRootPoly_recur (h : ℕ) :
    (strictAPRootPoly (2*(h+1)+1) : K[X])=
      (X^2-C ((2*((h+1:ℕ):K))^2))*strictAPRootPoly (2*h+1) := by
  unfold strictAPRootPoly
  have hen : 2*(h+1)+1=(2*h+2)+1 := by omega
  rw [hen,Finset.prod_range_succ',Finset.prod_range_succ]
  have he (i : ℕ) : strictAPLabel (2*h+3) (i+1)=strictAPLabel (K:=K) (2*h+1) i := by
    simp only [strictAPLabel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring
  have he0 : strictAPLabel (2*h+3) 0= -(2*((h+1:ℕ):K)) := by
    simp only [strictAPLabel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_zero]
    ring
  have he1 : strictAPLabel (2*h+3) (2*h+1+1)= 2*((h+1:ℕ):K) := by
    simp only [strictAPLabel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring
  rw [show 2*h+2+1=2*h+3 by omega]
  simp_rw [he,he0]
  -- the last remaining endpoint was translated by one before the split
  have hend : strictAPLabel (2*h+1) (2*h+1)=2*((h+1:ℕ):K) := by
    simp only [strictAPLabel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring
  rw [hend]
  simp only [map_neg,sub_neg_eq_add,map_pow]
  ring

omit [CharZero K] [DecidableEq K] in
theorem strictOddRootPoly_reflect (h : ℕ) :
    (strictAPRootPoly (2*h+1) : K[X]).comp (-X) = -strictAPRootPoly (2*h+1) := by
  induction h with
  | zero => simp [strictAPRootPoly,strictAPLabel]
  | succ h ih =>
    rw [strictOddRootPoly_recur,mul_comp,sub_comp,pow_comp,X_comp,C_comp,ih]
    ring

omit [CharZero K] [DecidableEq K] in
theorem strictOddResidue_reflect (k h : ℕ) (x y : K) :
    strictAPResidue k (2*h+1) x (-y)=strictAPResidue k (2*h+1) x y := by
  have he := congrArg derivative (strictOddRootPoly_reflect (K:=K) h)
  rw [derivative_comp,derivative_neg,derivative_X,derivative_neg,neg_one_mul,neg_inj] at he
  have hv := congrArg (eval y) he
  rw [eval_comp,eval_neg,eval_X] at hv
  unfold strictAPResidue
  rw [hv]

def strictOddPositive (h : ℕ) (a : Fin (h+1)) : K := 2*(a.val:K)

omit [DecidableEq K] [CharZero K] in
theorem strictOddPositive_mem (h : ℕ) (a : Fin (h+1)) :
    strictOddPositive (K:=K) h a=strictAPLabel (2*h+1) (h+a.val) := by
  simp only [strictOddPositive,strictAPLabel,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

omit [CharZero K] in
theorem strictOddLabel_cases (h : ℕ) (y : K) (hy : y∈strictAPLabels (2*h+1)) :
    ∃ a : Fin (h+1), y=strictOddPositive h a ∨ y= -strictOddPositive h a := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_range.mp hi
  by_cases hhi : h ≤ i
  · refine ⟨⟨i-h,by omega⟩,Or.inl ?_⟩
    simp only [strictAPLabel,strictOddPositive,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_sub hhi]
    ring
  · refine ⟨⟨h-i,by omega⟩,Or.inr ?_⟩
    have hih : i≤h := by omega
    simp only [strictAPLabel,strictOddPositive,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_sub hih]
    ring

omit [CharZero K] [DecidableEq K] in
theorem strictOddGrid_reflect (q : ℕ) (p : StrictShiftIndex q 3→K[X])
    (hodd : ∀ i,i.2.val=1→p i=0) (x y z : K) :
    strictGridValue p x (-y) z = strictGridValue p x y z := by
  unfold strictGridValue
  apply Finset.sum_congr rfl
  intro i _
  have h : i.2.val=0∨i.2.val=1∨i.2.val=2 := by have := i.2.isLt; omega
  rcases h with h|h|h
  · simp [h]
  · simp [hodd i h]
  · simp [h]

/-- Full grid dimension bound for odd lengths; the row budget is
k(h+1), not k(2h+1), since both signed partners are genuine duplicates. -/
theorem strictOddSpace_dimension (k h q M D j : ℕ) :
    (∑ i,(strictOddCap k (2*h+1) q M D i-j))≤
      Module.finrank K (strictOddSpace (K:=K) k (2*h+1) q M D j)+k*(h+1) := by
  classical
  let d := fun i=>strictOddCap k (2*h+1) q M D i-j
  let U := strictRows_cap (K:=K) d
  let N := strictOddSpace (K:=K) k (2*h+1) q M D j
  have hnU : N≤U := fun _ hp=>hp.1
  let T := (strictAPLabels (K:=K) k × Fin (h+1))→K
  let L : U→ₗ[K] T :=
    { toFun := fun p a=>strictGridValue p.val a.1.val (strictOddPositive h a.2)
        (strictAPResidue k (2*h+1) a.1.val (strictOddPositive h a.2))
      map_add' := by
        intros; funext a
        simp [strictGridValue,add_mul,Finset.sum_add_distrib,Pi.add_apply]
        rfl
      map_smul' := by
        intro c p
        funext a
        unfold strictGridValue
        change ∑ i,((c•p.val) i).eval a.1.val*(strictOddPositive h a.2)^i.2.val*
          strictAPResidue k (2*h+1) a.1.val (strictOddPositive h a.2)^i.1.val =
          c*(∑ i,(p.val i).eval a.1.val*(strictOddPositive h a.2)^i.2.val*
            strictAPResidue k (2*h+1) a.1.val (strictOddPositive h a.2)^i.1.val)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply,eval_smul,smul_eq_mul]
        ring }
  have he : LinearMap.ker L=N.comap U.subtype := by
    ext p
    change L p=0 ↔ p.val∈N
    constructor
    · intro hz
      refine ⟨p.property,?_⟩
      intro x hx y hy
      obtain ⟨a,ha|ha⟩ := strictOddLabel_cases h y hy
      · rw [ha]
        exact congrFun hz (⟨x,hx⟩,a)
      · rw [ha,strictOddResidue_reflect,strictOddGrid_reflect]
        · exact congrFun hz (⟨x,hx⟩,a)
        · intro i hi
          ext r
          rw [coeff_zero]
          exact p.property i r (by simp [d,strictOddCap,hi])
    · intro hz
      funext a
      apply hz.2 a.1.val a.1.property
      rw [strictOddPositive_mem]
      exact Finset.mem_image.mpr ⟨h+a.2.val,Finset.mem_range.mpr (by have := a.2.isLt; omega),rfl⟩
  let : FiniteDimensional K U := strictRows_cap_finite d
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [he] at hdim
  have hk := (Submodule.comapSubtypeEquivOfLe hnU).finrank_eq
  have hr := Submodule.finrank_le (LinearMap.range L)
  have hT : Module.finrank K T=k*(h+1) := by
    simp [T,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,strictAPLabels_card]
  rw [hT] at hr
  have hu := strictRows_cap_dim_ge (K:=K) d
  change (∑ i,d i)≤Module.finrank K N+k*(h+1)
  change (∑ i,d i)≤Module.finrank K U at hu
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddRootPoly_recur
#print axioms Conjectures.Erdos.P931.strictOddRootPoly_reflect
#print axioms Conjectures.Erdos.P931.strictOddResidue_reflect
#print axioms Conjectures.Erdos.P931.strictOddLabel_cases
#print axioms Conjectures.Erdos.P931.strictOddGrid_reflect
#print axioms Conjectures.Erdos.P931.strictOddSpace_dimension
