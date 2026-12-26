module
public import Erdos931.Geometry.Strict.StrictEvenLinearCaps

@[expose] public section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

omit [CharZero K] [DecidableEq K] in
theorem strictEvenRootPoly_recur (h : ℕ) :
    (strictAPRootPoly (2*(h+1)) : K[X])=
      (X^2-C ((2*(h:K)+1)^2))*strictAPRootPoly (2*h) := by
  unfold strictAPRootPoly
  have hen : 2*(h+1)=(2*h+1)+1 := by omega
  rw [hen,Finset.prod_range_succ',Finset.prod_range_succ]
  have he (i : ℕ) : strictAPLabel (2*h+2) (i+1)=strictAPLabel (K:=K) (2*h) i := by
    simp only [strictAPLabel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring
  have he0 : strictAPLabel (2*h+2) 0= -(2*(h:K)+1) := by
    simp only [strictAPLabel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero]
    ring
  rw [show 2*h+1+1=2*h+2 by omega]
  simp_rw [he,he0]
  have hend : strictAPLabel (2*h) (2*h)=2*(h:K)+1 := by
    simp only [strictAPLabel,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [hend]
  simp only [map_neg,sub_neg_eq_add,map_pow]
  ring

omit [CharZero K] [DecidableEq K] in
theorem strictEvenRootPoly_reflect (h : ℕ) :
    (strictAPRootPoly (2*h) : K[X]).comp (-X) = strictAPRootPoly (2*h) := by
  induction h with
  | zero => simp [strictAPRootPoly]
  | succ h ih =>
    rw [strictEvenRootPoly_recur,mul_comp,sub_comp,pow_comp,X_comp,C_comp,ih]
    ring

omit [CharZero K] [DecidableEq K] in
theorem strictEvenResidue_reflect (k h : ℕ) (x y : K) :
    strictAPResidue k (2*h) x (-y)= -strictAPResidue k (2*h) x y := by
  have he := congrArg derivative (strictEvenRootPoly_reflect (K:=K) h)
  rw [derivative_comp,derivative_neg,derivative_X,neg_one_mul] at he
  have hv := congrArg (eval y) he
  rw [eval_neg,eval_comp,eval_neg,eval_X] at hv
  have h := congrArg Neg.neg hv
  rw [neg_neg] at h
  unfold strictAPResidue
  rw [h,div_neg]

def strictEvenPositive (h : ℕ) (a : Fin h) : K := 2*(a.val:K)+1

omit [DecidableEq K] [CharZero K] in
theorem strictEvenPositive_mem (h : ℕ) (a : Fin h) :
    strictEvenPositive (K:=K) h a=strictAPLabel (2*h) (h+a.val) := by
  simp only [strictEvenPositive,strictAPLabel,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

omit [CharZero K] in
theorem strictEvenLabel_cases (h : ℕ) (y : K) (hy : y∈strictAPLabels (2*h)) :
    ∃ a : Fin h, y=strictEvenPositive h a ∨ y= -strictEvenPositive h a := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_range.mp hi
  by_cases hhi : h ≤ i
  · refine ⟨⟨i-h,by omega⟩,Or.inl ?_⟩
    simp only [strictAPLabel,strictEvenPositive,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hhi]
    ring
  · refine ⟨⟨h-1-i,by omega⟩,Or.inr ?_⟩
    have hih : i≤h-1 := by omega
    have hh : 1≤h := by omega
    simp only [strictAPLabel,strictEvenPositive,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_sub hih,Nat.cast_sub hh]
    ring

omit [CharZero K] [DecidableEq K] in
theorem strictEvenGrid_reflect (m : ℕ) (p : StrictShiftIndex 3 m→K[X])
    (hodd : ∀ i,(i.1.val+i.2.val)%2≠0→p i=0) (x y z : K) :
    strictGridValue p x (-y) (-z) = strictGridValue p x y z := by
  unfold strictGridValue
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (i.1.val+i.2.val)%2=0
  · have he : (-1:K)^(i.2.val+i.1.val)=1 := by
      obtain ⟨r,hr⟩ : Even (i.2.val+i.1.val) := Nat.even_iff.mpr (by omega)
      rw [hr,pow_add]
      have hh : (-1:K)^r*(-1:K)^r=1 := by rw [←mul_pow]; simp
      exact hh
    rw [show -y=(-1:K)*y by ring,show -z=(-1:K)*z by ring,mul_pow,mul_pow,
      show (p i).eval x*((-1:K)^i.2.val*y^i.2.val)*((-1:K)^i.1.val*z^i.1.val)=
        (-1:K)^(i.2.val+i.1.val)*((p i).eval x*y^i.2.val*z^i.1.val) by rw [pow_add]; ring,
      he,one_mul]
  · simp [hodd i h]

theorem strictEvenSpace_dimension (k h M D j : ℕ) :
    (∑ i,(strictEvenCap k (2*h) M D i-j))≤
      Module.finrank K (strictEvenSpace (K:=K) k (2*h) M D j)+k*h := by
  classical
  let d := fun i=>strictEvenCap k (2*h) M D i-j
  let U := strictRows_cap (K:=K) d
  let N := strictEvenSpace (K:=K) k (2*h) M D j
  have hnU : N≤U := fun _ hp=>hp.1
  let T := (strictAPLabels (K:=K) k × Fin h)→K
  let L : U→ₗ[K] T :=
    { toFun := fun p a=>strictGridValue p.val a.1.val (strictEvenPositive h a.2)
        (strictAPResidue k (2*h) a.1.val (strictEvenPositive h a.2))
      map_add' := by
        intros; funext a
        simp [strictGridValue,add_mul,Finset.sum_add_distrib,Pi.add_apply]
        rfl
      map_smul' := by
        intro c p
        funext a
        unfold strictGridValue
        change ∑ i,((c•p.val) i).eval a.1.val*(strictEvenPositive h a.2)^i.2.val*
          strictAPResidue k (2*h) a.1.val (strictEvenPositive h a.2)^i.1.val =
          c*(∑ i,(p.val i).eval a.1.val*(strictEvenPositive h a.2)^i.2.val*
            strictAPResidue k (2*h) a.1.val (strictEvenPositive h a.2)^i.1.val)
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
      obtain ⟨a,ha|ha⟩ := strictEvenLabel_cases h y hy
      · rw [ha]
        exact congrFun hz (⟨x,hx⟩,a)
      · rw [ha,strictEvenResidue_reflect,strictEvenGrid_reflect]
        · exact congrFun hz (⟨x,hx⟩,a)
        · intro i hi
          ext r
          rw [coeff_zero]
          exact p.property i r (by simp [d,strictEvenCap,hi])
    · intro hz
      funext a
      apply hz.2 a.1.val a.1.property
      rw [strictEvenPositive_mem]
      exact Finset.mem_image.mpr ⟨h+a.2.val,Finset.mem_range.mpr (by have := a.2.isLt; omega),rfl⟩
  let : FiniteDimensional K U := strictRows_cap_finite d
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [he] at hdim
  have hk := (Submodule.comapSubtypeEquivOfLe hnU).finrank_eq
  have hr := Submodule.finrank_le (LinearMap.range L)
  have hT : Module.finrank K T=k*h := by
    simp [T,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,strictAPLabels_card]
  rw [hT] at hr
  have hu := strictRows_cap_dim_ge (K:=K) d
  change (∑ i,d i)≤Module.finrank K N+k*h
  change (∑ i,d i)≤Module.finrank K U at hu
  omega


end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEvenRootPoly_recur
#print axioms Conjectures.Erdos.P931.strictEvenRootPoly_reflect
#print axioms Conjectures.Erdos.P931.strictEvenResidue_reflect
#print axioms Conjectures.Erdos.P931.strictEvenLabel_cases
#print axioms Conjectures.Erdos.P931.strictEvenGrid_reflect
#print axioms Conjectures.Erdos.P931.strictEvenSpace_dimension
