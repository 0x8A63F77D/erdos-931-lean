module
public import Conjectures.Erdos.P931.StrictLateFourColumns

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Four actual scalar jets: value, X derivative, Y derivative and Z derivative. -/
def strictLateFourJetWeight (a : Fin 4) (y z : K) (i : Fin 14) : K :=
  (if a=2 then (strictLateFourV i:K) else if a=3 then (strictLateFourS i:K) else 1) *
    y^(strictLateFourV i-if a=2 then 1 else 0) *
    z^(strictLateFourS i-if a=3 then 1 else 0)

def strictLateFourJet (a : Fin 4) (x y z : K) : (Fin 14→K[X])→ₗ[K] K where
  toFun p := ∑ i,(if a=1 then (p i).derivative.eval x else (p i).eval x)*
    strictLateFourJetWeight a y z i
  map_add' p q := by
    by_cases ha : a=1 <;> simp [ha,derivative_add,add_mul,Finset.sum_add_distrib]
  map_smul' c p := by
    change (∑ i,(if a=1 then ((c•p) i).derivative.eval x else ((c•p) i).eval x)*
      strictLateFourJetWeight a y z i)=c*(∑ i,(if a=1 then (p i).derivative.eval x else (p i).eval x)*
      strictLateFourJetWeight a y z i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha : a=1 <;> simp [ha,eval_smul,Pi.smul_apply] <;> ring

theorem strictLateFourJetWeight_reflect (a : Fin 4) (y z : K) (i : Fin 14) :
    strictLateFourJetWeight a (-y) (-z) i=
      (if a=2 ∨ a=3 then -1 else 1)*strictLateFourJetWeight a y z i := by
  fin_cases a <;> fin_cases i <;> norm_num [strictLateFourJetWeight,strictLateFourS,strictLateFourV] <;> ring_nf <;> simp

theorem strictLateFourJet_reflect (a : Fin 4) (x y z : K) (p : Fin 14→K[X]) :
    strictLateFourJet a x (-y) (-z) p=
      (if a=2 ∨ a=3 then -1 else 1)*strictLateFourJet a x y z p := by
  change ∑ i,(if a=1 then (p i).derivative.eval x else (p i).eval x)*
    strictLateFourJetWeight a (-y) (-z) i=_
  rw [show strictLateFourJet a x y z p=∑ i,(if a=1 then (p i).derivative.eval x else (p i).eval x)*
    strictLateFourJetWeight a y z i from rfl,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [strictLateFourJetWeight_reflect]
  ring

variable [CharZero K] [DecidableEq K]
omit [DecidableEq K] in
theorem strictLateFourResidue_reflect (k : ℕ) (x y : K) :
    strictAPResidue k 4 x (-y)=-strictAPResidue k 4 x y := by
  have hp : (strictAPRootPoly 4 : K[X])=X^4-C 10*X^2+C 9 := by
    simp [strictAPRootPoly,Finset.prod_range_succ,strictAPLabel,C_ofNat]
    ring
  unfold strictAPResidue
  rw [hp]
  have hder : (X^4-C 10*X^2+C 9 : K[X]).derivative=C 4*X^3-C 20*X := by
    norm_num [derivative_add,derivative_sub,derivative_mul,derivative_X_pow,C_ofNat]
    ring
  rw [hder]
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
  have hh : (4:K)*(-y)^3-20*(-y)=-(4*y^3-20*y) := by ring
  rw [hh,div_neg]

/-- Only the two positive-side labels are necessary; all four
actual late labels are their signed partners. -/
def strictLateFourPositive (a : Fin 2) : K := 2*(a.val:K)+1

theorem strictLateFourLabel_cases (y : K) (hy : y∈strictAPLabels 4) :
    ∃ a : Fin 2,y=strictLateFourPositive a ∨ y= -strictLateFourPositive a := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_range.mp hi
  interval_cases i
  · exact ⟨1,Or.inr (by norm_num [strictAPLabel,strictLateFourPositive])⟩
  · exact ⟨0,Or.inr (by norm_num [strictAPLabel,strictLateFourPositive])⟩
  · exact ⟨0,Or.inl (by norm_num [strictAPLabel,strictLateFourPositive])⟩
  · exact ⟨1,Or.inl (by norm_num [strictAPLabel,strictLateFourPositive])⟩

/-- All four values/partial derivatives evaluated on the true
positive-half grid. Their kernel imposes all signed grid conditions. -/
def strictLateFourGridMap (k : ℕ) :
    (Fin 14→K[X])→ₗ[K] ((strictAPLabels (K:=K) k)×Fin 2×Fin 4→K) :=
  LinearMap.pi fun a=>strictLateFourJet a.2.2 a.1.val (strictLateFourPositive a.2.1)
    (strictAPResidue k 4 a.1.val (strictLateFourPositive a.2.1))

def strictLateFourDoubleSpace (k : ℕ) (d : Fin 14→ℕ) : Submodule K (Fin 14→K[X]) :=
  strictRows_cap d ⊓ LinearMap.ker (strictLateFourGridMap k)

theorem strictLateFourDoubleSpace_fullGrid (k : ℕ) (d : Fin 14→ℕ)
    (p : strictLateFourDoubleSpace (K:=K) k d)
    (x y : K) (hx : x∈strictAPLabels k) (hy : y∈strictAPLabels 4) (a : Fin 4) :
    strictLateFourJet a x y (strictAPResidue k 4 x y) p.val=0 := by
  obtain ⟨b,hb|hb⟩ := strictLateFourLabel_cases y hy
  · subst y
    exact congrFun p.property.2 (⟨x,hx⟩,b,a)
  · subst y
    rw [strictLateFourResidue_reflect,strictLateFourJet_reflect]
    have hh : strictLateFourJet a x (strictLateFourPositive b)
        (strictAPResidue k 4 x (strictLateFourPositive b)) p.val=0 :=
      congrFun p.property.2 (⟨x,hx⟩,b,a)
    rw [hh,mul_zero]

theorem strictLateFourDoubleSpace_dimension (k : ℕ) (d : Fin 14→ℕ) :
    (∑ i,d i)≤Module.finrank K (strictLateFourDoubleSpace (K:=K) k d)+8*k := by
  classical
  let U := strictRows_cap (K:=K) d
  let N := strictLateFourDoubleSpace (K:=K) k d
  have hnU : N≤U := inf_le_left
  let L := (strictLateFourGridMap (K:=K) k).comp U.subtype
  have he : LinearMap.ker L=N.comap U.subtype := by
    ext p
    change strictLateFourGridMap k p.val=0 ↔ p.val∈N
    exact ⟨fun h=>⟨p.property,h⟩,fun h=>h.2⟩
  let : FiniteDimensional K U := strictRows_cap_finite d
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [he] at hdim
  have hk := (Submodule.comapSubtypeEquivOfLe hnU).finrank_eq
  have hr := Submodule.finrank_le (LinearMap.range L)
  have hT : Module.finrank K ((strictAPLabels (K:=K) k)×Fin 2×Fin 4→K)=8*k := by
    simp [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,strictAPLabels_card]
    omega
  rw [hT] at hr
  have hu := strictRows_cap_dim_ge (K:=K) d
  change (∑ i,d i)≤Module.finrank K N+8*k
  change (∑ i,d i)≤Module.finrank K U at hu
  omega

/-- The true double-grid kernel in late four has dimension at least 60
in the whole k≥25 strict upper-slope range. -/
theorem strictLateFourDoubleSpace_lower (k M D : ℕ) (hM : 0<M) (hk : 25≤k)
    (hhi : 3*D<k*M) :
    60≤Module.finrank K (strictLateFourDoubleSpace (K:=K) k (strictLateFourCap k M D)) := by
  have hc := strictLateFourCap_sum k M D hM hk hhi
  have hd := strictLateFourDoubleSpace_dimension (K:=K) k (strictLateFourCap k M D)
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFourJetWeight_reflect
#print axioms Conjectures.Erdos.P931.strictLateFourJet_reflect
#print axioms Conjectures.Erdos.P931.strictLateFourResidue_reflect
#print axioms Conjectures.Erdos.P931.strictLateFourLabel_cases
#print axioms Conjectures.Erdos.P931.strictLateFourDoubleSpace_fullGrid
#print axioms Conjectures.Erdos.P931.strictLateFourDoubleSpace_dimension
#print axioms Conjectures.Erdos.P931.strictLateFourDoubleSpace_lower
