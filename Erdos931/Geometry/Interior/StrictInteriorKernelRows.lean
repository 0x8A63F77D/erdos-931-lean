module
public import Erdos931.Geometry.Interior.StrictInteriorBivRows
public import Erdos931.Geometry.Interior.StrictInteriorKernelVanishing

@[expose] public section

/-!
# Actual row expansion for the cubic strict kernel
Only nonzero polynomial coefficients become columns; a degree cap
does not create spurious zero columns outside the strict weight region.
-/
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators LaurentSeries
open GeneralFirstOrder
noncomputable section
variable {K : Type*} [Field K] {n m : ℕ}

def strictRowColumnSet (p : StrictShiftIndex n m→K[X]) : Finset (StrictShiftIndex n m × ℕ) :=
  Finset.univ.biUnion fun i=>(p i).support.map ⟨fun u=>(i,u),fun _ _ h=>congrArg Prod.snd h⟩

def strictRowCol (a : StrictShiftIndex n m × ℕ) : Col n :=
  ⟨a.2,a.1.2.val,a.1.1.val,by have := a.1.1.isLt; omega⟩

theorem strictRowColumnSet_mem (p : StrictShiftIndex n m→K[X]) (i : StrictShiftIndex n m) (u : ℕ) :
    (i,u)∈strictRowColumnSet p↔(p i).coeff u≠0 := by
  classical
  unfold strictRowColumnSet
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hj
    change (j,v)=(i,u) at he
    cases he
    exact mem_support_iff.mp hv
  · intro h
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_map.mpr ⟨u,mem_support_iff.mpr h,rfl⟩⟩

theorem strictRowColumnSet_sum {A : Type*} [AddCommMonoid A]
    (p : StrictShiftIndex n m→K[X]) (f : StrictShiftIndex n m × ℕ→A) :
    ∑ a∈strictRowColumnSet p,f a = ∑ i,∑ u∈(p i).support,f (i,u) := by
  classical
  unfold strictRowColumnSet
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_map]
    rfl
  · intro i _ j _ hij
    change Disjoint ((p i).support.map ⟨fun u=>(i,u),fun _ _ h=>congrArg Prod.snd h⟩)
      ((p j).support.map ⟨fun u=>(j,u),fun _ _ h=>congrArg Prod.snd h⟩)
    rw [Finset.disjoint_left]
    intro a hi hj
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hi
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hj
    exact hij (congrArg Prod.fst (hu.trans hv.symm))

/-- Expansion of the actual polynomial row under evaluation at
three arbitrary coordinates in any extension field. -/
theorem strictRow_eval {A : Type*} [Field A] (f : K→+*A)
    (p : StrictShiftIndex n m→K[X]) (x y z : A) :
    GeneralFirstOrder.eval (strictRowColumnSet p) (fun a=>f ((p a.1).coeff a.2)) strictRowCol x y z =
      ∑ i,(p i).eval₂ f x*y^i.2.val*z^i.1.val := by
  unfold GeneralFirstOrder.eval
  rw [strictRowColumnSet_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_eq_sum,Polynomial.sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  unfold strictRowCol mono
  ring

theorem strictRow_eval_grid (p : StrictShiftIndex n m→K[X]) (x y z : K) :
    GeneralFirstOrder.eval (strictRowColumnSet p) (fun a=>(p a.1).coeff a.2) strictRowCol x y z =
      strictGridValue p x y z := by
  simpa [strictGridValue,eval₂_id] using strictRow_eval (RingHom.id K) p x y z

theorem strictRow_eval_actual (p : StrictShiftIndex n m→K[X]) (F G R : RatFunc K) :
    GeneralFirstOrder.eval (strictRowColumnSet p)
      (fun a=>algebraMap K (RatFunc K) ((p a.1).coeff a.2)) strictRowCol F G R =
      ∑ s : Fin (n+1),strictBivEval F G (strictRowBivPoly p s)*R^s.val := by
  rw [strictRow_eval,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [strictBivEval_row,Finset.sum_mul]
  rfl

variable [CharZero K] [DecidableEq K]

omit [DecidableEq K] in
theorem strictAPLabel_injective (k : ℕ) : Function.Injective (strictAPLabel (K:=K) k) := by
  intro i j h
  unfold strictAPLabel at h
  apply Nat.cast_injective (R:=K)
  linear_combination h/2

theorem strictAPLabels_card (k : ℕ) : (strictAPLabels (K:=K) k).card=k := by
  unfold strictAPLabels
  rw [Finset.card_image_of_injective _ (strictAPLabel_injective _),Finset.card_range]

theorem strictAPRootPoly_eq_prod (k : ℕ) : (strictAPRootPoly (K:=K) k)=
    ∏ x∈strictAPLabels (K:=K) k,(X-C x) := by
  unfold strictAPRootPoly strictAPLabels
  rw [Finset.prod_image (fun _ _ _ _ h=>strictAPLabel_injective k h)]

theorem strictAPRootPoly_labelWeight (k : ℕ) (x : K) (hx : x∈strictAPLabels k) :
    (strictAPRootPoly k : K[X]).derivative.eval x=labelWeight (strictAPLabels k) x := by
  rw [strictAPRootPoly_eq_prod]
  have he : (∏ y∈strictAPLabels (K:=K) k,(X-C y))=
      (X-C x)*∏ y∈(strictAPLabels (K:=K) k).erase x,(X-C y) :=
    (Finset.mul_prod_erase _ (fun y=>X-C y) hx).symm
  rw [he,derivative_mul,derivative_X_sub_C]
  simp [eval_prod,labelWeight]

/-- For n=3 and A=B=1 only the genuine double-simple value is
required; every other potential Taylor condition is vacuous. -/
theorem strictRow_cubic_TaylorOK (k l : ℕ) (p : StrictShiftIndex 3 m→K[X])
    (hp : ∀ i∈strictAPLabels k,∀ j∈strictAPLabels l,
      strictGridValue p i j (strictAPResidue k l i j)=0) :
    TaylorOK (strictAPLabels k) (strictAPLabels l) 1 1
      (strictRowColumnSet p) (fun a=>(p a.1).coeff a.2) strictRowCol := by
  intro i hi j hj x y hx hy hc r hr hlt
  have hx1 : x≤(1+r.1)*x := by nlinarith
  have hy1 : y≤(1+r.2.1)*y := by nlinarith
  have hr1 : 1+r.1≤(1+r.1)*x := by nlinarith
  have hr2 : 1+r.2.1≤(1+r.2.1)*y := by nlinarith
  have he : x=1 ∧ y=1 ∧ r.1=0 ∧ r.2.1=0 ∧ r.2.2=0 := by omega
  obtain ⟨rfl,rfl,h1,h2,h3⟩ := he
  have er : r=(0,0,0) := Prod.ext h1 (Prod.ext h2 h3)
  subst r
  have hcentre : centre (strictAPLabels k) (strictAPLabels l) i j 1 1=
      strictAPResidue k l i j := by
    unfold centre strictAPResidue
    rw [strictAPRootPoly_labelWeight k i hi,strictAPRootPoly_labelWeight l j hj]
    simp
  rw [hcentre]
  have hh : GeneralFirstOrder.taylor (strictRowColumnSet p) (fun a=>(p a.1).coeff a.2)
      strictRowCol i j (strictAPResidue k l i j) (0,0,0)=
      GeneralFirstOrder.eval (strictRowColumnSet p) (fun a=>(p a.1).coeff a.2)
        strictRowCol i j (strictAPResidue k l i j) := by
    simp [GeneralFirstOrder.taylor,GeneralFirstOrder.eval,rowTerm,bin,mono]
  rw [hh,strictRow_eval_grid]
  exact hp i hi j hj

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRowColumnSet_mem
#print axioms Conjectures.Erdos.P931.strictRowColumnSet_sum
#print axioms Conjectures.Erdos.P931.strictRow_eval
#print axioms Conjectures.Erdos.P931.strictRow_eval_grid
#print axioms Conjectures.Erdos.P931.strictRow_eval_actual
#print axioms Conjectures.Erdos.P931.strictAPRootPoly_labelWeight
#print axioms Conjectures.Erdos.P931.strictRow_cubic_TaylorOK
