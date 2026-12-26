module
public import Conjectures.Erdos.P931.StrictLateFourDoubleGrid

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators LaurentSeries
noncomputable section
variable {K : Type*} [Field K]

def strictLateFourColumns (p : Fin 14→K[X]) : Finset (Fin 14×ℕ) :=
  Finset.univ.biUnion fun i=>(p i).support.map ⟨fun u=>(i,u),fun _ _ h=>congrArg Prod.snd h⟩

def strictLateFourCol (a : Fin 14×ℕ) : Col 6 :=
  ⟨a.2,strictLateFourV a.1,strictLateFourS a.1,by change a.1.val/2≤6; have := a.1.isLt; omega⟩

theorem strictLateFourColumns_mem (p : Fin 14→K[X]) (i : Fin 14) (u : ℕ) :
    (i,u)∈strictLateFourColumns p↔(p i).coeff u≠0 := by
  classical
  unfold strictLateFourColumns
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hj
    change (j,v)=(i,u) at he
    cases he
    exact mem_support_iff.mp hv
  · intro h
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_map.mpr ⟨u,mem_support_iff.mpr h,rfl⟩⟩

theorem strictLateFourColumns_sum {A : Type*} [AddCommMonoid A]
    (p : Fin 14→K[X]) (f : Fin 14×ℕ→A) :
    ∑ a∈strictLateFourColumns p,f a=∑ i,∑ u∈(p i).support,f (i,u) := by
  classical
  unfold strictLateFourColumns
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

/-- Evaluation of the genuine supported columns equals the original
fourteen-layer polynomial expression. -/
theorem strictLateFour_eval {A : Type*} [Field A] (f : K→+*A)
    (p : Fin 14→K[X]) (x y z : A) :
    GeneralFirstOrder.eval (strictLateFourColumns p) (fun a=>f ((p a.1).coeff a.2))
      strictLateFourCol x y z=
      ∑ i,(p i).eval₂ f x*y^strictLateFourV i*z^strictLateFourS i := by
  unfold GeneralFirstOrder.eval
  rw [strictLateFourColumns_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_eq_sum,Polynomial.sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  unfold strictLateFourCol mono
  ring

/-- The four genuine ordinary Taylor coefficients are exactly the
four actual value/partial-derivative grid functionals. -/
theorem strictLateFour_taylor_zero (p : Fin 14→K[X]) (x y z : K) :
    GeneralFirstOrder.taylor (strictLateFourColumns p) (fun a=>(p a.1).coeff a.2)
      strictLateFourCol x y z (0,0,0)=strictLateFourJet 0 x y z p := by
  simp only [GeneralFirstOrder.taylor,rowTerm,bin,strictLateFourCol,
    Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,one_mul]
  rw [strictLateFourColumns_sum]
  change _=∑ i,(if (0:Fin 4)=1 then (p i).derivative.eval x else (p i).eval x)*
    strictLateFourJetWeight 0 y z i
  simp only [show (0:Fin 4)≠1 by decide,ite_false,strictLateFourJetWeight,
    show (0:Fin 4)≠2 by decide,show (0:Fin 4)≠3 by decide,Nat.sub_zero,one_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_eq_sum,Polynomial.sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem strictLateFour_taylor_X (p : Fin 14→K[X]) (x y z : K) :
    GeneralFirstOrder.taylor (strictLateFourColumns p) (fun a=>(p a.1).coeff a.2)
      strictLateFourCol x y z (1,0,0)=strictLateFourJet 1 x y z p := by
  simp only [GeneralFirstOrder.taylor,rowTerm,bin,strictLateFourCol,
    Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,one_mul]
  rw [strictLateFourColumns_sum]
  change _=∑ i,(if (1:Fin 4)=1 then (p i).derivative.eval x else (p i).eval x)*
    strictLateFourJetWeight 1 y z i
  simp only [ite_true,strictLateFourJetWeight,show (1:Fin 4)≠2 by decide,
    show (1:Fin 4)≠3 by decide,ite_false,Nat.sub_zero,one_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_eval,Polynomial.sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem strictLateFour_taylor_Y (p : Fin 14→K[X]) (x y z : K) :
    GeneralFirstOrder.taylor (strictLateFourColumns p) (fun a=>(p a.1).coeff a.2)
      strictLateFourCol x y z (0,1,0)=strictLateFourJet 2 x y z p := by
  simp only [GeneralFirstOrder.taylor,rowTerm,bin,strictLateFourCol,
    Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,one_mul]
  rw [strictLateFourColumns_sum]
  change _=∑ i,(if (2:Fin 4)=1 then (p i).derivative.eval x else (p i).eval x)*
    strictLateFourJetWeight 2 y z i
  simp only [show (2:Fin 4)≠1 by decide,ite_false,strictLateFourJetWeight,
    show (2:Fin 4)≠3 by decide,ite_true,Nat.sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_eq_sum,Polynomial.sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem strictLateFour_taylor_Z (p : Fin 14→K[X]) (x y z : K) :
    GeneralFirstOrder.taylor (strictLateFourColumns p) (fun a=>(p a.1).coeff a.2)
      strictLateFourCol x y z (0,0,1)=strictLateFourJet 3 x y z p := by
  simp only [GeneralFirstOrder.taylor,rowTerm,bin,strictLateFourCol,
    Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,one_mul]
  rw [strictLateFourColumns_sum]
  change _=∑ i,(if (3:Fin 4)=1 then (p i).derivative.eval x else (p i).eval x)*
    strictLateFourJetWeight 3 y z i
  simp only [show (3:Fin 4)≠1 by decide,ite_false,strictLateFourJetWeight,
    show (3:Fin 4)≠2 by decide,ite_true,Nat.sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_eq_sum,Polynomial.sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  ring

variable [CharZero K] [DecidableEq K]

/-- n=6, A=B=2 requires precisely the four double-simple jets;
all other reduced multiplicity pairs impose no conditions. -/
theorem strictLateFour_TaylorOK (k : ℕ) (d : Fin 14→ℕ)
    (p : strictLateFourDoubleSpace (K:=K) k d) :
    TaylorOK (strictAPLabels k) (strictAPLabels 4) 2 2 (strictLateFourColumns p.val)
      (fun a=>(p.val a.1).coeff a.2) strictLateFourCol := by
  intro i hi j hj x y hx hy hc r hr hlt
  have hx1 : (2+r.1)*x≥2*x := Nat.mul_le_mul_right _ (by omega)
  have hy1 : (2+r.2.1)*y≥2*y := Nat.mul_le_mul_right _ (by omega)
  have he : x=1 ∧ y=1 := by omega
  obtain ⟨rfl,rfl⟩ := he
  have hcentre : centre (strictAPLabels k) (strictAPLabels 4) i j 1 1=
      strictAPResidue k 4 i j := by
    unfold centre strictAPResidue
    rw [strictAPRootPoly_labelWeight k i hi,strictAPRootPoly_labelWeight 4 j hj]
    simp
  rw [hcentre]
  have hsum : r.1+r.2.1+r.2.2≤1 := by simp at hlt; omega
  obtain ⟨a,b,c⟩ := r
  have hh : (a,b,c)=(0,0,0) ∨ (a,b,c)=(1,0,0) ∨
      (a,b,c)=(0,1,0) ∨ (a,b,c)=(0,0,1) := by
    simp only [Prod.mk.injEq] at *
    omega
  rcases hh with hh|hh|hh|hh
  · rw [hh,strictLateFour_taylor_zero]
    exact strictLateFourDoubleSpace_fullGrid k d p i j hi hj 0
  · rw [hh,strictLateFour_taylor_X]
    exact strictLateFourDoubleSpace_fullGrid k d p i j hi hj 1
  · rw [hh,strictLateFour_taylor_Y]
    exact strictLateFourDoubleSpace_fullGrid k d p i j hi hj 2
  · rw [hh,strictLateFour_taylor_Z]
    exact strictLateFourDoubleSpace_fullGrid k d p i j hi hj 3

omit [CharZero K] in
theorem strictLateFour_weights (k M D : ℕ) (hM : 0<M)
    (p : strictLateFourDoubleSpace (K:=K) k (strictLateFourCap k M D)) :
    strictKernelWeights k 4 M D 2 2 (strictLateFourColumns p.val) strictLateFourCol := by
  intro a ha
  obtain ⟨i,u⟩ := a
  have hne := (strictLateFourColumns_mem p.val i u).mp ha
  have hh : u<strictLateFourCap k M D i := by
    by_contra! hn
    exact hne (p.property.1 i u hn)
  have he := (strictLateFourCap_iff k M D hM i u).mp hh
  unfold weight strictLateFourCol
  dsimp only
  unfold strictLateFourNumerator at he
  norm_num at he ⊢
  linarith only [he]

variable [IsAlgClosed K]

/-- The actual fourteen-layer double-grid kernel vanishes on the true
primitive geometry, using the sixfold differential budget, rather
than a separately assumed local order or a unique leading monomial. -/
theorem strictLateFour_vanishes (k : ℕ) (F G : InfinityPoleMap K)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels 4) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (p : strictLateFourDoubleSpace (K:=K) k (strictLateFourCap k F.M G.M)) :
    ∑ i,(p.val i).eval₂ (algebraMap K (RatFunc K)) F.map *
      G.map^strictLateFourV i * (strictAPRationalRatio k 4 F.map G.map)^strictLateFourS i=0 := by
  let I : Finset K := strictAPLabels k
  let J : Finset K := strictAPLabels 4
  let ω := markedLogForm I F.map
  let θ := markedLogForm J G.map
  have hω : ω≠0 := strictKernel_markedLogForm_nonzero I F
  have ht := strictLateFour_TaylorOK k (strictLateFourCap k F.M G.M) p
  have hW : strictKernelWeights I.card J.card F.M G.M 2 2
      (strictLateFourColumns p.val) strictLateFourCol := by
    change strictKernelWeights (strictAPLabels (K:=K) k).card (strictAPLabels (K:=K) 4).card _ _ _ _ _ _
    rw [strictAPLabels_card,strictAPLabels_card]
    exact strictLateFour_weights k F.M G.M F.M_pos p
  have hz := strictKernel_vanishes I J F G hp hj hinf hfin 2 2
    (strictLateFourColumns p.val) (fun a=>(p.val a.1).coeff a.2) strictLateFourCol ht hW
  have hclear := clearEval (strictLateFourColumns p.val)
    (fun a=>algebraMap K (RatFunc K) ((p.val a.1).coeff a.2))
    strictLateFourCol F.map G.map ω θ hω
  have he : ω^6*GeneralFirstOrder.eval (strictLateFourColumns p.val)
      (fun a=>algebraMap K (RatFunc K) ((p.val a.1).coeff a.2))
      strictLateFourCol F.map G.map (θ/ω)=0 := hclear.trans hz
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 6 hω)
  rw [strictLateFour_eval] at he'
  exact he'

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFourColumns_mem
#print axioms Conjectures.Erdos.P931.strictLateFourColumns_sum
#print axioms Conjectures.Erdos.P931.strictLateFour_eval
#print axioms Conjectures.Erdos.P931.strictLateFour_taylor_zero
#print axioms Conjectures.Erdos.P931.strictLateFour_taylor_X
#print axioms Conjectures.Erdos.P931.strictLateFour_taylor_Y
#print axioms Conjectures.Erdos.P931.strictLateFour_taylor_Z
#print axioms Conjectures.Erdos.P931.strictLateFour_TaylorOK
#print axioms Conjectures.Erdos.P931.strictLateFour_weights
#print axioms Conjectures.Erdos.P931.strictLateFour_vanishes
