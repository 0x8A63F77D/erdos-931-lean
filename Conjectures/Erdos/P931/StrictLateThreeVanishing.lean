module
public import Conjectures.Erdos.P931.StrictLateThreeGrid

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K]

theorem strictLateThree_taylorCoeff (p : K[X]) (x : K) (r : ℕ) :
    (Polynomial.taylor x p).coeff r=∑ u∈p.support,p.coeff u*bin u r x := by
  rw [Polynomial.taylor_coeff,hasseDeriv_apply,Polynomial.sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [eval_monomial,bin]
  ring

theorem strictLateThreeRow_taylor (p : StrictLateThreeIndex→K[X]) (x y z : K) (r t : ℕ) :
    GeneralFirstOrder.taylor (strictRowColumnSet p) (fun a=>(p a.1).coeff a.2) strictRowCol x y z (r,0,t)=
      strictLateThreeJet x z r t p := by
  unfold GeneralFirstOrder.taylor
  rw [strictRowColumnSet_sum]
  change _=∑ i,(Polynomial.taylor x (p i)).coeff r*bin i.1.val t z
  apply Finset.sum_congr rfl
  intro i _
  rw [strictLateThree_taylorCoeff,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  simp [rowTerm,strictRowCol,bin]
  ring

variable [CharZero K] [DecidableEq K]

omit [CharZero K] in
theorem strictLateThreeGrid_value (k : ℕ) (d : StrictLateThreeIndex→ℕ)
    (p : strictLateThreeSpace (K:=K) k d) (x : K) (hx : x∈strictAPLabels k)
    (s : StrictLateThreeIndex) : (p.val s).eval x=0 := by
  have he : s.2=0 := Subsingleton.elim _ _
  have h := congrFun p.property.2 (⟨x,hx⟩,Sum.inl s.1)
  change (p.val (s.1,0)).eval x=0 at h
  simpa [← he] using h

omit [CharZero K] in
theorem strictLateThreeGrid_first (k : ℕ) (d : StrictLateThreeIndex→ℕ)
    (p : strictLateThreeSpace (K:=K) k d) (x : K) (hx : x∈strictAPLabels k)
    (b t : Fin 2) : strictLateThreeJet x (strictLateThreeCenter k x b) 1 t.val p.val=0 :=
  congrFun p.property.2 (⟨x,hx⟩,Sum.inr (Sum.inl (b,t)))

omit [CharZero K] in
theorem strictLateThreeGrid_second (k : ℕ) (d : StrictLateThreeIndex→ℕ)
    (p : strictLateThreeSpace (K:=K) k d) (x : K) (hx : x∈strictAPLabels k)
    (b : Fin 2) : strictLateThreeJet x (strictLateThreeCenter k x b) 2 0 p.val=0 :=
  congrFun p.property.2 (⟨x,hx⟩,Sum.inr (Sum.inr b))

theorem strictLateThreeCenter_cases (k : ℕ) (x y : K) (hy : y∈strictAPLabels 3) :
    ∃ b : Fin 2, strictAPResidue k 3 x y=strictLateThreeCenter k x b := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  have hj' := Finset.mem_range.mp hj
  unfold strictAPResidue strictLateThreeCenter
  rw [strictLateThree_RootPoly]
  have hder : (X*(X^2-C 4):K[X]).derivative=C 3*X^2-C 4 := by
    simp [derivative_mul,C_ofNat]
    ring
  rw [hder]
  interval_cases j
  · refine ⟨0,?_⟩
    norm_num [strictAPLabel]
  · refine ⟨1,?_⟩
    norm_num [strictAPLabel]
  · refine ⟨0,?_⟩
    norm_num [strictAPLabel]

/-- The true 13k conditions imply every required Taylor vanishing:
all zero-X coefficients vanish for arbitrary multiplicity ratio;
positive X order forces x=y=1 and only (1,0),(1,1),(2,0). -/
theorem strictLateThree_TaylorOK (k : ℕ) (d : StrictLateThreeIndex→ℕ)
    (p : strictLateThreeSpace (K:=K) k d) :
    TaylorOK (strictAPLabels k) (strictAPLabels 3) 1 2
      (strictRowColumnSet p.val) (fun a=>(p.val a.1).coeff a.2) strictRowCol := by
  intro i hi j hj x y hx hy hc r hr hlt
  have hY : r.2.1=0 := by
    obtain ⟨a,ha,hra⟩ := Finset.mem_biUnion.mp hr
    have ht := (Finset.mem_product.mp hra).2
    have hv := (Finset.mem_product.mp ht).1
    have hv' := Finset.mem_range.mp hv
    change r.2.1<a.1.2.val+1 at hv'
    have h := a.1.2.isLt
    omega
  obtain ⟨a,b,c⟩ := r
  change b=0 at hY
  subst b
  change c+(1+a)*x+2*y<6 at hlt
  rw [strictLateThreeRow_taylor]
  by_cases ha : a=0
  · subst a
    unfold strictLateThreeJet
    change ∑ s,(Polynomial.taylor i (p.val s)).coeff 0 * bin s.1.val c _=0
    apply Finset.sum_eq_zero
    intro s _
    rw [taylor_coeff_zero,strictLateThreeGrid_value k d p i hi s,zero_mul]
  · have hx' : 2*x≤(1+a)*x := Nat.mul_le_mul_right x (by omega)
    have he : x=1 ∧ y=1 := by omega
    obtain ⟨rfl,rfl⟩ := he
    have hc : centre (strictAPLabels k) (strictAPLabels 3) i j 1 1=strictAPResidue k 3 i j := by
      unfold centre strictAPResidue
      rw [strictAPRootPoly_labelWeight k i hi,strictAPRootPoly_labelWeight 3 j hj]
      simp
    rw [hc]
    obtain ⟨u,hu⟩ := strictLateThreeCenter_cases k i j hj
    rw [hu]
    have ht : a=1 ∧ c≤1 ∨ a=2 ∧ c=0 := by omega
    rcases ht with ⟨rfl,hc⟩|⟨rfl,rfl⟩
    · exact strictLateThreeGrid_first k d p i hi u ⟨c,by omega⟩
    · exact strictLateThreeGrid_second k d p i hi u

omit [CharZero K] in
theorem strictLateThree_weights (k M D : ℕ) (hM : 0<M)
    (p : strictLateThreeSpace (K:=K) k (strictLateThreeCap k M D)) :
    strictKernelWeights k 3 M D 1 2 (strictRowColumnSet p.val) strictRowCol := by
  intro a ha
  have hn := (strictRowColumnSet_mem p.val a.1 a.2).mp ha
  have hc : a.2<strictLateThreeCap k M D a.1 := by
    by_contra! h
    exact hn (p.property.1 _ _ h)
  have he := (strictLateThreeCap_iff k M D hM a.1 a.2).mp hc
  unfold weight strictRowCol
  unfold strictLateThreeNumerator at he
  simp at *
  linarith only [he]

variable [IsAlgClosed K]

/-- A real nonzero late-three kernel row supplies a genuine Y-free
relation, with no numerical or geometric certificates beyond the
previously verified strict marked differential budget. -/
theorem strictLateThree_vanishes (k : ℕ) (F G : InfinityPoleMap K)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels 3) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (p : strictLateThreeSpace (K:=K) k (strictLateThreeCap k F.M G.M)) :
    ∑ i,(p.val i).eval₂ (algebraMap K (RatFunc K)) F.map*(strictAPRationalRatio k 3 F.map G.map)^i.1.val=0 := by
  let I : Finset K := strictAPLabels k
  let J : Finset K := strictAPLabels 3
  let ω := markedLogForm I F.map
  let θ := markedLogForm J G.map
  have hω : ω≠0 := strictKernel_markedLogForm_nonzero I F
  have ht := strictLateThree_TaylorOK k (strictLateThreeCap k F.M G.M) p
  have hW : strictKernelWeights I.card J.card F.M G.M 1 2
      (strictRowColumnSet p.val) strictRowCol := by
    change strictKernelWeights (strictAPLabels (K:=K) k).card (strictAPLabels (K:=K) 3).card _ _ _ _ _ _
    rw [strictAPLabels_card,strictAPLabels_card]
    exact strictLateThree_weights k F.M G.M F.M_pos p
  have hz := strictKernel_vanishes I J F G hp hj hinf hfin 1 2
    (strictRowColumnSet p.val) (fun a=>(p.val a.1).coeff a.2) strictRowCol ht hW
  have hclear := clearEval (strictRowColumnSet p.val)
    (fun a=>algebraMap K (RatFunc K) ((p.val a.1).coeff a.2))
    strictRowCol F.map G.map ω θ hω
  have he : ω^6*GeneralFirstOrder.eval (strictRowColumnSet p.val)
      (fun a=>algebraMap K (RatFunc K) ((p.val a.1).coeff a.2))
      strictRowCol F.map G.map (θ/ω)=0 := hclear.trans hz
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 6 hω)
  rw [strictRow_eval] at he'
  convert he' using 1
  apply Finset.sum_congr rfl
  intro i _
  have hv : i.2.val=0 := by have := i.2.isLt; omega
  rw [hv,pow_zero,mul_one]
  rfl

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateThreeRow_taylor
#print axioms Conjectures.Erdos.P931.strictLateThree_TaylorOK
#print axioms Conjectures.Erdos.P931.strictLateThree_weights
#print axioms Conjectures.Erdos.P931.strictLateThree_vanishes
