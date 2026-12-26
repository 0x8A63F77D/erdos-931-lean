module
public import Conjectures.Erdos.P931.StrictInteriorGridDimension

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators LaurentSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Odd-late two-layer kernel: only the even Y powers 0 and 2 remain.
All X caps use exact strict integral weight margins. -/
def strictOddNumerator (k l q M D : ℕ) (i : StrictShiftIndex q 3) : ℤ :=
  (2*(k:ℤ)-(q:ℤ))*M-(l:ℤ)*D-(i.2.val:ℤ)*D-
    (i.1.val:ℤ)*(((k:ℤ)-1)*M-((l:ℤ)-1)*D)

def strictOddCap (k l q M D : ℕ) (i : StrictShiftIndex q 3) : ℕ :=
  if i.2.val=1 then 0 else Int.toNat ((strictOddNumerator k l q M D i-1)/(M:ℤ)+1)

theorem strictOddCap_iff (k l q M D : ℕ) (hM : 0<M)
    (i : StrictShiftIndex q 3) (u : ℕ) :
    u<strictOddCap k l q M D i ↔ i.2.val≠1 ∧ (u:ℤ)*(M:ℤ)<strictOddNumerator k l q M D i := by
  unfold strictOddCap
  split
  · simp_all
  · rw [Int.lt_toNat,Int.lt_add_one_iff,Int.le_ediv_iff_mul_le (by exact_mod_cast hM)]
    omega

abbrev strictOddSpace (k l q M D j : ℕ) : Submodule K (StrictShiftIndex q 3→K[X]) :=
  strictAPKernel k l (fun i=>strictOddCap k l q M D i-j)

omit [CharZero K] in
theorem strictOddSpace_odd_zero (k l q M D j : ℕ)
    (p : strictOddSpace (K:=K) k l q M D j) (i : StrictShiftIndex q 3) (hi : i.2.val=1) :
    p.val i=0 := by
  ext r
  rw [coeff_zero]
  exact p.property.1 i r (by simp [strictOddCap,hi])

omit [CharZero K] in
theorem strictOddSpace_weights (k l q M D j : ℕ) (hq : 2≤q) (hM : 0<M)
    (p : strictOddSpace (K:=K) k l q M D j) :
    strictKernelWeights k l M D (q-2) 1 (strictRowColumnSet p.val) strictRowCol := by
  intro a ha
  obtain ⟨i,u⟩ := a
  have hne := (strictRowColumnSet_mem p.val i u).mp ha
  have hh : u<strictOddCap k l q M D i-j := by
    by_contra! hn
    exact hne (p.property.1 i u hn)
  have hu : u<strictOddCap k l q M D i := by omega
  have he := ((strictOddCap_iff k l q M D hM i u).mp hu).2
  have hq' : ((q-2:ℕ):ℤ)=(q:ℤ)-2 := by omega
  unfold weight strictRowCol
  dsimp only
  unfold strictOddNumerator at he
  norm_num at he ⊢
  rw [hq']
  linarith only [he]

/-- Every odd two-layer grid relation has precisely the required
double-simple Taylor vanishing, for differential order q≥3. -/
theorem strictOddRow_TaylorOK (k l q : ℕ) (hq : 3≤q) (p : StrictShiftIndex q 3→K[X])
    (hp : ∀ i∈strictAPLabels k,∀ j∈strictAPLabels l,
      strictGridValue p i j (strictAPResidue k l i j)=0) :
    TaylorOK (strictAPLabels k) (strictAPLabels l) (q-2) 1
      (strictRowColumnSet p) (fun a=>(p a.1).coeff a.2) strictRowCol := by
  intro i hi j hj x y hx hy hc r hr hlt
  have hx1 : (q-2+r.1)≤(q-2+r.1)*x := by nlinarith
  have hy1 : y≤(1+r.2.1)*y := by nlinarith
  have hr2 : 1+r.2.1≤(1+r.2.1)*y := by nlinarith
  have hX : (q-2)+ (x-1) + r.1≤(q-2+r.1)*x := by
    have h := Nat.mul_le_mul_right (x-1) (show 1≤q-2+r.1 by omega)
    have e : x-1+1=x := by omega
    nlinarith only [h,e]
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

variable [IsAlgClosed K]

theorem strictOddSpace_vanishes (k l q j : ℕ) (hq : 3≤q) (F G : InfinityPoleMap K)
    (hp : F.poles=G.poles)
    (he : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (p : strictOddSpace (K:=K) k l q F.M G.M j) :
    strictGridValue (fun i=> (p.val i).map (algebraMap K (RatFunc K)))
      F.map G.map (strictAPRationalRatio k l F.map G.map)=0 := by
  let I : Finset K := strictAPLabels k
  let J : Finset K := strictAPLabels l
  let ω := markedLogForm I F.map
  let θ := markedLogForm J G.map
  have hω : ω≠0 := strictKernel_markedLogForm_nonzero I F
  have ht := strictOddRow_TaylorOK k l q hq p.val p.property.2
  have hW : strictKernelWeights I.card J.card F.M G.M (q-2) 1 (strictRowColumnSet p.val) strictRowCol := by
    change strictKernelWeights (strictAPLabels (K:=K) k).card (strictAPLabels (K:=K) l).card F.M G.M (q-2) 1 _ _
    rw [strictAPLabels_card,strictAPLabels_card]
    exact strictOddSpace_weights k l q F.M G.M j (by omega) F.M_pos p
  have hz := strictKernel_vanishes I J F G hp he hinf hfin (q-2) 1
    (strictRowColumnSet p.val) (fun a=>(p.val a.1).coeff a.2) strictRowCol ht hW
  have hclear := clearEval (strictRowColumnSet p.val)
      (fun a=>algebraMap K (RatFunc K) ((p.val a.1).coeff a.2)) strictRowCol
      F.map G.map ω θ hω
  have he' := (mul_eq_zero.mp (hclear.trans hz)).resolve_left (pow_ne_zero q hω)
  rw [strictRow_eval] at he'
  unfold strictGridValue strictAPRationalRatio
  simpa only [eval_map, I, J, ω, θ] using he'

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddCap_iff
#print axioms Conjectures.Erdos.P931.strictOddSpace_odd_zero
#print axioms Conjectures.Erdos.P931.strictOddSpace_weights
#print axioms Conjectures.Erdos.P931.strictOddRow_TaylorOK
#print axioms Conjectures.Erdos.P931.strictOddSpace_vanishes
