module
public import Conjectures.Erdos.P931.UpperEndpointTripleCore

/-!
# Complete normalized real triple upper endpoint exclusion

All charge and trace terms use one constant and one family of
actual root sets. The positive signed quadratic trace contradicts
the total true multiplicity capacity at degree ratio 3/2.
-/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem simpleMarkedRealSum
    (F : RatFunc ℂ) (i : ℕ) (f : ℂ→ℂ)
    (hsimple : ∀ a∈markedFibre F i,markedMultiplicity F i a=1) :
    (∑ a∈markedFibre F i,(f a).re)=
      (∑ a∈markedFibre F i,(markedMultiplicity F i a:ℂ)*f a).re := by
  have hh : (∑ a∈markedFibre F i,(markedMultiplicity F i a:ℂ)*f a)=
      ∑ a∈markedFibre F i,f a := by
    apply Finset.sum_congr rfl
    intro a ha
    simp only [hsimple a ha,Nat.cast_one,one_mul]
  rw [hh]
  change _=Complex.reAddGroupHom _
  simp only [map_sum,Complex.coe_reAddGroupHom]

/-- The signed moment h=2W²−W is actually a strictly convex
quadratic in the early label. The linear trace does not alter its
positive quadratic coefficient. -/
theorem actualTripleTracePositive
    (F : RatFunc ℂ) (c : ℂ) (hc : c≠0) (hreal : c.im=0)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hmode : F.denom.natDegree=0 ∨ F.num.natDegree=2*F.denom.natDegree)
    (hsimple : ∀ i≤2,∀ a∈markedFibre F i,markedMultiplicity F i a=1)
    (hWreal : ∀ i≤2,∀ a∈markedFibre F i,∃ x : ℝ,
      endpointNormalizedW 2 3 c F a=(x:ℂ)) :
    ∃ A B C₀ : ℝ, 0<A ∧ ∀ i≤2,
      (∑ a∈markedFibre F i,tripleVal F c a)=A*(i:ℝ)^2+B*(i:ℝ)+C₀ := by
  have hcCast : (c.re:ℂ)=c := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hreal.symm
  have hcR : c.re≠0 := by
    intro h
    apply hc
    rw [← hcCast,h,Complex.ofReal_zero]
  have hW (a : ℂ) : endpointNormalizedW 2 3 c F a=c*endpointEulerAt F a := by
    norm_num [endpointNormalizedW,Nat.factorial]
  have hWR (a : ℂ) : endpointNormalizedW 2 3 c F a=(c.re:ℂ)*endpointEulerAt F a := by
    rw [hcCast,hW]
  obtain ⟨A,B,C₀,hA,hSq⟩ := actualEulerSquareTraceReal F c.re hcR hroots hF hmode
  obtain ⟨B₁,C₁,hLin⟩ := actualEulerLinearTraceReal F c hroots hF hmode
  have hM₂ (i : ℕ) (hi : i≤2) :
      markedMoment F 2 2 c i=A*(i:ℝ)^2+B*(i:ℝ)+C₀ := by
    rw [markedMoment_eq_realTrace F 2 2 c i (hsimple i hi)]
    simpa only [markedFibre,markedMultiplicity,hWR,Complex.ofReal_natCast] using hSq (i:ℝ)
  have hM₁ (i : ℕ) (hi : i≤2) :
      (∑ a∈markedFibre F i,(endpointNormalizedW 2 3 c F a).re)=B₁*(i:ℝ)+C₁ := by
    rw [simpleMarkedRealSum F i (fun a=>endpointNormalizedW 2 3 c F a) (hsimple i hi)]
    simpa only [markedFibre,markedMultiplicity,hW,Complex.ofReal_natCast] using hLin (i:ℝ)
  refine ⟨2*A,2*B-B₁,2*C₀-C₁,by positivity,?_⟩
  intro i hi
  calc
    _ = ∑ a∈markedFibre F i,
        (2*((endpointNormalizedW 2 3 c F a)^2).re-(endpointNormalizedW 2 3 c F a).re) := by
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨x,hx⟩ := hWreal i hi a ha
      simp only [tripleVal,tripleH,hx,← Complex.ofReal_pow,Complex.ofReal_re]
    _ = 2*markedMoment F 2 2 c i-
      (∑ a∈markedFibre F i,(endpointNormalizedW 2 3 c F a).re) := by
      simp only [Finset.sum_sub_distrib,← Finset.mul_sum,markedMoment]
    _ = _ := by rw [hM₂ i hi,hM₁ i hi]; ring

/-- The true real normalized rational maps with triple labels cannot
have upper-endpoint ratio 3/2. All roots, values, and traces are
genuine, with the same endpoint constant; no field order on ℂ or
unstated real-root assumption is used. -/
theorem noUpperTripleNormalized
    (F G : RatFunc ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 3, a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3, a∈(F.num-C i*F.denom).roots)
    (hend : 3*G.num.natDegree=3*F.num.natDegree+G.num.natDegree) :
    False := by
  obtain ⟨c,hc,hcReal,hE,hSigned⟩ :=
    actualTripleLocalGeometry F G hFroots hGroots hF hG hmode hFreal hGreal hshare hend
  have hm : F.denom.natDegree=0 ∨ F.num.natDegree=2*F.denom.natDegree :=
    hmode.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  have hreal : ∀ i≤2,∀ a∈markedFibre F i,∃ x : ℝ,
      endpointNormalizedW 2 3 c F a=(x:ℂ) := by
    intro i hi a ha
    obtain ⟨j,_,_,_,hs⟩ := hSigned i hi a ha
    exact ⟨tripleW i j (markedMultiplicity G j a),hs⟩
  obtain ⟨A,B,C₀,hA,hTrace⟩ := actualTripleTracePositive F c hc hcReal hFroots hF hm
    (fun i hi a ha=>(hE i hi a ha).2.1) hreal
  let Hsum (i : ℕ) := ∑ a∈markedFibre F i,tripleVal F c a
  let Bsum (i : ℕ) := ∑ a∈markedFibre F i,tripleCharge F G c a
  let M := (F.num.natDegree:ℝ)
  let D := (G.num.natDegree:ℝ)
  have hcard (i : ℕ) (hi : i≤2) : ((markedFibre F i).card:ℝ)=M :=
    markedFibre_cardReal F i hFroots hF (fun a ha=>(hE i hi a ha).2.1)
  have hlocal (i : ℕ) (hi : i≤2) (a : ℂ) (ha : a∈markedFibre F i) :
      ((i=0 ∨ i=2)→tripleVal F c a≤1 ∧ 2≤tripleCharge F G c a) ∧
        (i=1→4≤tripleVal F c a+tripleCharge F G c a) := by
    obtain ⟨j,hj,hja,he,hs⟩ := hSigned i hi a ha
    exact triplePoint_actual F G c i j hi hj a hja he hs
  have hOuter (i : ℕ) (hi : i=0 ∨ i=2) : Hsum i≤M ∧ 2*M≤Bsum i := by
    have hi' : i≤2 := by omega
    constructor
    · calc
        Hsum i ≤ ∑ a∈markedFibre F i,(1:ℝ) :=
          Finset.sum_le_sum (fun a ha=>((hlocal i hi' a ha).1 hi).1)
        _=M := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hcard i hi']
    · calc
        2*M = ∑ a∈markedFibre F i,(2:ℝ) := by
          rw [Finset.sum_const,nsmul_eq_mul,hcard i hi']; ring
        _≤Bsum i := Finset.sum_le_sum (fun a ha=>((hlocal i hi' a ha).1 hi).2)
  have hMid : 4*M≤Hsum 1+Bsum 1 := by
    calc
      _ = ∑ a∈markedFibre F 1,(4:ℝ) := by
        rw [Finset.sum_const,nsmul_eq_mul,hcard 1 (by omega)]; ring
      _ ≤ ∑ a∈markedFibre F 1,(tripleVal F c a+tripleCharge F G c a) :=
        Finset.sum_le_sum (fun a ha=>(hlocal 1 (by omega) a ha).2 rfl)
      _ = _ := by simp only [Finset.sum_add_distrib,Hsum,Bsum]
  have hcap : (∑ i∈Finset.range 3,Bsum i)≤4*D+M :=
    tripleCharge_capacity F G c hc hFroots hGroots hF hG (fun i hi a ha=>(hE i hi a ha).1)
  have hcap' : Bsum 0+Bsum 1+Bsum 2≤4*D+M := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using hcap
  have hdeg : 2*G.num.natDegree=3*F.num.natDegree := by omega
  have hdegR : 2*D=3*M := by
    change (2:ℝ)*(G.num.natDegree:ℝ)=3*(F.num.natDegree:ℝ)
    exact_mod_cast hdeg
  have h₀ := hOuter 0 (Or.inl rfl)
  have h₂ := hOuter 2 (Or.inr rfl)
  have h₁ : M≤Hsum 1 := by linarith only [hcap',hdegR,h₀.2,h₂.2,hMid]
  have hT₀ : Hsum 0=C₀ := by simpa [Hsum] using hTrace 0 (by omega)
  have hT₁ : Hsum 1=A+B+C₀ := by simpa [Hsum] using hTrace 1 (by omega)
  have hT₂ : Hsum 2=A*4+B*2+C₀ := by
    have h := hTrace 2 (by omega)
    norm_num at h
    exact h
  linarith only [hA,h₀.1,h₂.1,h₁,hT₀,hT₁,hT₂]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualTripleTracePositive
#print axioms Conjectures.Erdos.P931.UpperEndpoint.noUpperTripleNormalized
