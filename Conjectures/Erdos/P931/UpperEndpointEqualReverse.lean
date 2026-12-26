module
public import Conjectures.Erdos.P931.UpperEndpointEqualReverseMoment

/-! The equal upper endpoint for n≥7. The reverse trace on genuine
late fibres is affine; its two shared extreme masses bound the
quadratic trace on early extremes, contrary to the already verified
strict scaled Jensen inequality. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem noUpperEqualLargeNormalized
    (F G : RatFunc ℂ) (n : ℕ) (hn : 7≤n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hFzeroReal : (F.num.coeff 0).im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (n+1), a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) (n+1), a∈(F.num-C i*F.denom).roots)
    (hend : (n+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    False := by
  obtain ⟨c,hc,_,hEarly,hExclusive,hW,A,B,C₀,hA,hR⟩ :=
    actualEqualUpperGeometry F G n hFroots hGroots hF hG hmode hFreal hGreal hshare hend
  have hWsq : ∀ i≤n,∀ j≤n,∀ a∈markedFibre F i,a∈markedFibre G j →
      0<markedMultiplicity G j a ∧
      ((endpointNormalizedW n (n+1) c F a)^2).re=
        (Nat.choose n i:ℝ)^2/
          ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2) :=
    fun i hi j hj a ha hb =>⟨(hW i hi j hj a ha hb).1,(hW i hi j hj a ha hb).2.2⟩
  let M := (F.num.natDegree:ℝ)
  let D := (G.num.natDegree:ℝ)
  let S := markedMoment F n n c
  let s := sharedReverse F G n
  have hnR : 7≤(n:ℝ) := by exact_mod_cast hn
  have hM : 0<M := by
    change 0<(F.num.natDegree:ℝ)
    exact_mod_cast (by omega : 0<F.num.natDegree)
  have hdeg : n*G.num.natDegree=(n+1)*F.num.natDegree := by
    rw [Nat.add_mul,Nat.one_mul] at hend
    omega
  have hstrict : F.num.natDegree<G.num.natDegree := by
    by_contra! hn'
    have hh := Nat.mul_le_mul_left n hn'
    rw [hdeg,Nat.add_mul,Nat.one_mul] at hh
    omega
  have hreal : (n:ℝ)*D=((n:ℝ)+1)*M := by
    change (n:ℝ)*(G.num.natDegree:ℝ)=((n:ℝ)+1)*(F.num.natDegree:ℝ)
    exact_mod_cast hdeg
  have hD_eq : D=((n:ℝ)+1)*M/(n:ℝ) := by
    apply (eq_div_iff (by linarith : (n:ℝ)≠0)).2
    linarith only [hreal]
  have hlateReal := lateSharedReal F G n hFroots hGroots hF hG hmode hFzeroReal hExclusive
  obtain ⟨E,C,hL⟩ := actualLateRhoAffine F G n (by omega) hFroots hGroots hF hG hmode hstrict hlateReal
  have hlo := equalOuterMean_fromGeometry F G n c (by omega) hFroots hGroots hF hG hEarly hWsq A B C₀ hA hR hend
  change M*((n:ℝ)/((n:ℝ)+1))^2<(S 0+S n)/2 at hlo
  have hshared := sharedReverse_total F G n (by omega) hFroots hGroots hF hG hEarly hend
  change (∑ j∈Finset.range (n+1),s j)≤M*(((n:ℝ)+1)*((n:ℝ)+2)/(3*(n:ℝ)))+D at hshared
  have hmean := sharedOuterReverseActual F G n (by omega) hFroots hGroots hF hG hExclusive E C hL
  change (s 0+s n)/2≤((∑ j∈Finset.range (n+1),s j)+D)/((n:ℝ)+1) at hmean
  have hs : (s 0+s n)/2≤M*((n:ℝ)+8)/(3*(n:ℝ)) := by
    calc
      _≤((∑ j∈Finset.range (n+1),s j)+D)/((n:ℝ)+1) := hmean
      _≤(M*(((n:ℝ)+1)*((n:ℝ)+2)/(3*(n:ℝ)))+D+D)/((n:ℝ)+1) :=
        div_le_div_of_nonneg_right (by linarith only [hshared]) (by positivity)
      _=_ := by
        rw [hD_eq]
        field_simp [show (n:ℝ)≠0 by linarith,show (n:ℝ)+1≠0 by positivity]
        ring
  have hup := outerMoment_reverse F G n (by omega) c hFroots hF hEarly hWsq
  change S 0+S n≤s 0+s n+2*M/(n:ℝ)^2 at hup
  have hscalar1 : ((n:ℝ)+8)/(3*(n:ℝ))≤5/7 :=
    (div_le_iff₀ (by positivity)).2 (by linarith only [hnR])
  have hnsq : 49≤(n:ℝ)^2 := by nlinarith only [hnR,sq_nonneg ((n:ℝ)-7)]
  have hscalar2 : (1:ℝ)/(n:ℝ)^2≤1/49 :=
    (div_le_iff₀ (by linarith)).2 (by linarith only [hnsq])
  have hratio : (7/8:ℝ)≤(n:ℝ)/((n:ℝ)+1) :=
    (le_div_iff₀ (by positivity)).2 (by linarith only [hnR])
  have hratio2 : (49/64:ℝ)≤((n:ℝ)/((n:ℝ)+1))^2 :=
    by nlinarith only [hratio,sq_nonneg ((n:ℝ)/((n:ℝ)+1)-7/8)]
  have h1 := mul_le_mul_of_nonneg_left hscalar1 hM.le
  have h2 := mul_le_mul_of_nonneg_left hscalar2 hM.le
  have h3 := mul_le_mul_of_nonneg_left hratio2 hM.le
  rw [mul_div_assoc] at hs
  have htwo : 2*M/(n:ℝ)^2=2*(M*(1/(n:ℝ)^2)) := by ring
  rw [htwo] at hup
  have hup' : (S 0+S n)/2≤(s 0+s n)/2+M*(1/(n:ℝ)^2) := by
    linarith only [hup]
  linarith only [h1,h2,h3,hlo,hs,hup',hM]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.noUpperEqualLargeNormalized
