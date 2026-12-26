module
public import Conjectures.Erdos.P931.UpperEndpointEqualSmallCore

/-! The exact convex-trace correction eliminates both remaining
small odd n. No enumeration of curves or degree parameters. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem smallCorrectionSum
    (S : ℕ→ℝ) (n : ℕ) (hn : n=3 ∨ n=5)
    (A B C₀ : ℝ) (hA : 0<A)
    (hR : ∀ i≤n,S i=A*(i:ℝ)^2+B*(i:ℝ)+C₀) :
    (∑ i∈Finset.range (n+1),smallCorrection n (endpointGroup n i)*S i)<0 := by
  rcases hn with rfl|rfl
  · norm_num [Finset.sum_range_succ,smallCorrection,endpointGroup]
    rw [hR 0 (by omega),hR 1 (by omega),hR 2 (by omega),hR 3 (by omega)]
    norm_num
    linarith only [hA]
  · norm_num [Finset.sum_range_succ,smallCorrection,endpointGroup]
    rw [hR 0 (by omega),hR 1 (by omega),hR 2 (by omega),hR 3 (by omega),
      hR 4 (by omega),hR 5 (by omega)]
    norm_num
    linarith only [hA]

theorem smallRowSum (M : ℝ) (n : ℕ) (hn : n=3 ∨ n=5) :
    (∑ i∈Finset.range (n+1),smallRow n (endpointGroup n i)*M)=
      (if n=3 then 12 else 37/2)*M := by
  rcases hn with rfl|rfl <;>
    norm_num [Finset.sum_range_succ,smallRow,endpointGroup] <;> ring

theorem noUpperEqualSmallOddNormalized
    (F G : RatFunc ℂ) (n : ℕ) (hn : n=3 ∨ n=5)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (n+1), a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) (n+1), a∈(F.num-C i*F.denom).roots)
    (hend : (n+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    False := by
  obtain ⟨c,hc,_,hEarly,_,hW,A,B,C₀,hA,hR⟩ :=
    actualEqualUpperGeometry F G n hFroots hGroots hF hG hmode hFreal hGreal hshare hend
  let M := (F.num.natDegree:ℝ)
  let D := (G.num.natDegree:ℝ)
  let S := markedMoment F n n c
  let T := ∑ i∈Finset.range (n+1),∑ a∈markedFibre F i,smallCharge F G n c a
  let U := ∑ i∈Finset.range (n+1),smallCorrection n (endpointGroup n i)*S i
  have hcap := smallCharge_capacity F G n hn c hc hFroots hGroots hF hG hEarly hW
  change T≤(if n=3 then 6 else 12)*D+4*M at hcap
  have hcor : U<0 := smallCorrectionSum S n hn A B C₀ hA hR
  have hrow (i : ℕ) (hi : i≤n) :
      smallRow n (endpointGroup n i)*M ≤
        (∑ a∈markedFibre F i,smallCharge F G n c a)+
          smallCorrection n (endpointGroup n i)*S i := by
    have hcard := markedFibre_cardReal F i hFroots hF (fun a ha=>(hEarly i hi a ha).2.1)
    calc
      _=∑ a∈markedFibre F i,smallRow n (endpointGroup n i) := by
        rw [Finset.sum_const,nsmul_eq_mul,hcard]
        unfold M
        ring
      _≤∑ a∈markedFibre F i,(smallCharge F G n c a+
          smallCorrection n (endpointGroup n i)*((endpointNormalizedW n (n+1) c F a)^2).re) := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨_,_,j,hj,hja⟩ := hEarly i hi a ha
        obtain ⟨he,_,hsq⟩ := hW i hi j hj a ha hja
        exact smallPoint_actual F G n hn c a i j hi hj hja he hsq
      _=_ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,S,markedMoment]
  have htotal : (if n=3 then 12 else 37/2)*M≤T+U := by
    calc
      _=∑ i∈Finset.range (n+1),smallRow n (endpointGroup n i)*M :=
        (smallRowSum M n hn).symm
      _≤∑ i∈Finset.range (n+1),((∑ a∈markedFibre F i,smallCharge F G n c a)+
          smallCorrection n (endpointGroup n i)*S i) :=
        Finset.sum_le_sum (fun i hi=>hrow i (by have := Finset.mem_range.mp hi; omega))
      _=_ := by simp only [Finset.sum_add_distrib,T,U]
  have hdeg : n*G.num.natDegree=(n+1)*F.num.natDegree := by
    rw [Nat.add_mul,Nat.one_mul] at hend
    omega
  have hdegR : (n:ℝ)*D=((n:ℝ)+1)*M := by
    change (n:ℝ)*(G.num.natDegree:ℝ)=((n:ℝ)+1)*(F.num.natDegree:ℝ)
    exact_mod_cast hdeg
  have hM : 0<M := by
    change 0<(F.num.natDegree:ℝ)
    exact_mod_cast (by omega : 0<F.num.natDegree)
  rcases hn with rfl|rfl <;> norm_num at hcap htotal hdegR <;>
    linarith only [hcap,htotal,hcor,hdegR,hM]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.smallCorrectionSum
#print axioms Conjectures.Erdos.P931.UpperEndpoint.noUpperEqualSmallOddNormalized
