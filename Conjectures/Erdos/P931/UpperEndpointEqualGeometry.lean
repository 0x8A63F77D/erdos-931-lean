module
public import Conjectures.Erdos.P931.UpperEndpointSigned

/-! Common actual geometry for equal block lengths; retain the sign,
square, and strict quadratic trace for a single common endpoint
constant. The generic point-capacity lemma is the same true-disjoint
fibre sum used for the unequal and triple cases. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

/-- All equal-length marked roots, with the very same actual constant
obtained from the rational numerator identity. -/
theorem actualEqualUpperGeometry
    (F G : RatFunc ℂ) (n : ℕ)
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
    ∃ c : ℂ, c≠0 ∧ c.im=0 ∧
      (∀ i≤n,∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
        ∃ j≤n,a∈markedFibre G j) ∧
      (∀ j≤n,∀ a∈markedFibre G j,
        (¬∃ i≤n,a∈markedFibre F i)→a=0) ∧
      (∀ i≤n,∀ j≤n,∀ a∈markedFibre F i,a∈markedFibre G j →
        0<markedMultiplicity G j a ∧
        endpointNormalizedW n (n+1) c F a =
          (-1:ℂ)^(n-j+n-i)*(Nat.choose n i:ℂ)/
            ((markedMultiplicity G j a:ℂ)*(Nat.choose n j:ℂ)) ∧
        ((endpointNormalizedW n (n+1) c F a)^2).re=
          (Nat.choose n i:ℝ)^2/
            ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2)) ∧
      ∃ A B C₀ : ℝ,0<A ∧ ∀ i≤n,
        markedMoment F n n c i=A*(i:ℝ)^2+B*(i:ℝ)+C₀ := by
  have hmode' : (G.denom.natDegree=0 ∧ F.denom.natDegree=0) ∨
      (G.num.natDegree=2*G.denom.natDegree ∧ F.num.natDegree=2*F.denom.natDegree) :=
    hmode.elim (fun h=>Or.inl ⟨h.2,h.1⟩) (fun h=>Or.inr ⟨h.2,h.1⟩)
  obtain ⟨c,hc,hID,hW,hEarly,hzero⟩ := actualEndpointMarkerGeometry G F n (n+1)
    (by omega) hGroots hFroots hG hF hmode' hshare hend
  have hnum := endpointNumerator_of_ratFunc_identity G F
    (consecutiveLabels (K:=ℂ) (n+1)) (consecutiveLabels (K:=ℂ) (n+1)) c
    hGroots hFroots hmode' (by simpa only [consecutiveLabels_card] using hend) hID
  have hcReal := upperNumeratorConstant_real G.num F.num G.denom.natDegree F.denom.natDegree
    hG hF _ _ c hGreal hFreal hnum
  have hcCast : (c.re:ℂ)=c := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hcReal.symm
  have hcR : c.re≠0 := by
    intro h
    apply hc
    rw [← hcCast,h,Complex.ofReal_zero]
  have hE : ∀ i≤n, ∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤n,a∈markedFibre G j := by
    simp only [markedFibre,Multiset.mem_toFinset,markedMultiplicity]
    intro i hi a ha
    exact hEarly i (by omega) a ha
  refine ⟨c,hc,hcReal,hE,?_ ,?_ ,?_⟩
  · intro j hj a ha hnone
    have hno : ¬∃ i : ℕ, i<n+1 ∧ a∈(F.num-C (i:ℂ)*F.denom).roots := by
      rintro ⟨i,hi,hia⟩
      exact hnone ⟨i,by omega,Multiset.mem_toFinset.mpr hia⟩
    exact (hzero j hj a (Multiset.mem_toFinset.mp ha) hno).1
  · intro i hi j hj a ha hb
    have hG0 : G.num-C (j:ℂ)*G.denom≠0 := by
      rw [ratFunc_denom_eq_X_pow G hGroots,← fibrePolynomial]
      exact fibrePolynomial_nonzero G.num G.denom.natDegree hG _
    have hm : 0<markedMultiplicity G j a :=
      (rootMultiplicity_pos hG0).mpr ((mem_roots hG0).mp (Multiset.mem_toFinset.mp hb))
    have hs := actualUpperSignedResidue_fromIdentity F G n n c hFroots hGroots hF hG
      hmode hend hID i j hi hj a (hE i hi a ha).1 ha hb
    have hsq := hW j hj i (by omega) a (Multiset.mem_toFinset.mp hb) (Multiset.mem_toFinset.mp ha)
    have hreal :
        (Nat.choose ((n+1)-1) i:ℂ)^2/
          ((rootMultiplicity a (G.num-C (j:ℂ)*G.denom):ℂ)^2*(Nat.choose n j:ℂ)^2) =
        (((Nat.choose n i:ℝ)^2/
          ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2):ℝ):ℂ) := by
      simp only [Nat.add_sub_cancel,Complex.ofReal_div,Complex.ofReal_mul,
        Complex.ofReal_pow,Complex.ofReal_natCast,markedMultiplicity]
    rw [hreal] at hsq
    exact ⟨hm,hs,(congrArg Complex.re hsq).trans (Complex.ofReal_re _)⟩
  · have hWscale (a : ℂ) : endpointNormalizedW n (n+1) c F a=(c.re:ℂ)*endpointEulerAt F a := by
      simp only [endpointNormalizedW,Nat.add_sub_cancel,hcCast]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),one_mul]
    have hFm : F.denom.natDegree=0 ∨ F.num.natDegree=2*F.denom.natDegree :=
      hmode.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
    obtain ⟨A,B,C₀,hA,hTrace⟩ := actualEulerSquareTraceReal F c.re hcR hFroots hF hFm
    refine ⟨A,B,C₀,hA,?_⟩
    intro i hi
    rw [markedMoment_eq_realTrace F n n c i (fun a ha=>(hE i hi a ha).2.1)]
    simpa only [markedFibre,markedMultiplicity,hWscale,Complex.ofReal_natCast] using
      hTrace (i:ℝ)

/-- Generic true-root point capacity. The point function may include
a scaling factor, but all multiplicity sums on the right are actual.
The proof does not need distinct late-root labels for any point,
only the existence of one true containing late fibre. -/
theorem upperPointCapacity
    (F G : RatFunc ℂ) (n r : ℕ) (H : ℕ→ℂ→ℝ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hEarly : ∀ i≤n,∀ a∈markedFibre F i,a≠0 ∧ ∃ j≤r,a∈markedFibre G j)
    (hpoint : ∀ i≤n,∀ j≤r,∀ a∈markedFibre F i,a∈markedFibre G j →
      H i a≤(markedMultiplicity G j a:ℝ)*(Nat.choose r j:ℝ)) :
    (∑ i∈Finset.range (n+1),∑ a∈markedFibre F i,H i a)≤
      (G.num.natDegree:ℝ)*2^r := by
  classical
  let U := (Finset.range (n+1)).biUnion (markedFibre F)
  have hdisj := markedFibre_disjoint F n hFroots hF
    (fun i hi a ha => (hEarly i hi a ha).1)
  calc
    _ ≤ ∑ i∈Finset.range (n+1),∑ a∈markedFibre F i,
        ∑ j∈Finset.range (r+1),lateCharge G r j a := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤n := by have := Finset.mem_range.mp hi; omega
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨_,j,hj,hja⟩ := hEarly i hi' a ha
      have hh := hpoint i hi' j hj a ha hja
      have ht : lateCharge G r j a ≤ ∑ j∈Finset.range (r+1),lateCharge G r j a :=
        Finset.single_le_sum (fun k _=>lateCharge_nonneg G r k a)
          (Finset.mem_range.mpr (by omega))
      exact hh.trans (by simpa only [lateCharge,ite_eq_left hja] using ht)
    _ = ∑ a∈U,∑ j∈Finset.range (r+1),lateCharge G r j a :=
      (Finset.sum_biUnion hdisj).symm
    _ = ∑ j∈Finset.range (r+1),∑ a∈U,lateCharge G r j a := Finset.sum_comm
    _ ≤ ∑ j∈Finset.range (r+1),(G.num.natDegree:ℝ)*(Nat.choose r j:ℝ) :=
      Finset.sum_le_sum (fun j _=>lateCharge_capacity G r j U hGroots hG)
    _ = _ := by rw [← Finset.mul_sum,realChooseSum]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualEqualUpperGeometry
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperPointCapacity
