module
public import Conjectures.Erdos.P931.UpperEndpointEqualReverse
public import Conjectures.Erdos.P931.UpperEndpointTriple

/-! Complete normalized upper endpoint. The only reality assumptions
are the two leading coefficients and the early constant coefficient
(which is used only for a possible exceptional root in the long,
equal-length case). -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
noncomputable section

theorem noUpperNormalized
    (F G : RatFunc ℂ) (n r : ℕ) (hr : 2≤r) (hn : r≤n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hFzeroReal : (F.num.coeff 0).im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (r+1), a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) (n+1), a∈(F.num-C i*F.denom).roots)
    (hend : (r+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    False := by
  rcases lt_or_eq_of_le hn with hlt|heq
  · exact noUpperUnequalNormalized F G n r hr hlt hFroots hGroots hF hG hmode hFreal hGreal hshare hend
  · subst r
    by_cases hn7 : 7≤n
    · exact noUpperEqualLargeNormalized F G n hn7 hFroots hGroots hF hG hmode hFreal hGreal hFzeroReal hshare hend
    interval_cases n
    · exact noUpperTripleNormalized F G hFroots hGroots hF hG hmode hFreal hGreal hshare hend
    · exact noUpperEqualSmallOddNormalized F G 3 (Or.inl rfl) hFroots hGroots hF hG hmode hFreal hGreal hshare hend
    · exact noUpperEqualEvenNormalized F G 4 (by decide) (by decide) hFroots hGroots hF hG hmode hFreal hGreal hshare hend
    · exact noUpperEqualSmallOddNormalized F G 5 (Or.inr rfl) hFroots hGroots hF hG hmode hFreal hGreal hshare hend
    · exact noUpperEqualEvenNormalized F G 6 (by decide) (by decide) hFroots hGroots hF hG hmode hFreal hGreal hshare hend

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.noUpperNormalized
