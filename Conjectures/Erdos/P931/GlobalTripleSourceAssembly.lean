module
public import Conjectures.Erdos.P931.TripleProjective
public import Conjectures.Erdos.P931.GlobalTripleFirstOpenCertified
public import Conjectures.Erdos.P931.GlobalTripleFirstEndpointCertified
public import Conjectures.Erdos.P931.GlobalTripleSecondOpenCertified
public import Conjectures.Erdos.P931.GlobalTripleSecondEndpointCertified
public import Conjectures.Erdos.P931.GlobalTripleThirdOpenCertified
public import Conjectures.Erdos.P931.GlobalTripleThirdEndpointCertified
public import Conjectures.Erdos.P931.GlobalTripleFourthOpenCertified

@[expose] public section

namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section

/-- This is the full slope dispatch, independent of actual rational maps.
Every possible slope in the strict interior chooses one certified
source list; the same choice is used at all actual shared marks and poles. -/
theorem tripleInternalSlopeCertificates_from_rows
    (hFirstOpen : TripleSourceRows firstOpenGroups)
    (hFirstEndpoint : TripleSourceRows firstEndpointGroups)
    (hSecondOpen : TripleSourceRows secondOpenGroups)
    (hSecondEndpoint : TripleSourceRows secondEndpointGroups)
    (hThirdOpen : TripleSourceRows thirdOpenGroups)
    (hThirdEndpoint : TripleSourceRows thirdEndpointGroups)
    (hFourthOpen : TripleSourceRows fourthOpenGroups)
    (z : ℚ) (hz1 : 1 < z) (hz3 : z < 3/2) :
    CertifiedTripleSlope z := by
  rcases lt_trichotomy z (7/6:ℚ) with h | rfl | h
  · exact firstOpenCertified_from_rows hFirstOpen z hz1 h
  · exact firstEndpointCertified_from_rows hFirstEndpoint
  · rcases lt_trichotomy z (5/4:ℚ) with h' | rfl | h'
    · exact secondOpenCertified_from_rows hSecondOpen z h h'
    · exact secondEndpointCertified_from_rows hSecondEndpoint
    · rcases lt_trichotomy z (4/3:ℚ) with h'' | rfl | h''
      · exact thirdOpenCertified_from_rows hThirdOpen z h' h''
      · exact thirdEndpointCertified_from_rows hThirdEndpoint
      · exact fourthOpenCertified_from_rows hFourthOpen z h'' hz3

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Full projective-line rigidity for the strictly internal degree ratio
of three AP labels on each side, conditional only on the explicit row
interfaces. This smoke statement is not the final unconditional theorem. -/
theorem noTripleProjective_internal_from_rows
    (hFirstOpen : TripleSourceRows firstOpenGroups)
    (hFirstEndpoint : TripleSourceRows firstEndpointGroups)
    (hSecondOpen : TripleSourceRows secondOpenGroups)
    (hSecondEndpoint : TripleSourceRows secondEndpointGroups)
    (hThirdOpen : TripleSourceRows thirdOpenGroups)
    (hThirdEndpoint : TripleSourceRows thirdEndpointGroups)
    (hFourthOpen : TripleSourceRows fourthOpenGroups)
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (apLabels a h)) (pMarks g (apLabels b j))).card ≤ 2)
    (z : ℚ) (hz1 : 1 < z) (hz3 : z < 3/2)
    (hRatio : ∀ P ∈ pPoles f, (polePart P g : ℚ)/(polePart P f : ℚ) = z) :
    False := by
  obtain ⟨gs, hw, hrows, hcert⟩ := tripleInternalSlopeCertificates_from_rows hFirstOpen hFirstEndpoint hSecondOpen hSecondEndpoint hThirdOpen hThirdEndpoint hFourthOpen z hz1 hz3
  exact tripleProjectiveRigidity_from_certificates gs hw hrows
    f g hf hg a h b j hh hj hp hbudget z hz1 hz3 hRatio hcert

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.tripleInternalSlopeCertificates_from_rows
#print axioms Conjectures.Erdos.P931.noTripleProjective_internal_from_rows
#print axioms Conjectures.Erdos.P931.firstOpenCertified_from_rows
#print axioms Conjectures.Erdos.P931.firstEndpointCertified_from_rows
#print axioms Conjectures.Erdos.P931.secondOpenCertified_from_rows
#print axioms Conjectures.Erdos.P931.secondEndpointCertified_from_rows
#print axioms Conjectures.Erdos.P931.thirdOpenCertified_from_rows
#print axioms Conjectures.Erdos.P931.thirdEndpointCertified_from_rows
#print axioms Conjectures.Erdos.P931.fourthOpenCertified_from_rows
