module
public import Conjectures.Erdos.P931.GlobalTripleSourceAssembly
public import Conjectures.Erdos.P931.TripleProjective
public import Conjectures.Erdos.P931.GlobalTripleFirstOpenCertified
public import Conjectures.Erdos.P931.GlobalTripleFirstEndpointCertified
public import Conjectures.Erdos.P931.GlobalTripleSecondOpenCertified
public import Conjectures.Erdos.P931.GlobalTripleSecondEndpointCertified
public import Conjectures.Erdos.P931.GlobalTripleThirdOpenCertified
public import Conjectures.Erdos.P931.GlobalTripleThirdEndpointCertified
public import Conjectures.Erdos.P931.GlobalTripleFourthOpenCertified

@[expose] public section

/-! The full open degree-ratio interval is covered by seven fixed
certified sources. No arithmetic certificate conditions remain
in the arbitrary projective-line/AP statement. -/
namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section
/-- This is the full slope dispatch, independent of actual rational maps.
Every possible slope in the strict interior chooses one certified
source list; the same choice is used at all actual shared marks and poles. -/
theorem tripleInternalSlopeCertificates (z : ℚ) (hz1 : 1 < z) (hz3 : z < 3/2) :
    CertifiedTripleSlope z :=
  tripleInternalSlopeCertificates_from_rows firstOpenAllContracted firstEndpointAllContracted secondOpenAllContracted secondEndpointAllContracted thirdOpenAllContracted thirdEndpointAllContracted fourthOpenAllContracted z hz1 hz3

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Full projective-line rigidity for the strictly internal degree ratio
of three AP labels on each side, without normalization assumptions
or arithmetic witness hypotheses. -/
theorem noTripleProjective_internal
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (apLabels a h)) (pMarks g (apLabels b j))).card ≤ 2)
    (z : ℚ) (hz1 : 1 < z) (hz3 : z < 3/2)
    (hRatio : ∀ P ∈ pPoles f, (polePart P g : ℚ)/(polePart P f : ℚ) = z) :
    False :=
  noTripleProjective_internal_from_rows firstOpenAllContracted firstEndpointAllContracted secondOpenAllContracted secondEndpointAllContracted thirdOpenAllContracted thirdEndpointAllContracted fourthOpenAllContracted
    f g hf hg a h b j hh hj hp hbudget z hz1 hz3 hRatio

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.tripleInternalSlopeCertificates
#print axioms Conjectures.Erdos.P931.noTripleProjective_internal
