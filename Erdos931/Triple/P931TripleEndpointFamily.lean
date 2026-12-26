module
public import Erdos931.Assembly.P931ConditionalAssembly
public import Erdos931.Triple.GlobalTripleFirstEndpointCertified

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

/-- The independently replayed exact first endpoint removes it from the
remaining finite certificate family; all other slopes stay explicit. -/
theorem tripleCertificateFamily_from_except_firstEndpoint
    (h : ∀ z : ℚ, 1 < z → z < 3/2 → z ≠ 7/6 → CertifiedTripleSlope z) :
    TripleCertificateFamily := by
  intro z h1 h2
  by_cases hz : z = 7/6
  · subst z
    exact firstEndpointCertified
  · exact h z h1 h2 hz

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.tripleCertificateFamily_from_except_firstEndpoint
