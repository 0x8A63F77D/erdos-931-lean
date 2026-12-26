module
public import Conjectures.Erdos.P931.FourThreeBernsteinCore

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree

/-- Bernstein change-of-basis coefficient over any commutative ring.
The zero for m<p is part of the definition. -/
def bridgeBernsteinWeight {R : Type*} [CommRing R] (V p m : ℕ) : R :=
  if p ≤ m then (4:R)^p * ((V-p).choose (m-p) : R) else 0

theorem bridgeWeight_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (V p m : ℕ) :
    φ (bridgeBernsteinWeight V p m) = (bridgeBernsteinWeight V p m : S) := by
  have h4 : φ (4:R) = (4:S) := by exact map_natCast φ 4
  by_cases hm : p ≤ m
  · simp [bridgeBernsteinWeight, hm, h4]
  · simp [bridgeBernsteinWeight, hm]

#print axioms bridgeWeight_map

end Conjectures.Erdos.P931.FourThree
