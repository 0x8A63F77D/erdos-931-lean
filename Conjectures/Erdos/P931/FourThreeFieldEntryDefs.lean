module
public import Conjectures.Erdos.P931.FourThreeBridgeCore
public import Conjectures.Erdos.P931.FourThreeBernsteinWeight

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree

def bridgeEta (i : ℕ) : ℤ := 4*(i:ℤ)^3-20*(i:ℤ)
def bridgeSignedY (mid : Bool) (y : ℕ) : ℤ :=
  if mid then -2*(y:ℤ) else (y:ℤ)

def bridgeXZValid (r c f u s t : ℕ) : Prop :=
  r ≤ u ∧ f ≤ t ∧ t-f ≤ c ∧ c ≤ s+t-f

instance (r c f u s t : ℕ) : Decidable (bridgeXZValid r c f u s t) := by
  unfold bridgeXZValid
  infer_instance

/-- Exact X and the two shifted jet-variable coefficients;
the Y-variable is handled by the Bernstein change of basis. -/
def bridgeXZEntry {K : Type*} [Field K] (i z h : K) (r c f u s t : ℕ) : K :=
  if bridgeXZValid r c f u s t then
    (u.choose r : K)*i^(u-r) * (t.choose f : K) *
      (s.choose (c+f-t) : K) * z^(s+t-c-f)*h^(t-f)
  else 0

variable {K : Type*} [Field K] [CharZero K]

def bridgeResidueCentre (i : ℕ) (mid : Bool) (x y : ℕ) : K :=
  ((bridgeEta i / 8 : ℤ) : K) * ((bridgeSignedY mid y : ℤ):K)/(x:K)

def bridgeResidueSlope (i x : ℕ) : K :=
  ((bridgeEta i : ℤ):K)/(x:K)

def bridgeScale (n i x c f : ℕ) : K :=
  (x:K)^(n-c) * ((bridgeEta i / 8 : ℤ):K)^c *
    ((bridgeEta i * bridgeEta i / 8 : ℤ):K)^f

/-- Unscaled coefficient of the m-th Bernstein block. -/
def bridgeUnscaledEntry (V i r m : ℕ) (mid : Bool) (x y c f u v s t : ℕ) : K :=
  (bridgeBernsteinWeight V (v/2) m : K) *
    bridgeXZEntry (i:K) (bridgeResidueCentre i mid x y)
      (bridgeResidueSlope i x) r c f u s t

end Conjectures.Erdos.P931.FourThree
