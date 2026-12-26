module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderNumeric

@[expose] public section

/-!
# Exact endpoint weights and the complete projective implication
The same original columns appear in the arithmetic certificate and
the geometric strict dominance test. The green SlopeMargins affine
lemma transports endpoint inequalities throughout any open cell or
singleton.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open ProjectiveTransport Finset
noncomputable section
variable {n N : ℕ}

def eWeight (k l : ℕ) (m : Col n) : ℤ := weight k l m 1 0
def hWeight (k l : ℕ) (m : Col n) : ℤ := weight k l m 0 1

theorem weight_linear (k l : ℕ) (m : Col n) (M D : ℤ) :
    weight k l m M D = eWeight k l m*M+hWeight k l m*D := by
  unfold eWeight hWeight weight
  ring

def marginF (k l A : ℕ) (top : Col n) : ℤ :=
  ((k:ℤ)-1)*n-(k:ℤ)*A-eWeight k l top
def marginG (k l B : ℕ) (top : Col n) : ℤ :=
  -(l:ℤ)*B-hWeight k l top

def WeightCertificate (k l A B : ℕ) (a b : ℚ) (cols : Fin N → Col n) (top : Col n) : Prop :=
  AffineCertificate a b (marginF k l A top) (marginG k l B top) ∧
    ∀ j : Fin N, AffineCertificate a b (eWeight k l top-eWeight k l (cols j):ℤ)
      (hWeight k l top-hWeight k l (cols j):ℤ)

instance (k l A B : ℕ) (a b : ℚ) (cols : Fin N → Col n) (top : Col n) :
    Decidable (WeightCertificate k l A B a b cols top) :=
  inferInstanceAs (Decidable (AffineCertificate a b (marginF k l A top) (marginG k l B top) ∧ ∀ j : Fin N, AffineCertificate a b
    (eWeight k l top-eWeight k l (cols j):ℤ) (hWeight k l top-hWeight k l (cols j):ℤ)))

theorem positiveCross {a b : ℚ} {f g M D : ℤ} (hm : 0 < M)
    (hc : AffineCertificate a b f g)
    (hz : InSlopeCell a b ((D:ℚ)/(M:ℚ))) :
    0 < f*M+g*D := by
  have hmq : (0:ℚ) < (M:ℚ) := by exact_mod_cast hm
  have h := mul_pos hmq (affineCertificate_sound hc hz)
  have e : (M:ℚ)*((f:ℚ)+(g:ℚ)*((D:ℚ)/(M:ℚ)))=(f:ℚ)*M+(g:ℚ)*D := by
    field_simp [hmq.ne']
  rw [e] at h
  exact_mod_cast h

theorem admissible_of_weightCertificate (k l A B : ℕ) (a b : ℚ)
    (cols : Fin N → Col n) (top : Col n)
    (hc : WeightCertificate k l A B a b cols top) {M D : ℤ} (hm : 0 < M)
    (hz : InSlopeCell a b ((D:ℚ)/(M:ℚ))) :
    admissible k l M D A B univ cols top := by
  constructor
  · have h := positiveCross hm hc.1 hz
    unfold marginF marginG at h
    rw [weight_linear]
    nlinarith only [h]
  · intro j _
    have h := positiveCross hm (hc.2 j) hz
    rw [weight_linear,weight_linear]
    nlinarith only [h]

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual first-order projective exclusion for a complete arithmetic
certificate, transported from exact rational rows. -/
theorem projectiveExclusion_of_witness (k l A B : ℕ) (a b : ℚ)
    (cols : Fin N → Col n) (top : Col n)
    (hc : WeightCertificate k l A B a b cols top)
    (hw : ∃ w : Fin N → ℚ, TaylorOK (centeredLabels k) (centeredLabels l) A B
      (withTop univ) (plus 1 w) (plus top cols))
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (α h β j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card+
      (symmetricDifference (pMarks f (apLabels α h k)) (pMarks g (apLabels β j l))).card ≤ 2)
    (hproper : ∀ P ∈ pPoles f, polePart P g*pDegree f = pDegree g*polePart P f)
    (hz : InSlopeCell a b ((pDegree g:ℚ)/(pDegree f:ℚ))) : False := by
  obtain ⟨w,ht⟩ := hw
  exact projectiveSlopeCriterion f g hf hg α h β j hh hj k l hp hbudget hproper
    A B univ (fun i => (w i : K)) cols top
    (centeredTaylorOK_map (Rat.castHom K) k l A B univ w cols top ht)
    (admissible_of_weightCertificate k l A B a b cols top hc (pDegree_pos f hf) hz)

#print axioms positiveCross
#print axioms admissible_of_weightCertificate
#print axioms projectiveExclusion_of_witness
end
end Conjectures.Erdos.P931.GeneralFirstOrder

