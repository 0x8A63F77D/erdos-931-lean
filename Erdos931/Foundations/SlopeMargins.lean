module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact affine slope margins in logarithmic-jet interpolation

This layer proves that the rational comparisons at the ends of the
slope cells imply the inequalities throughout the open cells. The
actual interpolation matrices, local Taylor estimates and divisor
formulas remain separate obligations.
-/

namespace Conjectures.Erdos.P931

/-- Exact endpoint tests suffice on an open interval. -/
theorem affinePositiveBetween {a b z f g : ℚ}
    (haz : a < z) (hzb : z < b)
    (ha : 0 ≤ f + g * a) (hb : 0 ≤ f + g * b)
    (hs : 0 < (f + g * a) + (f + g * b)) :
    0 < f + g * z := by
  have hba : 0 < b - a := sub_pos.mpr (lt_trans haz hzb)
  have hbz : 0 < b - z := sub_pos.mpr hzb
  have hza : 0 < z - a := sub_pos.mpr haz
  have htotal : 0 < (b - z) * (f + g * a) + (z - a) * (f + g * b) := by
    by_cases h : 0 < f + g * a
    · exact add_pos_of_pos_of_nonneg (mul_pos hbz h) (mul_nonneg hza.le hb)
    · have hp : 0 < f + g * b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hbz.le ha) (mul_pos hza hp)
  have hid :
      (b - z) * (f + g * a) + (z - a) * (f + g * b) =
        (b - a) * (f + g * z) := by ring
  rw [hid] at htotal
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hba.le h)) htotal

/-- One interval or one singleton (the degenerate interval). -/
def InSlopeCell (a b z : ℚ) : Prop :=
  (a < z ∧ z < b) ∨ (a = b ∧ z = a)

/-- The exact endpoint comparisons used by the manuscript verifiers.
For a singleton the strict sum condition is equivalent to strict
positivity at its sole member. -/
def AffineCertificate (a b f g : ℚ) : Prop :=
  0 ≤ f + g * a ∧ 0 ≤ f + g * b ∧
    0 < (f + g * a) + (f + g * b)

instance (a b f g : ℚ) : Decidable (AffineCertificate a b f g) :=
  inferInstanceAs (Decidable
    (0 ≤ f + g * a ∧ 0 ≤ f + g * b ∧
      0 < (f + g * a) + (f + g * b)))

theorem affineCertificate_sound {a b z f g : ℚ}
    (hc : AffineCertificate a b f g) (hz : InSlopeCell a b z) :
    0 < f + g * z := by
  obtain ⟨ha, hb, hs⟩ := hc
  rcases hz with ⟨haz, hzb⟩ | ⟨hab, hza⟩
  · exact affinePositiveBetween haz hzb ha hb hs
  · rw [← hab] at hs
    rw [hza]
    linarith only [hs]

/-- A column's dominance gap is another affine expression in the
slope. This statement applies to the first-order and ordinary
second-order cases, not to the exceptional nominal tie at 3/2. -/
theorem leadingDominance {a b z E C e h : ℚ}
    (hc : AffineCertificate a b (E - e) (C - h))
    (hz : InSlopeCell a b z) :
    e + z * h < E + z * C := by
  have hp := affineCertificate_sound hc hz
  linarith only [hp]

/-- A row of first- or second-order interpolation parameters.
For the first-order family the pole margin is
\`((k-1)n-kA-E) - z(lB+C)\`. In four-plus-three the
second-order weights lead to exactly this same margin.
-/
structure SlopeCase where
  left : ℚ
  right : ℚ
  k : ℕ
  l : ℕ
  n : ℕ
  A : ℕ
  B : ℕ
  E : ℤ
  C : ℤ
  V : ℕ
  deriving Repr

def SlopeCase.f (c : SlopeCase) : ℚ :=
  ((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E

def SlopeCase.g (c : SlopeCase) : ℚ :=
  -(c.l : ℚ) * c.B - c.C

def SlopeCase.certified (c : SlopeCase) : Prop :=
  AffineCertificate c.left c.right c.f c.g

instance (c : SlopeCase) : Decidable c.certified :=
  inferInstanceAs (Decidable (AffineCertificate c.left c.right c.f c.g))

/-- If the parameter row's endpoint test is true, its pole budget
is strictly positive at any slope in that cell. -/
theorem SlopeCase.positive (c : SlopeCase) (z : ℚ)
    (hc : c.certified) (hz : InSlopeCell c.left c.right z) :
    0 < (((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E) -
      z * ((c.l : ℚ) * c.B + c.C) := by
  have h := affineCertificate_sound hc hz
  change 0 < c.f + c.g * z at h
  unfold SlopeCase.f SlopeCase.g at h
  linarith only [h]

/-- Parameters from five-three-differential.md §3 and its
manuscript appendix. There is no parameter row at slope 2:
that is handled by the separate integer-ratio argument. -/
def fiveThreeCases : List SlopeCase := [
  ⟨4/3, 3/2, 5, 3, 15, 3, 5, 42, -13, 7⟩,
  ⟨3/2, 3/2, 5, 3, 19, 4, 5, 51, -12, 9⟩,
  ⟨3/2, 5/3, 5, 3, 21, 4, 5, 67, -17, 9⟩,
  ⟨5/3, 5/3, 5, 3, 22, 5, 5, 56, -11, 8⟩,
  ⟨5/3, 7/4, 5, 3, 21, 5, 5, 64, -18, 7⟩,
  ⟨7/4, 7/4, 5, 3, 21, 5, 4, 57, -11, 7⟩,
  ⟨7/4, 11/6, 5, 3, 21, 5, 4, 57, -11, 7⟩,
  ⟨11/6, 11/6, 5, 3, 20, 5, 4, 64, -17, 6⟩,
  ⟨11/6, 2, 5, 3, 21, 6, 3, 52, -8, 7⟩,
  ⟨2, 9/4, 5, 3, 17, 5, 2, 45, -7, 5⟩,
  ⟨9/4, 9/4, 5, 3, 15, 6, 2, 23, -3, 3⟩,
  ⟨9/4, 5/2, 5, 3, 15, 6, 2, 32, -7, 3⟩
]

/-- Parameters from four-three-second.md §4. -/
def fourThreeCases : List SlopeCase := [
  ⟨1, 6/5, 4, 3, 15, 2, 4, 38, -13, 6⟩,
  ⟨6/5, 6/5, 4, 3, 16, 3, 4, 31, -8, 6⟩,
  ⟨6/5, 4/3, 4, 3, 20, 4, 5, 40, -12, 5⟩,
  ⟨4/3, 4/3, 4, 3, 21, 5, 4, 44, -13, 5⟩,
  ⟨4/3, 3/2, 4, 3, 18, 4, 3, 42, -12, 6⟩,
  ⟨3/2, 3/2, 4, 3, 19, 6, 3, 16, 2, 4⟩,
  ⟨3/2, 2, 4, 3, 21, 6, 3, 42, -11, 5⟩
]

/-- The finite endpoint arithmetic is replayed by kernel reduction,
not by a floating-point check or a native-code axiom. -/
theorem fiveThreeCertificates :
    fiveThreeCases.all (fun c => decide c.certified) = true := by decide +kernel

theorem fourThreeCertificates :
    fourThreeCases.all (fun c => decide c.certified) = true := by decide +kernel

private theorem mem_of_all_certified (cs : List SlopeCase)
    (h : cs.all (fun c => decide c.certified) = true)
    {c : SlopeCase} (hc : c ∈ cs) : c.certified := by
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)

theorem fiveThreeMargin {c : SlopeCase} (hc : c ∈ fiveThreeCases)
    {z : ℚ} (hz : InSlopeCell c.left c.right z) :
    0 < (((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E) -
      z * ((c.l : ℚ) * c.B + c.C) :=
  c.positive z (mem_of_all_certified _ fiveThreeCertificates hc) hz

theorem fourThreeMargin {c : SlopeCase} (hc : c ∈ fourThreeCases)
    {z : ℚ} (hz : InSlopeCell c.left c.right z) :
    0 < (((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E) -
      z * ((c.l : ℚ) * c.B + c.C) :=
  c.positive z (mem_of_all_certified _ fourThreeCertificates hc) hz

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.affinePositiveBetween
#print axioms Conjectures.Erdos.P931.leadingDominance
#print axioms Conjectures.Erdos.P931.fiveThreeMargin
#print axioms Conjectures.Erdos.P931.fourThreeMargin

