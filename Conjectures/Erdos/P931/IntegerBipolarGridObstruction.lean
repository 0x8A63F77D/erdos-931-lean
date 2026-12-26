module
public import Conjectures.Erdos.P931.IntegerBipolarMoment

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

/-- Exact arithmetic contradiction for a full inverse image of a
finite real set on a finite, uniformly spaced grid.  The degree
is even and at least four. -/
theorem integerBipolar_no_full_inverse_positive
    (P : ℝ[X]) (d : ℕ) (hd : 2≤d) (hdeg : P.natDegree=2*d)
    (hp : 0<P.leadingCoeff) (S T : Finset ℝ) (hT : 2≤T.card)
    (s : ℝ) (hs : 0<s)
    (hstep : ∀ x∈S,∀ y∈S,x<y→(∀ z∈S,¬(x<z ∧ z<y))→y=x+s)
    (hI : ∀ z:ℝ,z∈S↔P.eval z∈T)
    (hSplit : ∀ y∈T,(P-C y).Splits) : False := by
  classical
  let a := T.min' (Finset.card_pos.mp (by omega))
  have ha : a∈T := Finset.min'_mem _ _
  let U := T.erase a
  have hUc : U.card=T.card-1 := Finset.card_erase_of_mem ha
  let b := U.min' (Finset.card_pos.mp (by omega))
  have hbU : b∈U := Finset.min'_mem _ _
  have hb : b∈T := (Finset.mem_erase.mp hbU).2
  have hab : a<b := lt_of_le_of_ne (Finset.min'_le _ _ hb) (Finset.mem_erase.mp hbU).1.symm
  have hadj (z : ℝ) (hz : z∈T) : ¬(a<z ∧ z<b) := by
    intro h
    have hzu : z∈U := Finset.mem_erase.mpr ⟨h.1.ne',hz⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ hzu)) h.2
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  change P.natDegree=2*q+2 at hdeg
  obtain ⟨A,B,hA,hB,hAe,hBe,hAv,hBv,hsep⟩ := integerBipolar_two_interleaving P (2*q) hdeg a b hab.ne
    (hSplit a ha) (hSplit b hb)
  have hpos : 0<P.natDegree := by omega
  have hAlt := integerBipolar_alternating_motion (d:=q+1) P a b hab hp hpos A B hAe (hSplit a ha) hBv hsep
  have hAm (i : Fin (2*q+2)) : A i∈S := (hI _).mpr (by rw [hAv]; exact ha)
  have hBm (i : Fin (2*q+2)) : B i∈S := (hI _).mpr (by rw [hBv]; exact hb)
  have hInterval := integerBipolar_interval_levels P a b hab A B hpos (hSplit a ha) (hSplit b hb)
    hAe hBe hA hB hAv hBv hsep
  have hmotion (i : Fin (2*q+2)) :
      (i.val%2=0→B i=A i-s) ∧ (i.val%2=1→B i=A i+s) := by
    constructor
    · intro hi
      have hle := (hAlt i).1 hi
      have he := hstep (B i) (hBm i) (A i) (hAm i) hle
        (by
          intro z hz hzlt
          have hv := hInterval i z (by simpa only [min_eq_right hle.le] using hzlt.1)
            (by simpa only [max_eq_left hle.le] using hzlt.2)
          exact hadj (P.eval z) ((hI z).mp hz) hv)
      linarith
    · intro hi
      have hle := (hAlt i).2 hi
      exact hstep (A i) (hAm i) (B i) (hBm i) hle
        (by
          intro z hz hzlt
          have hv := hInterval i z (by simpa only [min_eq_left hle.le] using hzlt.1)
            (by simpa only [max_eq_right hle.le] using hzlt.2)
          exact hadj (P.eval z) ((hI z).mp hz) hv)
  have hlt := integerBipolar_paired_square_growth (q+1) (by omega) s hs A B hA hmotion
  have heq := integerBipolar_equal_square_sum P a b (by omega) (hSplit a ha) (hSplit b hb) A B hAe hBe
  exact (ne_of_lt hlt) heq

/-- Reflection of the target handles either leading sign. -/
theorem integerBipolar_no_full_inverse
    (P : ℝ[X]) (d : ℕ) (hd : 2≤d) (hdeg : P.natDegree=2*d)
    (S T : Finset ℝ) (hT : 2≤T.card)
    (s : ℝ) (hs : 0<s)
    (hstep : ∀ x∈S,∀ y∈S,x<y→(∀ z∈S,¬(x<z ∧ z<y))→y=x+s)
    (hI : ∀ z:ℝ,z∈S↔P.eval z∈T)
    (hSplit : ∀ y∈T,(P-C y).Splits) : False := by
  by_cases hp : 0<P.leadingCoeff
  · exact integerBipolar_no_full_inverse_positive P d hd hdeg hp S T hT s hs hstep hI hSplit
  · have hne : P.leadingCoeff≠0 := by
      apply leadingCoeff_ne_zero.mpr
      intro h
      rw [h,natDegree_zero] at hdeg
      omega
    let V := T.image fun y=> -y
    have hV : 2≤V.card := by rw [show V.card=T.card from Finset.card_image_of_injective _ neg_injective]; exact hT
    have hdeg' : (-P).natDegree=2*d := by simpa only [natDegree_neg] using hdeg
    have hp' : 0<(-P).leadingCoeff := by rw [leadingCoeff_neg]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hne)
    have hI' (z : ℝ) : z∈S↔(-P).eval z∈V := by
      rw [eval_neg,hI]
      constructor
      · intro hz
        exact Finset.mem_image.mpr ⟨P.eval z,hz,rfl⟩
      · intro hz
        obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz
        rwa [neg_injective he] at hy
    have hS' (y : ℝ) (hy: y∈V) : (-P-C y).Splits := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [show -P-C (-x)=-(P-C x) by rw [map_neg]; ring]
      exact (hSplit x hx).neg
    exact integerBipolar_no_full_inverse_positive (-P) d hd hdeg' hp' S V hV s hs hstep hI' hS'

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerBipolar_no_full_inverse_positive
#print axioms Conjectures.Erdos.P931.integerBipolar_no_full_inverse
