module
public import Erdos931.Foundations.P931ComplexOrderedEscape
public import Erdos931.Bounds.Lower.P931LowerEndpointComplete
public import Erdos931.Geometry.Comparable.ComparableRealProjectiveComplete

public section
noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint
open scoped Polynomial
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

/-- All original nonoverlapping infinite-pair families would yield
primitive projective maps with the entire strict degree window.
Comparable-growth and both boundary slopes have been eliminated. -/
theorem infinite_integer_pairs_strict_all_windows [DecidableEq K]
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (hkl : k 1 ≤ k 0)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 + (k 0 : ℤ) ≤ x 1) :
    ∃ g : Fin 2 → RatFunc ℂ,
      (∀ i c, g i ≠ RatFunc.C c) ∧
      (∀ i, ∃ p q : ℚ[X], (g i).num = p.map (algebraMap ℚ ℂ) ∧
        (g i).denom = q.map (algebraMap ℚ ℂ)) ∧
      pPoles (g 0) = pPoles (g 1) ∧
      (∃ P ∈ pPoles (g 0), ∀ c : ℂ, P = some c → Complex.conjAe c = c) ∧
      (∀ i P, P ∈ pPoles (g i) → ∀ Q ∈ pPoles (g i), polePart P (g i) = polePart Q (g i)) ∧
      ((pPoles (g 0)).card +
        ((pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))) \
          pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ)))) ∪
         (pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ))) \
          pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))))).card ≤ 2) ∧
      0 < pDegree (g 0) ∧ pDegree (g 0) < pDegree (g 1) ∧
      (∀ P ∈ pPoles (g 0), (polePart P (g 1) : ℚ)/(polePart P (g 0) : ℚ) =
        (pDegree (g 1) : ℚ)/(pDegree (g 0) : ℚ)) ∧
      ((k 0 : ℤ)-1)*pDegree (g 0) < (k 1 : ℤ)*pDegree (g 1) ∧
      ((k 1 : ℤ)-1)*pDegree (g 1) < (k 0 : ℤ)*pDegree (g 0) ∧
      IntermediateField.adjoin ℂ (Set.range g) = ⊤ ∧
      comparableProjectiveEscape (g 0) (g 1) (k 0) := by
  obtain ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hdeg,hratio,hgen,hesc⟩ :=
    infinite_integer_pairs_complex_projective_ordered_escape k hk S hS hgood
  have hfixed (i : Fin 2) : conjRat (g i) = g i := by
    obtain ⟨p,q,hp,hq⟩ := hcoef i
    exact rational_coefficients_conj_fixed _ p q hp hq
  have hreal : ∃ P : Point ℂ, realPoint P ∧ P ∈ pPoles (g 0) := by
    obtain ⟨P,hP,hR⟩ := hbase
    refine ⟨P,?_,hP⟩
    cases P with
    | none => trivial
    | some c => exact (conjAe_fixed_iff c).mp (hR c rfl)
  have hstrict : pDegree (g 0)<pDegree (g 1) := lt_of_le_of_ne hdeg (fun he =>
    noComparable_real_projective (g 0) (g 1) (k 0) (k 1) (hk 1) hkl
      (hnc 0) (hnc 1) (hfixed 0) (hfixed 1) hp hreal (hord 0) (hord 1) hbudget he hesc)
  let A (i : Fin 2) := (Finset.range (k i)).image (fun a : ℕ => -(a:ℂ))
  have hc (i : Fin 2) : (A i).card = k i := by
    unfold A
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.cast_injective (neg_injective h)),Finset.card_range]
  have hw := projective_degree_window (g 0) (g 1) (A 0) (A 1) (hnc 0) (hnc 1) hp hbudget
  rw [hc,hc] at hw
  have hlo : ((k 0 : ℤ)-1)*pDegree (g 0) < (k 1 : ℤ)*pDegree (g 1) := by
    by_cases hql : k 1 < k 0-1
    · exact strict_lower_complex_projective_complete g k hk hql hnc hcoef hp hbase hord hbudget hpos hratio hw.1 hgen
    · have he : (k 0:ℤ)-1 ≤ k 1 := by omega
      have h1 : (0:ℤ)<k 1 := by have := hk 1; omega
      exact (mul_le_mul_of_nonneg_right he hpos.le).trans_lt (mul_lt_mul_of_pos_left hstrict h1)
  exact ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hstrict,hratio,hlo,
    strict_upper_complex_projective g k hk hkl hnc hcoef hp hbase hord hbudget hpos hratio hw.2,hgen,hesc⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.infinite_integer_pairs_strict_all_windows
