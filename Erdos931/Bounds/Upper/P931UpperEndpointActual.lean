module
public import Erdos931.Assembly.P931ComplexInterface
public import Erdos931.Bounds.Upper.UpperEndpointRealProjectiveAP
public import Erdos931.Geometry.Projective.P931ProjectiveWindow

public section
noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint
open scoped Polynomial

theorem rational_coefficients_conj_fixed (f : RatFunc ℂ) (p q : ℚ[X])
    (hp : f.num = p.map (algebraMap ℚ ℂ))
    (hq : f.denom = q.map (algebraMap ℚ ℂ)) :
    conjRat f = f := by
  apply realFraction_fixed
  · intro i
    rw [hp,Polynomial.coeff_map]
    simp
  · intro i
    rw [hq,Polynomial.coeff_map]
    simp

theorem negativeLabels_upperAP (k : ℕ) :
    upperAPLabels k 0 (-1) = (Finset.range k).image (fun a : ℕ => -(a:ℂ)) := by
  simp [upperAPLabels]

theorem strict_upper_complex_projective
    (g : Fin 2 → RatFunc ℂ) (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (hkl : k 1 ≤ k 0)
    (hnc : ∀ i c, g i ≠ RatFunc.C c)
    (hcoeff : ∀ i, ∃ p q : ℚ[X], (g i).num = p.map (algebraMap ℚ ℂ) ∧
      (g i).denom = q.map (algebraMap ℚ ℂ))
    (hp : pPoles (g 0) = pPoles (g 1))
    (hbase : ∃ P ∈ pPoles (g 0), ∀ c : ℂ, P = some c → Complex.conjAe c = c)
    (hord : ∀ i P, P ∈ pPoles (g i) → ∀ Q ∈ pPoles (g i), polePart P (g i) = polePart Q (g i))
    (hbudget : (pPoles (g 0)).card +
      ((pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))) \
        pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ)))) ∪
       (pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ))) \
        pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))))).card ≤ 2)
    (hpos : 0 < pDegree (g 0))
    (hratio : ∀ P ∈ pPoles (g 0), (polePart P (g 1) : ℚ)/(polePart P (g 0) : ℚ) =
      (pDegree (g 1) : ℚ)/(pDegree (g 0) : ℚ))
    (hwindow : ((k 1 : ℤ)-1)*pDegree (g 1) ≤ (k 0 : ℤ)*pDegree (g 0)) :
    ((k 1 : ℤ)-1)*pDegree (g 1) < (k 0 : ℤ)*pDegree (g 0) := by
  by_contra hnot
  have hEq : ((k 1 : ℤ)-1)*pDegree (g 1) = (k 0 : ℤ)*pDegree (g 0) := by omega
  let n := k 0-1
  let r := k 1-1
  have hn : n+1 = k 0 := by dsimp [n]; have := hk 0; omega
  have hr : r+1 = k 1 := by dsimp [r]; have := hk 1; omega
  have hfixed (i : Fin 2) : conjRat (g i) = g i := by
    obtain ⟨p,q,hp,hq⟩ := hcoeff i
    exact rational_coefficients_conj_fixed _ p q hp hq
  have hreal : ∃ P : Point ℂ, realPoint P ∧ P ∈ pPoles (g 0) := by
    obtain ⟨P,hP,hR⟩ := hbase
    refine ⟨P,?_,hP⟩
    cases P with
    | none => trivial
    | some c => exact (conjAe_fixed_iff c).mp (hR c rfl)
  apply noUpperRealProjectiveAP (g 0) (g 1) n r (by have := hk 1; omega)
    (by omega) (hnc 0) (hnc 1) (hfixed 0) (hfixed 1)
    0 (-1) 0 (-1) (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (by norm_num) hp hreal (hord 0) (hord 1)
  · rw [upperExclusive,hn,hr,negativeLabels_upperAP,negativeLabels_upperAP]
    exact hbudget
  · intro P hP
    have hf : g 0 ≠ 0 := by simpa only [map_zero] using hnc 0 0
    have hpart : 0 < polePart P (g 0) := by
      have H := (mem_pPoles _ hf _).mp hP
      unfold polePart
      omega
    have h1 : (polePart P (g 0) : ℚ) ≠ 0 := by exact_mod_cast hpart.ne'
    have h2 : (pDegree (g 0) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hh := (div_eq_div_iff h1 h2).mp (hratio P hP)
    have he : (r:ℚ)*(pDegree (g 1):ℚ) = (k 0:ℚ)*(pDegree (g 0):ℚ) := by
      have he' : (r:ℤ) * pDegree (g 1) = (k 0:ℤ) * pDegree (g 0) := by
        have hR : (r:ℤ) = (k 1:ℤ)-1 := by omega
        rw [hR,hEq]
      exact_mod_cast he'
    have H : (r:ℚ)*(polePart P (g 1):ℚ) = (k 0:ℚ)*(polePart P (g 0):ℚ) := by
      apply mul_right_cancel₀ h2
      calc
        (r:ℚ)*(polePart P (g 1):ℚ)*(pDegree (g 0):ℚ) =
          (r:ℚ)*((polePart P (g 1):ℚ)*(pDegree (g 0):ℚ)) := by ring
        _ = (r:ℚ)*((pDegree (g 1):ℚ)*(polePart P (g 0):ℚ)) := by rw [hh]
        _ = ((r:ℚ)*(pDegree (g 1):ℚ))*(polePart P (g 0):ℚ) := by ring
        _ = ((k 0:ℚ)*(pDegree (g 0):ℚ))*(polePart P (g 0):ℚ) := by rw [he]
        _ = (k 0:ℚ)*(polePart P (g 0):ℚ)*(pDegree (g 0):ℚ) := by ring
    have hN : (n+1:ℤ) = (k 0:ℤ) := by omega
    rw [hN]
    exact_mod_cast H

open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical in
theorem infinite_integer_pairs_strict_upper [DecidableEq K]
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (hkl : k 1 ≤ k 0)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 ≤ x 1) :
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
      0 < pDegree (g 0) ∧ pDegree (g 0) ≤ pDegree (g 1) ∧
      (∀ P ∈ pPoles (g 0), (polePart P (g 1) : ℚ)/(polePart P (g 0) : ℚ) =
        (pDegree (g 1) : ℚ)/(pDegree (g 0) : ℚ)) ∧
      ((k 0 : ℤ)-1)*pDegree (g 0) ≤ (k 1 : ℤ)*pDegree (g 1) ∧
      ((k 1 : ℤ)-1)*pDegree (g 1) < (k 0 : ℤ)*pDegree (g 0) ∧
      IntermediateField.adjoin ℂ (Set.range g) = ⊤ := by
  obtain ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hdeg,hratio,hgen⟩ :=
    infinite_integer_pairs_complex_projective k hk S hS hgood
  let A (i : Fin 2) := (Finset.range (k i)).image (fun a : ℕ => -(a:ℂ))
  have hc (i : Fin 2) : (A i).card = k i := by
    unfold A
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.cast_injective (neg_injective h)),Finset.card_range]
  have hw := projective_degree_window (g 0) (g 1) (A 0) (A 1) (hnc 0) (hnc 1) hp hbudget
  rw [hc,hc] at hw
  exact ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hdeg,hratio,hw.1,
    strict_upper_complex_projective g k hk hkl hnc hcoef hp hbase hord hbudget hpos hratio hw.2,hgen⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.rational_coefficients_conj_fixed
#print axioms P931.UpstreamCurve.strict_upper_complex_projective
#print axioms P931.UpstreamCurve.infinite_integer_pairs_strict_upper
