module
public import Erdos931.Bounds.Lower.P931LowerEndpointActual
public import Erdos931.Bounds.Lower.P931LowerFiveNegative

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint

/-- Exact upstream reduction with primitive generation. All cases
L>q≥3 are covered except the actual discriminant estimates for L=4,q=3.
This theorem is deliberately conditional on only those remaining lemmas. -/
theorem strict_lower_complex_projective_of_discriminant_inputs
    (g : Fin 2 → RatFunc ℂ) (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (hql : k 1 < k 0-1)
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
    (hwindow : ((k 0 : ℤ)-1)*pDegree (g 0) ≤ (k 1 : ℤ)*pDegree (g 1))
    (hgen : IntermediateField.adjoin ℂ (Set.range g)=⊤)
    (hcritical : ∀ F G : RatFunc ℂ, F.denom=1 → G.denom=1 →
      0<F.num.natDegree → 0<G.num.natDegree →
      IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤ →
      ∀ y∈criticalValues G.num,
      criticalCharge G.num y≤rootMultiplicity y (fibreCollisionResultant F.num G.num))
    (hinfty : ∀ F G : RatFunc ℂ, F.denom=1 → G.denom=1 →
      0<F.num.natDegree → 0<G.num.natDegree →
      IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤ →
      5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree →
      (fibreCollisionResultant F.num G.num).natDegree≤
        F.num.natDegree*(G.num.natDegree-1)-(F.num.natDegree/3-1)) :
    ((k 0 : ℤ)-1)*pDegree (g 0) < (k 1 : ℤ)*pDegree (g 1) := by
  by_cases hfour : (k 0-1,k 1)=(4,3)
  · have hk0 : k 0=5 := by have := congrArg Prod.fst hfour; omega
    have hk1 : k 1=3 := congrArg Prod.snd hfour
    by_contra hnot
    have hEq : ((k 0 : ℤ)-1)*pDegree (g 0) = (k 1 : ℤ)*pDegree (g 1) := by omega
    have hfixed (i : Fin 2) : conjRat (g i) = g i := by
      obtain ⟨p,q,hp,hq⟩ := hcoeff i
      exact rational_coefficients_conj_fixed _ p q hp hq
    have hreal : ∃ P : Point ℂ, realPoint P ∧ P ∈ pPoles (g 0) := by
      obtain ⟨P,hP,hR⟩ := hbase
      refine ⟨P,?_,hP⟩
      cases P with
      | none => trivial
      | some c => exact (conjAe_fixed_iff c).mp (hR c rfl)
    have hset : Set.range g = ({g 0,g 1} : Set (RatFunc ℂ)) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · intro hx
        rcases Set.mem_insert_iff.mp hx with rfl|hx
        · exact ⟨0,rfl⟩
        · rw [Set.mem_singleton_iff] at hx
          exact ⟨1,hx.symm⟩
    apply lowerFive_negative_projective_of_discriminant_inputs (g 0) (g 1)
      (hnc 0) (hnc 1) (hfixed 0) (hfixed 1) hp hreal (hord 0) (hord 1)
    · simpa only [upperExclusive,hk0,hk1] using hbudget
    · intro P hP
      have hf : g 0 ≠ 0 := by simpa only [map_zero] using hnc 0 0
      have hpart : 0 < polePart P (g 0) := by
        have H := (mem_pPoles _ hf _).mp hP
        unfold polePart
        omega
      have h1 : (polePart P (g 0) : ℚ) ≠ 0 := by exact_mod_cast hpart.ne'
      have h2 : (pDegree (g 0) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hh := (div_eq_div_iff h1 h2).mp (hratio P hP)
      have he : (4:ℚ)*(pDegree (g 0):ℚ) = (3:ℚ)*(pDegree (g 1):ℚ) := by
        rw [hk0,hk1] at hEq
        exact_mod_cast hEq
      have H : (4:ℚ)*(polePart P (g 0):ℚ) = (3:ℚ)*(polePart P (g 1):ℚ) := by
        apply mul_right_cancel₀ h2
        calc
          (4:ℚ)*(polePart P (g 0):ℚ)*(pDegree (g 0):ℚ) =
            ((4:ℚ)*(pDegree (g 0):ℚ))*(polePart P (g 0):ℚ) := by ring
          _ = ((3:ℚ)*(pDegree (g 1):ℚ))*(polePart P (g 0):ℚ) := by rw [he]
          _ = (3:ℚ)*((pDegree (g 1):ℚ)*(polePart P (g 0):ℚ)) := by ring
          _ = (3:ℚ)*((polePart P (g 1):ℚ)*(pDegree (g 0):ℚ)) := by rw [hh]
          _ = (3:ℚ)*(polePart P (g 1):ℚ)*(pDegree (g 0):ℚ) := by ring
      exact_mod_cast H
    · simpa only [hset] using hgen
    · exact hcritical
    · exact hinfty
  · exact strict_lower_complex_projective_covered g k hk
      (lowerCovered_except_five _ _ (hk 1) hql hfour) hnc hcoeff hp hbase hord hbudget hpos hratio hwindow

open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical in
theorem infinite_integer_pairs_strict_both_of_discriminant_inputs [DecidableEq K]
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (hkl : k 1 ≤ k 0) (hql : k 1 < k 0-1)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 ≤ x 1)
    (hcritical : ∀ F G : RatFunc ℂ, F.denom=1 → G.denom=1 →
      0<F.num.natDegree → 0<G.num.natDegree →
      IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤ →
      ∀ y∈criticalValues G.num,
      criticalCharge G.num y≤rootMultiplicity y (fibreCollisionResultant F.num G.num))
    (hinfty : ∀ F G : RatFunc ℂ, F.denom=1 → G.denom=1 →
      0<F.num.natDegree → 0<G.num.natDegree →
      IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤ →
      5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree →
      (fibreCollisionResultant F.num G.num).natDegree≤
        F.num.natDegree*(G.num.natDegree-1)-(F.num.natDegree/3-1)) :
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
      ((k 0 : ℤ)-1)*pDegree (g 0) < (k 1 : ℤ)*pDegree (g 1) ∧
      ((k 1 : ℤ)-1)*pDegree (g 1) < (k 0 : ℤ)*pDegree (g 0) ∧
      IntermediateField.adjoin ℂ (Set.range g) = ⊤ := by
  obtain ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hdeg,hratio,hw,hu,hgen⟩ :=
    infinite_integer_pairs_strict_upper k hk hkl S hS hgood
  exact ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hdeg,hratio,
    strict_lower_complex_projective_of_discriminant_inputs g k hk hql hnc hcoef hp hbase hord hbudget hpos hratio hw hgen hcritical hinfty,hu,hgen⟩


end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strict_lower_complex_projective_of_discriminant_inputs
#print axioms P931.UpstreamCurve.infinite_integer_pairs_strict_both_of_discriminant_inputs
