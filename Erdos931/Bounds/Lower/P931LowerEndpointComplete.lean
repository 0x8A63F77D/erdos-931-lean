module
public import Erdos931.Bounds.Lower.P931LowerFiveInfinityClosed
public import Erdos931.Bounds.Lower.LowerEndpointRamifiedClosure
public import Erdos931.Bounds.Lower.LowerEndpointCriticalChargeBridge

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint

/-- The actual critical-value estimate for primitive polynomial maps. -/
theorem five_actual_critical_bound (F G : RatFunc ℂ)
    (hFden : F.denom=1) (hGden : G.denom=1)
    (_hF : 0<F.num.natDegree) (hG : 0<G.num.natDegree)
    (hgen : IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤)
    (y : ℂ) (_hy : y∈criticalValues G.num) :
    criticalCharge G.num y≤rootMultiplicity y (fibreCollisionResultant F.num G.num) :=
  by
    rw [criticalCharge_eq_ramificationValuePolynomial_multiplicity]
    exact rootMultiplicity_le_rootMultiplicity_of_dvd
      (fibreCollisionResultant_ne_zero F G hFden hGden hgen hG)
      (ramificationValuePolynomial_dvd F.num G.num hG) y

/-- Every L>q≥3 lower-endpoint equality is now excluded for actual
primitive coordinate maps, using only standard axioms. -/
theorem strict_lower_complex_projective_complete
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
 :
    ((k 0 : ℤ)-1)*pDegree (g 0) < (k 1 : ℤ)*pDegree (g 1) := by
  exact strict_lower_complex_projective_of_discriminant_inputs g k hk hql hnc hcoeff hp hbase hord hbudget hpos hratio hwindow hgen
    five_actual_critical_bound five_actual_infinity_bound

/-- The full actual five-three lower endpoint, with no discriminant
estimate or numeric witness treated as an input. -/
theorem lowerFive_actual_real_projective
    (f g : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+(upperExclusive f g
      (consecutiveLabels (K:=ℂ) 5) (consecutiveLabels (K:=ℂ) 3)).card≤2)
    (hRatio : ∀ P∈pPoles f,(4:ℤ)*polePart P f=(3:ℤ)*polePart P g)
    (hgen : IntermediateField.adjoin ℂ ({f,g} : Set (RatFunc ℂ))=⊤) : False :=
  lowerFive_real_projective_of_discriminant_inputs f g hf hg hfre hgre hp hbase hForders hGorders hbudget hRatio hgen
    five_actual_critical_bound five_actual_infinity_bound

open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical in
theorem infinite_integer_pairs_strict_both_complete [DecidableEq K]
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (hkl : k 1 ≤ k 0) (hql : k 1 < k 0-1)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 ≤ x 1)
 :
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
      IntermediateField.adjoin ℂ (Set.range g) = ⊤ :=
  infinite_integer_pairs_strict_both_of_discriminant_inputs k hk hkl hql S hS hgood
    five_actual_critical_bound five_actual_infinity_bound

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.five_actual_critical_bound
#print axioms P931.UpstreamCurve.strict_lower_complex_projective_complete
#print axioms P931.UpstreamCurve.lowerFive_actual_real_projective
#print axioms P931.UpstreamCurve.infinite_integer_pairs_strict_both_complete
