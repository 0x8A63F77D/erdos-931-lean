module
public import Erdos931.Geometry.Strict.StrictDifferentialField

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K A : Type*} [Field K] [Field A] [Algebra K A]

theorem strictIntermediate_aeval_mem (E V : IntermediateField K A)
    (hEV : E≤V) (x : A) (hx : x∈V) (P : E[X]) : aeval x P∈V := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact V.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact V.mul_mem (hEV a.property) (pow_mem hx n)

/-- Algebraic extension of a stable field is stable under the
ambient derivation, at every element integral over the base. -/
theorem strictDifferential_deriv_mem_of_integral [CharZero A]
    (δ : Derivation K A A) (E V : IntermediateField K A)
    (hEV : E≤V) (hc : ∀ x∈E,δ x∈E) (x : A) (hx : x∈V)
    (hi : IsIntegral E x) : δ x∈V := by
  let P := minpoly E x
  have hn : aeval x P.derivative≠0 :=
    ((minpoly.irreducible hi).separable).aeval_derivative_ne_zero (minpoly.aeval E x)
  have he := strictDerivCoeffs_aeval δ E hc x P
  rw [show aeval x P=0 from minpoly.aeval E x,map_zero] at he
  have hh : δ x=-(aeval x (strictDerivCoeffs (strictRestrictDerivation δ E hc) P))/
      aeval x P.derivative := by
    apply (eq_div_iff hn).mpr
    linear_combination -he
  rw [hh]
  exact V.div_mem (V.neg_mem (strictIntermediate_aeval_mem E V hEV x hx _))
    (strictIntermediate_aeval_mem E V hEV x hx _)

theorem strictDifferential_adjoin_simple_closed (δ : Derivation K A A) (t : A)
    (ht : δ t∈IntermediateField.adjoin K {t}) :
    ∀ x∈IntermediateField.adjoin K {t},δ x∈IntermediateField.adjoin K {t} := by
  intro x hx
  refine IntermediateField.adjoin_induction K (motive:=fun x _=>δ x∈IntermediateField.adjoin K {t})
    ?_ ?_ ?_ ?_ ?_ hx
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ht
  · intro a
    rw [δ.map_algebraMap]
    exact (IntermediateField.adjoin K {t}).zero_mem
  · intro a b ha hb hda hdb
    rw [map_add]
    exact IntermediateField.add_mem _ hda hdb
  · intro a ha hda
    rw [δ.leibniz_inv,smul_eq_mul]
    exact IntermediateField.mul_mem _ (IntermediateField.neg_mem _
      (pow_mem (IntermediateField.inv_mem _ ha) 2)) hda
  · intro a b ha hb hda hdb
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
    exact IntermediateField.add_mem _ (IntermediateField.mul_mem _ ha hdb)
      (IntermediateField.mul_mem _ hb hda)

/-- Extend integrality to a larger intermediate field without choosing
any extra structure on the ambient field. -/
theorem strictIntermediate_integral_up (E V : IntermediateField K A)
    (hEV : E≤V) (x : A) (hx : IsIntegral E x) : IsIntegral V x := by
  obtain ⟨P,hmonic,hvan⟩ := hx
  let f := (IntermediateField.inclusion hEV).toRingHom
  refine ⟨P.map f,hmonic.map f,?_⟩
  rw [eval₂_map]
  have he : (algebraMap V A).comp f=algebraMap E A := RingHom.ext fun _=>rfl
  rwa [he]

variable [CharZero K]

/-- Actual normalized derivation ∂/∂G is defined over the
rational function field and sends a nonconstant G to 1. -/
def strictDerivationBy (G : RatFunc K) : Derivation K (RatFunc K) (RatFunc K) :=
  (rationalDerivative G)⁻¹ • strictRationalDerivation

theorem strictRationalDerivative_nonzero (G : RatFunc K)
    (hG : ¬∃ c : K,G=RatFunc.C c) : rationalDerivative G≠0 := by
  intro hz
  obtain ⟨c,hc⟩ := strictRationalDerivation_constants G hz
  exact hG ⟨c,hc⟩

theorem strictDerivationBy_self (G : RatFunc K)
    (hG : ¬∃ c : K,G=RatFunc.C c) : strictDerivationBy G G=1 :=
  inv_mul_cancel₀ (strictRationalDerivative_nonzero G hG)

/-- The actual field K(G,T) is stable under ∂/∂G for every rational T.
This proves the separable minimal-polynomial step of late-four §3. -/
theorem strictDerivationBy_adjoin_pair_closed (G T : RatFunc K)
    (hG : ¬∃ c : K,G=RatFunc.C c) :
    ∀ x∈IntermediateField.adjoin K ({G,T}:Set (RatFunc K)),strictDerivationBy G x∈
      IntermediateField.adjoin K ({G,T}:Set (RatFunc K)) := by
  let E := IntermediateField.adjoin K {G}
  let V := IntermediateField.adjoin K ({G,T}:Set (RatFunc K))
  have hEV : E≤V := IntermediateField.adjoin.mono K _ _ (by simp)
  let δ := strictDerivationBy G
  have hGself : δ G=1 := strictDerivationBy_self G hG
  have hc : ∀ x∈E,δ x∈E := strictDifferential_adjoin_simple_closed δ G
    (by rw [hGself]; exact E.one_mem)
  let : Algebra.IsAlgebraic E (RatFunc K) := G.isAlgebraic_adjoin_simple_X' hG
  have hall (x : RatFunc K) : IsIntegral E x :=
    (Algebra.IsAlgebraic.isAlgebraic (R:=E) x).isIntegral
  intro x hx
  exact strictDifferential_deriv_mem_of_integral δ E V hEV hc x hx (hall x)

/-- If ∂F/∂G is in the generated field K(G,T), then so is F.
No formal series or new transcendence assumption on F is needed. -/
theorem strictDerivationBy_primitive_field (F G T : RatFunc K)
    (hG : ¬∃ c : K,G=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (hder : strictDerivationBy G F∈IntermediateField.adjoin K ({G,T}:Set (RatFunc K))) :
    IntermediateField.adjoin K ({G,T}:Set (RatFunc K))=⊤ := by
  let E := IntermediateField.adjoin K {G}
  let V := IntermediateField.adjoin K ({G,T}:Set (RatFunc K))
  have hEV : E≤V := IntermediateField.adjoin.mono K _ _ (by simp)
  let : Algebra.IsAlgebraic E (RatFunc K) := G.isAlgebraic_adjoin_simple_X' hG
  have hi : IsIntegral V F := strictIntermediate_integral_up E V hEV F
    (Algebra.IsAlgebraic.isAlgebraic (R:=E) F).isIntegral
  have hc : ∀ x∈V,strictDerivationBy G x∈V := strictDerivationBy_adjoin_pair_closed G T hG
  have hconst (x : RatFunc K) (h : strictDerivationBy G x=0) : x∈V := by
    change (rationalDerivative G)⁻¹*rationalDerivative x=0 at h
    have hx := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (strictRationalDerivative_nonzero G hG))
    obtain ⟨c,hc⟩ := strictRationalDerivation_constants x hx
    rw [hc]
    exact V.algebraMap_mem _
  have hF : F∈V := strictDifferential_integral_mem (strictDerivationBy G) V hc hconst F hi hder
  have hGV : G∈V := IntermediateField.subset_adjoin _ _ (by simp)
  have hs : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))≤V :=
    IntermediateField.adjoin_le_iff.mpr (by simp [Set.pair_subset_iff,hF,hGV])
  rw [hgen] at hs
  exact top_unique hs

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictIntermediate_aeval_mem
#print axioms Conjectures.Erdos.P931.strictDifferential_deriv_mem_of_integral
#print axioms Conjectures.Erdos.P931.strictDifferential_adjoin_simple_closed
#print axioms Conjectures.Erdos.P931.strictIntermediate_integral_up
#print axioms Conjectures.Erdos.P931.strictRationalDerivative_nonzero
#print axioms Conjectures.Erdos.P931.strictDerivationBy_self
#print axioms Conjectures.Erdos.P931.strictDerivationBy_adjoin_pair_closed
#print axioms Conjectures.Erdos.P931.strictDerivationBy_primitive_field
