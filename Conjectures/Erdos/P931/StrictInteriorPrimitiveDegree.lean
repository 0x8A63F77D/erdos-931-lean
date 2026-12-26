module
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Actual primitive field-degree obstruction
A genuine nonzero polynomial relation in G with coefficients in K(F)
has degree at least the degree of the rational function F.
-/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K]

theorem strictPrimitive_adjoin (F G : RatFunc K)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin K {F}) {G}=⊤ := by
  rw [← IntermediateField.restrictScalars_eq_top_iff (K:=K),
    IntermediateField.restrictScalars_adjoin_eq_sup,← IntermediateField.adjoin_union]
  simpa only [Set.singleton_union,Set.pair_comm G F] using hgen

/-- The exact degree lower bound holds for every nonzero relation in
the late coordinate over the actual subfield K(F). -/
theorem strictPrimitive_degree_of_relation (F G : RatFunc K)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (P : (IntermediateField.adjoin K {F})[X]) (hP : P≠0)
    (hzero : aeval G P=0) :
    max F.num.natDegree F.denom.natDegree≤P.natDegree := by
  let E := IntermediateField.adjoin K {F}
  have hg : IsAlgebraic E G := ⟨P,hP,hzero⟩
  have hfin := IntermediateField.adjoin.finrank hg.isIntegral
  rw [strictPrimitive_adjoin F G hgen,IntermediateField.finrank_top'] at hfin
  rw [← RatFunc.finrank_eq_max_natDegree F]
  change Module.finrank E (RatFunc K)≤P.natDegree
  rw [hfin]
  exact natDegree_le_of_dvd (minpoly.dvd E G hzero) hP

/-- Nonconstant F makes the actual substitution K[X] → K(F) faithful.
The finite relation below uses polynomial coefficients, never the
evaluation of arbitrary bivariate fractions. -/
@[expose] def strictEarlyCoeff (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c) :
    K[X] →+* IntermediateField.adjoin K {F} :=
  (RatFunc.algEquivOfTranscendental F (RatFunc.transcendental_of_ne_C F hF)).toRingHom.comp
    (algebraMap K[X] (RatFunc K))

theorem strictEarlyCoeff_injective (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c) :
    Function.Injective (strictEarlyCoeff F hF) := by
  exact (RatFunc.algEquivOfTranscendental F
    (RatFunc.transcendental_of_ne_C F hF)).injective.comp (RatFunc.algebraMap_injective K)

theorem strictEarlyCoeff_eval (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c) (p : K[X]) :
    ((strictEarlyCoeff F hF p : IntermediateField.adjoin K {F}) : RatFunc K)=aeval F p := by
  change (((RatFunc.algEquivOfTranscendental F (RatFunc.transcendental_of_ne_C F hF))
      (algebraMap K[X] (RatFunc K) p)) : RatFunc K)=aeval F p
  rw [RatFunc.algEquivOfTranscendental_algebraMap,AdjoinSimple.coe_aeval_gen_apply]

theorem strictPrimitive_degree_of_bivariate (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (P : K[X][X]) (hP : P≠0)
    (hzero : aeval G (P.map (strictEarlyCoeff F hF))=0) :
    max F.num.natDegree F.denom.natDegree≤P.natDegree := by
  have hinj := strictEarlyCoeff_injective F hF
  have hne : P.map (strictEarlyCoeff F hF)≠0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr hP
  have hh := strictPrimitive_degree_of_relation F G hgen _ hne hzero
  rwa [natDegree_map_eq_of_injective hinj] at hh

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictPrimitive_adjoin
#print axioms Conjectures.Erdos.P931.strictPrimitive_degree_of_relation
#print axioms Conjectures.Erdos.P931.strictEarlyCoeff_injective
#print axioms Conjectures.Erdos.P931.strictEarlyCoeff_eval
#print axioms Conjectures.Erdos.P931.strictPrimitive_degree_of_bivariate
