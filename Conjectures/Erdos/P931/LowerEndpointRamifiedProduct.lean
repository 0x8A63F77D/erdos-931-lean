module
public import Conjectures.Erdos.P931.LowerEndpointRamifiedValues

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [CharZero L] [IsAlgClosed K] [IsAlgClosed L]

omit [IsAlgClosed K] [CharZero K] in
/-- The ordinary (F = T) fibre collision resultant specializes to
the Sylvester determinant of the fibre polynomial and its derivative. -/
theorem ramified_ordinary_specialize (g : K[X]) (y : L) (hg : 0<g.natDegree) :
    let p := g.map (algebraMap K L)-C y
    aeval y (fibreCollisionResultant (X : K[X]) g) =
      resultant p p.derivative g.natDegree (g.natDegree-1) := by
  intro p
  classical
  have hdeg : p.natDegree=g.natDegree := by simp only [p,natDegree_sub_C,natDegree_map]
  have hpLC : p.leadingCoeff=algebraMap K L g.leadingCoeff := by
    dsimp only [p]
    rw [leadingCoeff_sub_of_degree_lt]
    · exact leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective K L) _
    · apply lt_of_le_of_lt degree_C_le
      exact natDegree_pos_iff_degree_pos.mp (by simpa using hg)
  have he := fibreCollisionResultant_specialize (X:K[X]) g y hg
  simp only [natDegree_X,pow_one,aeval_X,Multiset.map_id'] at he
  change aeval y (fibreCollisionResultant (X:K[X]) g) =
    (algebraMap K L g.leadingCoeff)^(g.natDegree-1) *
    (p.roots.map (fun a=>algebraMap K L g.leadingCoeff *
      ((p.roots.erase a).map (fun b=>a-b)).prod)).prod at he
  rw [he,← hpLC,← hdeg,resultant_eq_prod_eval p p.derivative _ (by rw [natDegree_derivative]) (IsAlgClosed.splits _)]
  congr 1
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro a ha
  conv_rhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [derivative_C_mul,eval_mul,eval_C,eval_multiset_prod_X_sub_C_derivative ha]

/-- Exact resultant comparison with the critical-value product,
including the nonzero scalar arising from the leading derivative coefficient. -/
theorem ramified_ordinary_eq_critical (g : K[X]) (y : L) (hg : 0<g.natDegree) :
    aeval y (fibreCollisionResultant (X:K[X]) g) =
      ((-1:L)^(g.natDegree*(g.natDegree-1)+(g.natDegree-1)) *
        (algebraMap K L g.derivative.leadingCoeff)^g.natDegree) *
      aeval y (ramificationValuePolynomial g) := by
  rw [ramified_ordinary_specialize g y hg,resultant_comm]
  let p := g.map (algebraMap K L)-C y
  have hpD : p.natDegree=g.natDegree := by
    simp only [p,natDegree_sub_C,natDegree_map]
  have hpder : p.derivative=g.derivative.map (algebraMap K L) := by
    simp [p,derivative_map]
  have hpdD : p.derivative.natDegree=g.natDegree-1 := by
    rw [hpder,natDegree_map,natDegree_derivative]
  have hLC : p.derivative.leadingCoeff=algebraMap K L g.derivative.leadingCoeff := by
    rw [hpder,leadingCoeff_map]
  change (-1:L)^(g.natDegree*(g.natDegree-1)) *
    resultant p.derivative p (g.natDegree-1) g.natDegree = _
  rw [← hpdD,resultant_eq_prod_eval p.derivative p _ hpD.le (IsAlgClosed.splits _),hLC,
    hpder,(IsAlgClosed.splits g.derivative).roots_map]
  have hprod : ((g.derivative.roots.map (algebraMap K L)).map p.eval).prod =
      (-1:L)^(g.natDegree-1)*aeval y (ramificationValuePolynomial g) := by
    unfold ramificationValuePolynomial
    rw [map_multiset_prod,Multiset.map_map,Multiset.map_map,Multiset.map_map]
    have h : ∀ a : K, p.eval (algebraMap K L a)=
        (-1:L)*(y-algebraMap K L (g.eval a)) := by
      intro a
      rw [show p.eval (algebraMap K L a) = algebraMap K L (g.eval a)-y by simp [p,aeval_algebraMap_apply_eq_algebraMap_eval]]
      ring
    simp only [Function.comp_apply, h, map_sub, aeval_X, aeval_C]
    rw [Multiset.prod_map_mul]
    simp only [Multiset.map_const',Multiset.prod_replicate,IsAlgClosed.card_roots_eq_natDegree,
      natDegree_derivative]
  rw [hprod,pow_add,natDegree_map,natDegree_derivative]
  ring

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.ramified_ordinary_specialize
#print axioms Conjectures.Erdos.P931.LowerEndpoint.ramified_ordinary_eq_critical
