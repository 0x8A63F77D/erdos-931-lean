module
public import Erdos931.Geometry.Interior.StrictInteriorFullSupport
public import Erdos931.Geometry.Interior.StrictInteriorDeterminantDegree

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] {n m : ℕ}

/-- One un-twisted row coordinate as a genuine polynomial in Y with
coefficients in K[X]. -/
@[expose] def strictRowBivPoly (p : StrictShiftIndex n m→K[X]) (s : Fin (n+1)) : K[X][X] :=
  ∑ v : Fin m,C (p (s,v))*X^v.val

theorem strictRowBivPoly_degree (p : StrictShiftIndex n m→K[X]) (s : Fin (n+1)) :
    (strictRowBivPoly p s).natDegree≤m-1 := by
  unfold strictRowBivPoly
  apply natDegree_sum_le_of_forall_le
  intro v _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := v.isLt; omega)

/-- Faithful embedding K[X,Y] → K(Y)(X) via the real polynomial
variable swap and the ordinary fraction embeddings. -/
@[expose] def strictBivEmbed : K[X][X] →+* RatFunc (RatFunc K) :=
  (algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))).comp
    ((Polynomial.mapRingHom (algebraMap K[X] (RatFunc K))).comp Bivariate.swap.toRingHom)

theorem strictBivEmbed_injective : Function.Injective (strictBivEmbed (K:=K)) :=
  (RatFunc.algebraMap_injective (RatFunc K)).comp
    ((Polynomial.map_injective _ (RatFunc.algebraMap_injective K)).comp Bivariate.swap.injective)

theorem strictBivEmbed_C (q : K[X]) : strictBivEmbed (C q)=strictOuterEmbed q := by
  change algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
    ((Bivariate.swap (C q)).map (algebraMap K[X] (RatFunc K)))=_
  rw [Bivariate.swap_C,Polynomial.map_map]
  have hC : (algebraMap K[X] (RatFunc K)).comp (C : K→+* K[X])=
      algebraMap K (RatFunc K) := by
    exact (IsScalarTower.algebraMap_eq K K[X] (RatFunc K)).symm
  rw [hC]
  rfl

theorem strictBivEmbed_X :
    strictBivEmbed (X:K[X][X]) =
      algebraMap (RatFunc K) (RatFunc (RatFunc K)) (algebraMap K[X] (RatFunc K) X) := by
  change algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
    ((Bivariate.swap (X:K[X][X])).map (algebraMap K[X] (RatFunc K)))=_
  rw [Bivariate.swap_Y,Polynomial.map_C]
  exact (IsScalarTower.algebraMap_apply (RatFunc K) (RatFunc K)[X] (RatFunc (RatFunc K)) _).symm

/-- Exactly the original polynomial row times H^s in the grouped
rational row coordinate. -/
theorem strictTwistedRow_eq_biv (H : K[X]) (p : StrictShiftIndex n m→K[X]) (s : Fin (n+1)) :
    strictTwistedRow H p s=(strictOuterEmbed H)^s.val*strictBivEmbed (strictRowBivPoly p s) := by
  unfold strictTwistedRow strictRowBivPoly
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [map_mul,map_pow,strictBivEmbed_C,strictBivEmbed_X]
  ring

theorem strictBivEval_row (F G : RatFunc K) (p : StrictShiftIndex n m→K[X]) (s : Fin (n+1)) :
    strictBivEval F G (strictRowBivPoly p s)=
      ∑ v : Fin m, aeval F (p (s,v))*G^v.val := by
  unfold strictRowBivPoly strictBivEval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul,map_pow]
  simp

/-- If a coordinate is absent from the true active support, its
un-twisted polynomial is itself identically zero (not just zero
after rational evaluation on the curve). -/
theorem strictRowBivPoly_zero_of_inactive (H : K[X]) (hH : H≠0)
    (N : Submodule K (StrictShiftIndex n m→K[X])) (p : N) (s : Fin (n+1))
    (hs : s∉strictTwistedActive H N) : strictRowBivPoly p.val s=0 := by
  have hz : strictTwistedRow H p.val s=0 := by
    by_contra hn
    exact hs ((strictTwistedActive_mem H N s).mpr ⟨p,hn⟩)
  rw [strictTwistedRow_eq_biv] at hz
  have hn : strictOuterEmbed H≠0 := (map_ne_zero_iff _ strictOuterEmbed_injective).mpr hH
  have hv := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn)
  exact (map_eq_zero_iff _ strictBivEmbed_injective).mp hv

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRowBivPoly_degree
#print axioms Conjectures.Erdos.P931.strictBivEmbed_injective
#print axioms Conjectures.Erdos.P931.strictBivEmbed_C
#print axioms Conjectures.Erdos.P931.strictBivEmbed_X
#print axioms Conjectures.Erdos.P931.strictTwistedRow_eq_biv
#print axioms Conjectures.Erdos.P931.strictBivEval_row
#print axioms Conjectures.Erdos.P931.strictRowBivPoly_zero_of_inactive
