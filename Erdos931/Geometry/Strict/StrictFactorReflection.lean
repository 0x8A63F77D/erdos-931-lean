module
public import Erdos931.Geometry.Strict.StrictPeriodicFactorActual
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

abbrev StrictFactorRing (K : Type*) [Field K] := (RatFunc K)[X][X]

/-- Translation of actual rational coefficients, with additive group law. -/
theorem strictRatShift_add (h j : K) (f : RatFunc K) :
    strictRatShift h (strictRatShift j f)=strictRatShift (h+j) f := by
  conv_lhs=> rw [← RatFunc.num_div_denom f]
  conv_rhs=> rw [← RatFunc.num_div_denom f]
  rw [map_div₀,map_div₀,map_div₀,strictRatShift_poly,strictRatShift_poly,
    strictRatShift_poly,strictRatShift_poly,strictRatShift_poly,strictRatShift_poly,
    taylor_taylor,taylor_taylor]

theorem strictRatShift_zero (f : RatFunc K) : strictRatShift 0 f=f := by
  conv_lhs=> rw [← RatFunc.num_div_denom f]
  rw [map_div₀,strictRatShift_poly,strictRatShift_poly,taylor_zero,taylor_zero,RatFunc.num_div_denom]

def strictFactorShiftEquiv (h : K) : StrictFactorRing K ≃+*StrictFactorRing K :=
  Polynomial.mapEquiv (Polynomial.mapEquiv (strictRatShiftEquiv h))

theorem strictFactorShiftEquiv_apply (h : K) (P : StrictFactorRing K) :
    strictFactorShiftEquiv h P=strictFactorShift h P := rfl

theorem strictFactorShift_add (h j : K) (P : StrictFactorRing K) :
    strictFactorShift h (strictFactorShift j P)=strictFactorShift (h+j) P := by
  ext s v
  rw [strictFactorShift_coeff,strictFactorShift_coeff,strictFactorShift_coeff,strictRatShift_add]

theorem strictFactorShift_zero (P : StrictFactorRing K) :
    strictFactorShift 0 P=P := by
  ext s v
  rw [strictFactorShift_coeff,strictRatShift_zero]

/-- Simultaneous Y,T reflection. It is a genuine ring automorphism. -/
def strictFactorReflectEquiv : StrictFactorRing K ≃+* StrictFactorRing K :=
  (Polynomial.mapEquiv (Polynomial.algEquivAevalNegX (R:=RatFunc K)).toRingEquiv).trans
    (Polynomial.algEquivAevalNegX (R:=(RatFunc K)[X])).toRingEquiv

abbrev strictFactorReflect : StrictFactorRing K→+*StrictFactorRing K :=
  (strictFactorReflectEquiv (K:=K)).toRingHom

theorem strictCompNeg_coeff {R : Type*} [CommRing R] (P : R[X]) (n : ℕ) :
    (P.comp (-X)).coeff n=(-1:R)^n*P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial m a =>
    rw [monomial_comp,show (-X:R[X])=(-1)*X by ring,mul_pow,
      show (-1:R[X])=C (-1:R) by simp,← C_pow,← mul_assoc,← C_mul,mul_comm a]
    rw [coeff_C_mul_X_pow,coeff_monomial_apply]
    by_cases hn : n=m
    · subst n; simp
    · simp [hn,Ne.symm hn]

theorem strictFactorReflect_coeff (P : StrictFactorRing K) (s v : ℕ) :
    ((strictFactorReflect P).coeff s).coeff v=
      (-1:RatFunc K)^s*(-1:RatFunc K)^v*(P.coeff s).coeff v := by
  change (((P.map (Polynomial.algEquivAevalNegX (R:=RatFunc K)).toRingHom).comp (-X)).coeff s).coeff v=_
  rw [strictCompNeg_coeff,coeff_map]
  change (((-1:(RatFunc K)[X])^s*((P.coeff s).comp (-X))).coeff v)=_
  rw [show (-1:(RatFunc K)[X])=C (-1:RatFunc K) by simp,← C_pow,coeff_C_mul,strictCompNeg_coeff]
  ring

theorem strictFactorReflect_involutive (P : StrictFactorRing K) :
    strictFactorReflect (strictFactorReflect P)=P := by
  ext s v
  rw [strictFactorReflect_coeff,strictFactorReflect_coeff]
  have hpow (n : ℕ) : (-1:RatFunc K)^n*(-1:RatFunc K)^n=1 := by rw [← mul_pow]; simp
  rw [show (-1:RatFunc K)^s*(-1:RatFunc K)^v*
      ((-1:RatFunc K)^s*(-1:RatFunc K)^v*(P.coeff s).coeff v)=
      ((-1:RatFunc K)^s*(-1:RatFunc K)^s)*
      ((-1:RatFunc K)^v*(-1:RatFunc K)^v)*(P.coeff s).coeff v by ring]
  simp [hpow]

theorem strictFactorReflect_shift (h : K) (P : StrictFactorRing K) :
    strictFactorReflect (strictFactorShift h P)=strictFactorShift h (strictFactorReflect P) := by
  ext s v
  rw [strictFactorReflect_coeff,strictFactorShift_coeff,strictFactorShift_coeff,
    strictFactorReflect_coeff,map_mul,map_mul,map_pow,map_pow,map_neg,map_one]

theorem strictFactorShift_irreducible (h : K) {C : StrictFactorRing K} (hc : Irreducible C) :
    Irreducible (strictFactorShift h C) := by
  rw [← strictFactorShiftEquiv_apply]
  exact (MulEquiv.irreducible_iff (strictFactorShiftEquiv h).toMulEquiv).mpr hc

theorem strictFactorReflect_irreducible {C : StrictFactorRing K} (hc : Irreducible C) :
    Irreducible (strictFactorReflect C) :=
  (MulEquiv.irreducible_iff (strictFactorReflectEquiv (K:=K)).toMulEquiv).mpr hc

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRatShift_add
#print axioms Conjectures.Erdos.P931.strictRatShift_zero
#print axioms Conjectures.Erdos.P931.strictFactorShift_add
#print axioms Conjectures.Erdos.P931.strictFactorShift_zero
#print axioms Conjectures.Erdos.P931.strictFactorReflect_coeff
#print axioms Conjectures.Erdos.P931.strictFactorReflect_involutive
#print axioms Conjectures.Erdos.P931.strictFactorReflect_shift
#print axioms Conjectures.Erdos.P931.strictFactorShift_irreducible
#print axioms Conjectures.Erdos.P931.strictFactorReflect_irreducible
