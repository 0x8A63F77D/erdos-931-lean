module
public import Erdos931.Geometry.Strict.StrictShiftConstants

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Actual coefficient translation on K(X)[Y,T], fixing Y and T. -/
def strictFactorShift (h : K) : (RatFunc K)[X][X]→+*(RatFunc K)[X][X] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (strictRatShift h).toRingHom)

/-- The constant coefficient embedding K[Y,T]→K(X)[Y,T]. -/
def strictFactorConstEmbed : K[X][X]→+*(RatFunc K)[X][X] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K (RatFunc K)))

omit [CharZero K] in
theorem strictFactorShift_coeff (h : K) (P : (RatFunc K)[X][X]) (s v : ℕ) :
    ((strictFactorShift h P).coeff s).coeff v=
      strictRatShift h ((P.coeff s).coeff v) := by
  unfold strictFactorShift
  simp only [coe_mapRingHom,coeff_map]
  rfl

/-- Association with a nonzero translate forces a nonzero polynomial,
after dividing by one nonzero coefficient, to have coefficients in K.
This holds for arbitrary rational-function coefficients. -/
theorem strictPeriodicFactor_constant (h : K) (hh : h≠0)
    (P : (RatFunc K)[X][X]) (hP : P≠0)
    (ha : Associated (strictFactorShift h P) P) :
    ∃ a : RatFunc K,a≠0 ∧ ∃ Q : K[X][X],Q≠0 ∧ Q.natDegree=P.natDegree ∧
      P=C (C a)*Q.map (Polynomial.mapRingHom (algebraMap K (RatFunc K))) := by
  obtain ⟨u,hu⟩ := ha.symm
  obtain ⟨b,hbu,hb⟩ := Polynomial.isUnit_iff.mp (u.isUnit)
  obtain ⟨c,hcu,hc⟩ := Polynomial.isUnit_iff.mp hbu
  rw [← hb,← hc] at hu
  have hcn : c≠0 := hcu.ne_zero
  have hcoef (s v : ℕ) :
      (P.coeff s).coeff v*c=strictRatShift h ((P.coeff s).coeff v) := by
    have he := congrArg (fun R : (RatFunc K)[X][X] => (R.coeff s).coeff v) hu
    rw [coeff_mul_C,coeff_mul_C,strictFactorShift_coeff] at he
    exact he
  have hex : ∃ s v : ℕ,(P.coeff s).coeff v≠0 := by
    by_contra! hz
    apply hP
    ext s v
    simpa using hz s v
  obtain ⟨s₀,v₀,hn⟩ := hex
  let a := (P.coeff s₀).coeff v₀
  let R := C (C a⁻¹)*P
  have ha0 : a≠0 := hn
  have hRn : R≠0 := mul_ne_zero (C_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero ha0))) hP
  have hRcoeff (s v : ℕ) : (R.coeff s).coeff v=a⁻¹*(P.coeff s).coeff v := by
    unfold R
    rw [coeff_C_mul,coeff_C_mul]
  have hfix (s v : ℕ) : strictRatShift h ((R.coeff s).coeff v)=(R.coeff s).coeff v := by
    rw [hRcoeff,map_mul,map_inv₀,← hcoef s v]
    have he : strictRatShift h a=a*c := (hcoef s₀ v₀).symm
    rw [he]
    field_simp [ha0,hcn]
  have hRange : R∈(Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K (RatFunc K)))).range := by
    apply (Polynomial.mem_map_range _).mpr
    intro s
    apply (Polynomial.mem_map_range _).mpr
    intro v
    obtain ⟨r,hr⟩ := strictShift_rat_constant h hh ((R.coeff s).coeff v) (hfix s v)
    exact ⟨r,hr.symm⟩
  obtain ⟨Q,hQ⟩ := hRange
  change Q.map (Polynomial.mapRingHom (algebraMap K (RatFunc K)))=R at hQ
  have hQn : Q≠0 := by
    intro he
    rw [he,Polynomial.map_zero] at hQ
    exact hRn hQ.symm
  have hQd : Q.natDegree=P.natDegree := by
    have hmap := natDegree_map_eq_of_injective (f:=Polynomial.mapRingHom (algebraMap K (RatFunc K)))
      (Polynomial.map_injective _ (algebraMap K (RatFunc K)).injective) Q
    rw [hQ,show R=C (C a⁻¹)*P from rfl,natDegree_mul (C_ne_zero.mpr
      (C_ne_zero.mpr (inv_ne_zero ha0))) hP,natDegree_C,zero_add] at hmap
    exact hmap.symm
  refine ⟨a,ha0,Q,hQn,hQd,?_⟩
  rw [hQ,show R=C (C a⁻¹)*P from rfl,← mul_assoc,← C_mul,← C_mul,mul_inv_cancel₀ ha0,C_1,C_1,one_mul]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictFactorShift_coeff
#print axioms Conjectures.Erdos.P931.strictPeriodicFactor_constant
