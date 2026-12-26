module
public import Erdos931.Geometry.Strict.StrictFactorBoxRank

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/- Clear nonzero scalars in K(X) without introducing roots or
denominators in the Y,T polynomial ring. -/
omit [CharZero K] [DecidableEq K] in
theorem strictFactor_divides_translate (B P : StrictFactorRing K) (h : K)
    (b : RatFunc K) (hb : b≠0) (hp : B∣P)
    (hd : B∣C (C b)*(strictFactorShift h P-P)) :
    strictFactorShift (-h) B∣P := by
  have hu : IsUnit (C (C b) : StrictFactorRing K) :=
    Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb))
  have hq : B∣strictFactorShift h P := (dvd_sub_left hp).mp ((IsUnit.dvd_mul_left hu).mp hd)
  obtain ⟨q,hq⟩ := hq
  refine ⟨strictFactorShift (-h) q,?_⟩
  have he := congrArg (strictFactorShift (-h)) hq
  rwa [strictFactorShift_add,neg_add_cancel,strictFactorShift_zero,map_mul] at he

/-- Precisely the two shifted-kernel transport statements needed for
the final late-four factor argument. The separate grid chain-rule
module supplies these using the actual q=8 and q=7 shifts. -/
def strictLateFourShiftTransport (k M D : ℕ) : Prop :=
  (∀ j (p : strictLateFourN (K:=K) k M D (j+7)) (h : K),h=2∨h= -2→
    ∃ q : strictLateFourN (K:=K) k M D j,∃ b : RatFunc K,b≠0 ∧
      strictLateFourTwistedFactorRow k q.val=C (C b)*
        (strictFactorShift h (strictLateFourTwistedFactorRow k p.val)-strictLateFourTwistedFactorRow k p.val)) ∧
  (∀ j (p : strictLateFourU (K:=K) k M D (j+6)) (h : K),h=2∨h= -2→
    ∃ q : strictLateFourN (K:=K) k M D j,∃ b : RatFunc K,b≠0 ∧
      strictLateFourTwistedFactorRow k q.val=C (C b)*
        (strictFactorShift h (strictLateFourTwistedFactorRow k p.val)-strictLateFourTwistedFactorRow k p.val))

def strictThreeShifts (B : StrictFactorRing K) : StrictFactorRing K :=
  strictFactorShift (-2:K) B*B*strictFactorShift (2:K) B

omit [CharZero K] [DecidableEq K] in
theorem strictThreeShifts_nonzero (B : StrictFactorRing K) (hB : B≠0) :
    strictThreeShifts B≠0 := by
  have hn (h : K) : strictFactorShift h B≠0 := by
    rw [←strictFactorShiftEquiv_apply]
    exact (map_ne_zero_iff _ (strictFactorShiftEquiv h).injective).mpr hB
  exact mul_ne_zero (mul_ne_zero (hn _) hB) (hn _)

omit [CharZero K] [DecidableEq K] in
theorem strictThreeShifts_degree (B : StrictFactorRing K) (hB : B≠0) :
    strictFactorYDegree (strictThreeShifts B)=3*strictFactorYDegree B ∧
      (strictThreeShifts B).natDegree=3*B.natDegree := by
  have hn (h : K) : strictFactorShift h B≠0 := by
    rw [←strictFactorShiftEquiv_apply]
    exact (map_ne_zero_iff _ (strictFactorShiftEquiv h).injective).mpr hB
  unfold strictThreeShifts
  rw [strictFactorYDegree_mul _ _ (mul_ne_zero (hn _) hB) (hn _),
    strictFactorYDegree_mul _ _ (hn _) hB,
    strictFactorShift_YDegree,strictFactorShift_YDegree,
    natDegree_mul (mul_ne_zero (hn _) hB) (hn _),natDegree_mul (hn _) hB,
    strictFactorShift_TDegree,strictFactorShift_TDegree]
  omega

omit [CharZero K] [DecidableEq K] in
theorem strictThreeShifts_parity (B : StrictFactorRing K) (ε : RatFunc K)
    (hε : ε=1∨ε= -1) (hB : strictFactorReflect B=C (C ε)*B) :
    strictFactorReflect (strictThreeShifts B)=C (C ε)*strictThreeShifts B := by
  have hfix (h : K) : strictFactorShift h (C (C ε))=C (C (strictRatShift h ε)) := by
    unfold strictFactorShift
    simp
  have he (h : K) : strictRatShift h ε=ε := by rcases hε with hε|hε <;> simp [hε]
  unfold strictThreeShifts
  rw [map_mul,map_mul,strictFactorReflect_shift,strictFactorReflect_shift,hB,
    map_mul,map_mul,hfix,hfix,he,he]
  rcases hε with hε|hε
  · simp [hε]
  · simp [hε]
    ring

/-- Three-shift product divides every row seven levels down (6 for
the endpoint-restricted space). The common factor is one actual
irreducible C, so all three reflected factors are relatively prime. -/
theorem strictLateFour_three_dvd (k M D : ℕ) (C : StrictFactorRing K)
    (hc : Irreducible C)
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h C) C)
    (hcommon : ∀ p : strictLateFourN (K:=K) k M D 0,
      C∣strictLateFourTwistedFactorRow k p.val)
    (htransport : strictLateFourShiftTransport (K:=K) k M D) :
    (∀ p : strictLateFourN (K:=K) k M D 7,
      strictThreeShifts (strictReflectedFactor C)∣strictLateFourTwistedFactorRow k p.val) ∧
    (∀ p : strictLateFourU (K:=K) k M D 6,
      strictThreeShifts (strictReflectedFactor C)∣strictLateFourTwistedFactorRow k p.val) := by
  let B := strictReflectedFactor C
  have hdiv (p : strictLateFourN (K:=K) k M D 0) : B∣strictLateFourTwistedFactorRow k p.val :=
    strictReflectedFactor_dvd hc (hcommon p) (strictLateFourTwistedFactorRow_reflect k p.val)
  have hfinish (P : StrictFactorRing K) (h0 : B∣P)
      (h1 : strictFactorShift (-2:K) B∣P) (h2 : strictFactorShift (2:K) B∣P) :
      strictThreeShifts B∣P := by
    have ha : IsRelPrime (strictFactorShift (-2:K) B) B := by
      have hh := strictReflectedFactor_shift_relPrime hc hn (a:=(-2:K)) (b:=0) (by norm_num)
      simpa only [strictFactorShift_zero] using hh
    have hb : IsRelPrime (strictFactorShift (-2:K) B) (strictFactorShift (2:K) B) :=
      strictReflectedFactor_shift_relPrime hc hn (by norm_num)
    have hc' : IsRelPrime B (strictFactorShift (2:K) B) := by
      have hh := strictReflectedFactor_shift_relPrime hc hn (a:=(0:K)) (b:=2) (by norm_num)
      simpa only [strictFactorShift_zero] using hh
    exact (hb.mul_left hc').mul_dvd (ha.mul_dvd h1 h0) h2
  constructor
  · intro p
    have hp0 := hdiv ⟨p.val,strictLateFourN_mono k M D 0 7 (by decide) p.property⟩
    have hS (h : K) (hh : h=2∨h= -2) :
        strictFactorShift (-h) B∣strictLateFourTwistedFactorRow k p.val := by
      obtain ⟨q,b,hb,hq⟩ := htransport.1 0 p h hh
      have hd := hdiv q
      rw [hq] at hd
      exact strictFactor_divides_translate _ _ h b hb hp0 hd
    exact hfinish _ hp0 (hS 2 (Or.inl rfl)) (by simpa using hS (-2) (Or.inr rfl))
  · intro p
    have hpN : p.val∈strictLateFourN (K:=K) k M D 6 := ⟨p.property.1,p.property.2.1⟩
    have hp0 := hdiv ⟨p.val,strictLateFourN_mono k M D 0 6 (by decide) hpN⟩
    have hS (h : K) (hh : h=2∨h= -2) :
        strictFactorShift (-h) B∣strictLateFourTwistedFactorRow k p.val := by
      obtain ⟨q,b,hb,hq⟩ := htransport.2 0 p h hh
      have hd := hdiv q
      rw [hq] at hd
      exact strictFactor_divides_translate _ _ h b hb hp0 hd
    exact hfinish _ hp0 (hS 2 (Or.inl rfl)) (by simpa using hS (-2) (Or.inr rfl))

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictFactor_divides_translate
#print axioms Conjectures.Erdos.P931.strictThreeShifts_nonzero
#print axioms Conjectures.Erdos.P931.strictThreeShifts_degree
#print axioms Conjectures.Erdos.P931.strictThreeShifts_parity
#print axioms Conjectures.Erdos.P931.strictLateFour_three_dvd
