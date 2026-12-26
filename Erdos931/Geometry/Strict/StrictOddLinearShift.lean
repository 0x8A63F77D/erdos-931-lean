module
public import Erdos931.Geometry.Strict.StrictOddLinearTwisted

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem strictOddTwist_shift {q : ℕ} (k : ℕ) (h a b : K)
    (hH : taylor h (strictAPRootPoly k)*(X-C b)=strictAPRootPoly k*(X-C a))
    (p : StrictShiftIndex q 3→K[X]) (i : StrictShiftIndex q 3) :
    strictOddTwist k (strictGridShift h a b p) i=
      algebraMap K[X] (RatFunc K) ((X-C b)^(q+1))*
        (strictRatShift h (strictOddTwist k p i)-strictOddTwist k p i) := by
  have hs : i.1.val≤q+1 := by have := i.1.isLt; omega
  unfold strictOddTwist strictGridShift
  rw [mul_comm (strictShiftLayer _ _ _ _ _ _),
    strictShiftLayer_twist (q+1) i.1.val hs h a b (strictAPRootPoly k) (p i) hH,
    map_mul,map_sub,strictRatShift_poly,mul_comm (p i)]

/-- Actual W-linear row after the verified cleared AP shift,
with no endpoint condition needed. -/
theorem strictOddWRow_shift {q : ℕ} (k : ℕ) (h a b : K)
    (hH : taylor h (strictAPRootPoly k)*(X-C b)=strictAPRootPoly k*(X-C a))
    (p : StrictShiftIndex q 3→K[X]) :
    strictOddWRow k (strictGridShift h a b p)=
      C (C (algebraMap K[X] (RatFunc K) ((X-C b)^(q+1))))*
        (strictFactorShift h (strictOddWRow k p)-strictOddWRow k p) := by
  let d := algebraMap K[X] (RatFunc K) ((X-C b)^(q+1))
  ext s v
  rw [coeff_C_mul,coeff_C_mul,coeff_sub,coeff_sub,strictFactorShift_coeff]
  unfold strictOddWRow
  simp only [strictOddW_coeff]
  by_cases hs : s≤q
  · let j : Fin (q+1) := ⟨s,by omega⟩
    by_cases h0 : v=0
    · subst v
      rw [← show j.val=s from rfl]
      simp only [strictOddPair_coeff]
      exact strictOddTwist_shift k h a b hH p (j,0)
    · by_cases h1 : v=1
      · subst v
        simp only [ite_eq_right (by decide : (1:ℕ)≠0)]
        rw [← show j.val=s from rfl]
        simp only [strictOddPair_coeff]
        exact strictOddTwist_shift k h a b hH p (j,2)
      · simp [h0,h1]
  · have ha (c : Fin 3) (r : StrictShiftIndex q 3→K[X]) :
        (strictOddPair c (strictOddTwist k r)).coeff s=0 :=
      coeff_eq_zero_of_natDegree_lt ((strictOddPair_degree _ _).trans_lt (by omega))
    rw [ha,ha,ha,ha]
    simp

variable [DecidableEq K]
/-- The filtered nonzero odd kernel element admits the same actual
endpoint-safe q+1 cleared shift already proved for arbitrary AP rows. -/
theorem strictOddShift_mem (k l q M D : ℕ)
    (p : strictOddSpace (K:=K) k l q M D q) :
    strictGridShift (2:K) (-(k:K)-1) ((k:K)-1) p.val∈
      strictOddSpace (K:=K) k l q M D 0 := by
  refine ⟨?_,strictGridShift_AP_pos k l p.val p.property.2⟩
  intro i r hr
  change strictOddCap k l q M D i-0≤r at hr
  by_cases hi : strictOddCap k l q M D i≤q
  · have hz : p.val i=0 := by
      ext t
      exact p.property.1 i t (by change strictOddCap k l q M D i-q≤t; omega)
    simp [strictGridShift,strictShiftLayer,hz]
  · exact strictGridShift_cap (2:K) (-(k:K)-1) ((k:K)-1) _ p.val p.property.1 i r
      (by change strictOddCap k l q M D i-q+q≤r; omega)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddTwist_shift
#print axioms Conjectures.Erdos.P931.strictOddWRow_shift
#print axioms Conjectures.Erdos.P931.strictOddShift_mem
