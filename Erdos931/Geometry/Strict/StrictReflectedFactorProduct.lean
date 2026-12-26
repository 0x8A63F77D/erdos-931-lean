module
public import Erdos931.Geometry.Strict.StrictFactorReflection
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Reflection closure of one irreducible factor: use it once when
already associated to its reflection and otherwise use both factors. -/
def strictReflectedFactor (C : StrictFactorRing K) : StrictFactorRing K := by
  classical
  exact if Associated (strictFactorReflect C) C then C else C*strictFactorReflect C

omit [CharZero K] in
theorem strictReflectedFactor_dvd {C P : StrictFactorRing K} (hc : Irreducible C)
    (h : C∣P) (hr : strictFactorReflect P=P) : strictReflectedFactor C∣P := by
  classical
  unfold strictReflectedFactor
  split
  · exact h
  · rename_i hn
    have hrd : strictFactorReflect C∣P := by
      obtain ⟨Q,hQ⟩ := h
      refine ⟨strictFactorReflect Q,?_⟩
      conv_lhs=> rw [← hr,hQ,map_mul]
    have hrel : IsRelPrime C (strictFactorReflect C) := by
      apply hc.isRelPrime_iff_not_dvd.mpr
      intro hd
      exact hn (hc.associated_of_dvd (strictFactorReflect_irreducible hc) hd).symm
    exact hrel.mul_dvd h hrd

/- Distinct shifts of a nonperiodic polynomial are not associated. -/
omit [CharZero K] in
theorem strictShift_distinct_nonassoc {C : StrictFactorRing K}
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h C) C)
    {a b : K} (hab : a≠b) :
    ¬Associated (strictFactorShift a C) (strictFactorShift b C) := by
  intro ha
  have he := ha.map (strictFactorShift (-b))
  rw [strictFactorShift_add,strictFactorShift_add,neg_add_cancel,strictFactorShift_zero] at he
  exact hn (-b+a) (by intro hz; apply hab; linear_combination hz) he

/-- A nonzero shift cannot send C to its reflected associate:
reflecting again and shifting doubles the period. -/
theorem strictShift_reflection_nonassoc {C : StrictFactorRing K}
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h C) C)
    (h : K) (hh : h≠0) :
    ¬Associated (strictFactorShift h C) (strictFactorReflect C) := by
  intro ha
  have hr := ha.map (strictFactorReflect (K:=K))
  rw [strictFactorReflect_shift,strictFactorReflect_involutive] at hr
  have hs := ha.map (strictFactorShift h)
  rw [strictFactorShift_add] at hs
  exact hn (h+h) (by intro he; apply hh; linear_combination he/2) (hs.trans hr)

theorem strictShift_cross_nonassoc {C : StrictFactorRing K}
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h C) C)
    {a b : K} (hab : a≠b) :
    ¬Associated (strictFactorShift a C) (strictFactorShift b (strictFactorReflect C)) := by
  intro ha
  have he := ha.map (strictFactorShift (-b))
  rw [strictFactorShift_add,strictFactorShift_add,neg_add_cancel,strictFactorShift_zero] at he
  exact strictShift_reflection_nonassoc hn (-b+a) (by intro hz; apply hab; linear_combination hz) he

omit [CharZero K] in
theorem strictShift_reflect_distinct_nonassoc {C : StrictFactorRing K}
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h C) C)
    {a b : K} (hab : a≠b) :
    ¬Associated (strictFactorShift a (strictFactorReflect C))
      (strictFactorShift b (strictFactorReflect C)) := by
  intro ha
  have he := ha.map (strictFactorReflect (K:=K))
  rw [strictFactorReflect_shift,strictFactorReflect_involutive,
    strictFactorReflect_shift,strictFactorReflect_involutive] at he
  exact strictShift_distinct_nonassoc hn hab he

omit [CharZero K] in
private theorem strictIrreducibleRelPrime {C D : StrictFactorRing K}
    (hc : Irreducible C) (hd : Irreducible D) (h : ¬Associated C D) :
    IsRelPrime C D := hc.isRelPrime_iff_not_dvd.mpr (fun hh=>h (hc.associated_of_dvd hd hh))

/-- The genuine reflected products at arbitrary distinct shifts are
pairwise relatively prime. The reflected partner need not vanish. -/
theorem strictReflectedFactor_shift_relPrime {C : StrictFactorRing K}
    (hc : Irreducible C)
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h C) C)
    {a b : K} (hab : a≠b) :
    IsRelPrime (strictFactorShift a (strictReflectedFactor C))
      (strictFactorShift b (strictReflectedFactor C)) := by
  classical
  have hc1 := strictFactorShift_irreducible a hc
  have hc2 := strictFactorShift_irreducible b hc
  have hr1 := strictFactorShift_irreducible a (strictFactorReflect_irreducible hc)
  have hr2 := strictFactorShift_irreducible b (strictFactorReflect_irreducible hc)
  have hcc := strictIrreducibleRelPrime hc1 hc2 (strictShift_distinct_nonassoc hn hab)
  have hcr := strictIrreducibleRelPrime hc1 hr2 (strictShift_cross_nonassoc hn hab)
  have hrc := strictIrreducibleRelPrime hc2 hr1 (strictShift_cross_nonassoc hn hab.symm)
  have hrr := strictIrreducibleRelPrime hr1 hr2 (strictShift_reflect_distinct_nonassoc hn hab)
  unfold strictReflectedFactor
  split
  · exact hcc
  · rw [map_mul,map_mul]
    exact (hcc.mul_right hcr).mul_left (hrc.symm.mul_right hrr)

/-- Exact product-divisibility for any finite family of distinct shifts,
from true divisibility by each shifted reflected factor. -/
theorem strictReflectedFactor_shift_prod_dvd (C P : StrictFactorRing K)
    (hc : Irreducible C)
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h C) C)
    (S : Finset K)
    (hd : ∀ h∈S,strictFactorShift h (strictReflectedFactor C)∣P) :
    (∏ h∈S,strictFactorShift h (strictReflectedFactor C))∣P := by
  apply Finset.prod_dvd_of_isRelPrime _ hd
  intro a ha b hb hab
  exact strictReflectedFactor_shift_relPrime hc hn hab

variable [DecidableEq K]

/-- Actual late-four factor products are coprime across distinct
translates as soon as the one original irreducible vanishes on the
true primitive curve and has small T-degree. -/
theorem strictActualReflectedFactor_shift_prod_dvd (k l : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hG : ¬∃ c : K,G=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (C P : StrictFactorRing K) (hc : Irreducible C)
    (hz : strictFactorEval F G (strictTwistedActualRatio k l F G) hF C=0)
    (hdeg : C.natDegree<max G.num.natDegree G.denom.natDegree)
    (S : Finset K)
    (hd : ∀ h∈S,strictFactorShift h (strictReflectedFactor C)∣P) :
    (∏ h∈S,strictFactorShift h (strictReflectedFactor C))∣P :=
  strictReflectedFactor_shift_prod_dvd C P hc
    (fun h hh=>strictActualFactor_nonperiodic k l F G hF hG hgen C hc.ne_zero hz hdeg h hh) S hd

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictReflectedFactor_dvd
#print axioms Conjectures.Erdos.P931.strictShift_distinct_nonassoc
#print axioms Conjectures.Erdos.P931.strictShift_reflection_nonassoc
#print axioms Conjectures.Erdos.P931.strictShift_cross_nonassoc
#print axioms Conjectures.Erdos.P931.strictShift_reflect_distinct_nonassoc
#print axioms Conjectures.Erdos.P931.strictReflectedFactor_shift_relPrime
#print axioms Conjectures.Erdos.P931.strictReflectedFactor_shift_prod_dvd
#print axioms Conjectures.Erdos.P931.strictActualReflectedFactor_shift_prod_dvd
