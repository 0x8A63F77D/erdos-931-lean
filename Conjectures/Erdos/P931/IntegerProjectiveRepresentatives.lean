module
public import Conjectures.Erdos.P931.IntegerCommonProjective

@[expose] public section

/-!
# Finite projective representatives for actual integer-slope systems

Each system's genuine homogeneous expression has total degree hi-lo,
using its original exponent bounds. A witness at [t:1] or [1:0]
therefore excludes every nonzero scalar multiple, including the axes.
-/
namespace Conjectures.Erdos.P931.IntegerProjectiveRepresentatives
open Matrix IntegerCommonProjective IntegerProjectiveLeadingTest IntegerKernelLift
open scoped BigOperators
noncomputable section

variable {k l d p : ℕ}

theorem value_scale (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p)
    (r a b : ZMod p) :
    sys.value z (r*a) (r*b)=r^((sys.hi-sys.lo).toNat)*sys.value z a b := by
  unfold MonomialSystem.value homogeneousTopLinear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let h := lateExponent l (sys.cols i).v (sys.cols i).s
  have hl : sys.lo≤h := (sys.exponent_bounds i hi).1
  have hh : h≤sys.hi := (sys.exponent_bounds i hi).2
  have hadd : (h-sys.lo).toNat+(sys.hi-h).toNat=(sys.hi-sys.lo).toNat := by omega
  change z i*(d:ZMod p)^(sys.cols i).s*(r*a)^(h-sys.lo).toNat*(r*b)^(sys.hi-h).toNat =
    r^((sys.hi-sys.lo).toNat)*
      (z i*(d:ZMod p)^(sys.cols i).s*a^(h-sys.lo).toNat*b^(sys.hi-h).toNat)
  calc
    _ = (r^(h-sys.lo).toNat*r^(sys.hi-h).toNat)*
        (z i*(d:ZMod p)^(sys.cols i).s*a^(h-sys.lo).toNat*b^(sys.hi-h).toNat) := by
      rw [mul_pow,mul_pow]
      ring
    _ = _ := by rw [← pow_add,hadd]

/-- It suffices to exclude p affine representatives and the one
point at infinity. Different representatives may use different
actual verified systems or different genuine kernel vectors. -/
theorem coverage_from_representatives [Fact p.Prime]
    (haff : ∀ t : ZMod p,∃ (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p),
      reduceMat p sys.U *ᵥ z=0 ∧ sys.value z t 1≠0)
    (hinf : ∃ (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p),
      reduceMat p sys.U *ᵥ z=0 ∧ sys.value z 1 0≠0) :
    ∀ a b : ZMod p,a≠0 ∨ b≠0 →
      ∃ (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p),
        reduceMat p sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  intro a b hab
  by_cases hb : b=0
  · have ha := hab.resolve_right (fun hn => hn hb)
    obtain ⟨sys,z,hz,hnz⟩ := hinf
    refine ⟨sys,z,hz,?_⟩
    have h := value_scale sys z a 1 0
    rw [mul_one,mul_zero] at h
    rw [hb,h]
    exact mul_ne_zero (pow_ne_zero _ ha) hnz
  · obtain ⟨sys,z,hz,hnz⟩ := haff (a/b)
    refine ⟨sys,z,hz,?_⟩
    have h := value_scale sys z b (a/b) 1
    rw [mul_div_cancel₀ _ hb,mul_one] at h
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ hb) hnz

end
end Conjectures.Erdos.P931.IntegerProjectiveRepresentatives

#print axioms Conjectures.Erdos.P931.IntegerProjectiveRepresentatives.value_scale
#print axioms Conjectures.Erdos.P931.IntegerProjectiveRepresentatives.coverage_from_representatives
