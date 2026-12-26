module
public import Erdos931.Geometry.Disks.StrictDiskInseparable
public import Erdos931.Geometry.Projective.ProjectiveInfinityMap

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Fact (Nat.Prime p)] in
theorem strictDisk_derivative_zero_of_root_dvd (P : K[X])
    (h : ∀ a∈P.roots,p∣rootMultiplicity a P) : P.derivative=0 := by
  classical
  have hprod : C P.leadingCoeff * (∏ a∈P.roots.toFinset,(X-C a)^rootMultiplicity a P)=P := by
    rw [←prod_multiset_root_eq_finset_root]
    exact C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hz : (∏ a∈P.roots.toFinset,(X-C a)^rootMultiplicity a P).derivative=0 := by
    rw [derivative_prod_finset]
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨m,hm⟩ := h a (Multiset.mem_toFinset.mp ha)
    have hn : (rootMultiplicity a P:K)=0 := by
      rw [hm,Nat.cast_mul,CharP.cast_eq_zero K p,zero_mul]
    rw [derivative_pow,hn]
    simp
  conv_lhs => rw [←hprod,derivative_mul,derivative_C,hz]
  simp

/-- Zero Wronskian is equivalent to p-divisibility of every actual
projective zero/pole order; invariant under verified parameter charts. -/
theorem strictDisk_wronskian_zero_iff_order_dvd (f : RatFunc K) (hf : f≠0) :
    wronskian f.num f.denom=0 ↔ ∀ P : Point K,(p:ℤ)∣pOrder P f := by
  have hp : p≠0 := (Fact.out : p.Prime).ne_zero
  constructor
  · intro hw
    obtain ⟨hn,hq⟩ := strictDisk_coprime_derivative_zero f.num f.denom
      (RatFunc.num_ne_zero hf) f.denom_ne_zero (RatFunc.isCoprime_num_denom f) hw
    have hdeg (P : K[X]) (hP : P.derivative=0) : p∣P.natDegree := by
      have he := congrArg natDegree (expand_contract p hP hp)
      rw [natDegree_expand] at he
      rw [←he,mul_comm]
      exact dvd_mul_right p _
    have hmult (P : K[X]) (hP : P.derivative=0) (a : K) : p∣rootMultiplicity a P := by
      rw [←expand_contract p hP hp,rootMultiplicity_expand]
      exact dvd_mul_right p _
    intro P
    cases P with
    | none =>
      change (p:ℤ)∣-((f.num.natDegree:ℤ)-f.denom.natDegree)
      exact dvd_neg.mpr (dvd_sub (Int.natCast_dvd_natCast.mpr (hdeg f.num hn))
        (Int.natCast_dvd_natCast.mpr (hdeg f.denom hq)))
    | some a =>
      change (p:ℤ)∣(rootMultiplicity a f.num:ℤ)-rootMultiplicity a f.denom
      exact dvd_sub (Int.natCast_dvd_natCast.mpr (hmult f.num hn a))
        (Int.natCast_dvd_natCast.mpr (hmult f.denom hq a))
  · intro h
    have hn : f.num.derivative=0 := strictDisk_derivative_zero_of_root_dvd p f.num (by
      intro a ha
      have hpos := (rootMultiplicity_pos (RatFunc.num_ne_zero hf)).mpr ((mem_roots (RatFunc.num_ne_zero hf)).mp ha)
      have hq := denomMult_zero f hf a hpos
      have he := h (some a)
      change (p:ℤ)∣(rootMultiplicity a f.num:ℤ)-rootMultiplicity a f.denom at he
      rw [hq,Nat.cast_zero,sub_zero] at he
      exact Int.natCast_dvd_natCast.mp he)
    have hq : f.denom.derivative=0 := strictDisk_derivative_zero_of_root_dvd p f.denom (by
      intro a ha
      have hpos := (rootMultiplicity_pos f.denom_ne_zero).mpr ((mem_roots f.denom_ne_zero).mp ha)
      have hn := numMult_zero f hf a hpos
      have he := h (some a)
      change (p:ℤ)∣(rootMultiplicity a f.num:ℤ)-rootMultiplicity a f.denom at he
      rw [hn,Nat.cast_zero,zero_sub,dvd_neg] at he
      exact Int.natCast_dvd_natCast.mp he)
    simp [wronskian,hn,hq]

theorem strictDisk_wronskian_change (p' : ℕ) [Fact p'.Prime] [CharP K p'] (base : Point K) (f : RatFunc K) (hf : f≠0) :
    wronskian (parameterChange base f).num (parameterChange base f).denom=0 ↔
      wronskian f.num f.denom=0 := by
  rw [strictDisk_wronskian_zero_iff_order_dvd p' _ ((_root_.map_ne_zero _).mpr hf),
    strictDisk_wronskian_zero_iff_order_dvd p' f hf]
  constructor
  · intro h P
    have hP := h ((pointChange base).symm P)
    rwa [parameterChange_order base _ hf,Equiv.apply_symm_apply] at hP
  · intro h P
    rw [parameterChange_order base P hf]
    exact h _

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_derivative_zero_of_root_dvd
#print axioms Conjectures.Erdos.P931.strictDisk_wronskian_zero_iff_order_dvd
#print axioms Conjectures.Erdos.P931.strictDisk_wronskian_change
