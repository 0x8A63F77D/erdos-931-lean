module
public import Erdos931.Geometry.Disks.StrictDiskSeparableBudget
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem strictDisk_coprime_derivative_zero (P Q : K[X])
    (hP : P≠0) (_hQ : Q≠0) (hPQ : IsCoprime P Q)
    (hW : wronskian P Q=0) : P.derivative=0 ∧ Q.derivative=0 := by
  have he : P.derivative*Q=P*Q.derivative := sub_eq_zero.mp hW
  have hd : P∣P.derivative := hPQ.dvd_of_dvd_mul_right (he ▸ dvd_mul_right P Q.derivative)
  have hdz : P.derivative=0 := by
    by_contra h
    have hf := natDegree_le_of_dvd hd h
    have hg := natDegree_derivative_le P
    have hn : P.natDegree≠0 := fun hn=>h (derivative_of_natDegree_zero hn)
    omega
  refine ⟨hdz,?_⟩
  rw [hdz,zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hP

/-- Exact fraction normalization for genuinely coprime coefficients. -/
theorem strictDisk_normalized_div (P Q : K[X]) (hm : Q.Monic) (hc : IsCoprime P Q) :
    let f : RatFunc K := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
    f.num=P ∧ f.denom=Q := by
  dsimp only
  let f : RatFunc K := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
  change f.num=P ∧ f.denom=Q
  have he := (RatFunc.num_mul_eq_mul_denom_iff (x:=f) hm.ne_zero).mpr rfl
  have hdiv1 : f.denom∣Q := RatFunc.denom_div_dvd P Q
  have hdiv2 : Q∣f.denom :=
    hc.symm.dvd_of_dvd_mul_left (mul_comm P f.denom ▸
      (he ▸ dvd_mul_left Q f.num : Q∣P*f.denom))
  have hden : f.denom=Q :=
    eq_of_monic_of_dvd_of_natDegree_le hm (RatFunc.monic_denom f) hdiv2
      (natDegree_le_of_dvd hdiv1 hm.ne_zero)
  rw [hden] at he
  exact ⟨mul_right_cancel₀ hm.ne_zero he,hden⟩

namespace InfinityPoleMap
variable (F : InfinityPoleMap K)

theorem strictDisk_inseparable_derivatives (hw : F.W=0) :
    F.map.num.derivative=0 ∧ F.map.denom.derivative=0 := by
  have hP : F.map.num≠0 := by
    intro hh
    have h := F.degree_lt
    rw [hh,natDegree_zero] at h
    omega
  exact strictDisk_coprime_derivative_zero _ _ hP F.map.denom_ne_zero
    (RatFunc.isCoprime_num_denom F.map) hw

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem strictDisk_inseparable_degree (hw : F.W=0) : p∣F.M := by
  have hp : p≠0 := (Fact.out : p.Prime).ne_zero
  have hd := (F.strictDisk_inseparable_derivatives hw).1
  have he := congrArg natDegree (expand_contract p hd hp)
  rw [natDegree_expand] at he
  refine ⟨(contract p F.map.num).natDegree,?_⟩
  change F.map.num.natDegree=_
  rw [←he,mul_comm]

theorem strictDisk_inseparable_fiber (hw : F.W=0) (c a : K) :
    p∣rootMultiplicity a (F.fiberPoly c) := by
  have hp : p≠0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨hn,hq⟩ := F.strictDisk_inseparable_derivatives hw
  have hd : (F.fiberPoly c).derivative=0 := by
    simp [fiberPoly,derivative_sub,derivative_mul,hn,hq]
  rw [←expand_contract p hd hp,rootMultiplicity_expand]
  exact dvd_mul_right p _

/-- Prime characteristic with reduced degree strictly below p²:
one contraction exhausts the entire inseparable exponent.  The
contracted map is an actual normalized rational map, and every
actual finite-fiber multiplicity is p times its contracted value. -/
theorem strictDisk_contract_separable (hw : F.W=0) (hM : F.M<p*p) :
    ∃ H : InfinityPoleMap K,H.W≠0 ∧ F.M=p*H.M ∧ F.Q=p*H.Q ∧
      ∀ c a,rootMultiplicity a (F.fiberPoly c)=
        p*rootMultiplicity (a^p) (H.fiberPoly c) := by
  classical
  have hp : 0<p := (Fact.out : p.Prime).pos
  obtain ⟨hn,hq⟩ := F.strictDisk_inseparable_derivatives hw
  let P := contract p F.map.num
  let Q := contract p F.map.denom
  have hP : expand K p P=F.map.num := expand_contract p hn hp.ne'
  have hQ : expand K p Q=F.map.denom := expand_contract p hq hp.ne'
  have hc : IsCoprime P Q := (isCoprime_expand hp.ne').mp
    (by rw [hP,hQ]; exact RatFunc.isCoprime_num_denom F.map)
  have hm : Q.Monic := (monic_expand_iff hp).mp (by rw [hQ]; exact RatFunc.monic_denom F.map)
  let f : RatFunc K := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
  have hnorm := strictDisk_normalized_div P Q hm hc
  change f.num=P ∧ f.denom=Q at hnorm
  have hpn : F.M=P.natDegree*p := by
    change F.map.num.natDegree=_
    rw [←hP,natDegree_expand]
  have hqn : F.Q=Q.natDegree*p := by
    change F.map.denom.natDegree=_
    rw [←hQ,natDegree_expand]
  have hdeg : f.denom.natDegree<f.num.natDegree := by
    rw [hnorm.1,hnorm.2]
    apply Nat.lt_of_mul_lt_mul_right
    rw [←hpn,←hqn]
    exact F.degree_lt
  let H : InfinityPoleMap K := ⟨f,hdeg⟩
  have hHM : H.M=P.natDegree := congrArg natDegree hnorm.1
  have hHQ : H.Q=Q.natDegree := congrArg natDegree hnorm.2
  have hsmall : H.M<p := by
    apply Nat.lt_of_mul_lt_mul_right
    rw [hHM,←hpn]
    exact hM
  have hsep : H.W≠0 := by
    intro H0
    have hdiv := H.strictDisk_inseparable_degree p H0
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd H.M_pos hdiv)
  refine ⟨H,hsep,by rw [hHM,←mul_comm,hpn],by rw [hHQ,←mul_comm,hqn],?_⟩
  intro c a
  have he : expand K p (H.fiberPoly c)=F.fiberPoly c := by
    change expand K p (f.num-C c*f.denom)=_
    rw [hnorm.1,hnorm.2,map_sub,map_mul,expand_C,hP,hQ]
    rfl
  rw [←he,rootMultiplicity_expand]

end InfinityPoleMap
end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_coprime_derivative_zero
#print axioms Conjectures.Erdos.P931.strictDisk_normalized_div
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_inseparable_derivatives
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_inseparable_degree
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_inseparable_fiber
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_contract_separable
