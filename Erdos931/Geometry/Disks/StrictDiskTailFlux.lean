module
public import Erdos931.Geometry.Disks.StrictDiskTailTerminal
public import Erdos931.Geometry.Disks.StrictDiskBoundaryFluxSum

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- At the lower terminal a positive norm contributes exactly the
negative denominator pole multiplicity; all nonpoles contribute zero. -/
theorem strictDisk_lower_terminal_flux (O : ValuationSubring K) (A B : Finset K)
    (r : O.ValueGroup) (hr : strictDiskLowerRadius O A r) (hB : B∈strictDiskLevel O A r)
    (P Q : K[X]) (hPn : P≠0) (hQn : Q≠0) (hcop : IsCoprime P Q)
    (hSign : ∀ x∈A,strictDiskLowerSign O x r P Q) :
    strictDiskHighIndicator O (strictDiskLevelValue O r B P Q)*strictDiskClusterSlope P Q B=
      -(strictDiskAnchorCount Q.roots B:ℤ) := by
  classical
  obtain ⟨x,hx,rfl⟩ := strictDisk_lowerLevel_singleton O A B r hr hB
  have hxb : x∈({x}:Finset K) := by simp
  rw [strictDisk_levelValue_center O A {x} r hB x hxb P Q,
    strictDisk_clusterSlope_singleton,strictDisk_anchorCount_singleton,count_roots]
  have hc := strictDisk_singleton_coprime_slope P Q hPn hQn hcop x
  by_cases hq : x∈Q.roots
  · have hneg := hc.1 hq
    have hv := (hSign x hx).2 hneg
    have hp : x∉P.roots := by
      intro hp
      have he := aeval_ne_zero_of_isCoprime hcop x
      have hz1 := (mem_roots hPn).mp hp
      have hz2 := (mem_roots hQn).mp hq
      change P.eval x=0 at hz1
      change Q.eval x=0 at hz2
      rw [aeval_def,aeval_def] at he
      simp [eval₂_id,hz1,hz2] at he
    have hp0 : P.rootMultiplicity x=0 := by rw [←count_roots,Multiset.count_eq_zero]; exact hp
    unfold strictDiskSingletonSlope strictDiskHighIndicator
    rw [ite_eq_left hv,hp0]
    simp
  · have hq0 : Q.rootMultiplicity x=0 := by rw [←count_roots,Multiset.count_eq_zero]; exact hq
    have hs := hc.2.1 hq
    rcases lt_or_eq_of_le hs with hp|h0
    · have hv := (hSign x hx).1 hp
      unfold strictDiskHighIndicator
      rw [ite_eq_right (not_lt_of_ge hv.le),zero_mul,hq0,Nat.cast_zero,neg_zero]
    · rw [←h0,mul_zero,hq0,Nat.cast_zero,neg_zero]

/-- Exact degree flux from real lower and upper terminals. The
upper slope gives degree(P)−degree(Q), and the lower high branches
give −degree(Q), so their difference is precisely degree(P). -/
theorem strictDisk_tail_degree_flux (O : ValuationSubring K) (A : Finset K)
    (r s : O.ValueGroup) (hr : strictDiskLowerRadius O A r)
    (hs : strictDiskUpperRadius O A s) (hrs : r≤s) (hA : A.Nonempty)
    (P Q : K[X]) (hPn : P≠0) (hQn : Q≠0) (hcop : IsCoprime P Q)
    (hP : ∀ x∈P.roots,x∈A) (hQ : ∀ x∈Q.roots,x∈A)
    (hPs : P.Splits) (hQs : Q.Splits)
    (hLow : ∀ x∈A,strictDiskLowerSign O x r P Q)
    (hHigh : ∀ x∈A,1<strictDiskGaussRat O x s P Q) :
    (∑ C∈strictDiskLevel O A s,strictDiskHighIndicator O (strictDiskLevelValue O s C P Q)*
      strictDiskClusterSlope P Q C) -
    (∑ B∈strictDiskLevel O A r,strictDiskHighIndicator O (strictDiskLevelValue O r B P Q)*
      strictDiskClusterSlope P Q B)=(P.natDegree:ℤ) := by
  classical
  have hTop := strictDisk_upperLevel_single O A s hs hA
  have hAlevel : A∈strictDiskLevel O A s := by rw [hTop]; simp
  obtain ⟨x,hx⟩ := hA
  have hval := strictDisk_levelValue_center O A A s hAlevel x hx P Q
  have htop := strictDisk_clusterSlope_all P Q A hP hQ hPs hQs
  have hChild : strictDiskLevelChildren O A A r=strictDiskLevel O A r := by
    ext B
    simp only [strictDiskLevelChildren,Finset.mem_filter]
    exact ⟨And.left,fun h=>⟨h,strictDisk_level_subset O A B r h⟩⟩
  have hCnt := strictDisk_level_child_count O A A r s hrs hAlevel Q.roots
  rw [hChild,strictDisk_anchorCount_all Q.roots A hQ,←hQs.natDegree_eq_card_roots] at hCnt
  have he (B : Finset K) (hB : B∈strictDiskLevel O A r) :
      strictDiskHighIndicator O (strictDiskLevelValue O r B P Q)*strictDiskClusterSlope P Q B=
        -(strictDiskAnchorCount Q.roots B:ℤ) :=
    strictDisk_lower_terminal_flux O A B r hr hB P Q hPn hQn hcop hLow
  rw [hTop,Finset.sum_singleton,hval,strictDiskHighIndicator,ite_eq_left (hHigh x hx),one_mul,
    htop,Finset.sum_congr rfl he,Finset.sum_neg_distrib,←Nat.cast_sum,hCnt]
  ring

/-- Unit-norm lower endpoints have zero slope, hence no upward
charge. -/
theorem strictDisk_tail_upCharge_zero (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (hr : strictDiskLowerRadius O A r) (P Q : K[X])
    (hLow : ∀ x∈A,strictDiskLowerSign O x r P Q) :
    strictDiskUpCharge O A r P Q=0 := by
  classical
  unfold strictDiskUpCharge
  apply Finset.sum_eq_zero
  intro B hB
  obtain ⟨x,hx,rfl⟩ := strictDisk_lowerLevel_singleton O A B r hr hB
  have hxb : x∈({x}:Finset K) := by simp
  rw [strictDisk_levelValue_center O A {x} r hB x hxb P Q,strictDisk_clusterSlope_singleton]
  split_ifs with h
  · rw [strictDisk_lowerSign_unit_slope O x r P Q (hLow x hx) h,max_self]
  · rfl

/-- All upper endpoints are high, hence no downward charge at the
top, independently of the previous subdivided level. -/
theorem strictDisk_tail_downCharge_zero (O : ValuationSubring K) (A : Finset K)
    (r s : O.ValueGroup) (_hs : strictDiskUpperRadius O A s) (_hA : A.Nonempty)
    (P Q : K[X]) (hHigh : ∀ x∈A,1<strictDiskGaussRat O x s P Q) :
    strictDiskDownCharge O A r s P Q=0 := by
  classical
  unfold strictDiskDownCharge
  apply Finset.sum_eq_zero
  intro B hB
  obtain ⟨x,hx⟩ := strictDisk_level_nonempty O A B s hB
  have hxA := strictDisk_level_subset O A B s hB hx
  rw [strictDisk_levelValue_center O A B s hB x hx P Q,ite_eq_right (hHigh x hxA).ne']

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_tail_degree_flux
#print axioms Conjectures.Erdos.P931.strictDisk_tail_upCharge_zero
#print axioms Conjectures.Erdos.P931.strictDisk_tail_downCharge_zero
