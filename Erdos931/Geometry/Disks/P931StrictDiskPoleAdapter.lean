module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Geometry.Disks.StrictDiskTailComparisonBound
public import Erdos931.Geometry.Disks.StrictDiskCenteredClasses
public import Erdos931.Geometry.Disks.StrictDiskMixedCharacteristic

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

theorem StrictInteriorGeometry.disk_commonPole (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) :
    ∀ x : ℂ,x∈F.map.denom.roots ↔ x∈G.map.denom.roots := by
  classical
  intro x
  have he := congrArg (fun S : Finset ℂ=>x∈S) h.samePoles
  simpa [InfinityPoleMap.poles] using Iff.of_eq he

/-- At an actual pole of a reduced rational map the numerator has
zero root multiplicity. This is a direct coprimality consequence. -/
theorem disk_num_multiplicity_zero_at_pole (f : RatFunc ℂ) (x : ℂ)
    (hx : x∈f.denom.roots) : rootMultiplicity x f.num=0 := by
  classical
  rw [←count_roots,Multiset.count_eq_zero]
  intro hp
  have hcop := aeval_ne_zero_of_isCoprime f.isCoprime_num_denom x
  have h1 := (mem_roots (ne_zero_of_mem_roots hp)).mp hp
  have h2 := (mem_roots f.denom_ne_zero).mp hx
  change f.num.eval x=0 at h1
  change f.denom.eval x=0 at h2
  rw [aeval_def,aeval_def] at hcop
  simp [eval₂_id,h1,h2] at hcop

theorem StrictInteriorGeometry.disk_finiteSlope_prop (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) :
    ∀ x∈F.map.denom.roots,
      (G.M:ℤ)*strictDiskSingletonSlope F.map.num F.map.denom x=
      (F.M:ℤ)*strictDiskSingletonSlope G.map.num G.map.denom x := by
  classical
  intro x hx
  have hxG := (h.disk_commonPole F G k l x).mp hx
  have hF0 := disk_num_multiplicity_zero_at_pole F.map x hx
  have hG0 := disk_num_multiplicity_zero_at_pole G.map x hxG
  have hx' : x∈F.poles := by simpa [InfinityPoleMap.poles] using hx
  have hh := h.finite_ratio F G k l x hx'
  unfold strictDiskSingletonSlope
  rw [hF0,hG0]
  push_cast
  linear_combination hh

theorem StrictInteriorGeometry.disk_infinitySlope_prop (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) :
    (G.M:ℤ)*((F.map.num.natDegree:ℤ)-F.map.denom.natDegree)=
      (F.M:ℤ)*((G.map.num.natDegree:ℤ)-G.map.denom.natDegree) := by
  have he := h.infinity_ratio F G k l
  change (G.M:ℤ)*((F.M:ℤ)-F.Q)=(F.M:ℤ)*((G.M:ℤ)-G.Q)
  linear_combination -he

/-- The finite exceptional set in the actual mixed-characteristic
labels is still the original singleton bound. -/
theorem StrictInteriorGeometry.disk_exceptional (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) (O : ValuationSubring ℂ) :
    F.poles ∪ ((F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k)) \ G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l))) ∪
      (G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l)) \ F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k)))) ⊆ {0} := by
  rw [strictDisk_centeredLabel_set O k,strictDisk_centeredLabel_set O l]
  exact h.exceptional_subset F G k l

/-- A nontrivial valuation radius comes from p itself, since p is
nonzero in characteristic zero and vanishes in the residue field. -/
theorem disk_mixedChar_positive_small (O : ValuationSubring ℂ) (p : ℕ)
    [CharP (IsLocalRing.ResidueField O) p] (hp : p.Prime) :
    0<O.valuation (p:ℂ) ∧ O.valuation (p:ℂ)<1 := by
  have hpn : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨pos_iff_ne_zero.mpr (O.valuation.ne_zero_iff.mpr hpn),?_⟩
  have hr : IsLocalRing.residue O (p:O)=0 := by simp
  have hm := (IsLocalRing.residue_eq_zero_iff (p:O)).mp hr
  exact (O.valuation_lt_one_iff (p:O)).mp hm

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.disk_commonPole
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.disk_finiteSlope_prop
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.disk_infinitySlope_prop
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.disk_exceptional
#print axioms P931.UpstreamCurve.disk_mixedChar_positive_small
