module
public import Erdos931.Geometry.Disks.StrictDiskLevelTree
public import Erdos931.Geometry.Disks.StrictDiskOpenChildren
public import Erdos931.Geometry.Disks.StrictDiskActualHarmonic
public import Erdos931.Geometry.Disks.StrictDiskHighMass

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- If the common radius grid includes every anchor pair distance,
the child at the lower adjacent level is exactly the open residue
direction at the upper level, even when upper radius is artificial. -/
theorem strictDisk_level_open_eq (O : ValuationSubring K) (A : Finset K)
    (a : K) (ha : a∈A) (r s : O.ValueGroup) (hrs : r<s)
    (hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤r ∨ s≤strictDiskDist O x y) :
    strictDiskCluster O A a r=strictDiskOpenCluster O A a s := by
  classical
  ext b
  rw [strictDisk_mem_cluster,strictDisk_mem_open_cluster]
  constructor
  · exact fun ⟨hb,hbr⟩=>⟨hb,hbr.trans_lt hrs⟩
  · rintro ⟨hb,hbs⟩
    exact ⟨hb,(hgap a ha b hb).resolve_right hbs.not_ge⟩

/-- Literal affine coordinates preserve the open direction criterion
for a given integral representative. -/
theorem strictDisk_affine_direction_mem (O : ValuationSubring K)
    (x τ : K) (hτ : τ≠0) (u : O) (b : K) :
    strictDiskInDirection O (IsLocalRing.residue O u) b ↔
      strictDiskDist O (τ*(u:K)+x) (τ*b+x)<O.valuation τ := by
  have hτv : O.valuation τ≠0 := O.valuation.ne_zero_iff.mpr hτ
  have he : strictDiskDist O (τ*(u:K)+x) (τ*b+x)=O.valuation τ*O.valuation ((u:K)-b) := by
    unfold strictDiskDist
    rw [show τ*(u:K)+x-(τ*b+x)=τ*((u:K)-b) by ring,map_mul]
  rw [he]
  have he' : O.valuation τ*O.valuation ((u:K)-b)<O.valuation τ ↔ O.valuation ((u:K)-b)<1 := by
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ (pos_iff_ne_zero.mpr hτv) :
      O.valuation τ*O.valuation ((u:K)-b)<O.valuation τ*1 ↔ _)
  rw [he']
  constructor
  · rintro ⟨hb,hres⟩
    let v : O := ⟨b,hb⟩
    have hh : IsLocalRing.residue O (u-v)=0 := by
      rw [map_sub,sub_eq_zero]
      exact hres.symm
    exact (O.valuation_lt_one_iff _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hh)
  · intro h
    have hd : (u:K)-b∈O := (O.valuation_le_one_iff _).mp h.le
    have hb : b∈O := by
      have hh := O.sub_mem u.property hd
      simpa using hh
    let v : O := ⟨b,hb⟩
    have hres : IsLocalRing.residue O (u-v)=0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((O.valuation_lt_one_iff _).mpr h)
    refine ⟨hb,?_⟩
    rw [map_sub,sub_eq_zero] at hres
    exact hres.symm

/-- An actual polynomial fiber's original root count in an open
child cluster equals the affine-coordinate residue-direction count. -/
theorem strictDisk_affine_direction_count (O : ValuationSubring K) (A : Finset K)
    (P : K[X]) (hA : ∀ a∈P.roots,a∈A)
    (x τ : K) (hτ : τ≠0) (u : O) :
    strictDiskDirectionCount O (IsLocalRing.residue O u)
      (P.comp (C τ*X+C x)).roots =
      strictDiskAnchorCount P.roots (strictDiskOpenCluster O A (τ*(u:K)+x) (O.valuation τ)) := by
  classical
  let R := (P.comp (C τ*X+C x)).roots
  have hm : R.map (fun b=>τ*b+x)=P.roots :=
    map_roots_comp_C_mul_X_add_C P τ x hτ.isUnit
  rw [strictDisk_direction_count_filter]
  change (R.filter _).card=_
  unfold strictDiskAnchorCount
  rw [←hm,Multiset.filter_map,Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro b hb
  change strictDiskInDirection O (IsLocalRing.residue O u) b ↔
    τ*b+x∈strictDiskOpenCluster O A (τ*(u:K)+x) (O.valuation τ)
  rw [strictDisk_mem_open_cluster]
  have hba : τ*b+x∈A := hA _ (hm ▸ Multiset.mem_map.mpr ⟨b,hb,rfl⟩)
  rw [strictDisk_affine_direction_mem O x τ hτ u b]
  simp [hba]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_level_open_eq
#print axioms Conjectures.Erdos.P931.strictDisk_affine_direction_mem
#print axioms Conjectures.Erdos.P931.strictDisk_affine_direction_count
