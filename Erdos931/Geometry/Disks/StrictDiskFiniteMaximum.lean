module
public import Erdos931.Geometry.Disks.StrictDiskGaussNorm

@[expose] public section

namespace Conjectures.Erdos.P931
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- An actual multiplicative edge coordinate with radius ratio >1:
a nonincrease in value forces the signed slope to be nonpositive. -/
theorem strictDisk_slope_nonpos (O : ValuationSubring K)
    (r a b : O.ValueGroup) (hr : 1<r) (ha : a≠0)
    (s : ℤ) (he : b=r^s*a) (hab : b≤a) : s≤0 := by
  by_contra! hs
  have hg : 1<r^s := by
    exact one_lt_zpow₀ hr hs
  have hlt : a<r^s*a := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hg (pos_iff_ne_zero.mpr ha)
  rw [←he] at hlt
  exact hlt.not_ge hab

/-- A harmonic local maximum is flat along every incident edge.
No numerical lengths, logs, or rank-one valuation are assumed. -/
theorem strictDisk_harmonic_max_flat (O : ValuationSubring K)
    {ι : Type*} (S : Finset ι) (r b : ι→O.ValueGroup)
    (a : O.ValueGroup) (ha : a≠0) (s : ι→ℤ)
    (hr : ∀ i∈S,1<r i) (he : ∀ i∈S,b i=r i^(s i)*a)
    (hmax : ∀ i∈S,b i≤a) (hsum : ∑ i∈S,s i=0) :
    ∀ i∈S,b i=a := by
  classical
  have hnonpos : ∀ i∈S,s i≤0 := fun i hi=>
    strictDisk_slope_nonpos O _ a _ (hr i hi) ha _ (he i hi) (hmax i hi)
  have hzero : ∀ i∈S,s i=0 := by
    intro i hi
    have hi' := hnonpos i hi
    have hs : s i+∑ j∈S.erase i,s j=∑ j∈S,s j := Finset.add_sum_erase _ _ hi
    have hn : ∑ j∈S.erase i,s j≤0 :=
      Finset.sum_nonpos (fun j hj=>hnonpos j (Finset.mem_of_mem_erase hj))
    omega
  intro i hi
  rw [he i hi,hzero i hi,zpow_zero,one_mul]

/-- Maximum principle on any finite connected positive region with
flat harmonic maxima and a path to boundary. This is the finite
combinatorial propagation step; actual disk geometry supplies the
incident edge slopes and endpoint set. -/
theorem strictDisk_finite_maximum (O : ValuationSubring K)
    {ι : Type*} [DecidableEq ι] (V : Finset ι) (B : Finset ι)
    (v : ι→O.ValueGroup) (C : O.ValueGroup)
    (E : ι→ι→Prop)
    (hpath : ∀ i∈V, ∃ j∈B,Relation.ReflTransGen E i j)
    (hedge : ∀ i∈V,∀ j,E i j→j∈V)
    (hbound : ∀ i∈B,v i≤C)
    (hflat : ∀ i∈V,i∉B→(∀ j∈V,v j≤v i)→∀ j,E i j→v j=v i) :
    ∀ i∈V,v i≤C := by
  classical
  intro i hi
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image V v ⟨i,hi⟩
  by_contra! h
  have hbad : C<v m := h.trans_le (hmax i hi)
  obtain ⟨j,hj,hp⟩:=hpath m hm
  have hprop : ∀ k,Relation.ReflTransGen E m k→k∈V ∧ v k=v m := by
    intro k hk
    induction hk with
    | refl => exact ⟨hm,rfl⟩
    | tail hab hbc ih =>
      obtain ⟨ha,hav⟩:=ih
      have haB : _ ∉ B := fun haB=>hbad.not_ge (hav ▸ hbound _ haB)
      refine ⟨hedge _ ha _ hbc,?_⟩
      exact (hflat _ ha haB (fun a ha'=>hav.symm ▸ hmax a ha') _ hbc).trans hav
  obtain ⟨_,hje⟩:=hprop j hp
  exact hbad.not_ge (hje ▸ hbound j hj)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_slope_nonpos
#print axioms Conjectures.Erdos.P931.strictDisk_harmonic_max_flat
#print axioms Conjectures.Erdos.P931.strictDisk_finite_maximum
