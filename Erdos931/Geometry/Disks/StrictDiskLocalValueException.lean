module
public import Erdos931.Geometry.Disks.StrictDiskLocalMarkLift
public import Erdos931.Geometry.Disks.StrictDiskProjectiveSeparable
public import Erdos931.Geometry.Disks.StrictDiskCenteredClasses

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- When at most two directions are blocked and one is a genuine
reduced pole, at most one marked direction can be blocked. -/
theorem strictDisk_blocked_mark_exception (g : RatFunc K) (hg : ∀ c:K,g≠RatFunc.C c)
    (T : Finset K) (E : Finset (Point K)) (hE : E.card≤2) (hP : pPoles g⊆E) :
    ∃ B : Point K,∀ P∈pMarks g T,P≠B→P∉E := by
  obtain ⟨P0,hP0⟩:=pPoles_nonempty g hg
  have h0 : P0∉pMarks g T := by
    intro h
    obtain ⟨c,_,hc⟩:=(mem_pMarks g hg T P0).mp h
    obtain ⟨a,ha,_⟩:=strictDiskChart_fiber_lift g hg P0 hP0 P0 c hc
    have ha' : pointChange P0 (some a)=pointChange P0 none := ha.trans (pointChange_infinity P0).symm
    have he := (pointChange P0).injective ha'
    cases he
  let D := pMarks g T∩E
  have hD : D⊆E.erase P0 := by
    intro a ha
    rw [Finset.mem_erase]
    have h := Finset.mem_inter.mp ha
    exact ⟨fun hh=>h0 (hh ▸ h.1),h.2⟩
  have hc := Finset.card_le_card hD
  rw [Finset.card_erase_of_mem (hP hP0)] at hc
  obtain ⟨B,hB⟩:=(Finset.card_le_one_iff_subset_singleton.mp (show D.card≤1 by omega))
  refine ⟨B,?_⟩
  intro a ha hab he
  exact hab (Finset.mem_singleton.mp (hB (Finset.mem_inter.mpr ⟨ha,he⟩)))

/-- Every unblocked genuine residue mark of G has a corresponding
residue mark of F with an actual centered label. This uses a real
child from all actual anchors, not a formal direction assignment. -/
theorem strictDisk_unblocked_shared_value (O : ValuationSubring K)
    (F G : InfinityPoleMap K) (S T : Finset O) (E : Finset K)
    (hE : G.poles⊆E) (hpoles : F.poles=G.poles)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O S) ↔ a∈G.marks (strictDiskLabelSet O T))
    (x τ cF cG : K) (hτ : τ≠0) (hcF : cF≠0) (hcG : cG≠0)
    (UF VF UG VG : O[X])
    (hUF : UF.map O.subtype=Polynomial.C cF*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hVF : VF.map O.subtype=Polynomial.C cF*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUG : UG.map O.subtype=Polynomial.C cG*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hVG : VG.map O.subtype=Polynomial.C cG*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (f g : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (UF.map (IsLocalRing.residue O)) / algebraMap _ _ (VF.map (IsLocalRing.residue O)))
    (hg : g=algebraMap _ _ (UG.map (IsLocalRing.residue O)) / algebraMap _ _ (VG.map (IsLocalRing.residue O)))
    (hdf : 0<max f.num.natDegree f.denom.natDegree) (hdg : 0<max g.num.natDegree g.denom.natDegree)
    (hVFr : VF.map (IsLocalRing.residue O)≠0) (hVGr : VG.map (IsLocalRing.residue O)≠0)
    (j : O) (hj : j∈T) (z : IsLocalRing.ResidueField O)
    (hz : some z∉strictDiskBlocked O x τ E)
    (hm : 0<pOrder (some z) (g-RatFunc.C (IsLocalRing.residue O j))) :
    ∃ a∈S.image (IsLocalRing.residue O),0<pOrder (some z) (f-RatFunc.C a) := by
  classical
  let A := insert x ((F.marks (strictDiskLabelSet O S) ∪ G.marks (strictDiskLabelSet O T)) ∪ G.poles)
  have hxA : x∈A := Finset.mem_insert_self _ _
  have hFP (i : O) (hi : i∈S) (a : K) (ha : a∈(F.fiberPoly (i:K)).roots) : a∈A :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(i:K),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Multiset.mem_toFinset.mpr ha⟩)))
  have hGP (i : O) (hi : i∈T) (a : K) (ha : a∈(G.fiberPoly (i:K)).roots) : a∈A :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(i:K),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Multiset.mem_toFinset.mpr ha⟩)))
  have hGQ (a : K) (ha : a∈G.map.denom.roots) : a∈A := Finset.mem_insert_of_mem (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
  have hFQ (a : K) (ha : a∈F.map.denom.roots) : a∈A := by
    apply Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    rw [←hpoles]
    exact Multiset.mem_toFinset.mpr ha
  let s := O.valuation τ
  have hs : s≠0 := O.valuation.ne_zero_iff.mpr hτ
  obtain ⟨r,hrs,hgap⟩:=strictDisk_local_prev_radius (K:=K) O A s hs
  let C := strictDiskCluster O A x s
  have hC : C∈strictDiskLevel O A s := Finset.mem_image.mpr ⟨x,hxA,rfl⟩
  have hx : x∈C := (strictDisk_mem_cluster O A x x s).mpr ⟨hxA,by simp [strictDiskDist]⟩
  obtain ⟨B,hB,hzB⟩:=strictDisk_mark_child_lift O A C G j (hGP j hj) x τ cG hτ hcG r hrs hC hx
    UG VG hUG hVG g hg hdg hVGr z hm
  have hdis := strictDisk_child_notBlocked O A C B E x τ hτ r hrs hC hx hB (by rwa [hzB])
  have hnG : strictDiskAnchorCount G.map.denom.roots B=0 := by
    unfold strictDiskAnchorCount
    apply Multiset.card_eq_zero.mpr
    rw [Multiset.filter_eq_nil]
    intro a ha haB
    exact Finset.disjoint_left.mp hdis haB (hE (Multiset.mem_toFinset.mpr ha))
  have hnF : strictDiskAnchorCount F.map.denom.roots B=0 := by
    unfold strictDiskAnchorCount
    apply Multiset.card_eq_zero.mpr
    rw [Multiset.filter_eq_nil]
    intro a ha haB
    exact Finset.disjoint_left.mp hdis haB (hE (hpoles ▸ Multiset.mem_toFinset.mpr ha))
  have hUV : (UG-Polynomial.C j*VG).map O.subtype=
    Polynomial.C cG*((G.fiberPoly (j:K)).comp (Polynomial.C τ*X+Polynomial.C x)) := by
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,hUG,hVG,InfinityPoleMap.fiberPoly,
      sub_comp,mul_comp,C_comp,ValuationSubring.subtype_apply]
    ring
  have h1 := strictDisk_child_count_residue O A C B _ (hGP j hj) x τ cG hτ hcG r hrs hC hx hB hgap _ hUV
  have h2 := strictDisk_child_count_residue O A C B _ hGQ x τ cG hτ hcG r hrs hC hx hB hgap VG hVG
  have horder := strictDisk_actual_label_order O UG VG j g hg hdg hVGr z
  rw [←hzB,h1,h2,hnG,Int.natCast_zero,sub_zero] at horder
  rw [←hzB,horder] at hm
  have hpos : 0<strictDiskAnchorCount (G.fiberPoly (j:K)).roots B := by exact_mod_cast hm
  obtain ⟨a,ha,hmark⟩:=strictDisk_child_positive_mark O G T j hj B hpos
  have hmarkF := (hshared a (Finset.disjoint_left.mp hdis ha)).mpr hmark
  have he:=strictDisk_shared_child_residual_value O A C B F S hFP x τ cF hτ hcF r hrs hC hx hB hgap
    UF VF hUF hVF f hf hdf hVFr hFQ hnF a ha hmarkF
  rwa [hzB] at he

/-- Coordinate-free actual prime-field value condition, exactly as
consumed by strictDisk_projective_separable_exclusion. -/
theorem strictDisk_local_primefield_values (O : ValuationSubring K) (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField O) p]
    (F G : InfinityPoleMap K) (k l : ℕ) (E : Finset K)
    (hE : G.poles⊆E) (hpoles : F.poles=G.poles) (hEcard : E.card≤1)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k)) ↔
      a∈G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l)))
    (x τ cF cG : K) (hτ : τ≠0) (hcF : cF≠0) (hcG : cG≠0)
    (UF VF UG VG : O[X])
    (hUF : UF.map O.subtype=Polynomial.C cF*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hVF : VF.map O.subtype=Polynomial.C cF*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUG : UG.map O.subtype=Polynomial.C cG*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hVG : VG.map O.subtype=Polynomial.C cG*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (f g : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (UF.map (IsLocalRing.residue O)) / algebraMap _ _ (VF.map (IsLocalRing.residue O)))
    (hg : g=algebraMap _ _ (UG.map (IsLocalRing.residue O)) / algebraMap _ _ (VG.map (IsLocalRing.residue O)))
    (hdf : 0<max f.num.natDegree f.denom.natDegree) (hdg : 0<max g.num.natDegree g.denom.natDegree)
    (hVFr : VF.map (IsLocalRing.residue O)≠0) (hUGr : UG.map (IsLocalRing.residue O)≠0)
    (hVGr : VG.map (IsLocalRing.residue O)≠0) :
    let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
    ∃ B : Point (IsLocalRing.ResidueField O),∀ P∈pMarks g (strictDiskResidualLabels O l),P≠B→
      ∃ c : IsLocalRing.ResidueField O,c^p=c ∧ 0<pOrder P (f-RatFunc.C c) := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  dsimp only
  have hp := strictDisk_reduced_poles_blocked O G x τ cG hτ hcG UG VG hUG hVG hUGr hVGr g hg
  have hp' := hp.trans (strictDisk_blocked_mono O x τ hE)
  have hcard := strictDisk_blocked_card O x τ E
  obtain ⟨B,hB⟩:=strictDisk_blocked_mark_exception g (strictDisk_nonconstant_of_pos_degree g hdg)
    (strictDiskResidualLabels O l) (strictDiskBlocked O x τ E) (by omega) hp'
  refine ⟨B,?_⟩
  intro P hP hnot
  have hblock := hB P hP hnot
  cases P with
  | none => exact False.elim (hblock (Finset.mem_insert_self _ _))
  | some z =>
    obtain ⟨j,hj,horder⟩:=(mem_pMarks g (strictDisk_nonconstant_of_pos_degree g hdg) _ _).mp hP
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨a,ha,hav⟩:=strictDisk_unblocked_shared_value O F G _ _ E hE hpoles hshared x τ cF cG hτ hcF hcG
      UF VF UG VG hUF hVF hUG hVG f g hf hg hdf hdg hVFr hVGr i hi z hblock horder
    exact ⟨a,strictDisk_residualLabel_fixed O p k a ha,hav⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_blocked_mark_exception
#print axioms Conjectures.Erdos.P931.strictDisk_unblocked_shared_value
#print axioms Conjectures.Erdos.P931.strictDisk_local_primefield_values
