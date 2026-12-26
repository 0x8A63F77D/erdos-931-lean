module
public import Erdos931.Geometry.Disks.StrictDiskLocalMarkLift
public import Erdos931.Geometry.Disks.StrictDiskChildHighExclusion
public import Erdos931.Geometry.Disks.StrictDiskComparisonAssembly

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- A genuinely small eligible direction of the reduced late map
forces the early original Gauss norm to be bounded at this disk.
The finite local radius grid is constructed from the actual
original marks and poles; no abstract child data is assumed. -/
theorem strictDisk_local_reject_from_direction (O : ValuationSubring K)
    (F G : InfinityPoleMap K) (S T : Finset O) (E : Finset K)
    (hE : G.poles⊆E)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O S) ↔ a∈G.marks (strictDiskLabelSet O T))
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (g : RatFunc (IsLocalRing.ResidueField O))
    (hg : g=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max g.num.natDegree g.denom.natDegree)
    (hVr : V.map (IsLocalRing.residue O)≠0)
    (j : O) (hj : j∈T) (z : IsLocalRing.ResidueField O)
    (hz : some z∉strictDiskBlocked O x τ E)
    (hm : 0<pOrder (some z) (g-RatFunc.C (IsLocalRing.residue O j)))
    (hcap : ((T.filter fun i=>IsLocalRing.residue O i=IsLocalRing.residue O j).card) *
      (pOrder (some z) (g-RatFunc.C (IsLocalRing.residue O j))).toNat < S.card) :
    strictDiskGaussRat O x (O.valuation τ) F.map.num F.map.denom≤1 := by
  classical
  let A := insert x ((F.marks (strictDiskLabelSet O S) ∪ G.marks (strictDiskLabelSet O T)) ∪ G.poles)
  have hxA : x∈A := Finset.mem_insert_self _ _
  have hFP (i : O) (hi : i∈S) (a : K) (ha : a∈(F.fiberPoly (i:K)).roots) : a∈A :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(i:K),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Multiset.mem_toFinset.mpr ha⟩)))
  have hGP (i : O) (hi : i∈T) (a : K) (ha : a∈(G.fiberPoly (i:K)).roots) : a∈A :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(i:K),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Multiset.mem_toFinset.mpr ha⟩)))
  have hGQ (a : K) (ha : a∈G.map.denom.roots) : a∈A :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
  let s := O.valuation τ
  have hs : s≠0 := O.valuation.ne_zero_iff.mpr hτ
  obtain ⟨r,hrs,hgap⟩:=strictDisk_local_prev_radius (K:=K) O A s hs
  let C := strictDiskCluster O A x s
  have hC : C∈strictDiskLevel O A s := Finset.mem_image.mpr ⟨x,hxA,rfl⟩
  have hx : x∈C := (strictDisk_mem_cluster O A x x s).mpr ⟨hxA,by simp [strictDiskDist]⟩
  obtain ⟨B,hB,hzB⟩:=strictDisk_mark_child_lift O A C G j (hGP j hj) x τ c hτ hc r hrs hC hx
    U V hU hV g hg hd hVr z hm
  have hdis := strictDisk_child_notBlocked O A C B E x τ hτ r hrs hC hx hB (by rwa [hzB])
  have hshared' : B∩F.marks (strictDiskLabelSet O S)=B∩G.marks (strictDiskLabelSet O T) := by
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h=>⟨h.1,(hshared a (Finset.disjoint_left.mp hdis h.1)).mp h.2⟩,
      fun h=>⟨h.1,(hshared a (Finset.disjoint_left.mp hdis h.1)).mpr h.2⟩⟩
  have hn : strictDiskAnchorCount G.map.denom.roots B=0 := by
    unfold strictDiskAnchorCount
    apply Multiset.card_eq_zero.mpr
    rw [Multiset.filter_eq_nil]
    intro a ha haB
    exact Finset.disjoint_left.mp hdis haB (hE (Multiset.mem_toFinset.mpr ha))
  have hUV : (U-Polynomial.C j*V).map O.subtype=
    Polynomial.C c*((G.fiberPoly (j:K)).comp (Polynomial.C τ*X+Polynomial.C x)) := by
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,hU,hV,InfinityPoleMap.fiberPoly,
      sub_comp,mul_comp,C_comp,ValuationSubring.subtype_apply]
    ring
  have h1 := strictDisk_child_count_residue O A C B _ (hGP j hj) x τ c hτ hc r hrs hC hx hB hgap _ hUV
  have h2 := strictDisk_child_count_residue O A C B _ hGQ x τ c hτ hc r hrs hC hx hB hgap V hV
  have h3 := strictDisk_child_mark_mass O A C B G j (hGP j hj) hGQ x τ c hτ hc r hrs hC hx hB hgap
    U V hU hV g hg hd hVr hn
  have horder := strictDisk_actual_label_order O U V j g hg hd hVr z
  rw [←hzB,h1,h2,hn,h3,Int.natCast_zero,sub_zero] at horder
  rw [←hzB,horder] at hm
  rw [←hzB,horder,Int.toNat_natCast] at hcap
  have hb := strictDisk_child_reject_high O A C B F G S T hFP hGP hGQ x τ c hτ hc r hrs hC hx hB hgap U V
    hU hV g hg hd hVr hn j hj (by exact_mod_cast hm) hcap hshared'
  unfold strictDiskGaussRat
  rw [div_le_iff₀ (pos_iff_ne_zero.mpr (strictDisk_gaussPoly_ne_zero O x s hs _ F.map.denom_ne_zero)),one_mul]
  exact hb

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_local_reject_from_direction
