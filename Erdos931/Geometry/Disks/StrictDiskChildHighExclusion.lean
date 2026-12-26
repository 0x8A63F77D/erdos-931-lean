module
public import Erdos931.Geometry.Disks.StrictDiskChildLabelBudget

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

omit [IsAlgClosed K] in
/-- Positive actual root mass means the child contains an original mark. -/
theorem strictDisk_child_positive_mark (O : ValuationSubring K) (F : InfinityPoleMap K)
    (S : Finset O) (i : O) (hi : i∈S) (B : Finset K)
    (h : 0<strictDiskAnchorCount (F.fiberPoly (i:K)).roots B) :
    ∃ a∈B,a∈F.marks (strictDiskLabelSet O S) := by
  obtain ⟨a,ha⟩:=Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨a,(Multiset.mem_filter.mp ha).2,Finset.mem_biUnion.mpr
    ⟨(i:K),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp ha).1⟩⟩

omit [IsAlgClosed K] in
/-- A genuine original mark in a child supplies one positive label mass. -/
theorem strictDisk_child_mark_positive (O : ValuationSubring K) (F : InfinityPoleMap K)
    (S : Finset O) (B : Finset K) (a : K) (ha : a∈B)
    (hm : a∈F.marks (strictDiskLabelSet O S)) :
    ∃ i∈S,0<strictDiskAnchorCount (F.fiberPoly (i:K)).roots B := by
  obtain ⟨j,hj,haj⟩:=Finset.mem_biUnion.mp hm
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
  exact ⟨i,hi,Multiset.card_pos_iff_exists_mem.mpr
    ⟨a,Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp haj,ha⟩⟩⟩

/-- Local G-boundary exclusion: in a pole-free child with no
exclusive mark, a reduced G label of small multiplicity and small
class forces F's Gauss norm not to be high. Every transferred
count refers to actual original polynomials and genuine child. -/
theorem strictDisk_child_reject_high (O : ValuationSubring K) (A C B : Finset K)
    (F G : InfinityPoleMap K) (S T : Finset O)
    (hFP : ∀ i∈S,∀ a∈(F.fiberPoly (i:K)).roots,a∈A)
    (hGP : ∀ i∈T,∀ a∈(G.fiberPoly (i:K)).roots,a∈A)
    (hGQ : ∀ a∈G.map.denom.roots,a∈A)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (g : RatFunc (IsLocalRing.ResidueField O))
    (hg : g=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max g.num.natDegree g.denom.natDegree)
    (hVr : V.map (IsLocalRing.residue O)≠0)
    (hn : strictDiskAnchorCount G.map.denom.roots B=0)
    (j : O) (hj : j∈T)
    (hm : 0<rootMultiplicity (strictDiskChildResidue O x τ B)
      (g.num-Polynomial.C (IsLocalRing.residue O j)*g.denom))
    (hcap : ((T.filter fun i=>IsLocalRing.residue O i=IsLocalRing.residue O j).card) *
      rootMultiplicity (strictDiskChildResidue O x τ B)
        (g.num-Polynomial.C (IsLocalRing.residue O j)*g.denom)<S.card)
    (hshared : B∩F.marks (strictDiskLabelSet O S)=B∩G.marks (strictDiskLabelSet O T)) :
    strictDiskGaussPoly O x (O.valuation τ) F.map.num≤
      strictDiskGaussPoly O x (O.valuation τ) F.map.denom := by
  by_contra! hhigh
  have hG := strictDisk_child_mark_mass O A C B G j (hGP j hj) hGQ x τ c hτ hc r hrs hC hx hB hgap
    U V hU hV g hg hd hVr hn
  have hpos : 0<strictDiskAnchorCount (G.fiberPoly (j:K)).roots B := hG ▸ hm
  obtain ⟨a,ha,haG⟩:=strictDisk_child_positive_mark O G T j hj B hpos
  have hmem : a∈B∩F.marks (strictDiskLabelSet O S) :=
    hshared ▸ Finset.mem_inter.mpr ⟨ha,haG⟩
  obtain ⟨i,hi,hposF⟩:=strictDisk_child_mark_positive O F S B a ha (Finset.mem_inter.mp hmem).2
  have hlow := strictDisk_child_mark_card_ge_labels O F S B
    (strictDisk_child_high_all_labels O A C B F S i hi hFP x τ hτ r hrs hC hx hB hgap hhigh hposF)
  have hu := strictDisk_child_class_cap O A C B G T hGP hGQ x τ c hτ hc r hrs hC hx hB hgap
    U V hU hV g hg hd hVr hn _ hm
  rw [hshared] at hlow
  exact (hcap.trans_le hlow).not_ge hu

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_child_positive_mark
#print axioms Conjectures.Erdos.P931.strictDisk_child_mark_positive
#print axioms Conjectures.Erdos.P931.strictDisk_child_reject_high
