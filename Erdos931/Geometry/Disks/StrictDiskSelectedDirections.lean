module
public import Erdos931.Geometry.Disks.StrictDiskSelectedBudget
public import Erdos931.Geometry.Disks.StrictDiskBoundaryRejection

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- Arbitrary projective map of zero Wronskian: actual finite
label multiplicities are divisible by p in its given chart. -/
theorem strictDisk_inseparable_mark_mass {L : Type*} [Field L] (p : ℕ)
    [Fact p.Prime] [CharP L p] (g : RatFunc L) (hg : g≠0)
    (hw : wronskian g.num g.denom=0) (a z : L) :
    p∣rootMultiplicity z (g.num-C a*g.denom) := by
  obtain ⟨hn,hq⟩:=strictDisk_coprime_derivative_zero g.num g.denom
    (RatFunc.num_ne_zero hg) g.denom_ne_zero (RatFunc.isCoprime_num_denom g) hw
  have hz : (g.num-C a*g.denom).derivative=0 := by simp [derivative_sub,derivative_mul,hn,hq]
  rw [←expand_contract p hz (Fact.out : p.Prime).ne_zero,rootMultiplicity_expand]
  exact dvd_mul_right p _

/-- The genuine selected F-boundary yields at least (p−1)n
eligible, pairwise distinct literal children. Each carries at least
p late ramification multiplicities; per-label early charge is at
most the actual reduced early degree n. The maps are their
actual unit reductions, with g inseparable and f separable. -/
theorem strictDisk_selected_directions_actual (O : ValuationSubring K) (p : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p] (hp : 3≤p)
    (A C : Finset K) (F G : InfinityPoleMap K) (S T : Finset O) (E : Finset K)
    (hEpF : F.poles⊆E) (hEpG : G.poles⊆E) (hEcard : E.card+1≤2)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O S) ↔ a∈G.marks (strictDiskLabelSet O T))
    (hFP : ∀ i∈S,∀ a∈(F.fiberPoly (i:K)).roots,a∈A)
    (hFQ : ∀ a∈F.map.denom.roots,a∈A)
    (hGP : ∀ j∈T,∀ a∈(G.fiberPoly (j:K)).roots,a∈A)
    (hGQ : ∀ a∈G.map.denom.roots,a∈A)
    (hS : (S.image (IsLocalRing.residue O)).card=p)
    (x τ c d : K) (hτ : τ≠0) (hc : c≠0) (hcd : d≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (U V U' V' : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (hU' : U'.map O.subtype=Polynomial.C d*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV' : V'.map O.subtype=Polynomial.C d*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV'r : V'.map (IsLocalRing.residue O)≠0)
    (f g : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hg : g=algebraMap _ _ (U'.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V'.map (IsLocalRing.residue O)))
    (n : ℕ) (hn : n=max f.num.natDegree f.denom.natDegree)
    (hnpos : 0<n) (hgpos : 0<max g.num.natDegree g.denom.natDegree)
    (hwf : wronskian f.num f.denom≠0) (hwg : wronskian g.num g.denom=0) :
    ∃ J : Finset (Finset K),J⊆strictDiskLevelChildren O A C r ∧ (p-1)*n≤J.card ∧
      (∀ B∈J,strictDiskAnchorCount F.map.denom.roots B=0) ∧
      (∀ B∈J,p≤∑ a∈B∩G.marks (strictDiskLabelSet O T),(rootMultiplicity a G.W+1)) ∧
      (∀ a∈strictDiskLabelSet O S,
        ((J.biUnion (fun B=>B∩G.marks (strictDiskLabelSet O T)))∩F.fiberSet a).card≤n) := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  have hfpos : 0<max f.num.natDegree f.denom.natDegree := hn ▸ hnpos
  have hfn := strictDisk_nonconstant_of_pos_degree f hfpos
  have hgn := strictDisk_nonconstant_of_pos_degree g hgpos
  let E' := strictDiskBlocked O x τ E
  let R := S.image (IsLocalRing.residue O)
  have hb' : E'.card≤2 := (strictDisk_blocked_card O x τ E).trans hEcard
  have hEf : pPoles f⊆E' :=
    (strictDisk_reduced_poles_blocked O F x τ c hτ hc U V hU hV hUr hVr f hf).trans
      (strictDisk_blocked_mono O x τ hEpF)
  have hn' : (n:ℤ)=pDegree f := by rw [hn];simp [pDegree]
  have hR : 2≤R.card := by change 2≤(S.image (IsLocalRing.residue O)).card;rw [hS];omega
  obtain ⟨I,_,_,hI,_,hcard,_⟩ := strictDisk_projective_directions_separable p f hfn hwf n hn' R E' 2 hb' hEf hR
  let σ := strictDiskChildResidue O x τ
  let J := (strictDiskLevelChildren O A C r).filter (fun B=>some (σ B)∈I)
  have hJ : J⊆strictDiskLevelChildren O A C r := Finset.filter_subset _ _
  have hIeq : I=J.image (fun B=>some (σ B)) := by
    ext P
    constructor
    · intro hP
      obtain ⟨hnE,a,ha,hm⟩ := hI P hP
      obtain ⟨i,hi,hres⟩:=Finset.mem_image.mp ha
      cases P with
      | none => exact False.elim (hnE (Finset.mem_insert_self _ _))
      | some z =>
        rw [←hres] at hm
        obtain ⟨B,hB,hz⟩ := strictDisk_mark_child_lift O A C F i (hFP i hi) x τ c hτ hc r hrs hC hx
          U V hU hV f hf hfpos hVr z hm
        exact Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,by change some (strictDiskChildResidue O x τ B)∈I; rwa [hz]⟩,
          congrArg some hz⟩
    · intro h
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hB).2
  have hJcard : (p-1)*n≤J.card := by
    have hcI : I.card≤J.card := by rw [hIeq];exact Finset.card_image_le
    change (R.card-1)*n+2≤I.card+2 at hcard
    change R.card=p at hS
    rw [hS] at hcard
    omega
  have hdis (B : Finset K) (hB : B∈J) : Disjoint B E :=
    strictDisk_child_notBlocked O A C B E x τ hτ r hrs hC hx (hJ hB)
      (hI _ (Finset.mem_filter.mp hB).2).1
  have hnF (B : Finset K) (hB : B∈J) : strictDiskAnchorCount F.map.denom.roots B=0 := by
    unfold strictDiskAnchorCount
    apply Multiset.card_eq_zero.mpr
    rw [Multiset.filter_eq_nil]
    intro a ha haB
    exact Finset.disjoint_left.mp (hdis B hB) haB (hEpF (Multiset.mem_toFinset.mpr ha))
  have hnG (B : Finset K) (hB : B∈J) : strictDiskAnchorCount G.map.denom.roots B=0 := by
    unfold strictDiskAnchorCount
    apply Multiset.card_eq_zero.mpr
    rw [Multiset.filter_eq_nil]
    intro a ha haB
    exact Finset.disjoint_left.mp (hdis B hB) haB (hEpG (Multiset.mem_toFinset.mpr ha))
  refine ⟨J,hJ,hJcard,hnF,?_,?_⟩
  · intro B hB
    have hB' := hJ hB
    let z := strictDiskChildResidue O x τ B
    obtain ⟨_,a,ha,hm⟩ := hI _ (Finset.mem_filter.mp hB).2
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp ha
    rw [←he] at hm
    have hUV : (U-Polynomial.C i*V).map O.subtype=
      Polynomial.C c*((F.fiberPoly (i:K)).comp (Polynomial.C τ*X+Polynomial.C x)) := by
      simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,hU,hV,InfinityPoleMap.fiberPoly,
        sub_comp,mul_comp,C_comp,ValuationSubring.subtype_apply]
      ring
    have h1 := strictDisk_child_count_residue O A C B _ (hFP i hi) x τ c hτ hc r hrs hC hx hB' hgap _ hUV
    have h2 := strictDisk_child_count_residue O A C B _ hFQ x τ c hτ hc r hrs hC hx hB' hgap V hV
    have ho := strictDisk_actual_label_order O U V i f hf hfpos hVr z
    change 0<pOrder (some z) (f-RatFunc.C (IsLocalRing.residue O i)) at hm
    rw [ho] at hm
    change 0<((strictDiskDirectionCount O (strictDiskChildResidue O x τ B) ((U-Polynomial.C i*V).map O.subtype).roots):ℤ)-
      strictDiskDirectionCount O (strictDiskChildResidue O x τ B) (V.map O.subtype).roots at hm
    rw [h1,h2,hnF B hB] at hm
    obtain ⟨b,hb,hbm⟩ := strictDisk_child_positive_mark O F S i hi B (by omega)
    have hGm := (hshared b (Finset.disjoint_left.mp (hdis B hB) hb)).mp hbm
    obtain ⟨j,hj,hpos⟩:=strictDisk_child_mark_positive O G T B b hb hGm
    have hG := strictDisk_child_mark_mass O A C B G j (hGP j hj) hGQ x τ d hτ hcd r hrs hC hx hB' hgap
      U' V' hU' hV' g hg hgpos hV'r (hnG B hB)
    rw [hG] at hpos
    have hmult := strictDisk_inseparable_mark_mass p g (by simpa only [map_zero] using hgn 0) hwg
      (IsLocalRing.residue O j) z
    have hple := Nat.le_of_dvd hpos hmult
    rw [←hG] at hple
    exact hple.trans (strictDisk_child_late_charge G _ (j:K) (Finset.mem_image.mpr ⟨j,hj,rfl⟩) B)
  · intro a ha
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
    have hcap := strictDisk_selected_early_cap O A C J F i (hFP i hi) hFQ x τ c hτ hc r hrs hC hx hJ hgap
      U V hU hV f hf hfpos hVr hnF
    rw [←hn] at hcap
    exact (Finset.card_le_card (fun a ha=>by
      obtain ⟨ha1,ha2⟩:=Finset.mem_inter.mp ha
      obtain ⟨B,hB,haB⟩:=Finset.mem_biUnion.mp ha1
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨B,hB,(Finset.mem_inter.mp haB).1⟩,ha2⟩)).trans hcap

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_inseparable_mark_mass
#print axioms Conjectures.Erdos.P931.strictDisk_selected_directions_actual
