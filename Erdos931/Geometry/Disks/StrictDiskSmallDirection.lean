module
public import Erdos931.Geometry.Disks.StrictDiskLocalHighBound
public import Erdos931.Geometry.Disks.StrictDiskProjectiveDirections
public import Erdos931.Geometry.Disks.StrictDiskProjectivePrimeDegree

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

omit [IsAlgClosed K] in
/-- Normalized affine reduction cannot increase the rational map degree. -/
theorem strictDisk_reduced_degree_le (O : ValuationSubring K)
    (F : InfinityPoleMap K) (x τ c : K) (_hτ : τ≠0) (hc : c≠0)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O))) :
    max f.num.natDegree f.denom.natDegree≤F.M := by
  have hL : (Polynomial.C τ*X+Polynomial.C x).natDegree≤1 := by
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_C_mul_le _ _ |>.trans_eq natDegree_X) (by simp))
  have h1 : (U.map (IsLocalRing.residue O)).natDegree≤F.M := by
    calc
      _ ≤ U.natDegree := natDegree_map_le
      _ = (U.map O.subtype).natDegree := (natDegree_map_eq_of_injective (f:=O.subtype) Subtype.val_injective U).symm
      _ = _ := congrArg natDegree hU
      _ ≤ F.map.num.natDegree := by
        rw [natDegree_C_mul hc]
        exact natDegree_comp_le.trans (by have hh := Nat.mul_le_mul_left F.map.num.natDegree hL; simpa using hh)
  have h2 : (V.map (IsLocalRing.residue O)).natDegree≤F.Q := by
    calc
      _ ≤ V.natDegree := natDegree_map_le
      _ = (V.map O.subtype).natDegree := (natDegree_map_eq_of_injective (f:=O.subtype) Subtype.val_injective V).symm
      _ = _ := congrArg natDegree hV
      _ ≤ F.map.denom.natDegree := by
        rw [natDegree_C_mul hc]
        exact natDegree_comp_le.trans (by have hh := Nat.mul_le_mul_left F.map.denom.natDegree hL; simpa using hh)
  have hn : f.num∣U.map (IsLocalRing.residue O) := by rw [hf];exact RatFunc.num_div_dvd _ hVr
  have hde : f.denom∣V.map (IsLocalRing.residue O) := by rw [hf];exact RatFunc.denom_div_dvd _ _
  exact max_le ((natDegree_le_of_dvd hn hUr).trans h1)
    ((natDegree_le_of_dvd hde hVr).trans (h2.trans F.degree_lt.le))

/-- From the three small residue classes select a literal
finite projective direction with sufficiently small original
label-class mass. Both separability branches are genuine
characteristic-p wrappers. -/
theorem strictDisk_choose_small_direction (O : ValuationSubring K) (p : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (g : RatFunc (IsLocalRing.ResidueField O)) (hd : 0<max g.num.natDegree g.denom.natDegree)
    (T : Finset O) (R : Finset (IsLocalRing.ResidueField O))
    (E : Finset (Point (IsLocalRing.ResidueField O))) (hEcard : E.card≤2) (hEnone : none∈E)
    (hEp : let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
      pPoles g⊆E)
    (hR : R.card=3) (hRsub : R⊆T.image (IsLocalRing.residue O))
    (m : ℕ) (hm : ∀ a∈R,((T.filter fun i=>IsLocalRing.residue O i=a).card)≤m)
    (L : ℕ)
    (hbound : (wronskian g.num g.denom≠0 ∧ m<L) ∨
      (max g.num.natDegree g.denom.natDegree<p*p ∧ p*m<L)) :
    ∃ j∈T,∃ z : IsLocalRing.ResidueField O,some z∉E ∧
      0<pOrder (some z) (g-RatFunc.C (IsLocalRing.residue O j)) ∧
      (T.filter fun i=>IsLocalRing.residue O i=IsLocalRing.residue O j).card *
      (pOrder (some z) (g-RatFunc.C (IsLocalRing.residue O j))).toNat<L := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  let n := max g.num.natDegree g.denom.natDegree
  have hn : (n:ℤ)=pDegree g := by simp [n,pDegree]
  have hg := strictDisk_nonconstant_of_pos_degree g hd
  have hs : 2≤R.card := by omega
  have hb : ∃ u : ℕ,0<u ∧ u*m<L ∧ ∃ A B : Finset (Point (IsLocalRing.ResidueField O)),
      B⊆A ∧ (∀ P∈A,P∉E ∧ ∃ a∈R,0<pOrder P (g-RatFunc.C a)) ∧
      (∀ P∈B,∃ a∈R,pOrder P (g-RatFunc.C a)=(u:ℤ)) ∧ B.Nonempty := by
    by_cases hW : wronskian g.num g.denom≠0
    · obtain ⟨A,B,hBA,hA,hB,_,hc⟩ := strictDisk_projective_directions_separable p g hg hW n hn R E 2 hEcard hEp hs
      have hnon : B.Nonempty := Finset.card_pos.mp (by rw [hR] at hc; dsimp [n] at hc; omega)
      refine ⟨1,by decide,?_,A,B,hBA,hA,hB,hnon⟩
      rcases hbound with h|h
      · simpa using h.2
      · have hh := Nat.mul_le_mul_right m (show 1≤p from (Fact.out : p.Prime).pos)
        omega
    · have hp : p∣n := by
        by_contra hnot
        have hh : ¬(p:ℤ)∣pDegree g := by
          rw [←hn]
          exact_mod_cast hnot
        exact hW (strictDisk_primeDegree_separable p g (by simpa only [map_zero] using hg 0) hh)
      have hp' : 0<p := (Fact.out : p.Prime).pos
      have hnpos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hd hp) hp'
      rcases hbound with h|h
      · exact False.elim (hW h.1)
      · obtain ⟨A,B,hBA,hA,hB,_,hc⟩ :=
          strictDisk_projective_directions_inseparable p g hg (not_not.mp hW) n hn h.1 R E 2 hEcard hEp hs
        have hnon : B.Nonempty := Finset.card_pos.mp (by rw [hR] at hc; omega)
        exact ⟨p,hp',h.2,A,B,hBA,hA,hB,hnon⟩
  obtain ⟨u,hu,huc,A,B,hBA,hA,hB,hnon⟩ := hb
  obtain ⟨P,hP⟩:=hnon
  have hpE := (hA P (hBA hP)).1
  obtain ⟨a,ha,hord⟩ := hB P hP
  obtain ⟨j,hj,hja⟩:=Finset.mem_image.mp (hRsub ha)
  cases P with
  | none => exact False.elim (hpE hEnone)
  | some z =>
    refine ⟨j,hj,z,hpE,?_,?_⟩
    · rw [hja,hord]
      exact_mod_cast hu
    · rw [hja,hord,Int.toNat_natCast,mul_comm]
      exact (Nat.mul_le_mul_left u (hm a ha)).trans_lt huc

/-- Both needed high-norm rejections follow from the same actual
local argument: for G use degree below p² and p*cq<k; for F use
prime-to-p reduction degree and cp<l (separable). -/
theorem strictDisk_reject_small_classes (O : ValuationSubring K) (p : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (F G : InfinityPoleMap K) (S T : Finset O) (E : Finset K)
    (hE : G.poles⊆E) (hEcard : E.card+1≤2)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O S) ↔ a∈G.marks (strictDiskLabelSet O T))
    (R : Finset (IsLocalRing.ResidueField O)) (hR : R.card=3)
    (hRsub : R⊆T.image (IsLocalRing.residue O))
    (m : ℕ) (hm : ∀ a∈R,((T.filter fun i=>IsLocalRing.residue O i=a).card)≤m)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (g : RatFunc (IsLocalRing.ResidueField O))
    (hg : g=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max g.num.natDegree g.denom.natDegree)
    (hbound : (wronskian g.num g.denom≠0 ∧ m<S.card) ∨
      (max g.num.natDegree g.denom.natDegree<p*p ∧ p*m<S.card)) :
    strictDiskGaussRat O x (O.valuation τ) F.map.num F.map.denom≤1 := by
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  let E' := strictDiskBlocked O x τ E
  have hcard : E'.card≤2 := (strictDisk_blocked_card O x τ E).trans hEcard
  have hn : none∈E' := Finset.mem_insert_self _ _
  have hEp : pPoles g⊆E' := (strictDisk_reduced_poles_blocked O G x τ c hτ hc U V hU hV hUr hVr g hg).trans
    (strictDisk_blocked_mono O x τ hE)
  obtain ⟨j,hj,z,hz,hm',hcap⟩ := strictDisk_choose_small_direction O p g hd T R E' hcard hn hEp hR hRsub m hm S.card hbound
  exact strictDisk_local_reject_from_direction O F G S T E hE hshared x τ c hτ hc U V hU hV g hg hd hVr j hj z hz hm' hcap

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_degree_le
#print axioms Conjectures.Erdos.P931.strictDisk_choose_small_direction
#print axioms Conjectures.Erdos.P931.strictDisk_reject_small_classes
