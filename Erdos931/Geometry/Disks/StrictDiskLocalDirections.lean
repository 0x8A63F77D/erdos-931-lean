module
public import Erdos931.Geometry.Disks.StrictDiskCenteredClasses
public import Erdos931.Geometry.Disks.StrictDiskProjectiveChart

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- The finite set of actual exterior and finite blocked directions.
The original exterior always contains the true infinity pole. -/
def strictDiskBlocked (O : ValuationSubring K) (x τ : K) (E : Finset K) :
    Finset (Point (IsLocalRing.ResidueField O)) :=
  insert none ((E.filter fun a=>strictDiskDist O x a≤O.valuation τ).image
    (fun a=>some (IsLocalRing.residue O (strictDiskAffineCoord O x τ a))))

omit [IsAlgClosed K] in
theorem strictDisk_blocked_card (O : ValuationSubring K) (x τ : K) (E : Finset K) :
    (strictDiskBlocked O x τ E).card≤E.card+1 := by
  unfold strictDiskBlocked
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_image_le).trans (Finset.card_filter_le _ _)) 1)

omit [IsAlgClosed K] in
theorem strictDisk_child_notBlocked (O : ValuationSubring K) (A C B E : Finset K)
    (x τ : K) (hτ : τ≠0) (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r)
    (hn : some (strictDiskChildResidue O x τ B)∉strictDiskBlocked O x τ E) :
    Disjoint B E := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro a haB haE
  have haC := (Finset.mem_filter.mp hB).2 haB
  rw [strictDisk_level_eq_cluster O A C _ hC x hx,strictDisk_mem_cluster] at haC
  have hBl := (Finset.mem_filter.mp hB).1
  have hbr := strictDisk_repr_mem B (strictDisk_level_nonempty O A B r hBl)
  have hdist : strictDiskDist O (strictDiskRepresentative B) a≤r := by
    rw [strictDisk_level_eq_cluster O A B r hBl _ hbr,strictDisk_mem_cluster] at haB
    exact haB.2
  have he := (strictDisk_affineCoord_residue O x τ _ a hτ
    (strictDisk_child_coord_dist O A C B x τ r hC hx hB) haC.2).mpr (hdist.trans_lt hrs)
  apply hn
  unfold strictDiskBlocked strictDiskChildResidue
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨haE,haC.2⟩,
    congrArg some he.symm⟩)

omit [IsAlgClosed K] in
theorem strictDisk_blocked_mono (O : ValuationSubring K) (x τ : K) {E H : Finset K}
    (h : E⊆H) : strictDiskBlocked O x τ E⊆strictDiskBlocked O x τ H := by
  unfold strictDiskBlocked
  exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.filter_subset_filter _ h))

/-- No hidden residual pole: the reduced pole set is contained in
the actual blocked pole directions, including the exterior.
No pole-adapted residual chart is needed for this inclusion. -/
theorem strictDisk_reduced_poles_blocked (O : ValuationSubring K)
    (G : InfinityPoleMap K) (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (U V : O[X])
    (_hU : U.map O.subtype=Polynomial.C c*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O))) :
    let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
    pPoles f⊆strictDiskBlocked O x τ G.poles := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  dsimp only
  intro P hP
  cases P with
  | none => exact Finset.mem_insert_self _ _
  | some z =>
    have hf0 : f≠0 := by rw [hf];exact div_ne_zero (RatFunc.algebraMap_ne_zero hUr) (RatFunc.algebraMap_ne_zero hVr)
    have hpo := (mem_pPoles f hf0 (some z)).mp hP
    change (rootMultiplicity z f.num:ℤ)-rootMultiplicity z f.denom<0 at hpo
    have hdiv : f.denom∣V.map (IsLocalRing.residue O) := by rw [hf];exact RatFunc.denom_div_dvd _ _
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hVr hdiv z
    rw [strictDisk_actual_polynomial_count O V hVr (IsAlgClosed.splits _) z] at hle
    have hpos : 0<strictDiskDirectionCount O z (V.map O.subtype).roots := by omega
    rw [hV,roots_C_mul _ hc] at hpos
    obtain ⟨a,ha,⟨haO,haz⟩⟩:=strictDisk_direction_positive O z _ hpos
    let b := τ*a+x
    have hb : b∈G.map.denom.roots := by
      rw [←map_roots_comp_C_mul_X_add_C G.map.denom τ x hτ.isUnit]
      exact Multiset.mem_map.mpr ⟨a,ha,rfl⟩
    have hdist : strictDiskDist O x b≤O.valuation τ := by
      unfold strictDiskDist b
      rw [show x-(τ*a+x)= -(τ*a) by ring,O.valuation.map_neg,map_mul]
      calc
        _ ≤ O.valuation τ*1 := by gcongr; exact (O.valuation_le_one_iff a).mpr haO
        _ = _ := mul_one _
    have he : strictDiskAffineCoord O x τ b=⟨a,haO⟩ := by
      apply Subtype.ext
      rw [strictDisk_affineCoord_val O x τ b hτ hdist]
      dsimp [b]
      field_simp; ring
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hb,hdist⟩,by rw [he,haz]⟩)

omit [IsAlgClosed K] in
/-- A finite original anchor set has an immediate radius below
any given positive radius, in the sense that no anchor distance
lies strictly between them. The lower radius can be zero. -/
theorem strictDisk_local_prev_radius (O : ValuationSubring K)
    (A : Finset K) (s : O.ValueGroup) (hs : s≠0) :
    ∃ r : O.ValueGroup,r<s ∧
      ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ s≤strictDiskDist O a b := by
  classical
  let D := (A.product A).image (fun ab=>strictDiskDist O ab.1 ab.2)
  let J := insert 0 (D.filter (fun t=>t<s))
  have hne : J.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let r := J.max' hne
  have hr : r∈J := Finset.max'_mem J hne
  have hr' : r<s := by
    rcases Finset.mem_insert.mp hr with he|he
    · exact he ▸ pos_iff_ne_zero.mpr hs
    · exact (Finset.mem_filter.mp he).2
  refine ⟨r,hr',?_⟩
  intro a ha b hb
  by_cases h : s≤strictDiskDist O a b
  · exact Or.inr h
  · refine Or.inl (Finset.le_max' J _ ?_)
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,lt_of_not_ge h⟩)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_blocked_card
#print axioms Conjectures.Erdos.P931.strictDisk_child_notBlocked
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_poles_blocked
#print axioms Conjectures.Erdos.P931.strictDisk_local_prev_radius
