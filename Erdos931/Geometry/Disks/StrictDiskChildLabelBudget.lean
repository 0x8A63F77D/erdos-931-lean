module
public import Erdos931.Geometry.Disks.StrictDiskChildMarks
public import Erdos931.Geometry.Disks.StrictDiskGaussReduction

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

def strictDiskLabelSet (O : ValuationSubring K) (S : Finset O) : Finset K :=
  S.image Subtype.val

omit [IsAlgClosed K] in
theorem strictDisk_label_card (O : ValuationSubring K) (S : Finset O) :
    (strictDiskLabelSet O S).card=S.card := by
  exact Finset.card_image_of_injective _ Subtype.val_injective

omit [IsAlgClosed K] in
/-- Distinct original labels have disjoint fibers, so the number
of original marks in any child cannot exceed its total root mass. -/
theorem strictDisk_child_mark_card_le_mass (O : ValuationSubring K) (F : InfinityPoleMap K)
    (S : Finset O) (B : Finset K) :
    (B∩F.marks (strictDiskLabelSet O S)).card ≤
      ∑ i∈S,strictDiskAnchorCount (F.fiberPoly (i:K)).roots B := by
  classical
  have he : B∩F.marks (strictDiskLabelSet O S)=S.biUnion fun i=>B∩F.fiberSet (i:K) := by
    ext a
    simp [InfinityPoleMap.marks,strictDiskLabelSet]
    tauto
  rw [he]
  calc
    _ ≤ ∑ i∈S,(B∩F.fiberSet (i:K)).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have he' : B∩F.fiberSet (i:K)=((F.fiberPoly (i:K)).roots.filter (fun a=>a∈B)).toFinset := by
        ext a
        simp [InfinityPoleMap.fiberSet,and_comm]
      rw [he']
      exact Multiset.toFinset_card_le _

omit [IsAlgClosed K] in
/-- If every label contributes a root to the child, the distinct
label points give a lower bound on the original mark cardinality. -/
theorem strictDisk_child_mark_card_ge_labels (O : ValuationSubring K) (F : InfinityPoleMap K)
    (S : Finset O) (B : Finset K)
    (hroots : ∀ i∈S,0<strictDiskAnchorCount (F.fiberPoly (i:K)).roots B) :
    S.card≤(B∩F.marks (strictDiskLabelSet O S)).card := by
  classical
  have h (i : O) (hi : i∈S) : ∃ a∈B,a∈F.fiberSet (i:K) := by
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (hroots i hi)
    exact ⟨a,(Multiset.mem_filter.mp ha).2,Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp ha).1⟩
  let a : O→K := fun i=>if hi:i∈S then (h i hi).choose else 0
  have ha (i : O) (hi:i∈S) : a i∈B ∧ a i∈F.fiberSet (i:K) := by
    dsimp [a]
    rw [dite_eq_left hi]
    exact (h i hi).choose_spec
  have hinj : Set.InjOn a S := by
    intro i hi j hj he
    by_contra! hne
    have hne' : (i:K)≠j := fun h=>hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (F.fiberSet_disjoint hne')
      (ha i hi).2 (he.symm ▸ (ha j hj).2)
  have hsub : S.image a⊆B∩F.marks (strictDiskLabelSet O S) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hb
    exact Finset.mem_inter.mpr ⟨(ha i hi).1,Finset.mem_biUnion.mpr
      ⟨(i:K),Finset.mem_image.mpr ⟨i,hi,rfl⟩,(ha i hi).2⟩⟩
  exact (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)

/-- One mark in a high-norm child forces every original label
to occur in the same direction. This uses actual Gauss normalization. -/
theorem strictDisk_child_high_all_labels (O : ValuationSubring K) (A C B : Finset K)
    (F : InfinityPoleMap K) (S : Finset O) (i : O) (hi : i∈S)
    (hP : ∀ j∈S,∀ a∈(F.fiberPoly (j:K)).roots,a∈A)
    (x τ : K) (hτ : τ≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (hhigh : strictDiskGaussPoly O x (O.valuation τ) F.map.denom <
       strictDiskGaussPoly O x (O.valuation τ) F.map.num)
    (hroot : 0<strictDiskAnchorCount (F.fiberPoly (i:K)).roots B) :
    ∀ j∈S,0<strictDiskAnchorCount (F.fiberPoly (j:K)).roots B := by
  obtain ⟨c,hc,U,V,hU,hV,hUr,hVr⟩:=strictDisk_high_norm_actual O F x τ hτ hhigh
  let z := strictDiskChildResidue O x τ B
  have he (j : O) (hj : j∈S) :
      strictDiskDirectionCount O z ((U-Polynomial.C j*V).map O.subtype).roots=
      strictDiskAnchorCount (F.fiberPoly (j:K)).roots B := by
    apply strictDisk_child_count_residue O A C B _ (hP j hj) x τ c hτ hc r hrs hC hx hB hgap
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,hU,hV,InfinityPoleMap.fiberPoly,
      sub_comp,mul_comp,C_comp,ValuationSubring.subtype_apply]
    ring
  rw [←he i hi] at hroot
  intro j hj
  rw [←he j hj]
  exact strictDisk_high_norm_all_labels O U V hUr hVr i z hroot j

omit [IsAlgClosed K] in
/-- Any actual finite residue root lies in exactly one residual label fiber. -/
theorem strictDisk_residual_other_fiber_zero (f : RatFunc K)
    (hd : 0<max f.num.natDegree f.denom.natDegree) (a b z : K)
    (hab : a≠b) (ha : 0<rootMultiplicity z (f.num-C a*f.denom)) :
    rootMultiplicity z (f.num-C b*f.denom)=0 := by
  have hF : ∀ c : K, f.num-C c*f.denom≠0 := strictDisk_nonconstant_fiber f hd
  have hz := (rootMultiplicity_pos (hF a)).mp ha
  have hn : f.denom.eval z≠0 := by
    intro he
    have hz' := hz
    simp only [IsRoot.def,eval_sub,eval_mul,eval_C,he,mul_zero,sub_zero] at hz'
    obtain ⟨u,v,huv⟩:=RatFunc.isCoprime_num_denom f
    have h := congrArg (eval z) huv
    simp [eval_add,eval_mul,hz',he] at h
  by_contra! h
  have hz' := (rootMultiplicity_pos (hF b)).mp (Nat.pos_of_ne_zero h)
  simp only [IsRoot.def,eval_sub,eval_mul,eval_C,sub_eq_zero] at hz hz'
  exact hab (mul_right_cancel₀ hn (hz.symm.trans hz'))

/-- The entire actual mark mass in one pole-free original child is
concentrated in one residual target class. -/
theorem strictDisk_child_class_cap (O : ValuationSubring K) (A C B : Finset K)
    (F : InfinityPoleMap K) (S : Finset O)
    (hP : ∀ i∈S,∀ a∈(F.fiberPoly (i:K)).roots,a∈A)
    (hQ : ∀ a∈F.map.denom.roots,a∈A)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max f.num.natDegree f.denom.natDegree)
    (hVr : V.map (IsLocalRing.residue O)≠0)
    (hn : strictDiskAnchorCount F.map.denom.roots B=0)
    (a : IsLocalRing.ResidueField O)
    (hm : 0<rootMultiplicity (strictDiskChildResidue O x τ B) (f.num-Polynomial.C a*f.denom)) :
    (B∩F.marks (strictDiskLabelSet O S)).card ≤
      (S.filter fun i=>IsLocalRing.residue O i=a).card *
        rootMultiplicity (strictDiskChildResidue O x τ B) (f.num-Polynomial.C a*f.denom) := by
  classical
  let z := strictDiskChildResidue O x τ B
  let m := rootMultiplicity z (f.num-Polynomial.C a*f.denom)
  have he (i : O) (hi : i∈S) : strictDiskAnchorCount (F.fiberPoly (i:K)).roots B=
      (if IsLocalRing.residue O i=a then m else 0) := by
    rw [strictDisk_child_mark_mass O A C B F i (hP i hi) hQ x τ c hτ hc r hrs hC hx hB hgap
      U V hU hV f hf hd hVr hn]
    by_cases ha : IsLocalRing.residue O i=a
    · simp [ha,m,z]
    · rw [ite_eq_right ha]
      exact strictDisk_residual_other_fiber_zero f hd a _ z (Ne.symm ha) hm
  calc
    _ ≤ ∑ i∈S,strictDiskAnchorCount (F.fiberPoly (i:K)).roots B :=
      strictDisk_child_mark_card_le_mass O F S B
    _ = ∑ i∈S,(if IsLocalRing.residue O i=a then m else 0) := Finset.sum_congr rfl he
    _ = _ := by rw [←Finset.sum_filter]; simp [m,z]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_child_mark_card_le_mass
#print axioms Conjectures.Erdos.P931.strictDisk_child_mark_card_ge_labels
#print axioms Conjectures.Erdos.P931.strictDisk_child_high_all_labels
#print axioms Conjectures.Erdos.P931.strictDisk_residual_other_fiber_zero
#print axioms Conjectures.Erdos.P931.strictDisk_child_class_cap
