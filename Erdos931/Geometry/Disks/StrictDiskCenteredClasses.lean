module
public import Erdos931.Geometry.Disks.StrictDiskChildLabelBudget
public import Erdos931.Geometry.Late.StrictLateFourSmallPrime
public import Erdos931.Geometry.Comparable.ComparableSinglePoleCenter

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
attribute [local instance] Classical.decEq

def strictDiskCenteredLabel (O : ValuationSubring K) (L i : ℕ) : O :=
  (2:O)*(i:O)-((L-1:ℕ):O)

def strictDiskCenteredLabels (O : ValuationSubring K) (L : ℕ) : Finset O :=
  (Finset.range L).image (strictDiskCenteredLabel O L)

theorem strictDisk_centeredLabel_inj (O : ValuationSubring K) (L : ℕ) :
    Function.Injective (strictDiskCenteredLabel O L) := by
  intro a b h
  have hh := congrArg (fun a:O=>(a:K)) h
  change (2:K)*(a:K)-((L-1:ℕ):K)=(2:K)*(b:K)-((L-1:ℕ):K) at hh
  apply Nat.cast_injective (R:=K)
  linear_combination hh/2

theorem strictDisk_centeredLabels_card (O : ValuationSubring K) (L : ℕ) :
    (strictDiskCenteredLabels O L).card=L := by
  rw [strictDiskCenteredLabels,Finset.card_image_of_injective _ (strictDisk_centeredLabel_inj O L),Finset.card_range]

theorem strictDisk_centeredLabel_set (O : ValuationSubring ℂ) (L : ℕ) :
    strictDiskLabelSet O (strictDiskCenteredLabels O L)=comparableCenterGrid L := by
  rw [strictDiskLabelSet,strictDiskCenteredLabels,Finset.image_image,comparableCenterGrid]
  rfl

def strictDiskResidualLabel (O : ValuationSubring K) (L i : ℕ) : IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (strictDiskCenteredLabel O L i)

omit [CharZero K] in
theorem strictDisk_residualLabel_formula (O : ValuationSubring K) (L i : ℕ) :
    strictDiskResidualLabel O L i=
      (2:IsLocalRing.ResidueField O)*(i:IsLocalRing.ResidueField O)-((L-1:ℕ):IsLocalRing.ResidueField O) := by
  simp only [strictDiskResidualLabel,strictDiskCenteredLabel,map_sub,map_mul,map_natCast,map_ofNat]

variable (O : ValuationSubring K) (p : ℕ) [CharP (IsLocalRing.ResidueField O) p]

omit [CharZero K] in
/-- Centering and the factor two permute residue classes when p≥3. -/
theorem strictDisk_residualLabel_eq_iff (hp : 3≤p) (L a b : ℕ) :
    strictDiskResidualLabel O L a=strictDiskResidualLabel O L b ↔ a%p=b%p := by
  have h2 : (2:IsLocalRing.ResidueField O)≠0 := by
    intro h
    have hh : p∣2 := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p 2).mp h
    have hle := Nat.le_of_dvd (by decide : 0<2) hh
    omega
  rw [strictDisk_residualLabel_formula,strictDisk_residualLabel_formula,sub_left_inj]
  constructor
  · intro h
    have he := mul_left_cancel₀ h2 h
    rw [CharP.natCast_eq_natCast_mod (IsLocalRing.ResidueField O) p a,
      CharP.natCast_eq_natCast_mod (IsLocalRing.ResidueField O) p b] at he
    exact CharP.natCast_injOn_Iio (IsLocalRing.ResidueField O) p
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) he
  · intro h
    congr 1
    rw [CharP.natCast_eq_natCast_mod (IsLocalRing.ResidueField O) p a,
      CharP.natCast_eq_natCast_mod (IsLocalRing.ResidueField O) p b,h]

/-- Exact size of an actual centered label class. -/
theorem strictDisk_centered_class_card (hp : 3≤p) (L a : ℕ) (ha : a<p) :
    ((strictDiskCenteredLabels O L).filter fun i=>IsLocalRing.residue O i=
        strictDiskResidualLabel O L a).card=
      ((Finset.range L).filter fun i=>i%p=a).card := by
  classical
  have he : (strictDiskCenteredLabels O L).filter
      (fun i=>IsLocalRing.residue O i=strictDiskResidualLabel O L a)=
      ((Finset.range L).filter fun i=>i%p=a).image (strictDiskCenteredLabel O L) := by
    ext x
    unfold strictDiskCenteredLabels
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      have hh := (Finset.mem_filter.mp hx).2
      change strictDiskResidualLabel O L i=strictDiskResidualLabel O L a at hh
      have hmod := (strictDisk_residualLabel_eq_iff O p hp L i a).mp hh
      rw [Nat.mod_eq_of_lt ha] at hmod
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hmod⟩,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨i,(Finset.mem_filter.mp hi).1,rfl⟩,?_⟩
      change strictDiskResidualLabel O L i=strictDiskResidualLabel O L a
      exact (strictDisk_residualLabel_eq_iff O p hp L i a).mpr
        ((Finset.mem_filter.mp hi).2.trans (Nat.mod_eq_of_lt ha).symm)
  rw [he,Finset.card_image_of_injective _ (strictDisk_centeredLabel_inj O L)]

def strictDiskResidualLabels (O : ValuationSubring K) (L : ℕ) :
    Finset (IsLocalRing.ResidueField O) :=
  (strictDiskCenteredLabels O L).image (IsLocalRing.residue O)

omit [CharZero K] in
theorem strictDisk_residualLabels_eq (hp : 3≤p) (L : ℕ) :
    strictDiskResidualLabels O L=(Finset.range (min L p)).image (strictDiskResidualLabel O L) := by
  classical
  ext z
  simp only [strictDiskResidualLabels,strictDiskCenteredLabels,Finset.image_image]
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨i%p,Finset.mem_range.mpr (lt_min
      ((Nat.mod_le _ _).trans_lt (Finset.mem_range.mp hi)) (Nat.mod_lt _ (by omega))),?_⟩
    exact (strictDisk_residualLabel_eq_iff O p hp L (i%p) i).mpr (by rw [Nat.mod_mod])
  · intro hz
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans_le (min_le_left _ _)),rfl⟩

omit [CharZero K] in
theorem strictDisk_residualLabels_card (hp : 3≤p) (L : ℕ) :
    (strictDiskResidualLabels O L).card=min L p := by
  rw [strictDisk_residualLabels_eq O p hp L,Finset.card_image_of_injOn _,Finset.card_range]
  intro a ha b hb he
  have h := (strictDisk_residualLabel_eq_iff O p hp L a b).mp he
  rw [Nat.mod_eq_of_lt ((Finset.mem_range.mp ha).trans_le (min_le_right _ _)),
    Nat.mod_eq_of_lt ((Finset.mem_range.mp hb).trans_le (min_le_right _ _))] at h
  exact h

/-- Real centered classes with three chosen labels of multiplicity
at most the exact small-class bound from the scalar theorem. -/
theorem strictDisk_three_residual_labels (hp : 3≤p) (L c : ℕ)
    (h : strictThreeSmallClasses L p c) :
    ∃ S : Finset (IsLocalRing.ResidueField O),S.card=3 ∧ S⊆strictDiskResidualLabels O L ∧
      ∀ a∈S,0<((strictDiskCenteredLabels O L).filter (fun i=>IsLocalRing.residue O i=a)).card ∧
        ((strictDiskCenteredLabels O L).filter (fun i=>IsLocalRing.residue O i=a)).card≤c := by
  classical
  obtain ⟨r,hinj,hr⟩:=h
  let S := Finset.univ.image (fun i:Fin 3=>strictDiskResidualLabel O L (r i))
  have hinj' : Function.Injective (fun i:Fin 3=>strictDiskResidualLabel O L (r i)) := by
    intro i j he
    have h := (strictDisk_residualLabel_eq_iff O p hp L (r i) (r j)).mp he
    rw [Nat.mod_eq_of_lt (hr i).1,Nat.mod_eq_of_lt (hr j).1] at h
    exact hinj h
  refine ⟨S,by simp [S,Finset.card_image_of_injective _ hinj'],?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
    have hpos := (hr i).2.1
    obtain ⟨j,hj⟩:=Finset.card_pos.mp hpos
    obtain ⟨hjL,hjr⟩:=Finset.mem_filter.mp hj
    have he := (strictDisk_residualLabel_eq_iff O p hp L j (r i)).mpr
      (hjr.trans (Nat.mod_eq_of_lt (hr i).1).symm)
    exact Finset.mem_image.mpr ⟨strictDiskCenteredLabel O L j,
      Finset.mem_image.mpr ⟨j,hjL,rfl⟩,he⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
    rw [strictDisk_centered_class_card O p hp L (r i) (hr i).1]
    exact (hr i).2

omit [CharZero K] in
/-- Every residual centered label belongs to the prime field (as
expressed by the Frobenius fixed condition). -/
theorem strictDisk_residualLabel_fixed [Fact p.Prime] (L : ℕ) (a : IsLocalRing.ResidueField O)
    (ha : a∈strictDiskResidualLabels O L) : a^p=a := by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi
  change (strictDiskResidualLabel O L j)^p=_
  rw [strictDisk_residualLabel_formula]
  let φ:=frobenius (IsLocalRing.ResidueField O) p
  change φ _=_
  simp only [map_sub,map_mul,map_natCast,map_ofNat]
  exact (strictDisk_residualLabel_formula O L j).symm

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_centeredLabel_set
#print axioms Conjectures.Erdos.P931.strictDisk_centered_class_card
#print axioms Conjectures.Erdos.P931.strictDisk_residualLabels_card
#print axioms Conjectures.Erdos.P931.strictDisk_three_residual_labels
#print axioms Conjectures.Erdos.P931.strictDisk_residualLabel_fixed
