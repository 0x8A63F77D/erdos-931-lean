module
public import Erdos931.Geometry.Strict.StrictOddLinearDimension

@[expose] public section

namespace Conjectures.Erdos.P931
open scoped BigOperators
noncomputable section

def strictOddSignedNumerator (k l q M D : ℕ) (i : StrictShiftIndex q 3) : ℤ :=
  if i.2.val=1 then 0 else strictOddNumerator k l q M D i

theorem strictOddCap_sum_lower (k l q M D : ℕ) (hM : 0<M) :
    (∑ i : StrictShiftIndex q 3,strictOddSignedNumerator k l q M D i)≤
      (∑ i : StrictShiftIndex q 3,(strictOddCap k l q M D i:ℤ))*M := by
  have hc (i : StrictShiftIndex q 3) :
      strictOddSignedNumerator k l q M D i≤(strictOddCap k l q M D i:ℤ)*M := by
    unfold strictOddSignedNumerator
    split
    · positivity
    · rename_i hi
      apply le_of_not_gt
      intro h
      exact (lt_irrefl _) ((strictOddCap_iff k l q M D hM i _).mpr ⟨hi,h⟩)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _=>hc i

theorem strictOddNumerator_sum_3 (k l M D : ℕ) :
    (∑ i : StrictShiftIndex 3 3,strictOddSignedNumerator k l 3 M D i)=
      (4*(k:ℤ)-12)*M+(4*(l:ℤ)-20)*D := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  simp only [Fin.sum_univ_three]
  norm_num [strictOddSignedNumerator,strictOddNumerator]
  ring

theorem strictOddNumerator_sum_4 (k l M D : ℕ) :
    (∑ i : StrictShiftIndex 4 3,strictOddSignedNumerator k l 4 M D i)=
      -20*(M:ℤ)+(10*(l:ℤ)-30)*D := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_four,Fin.sum_univ_three]
  norm_num [strictOddSignedNumerator,strictOddNumerator]
  ring

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The actual symmetric two-layer kernel dimension meets the
strict threshold for q=3, late lengths 5 and 7. -/
theorem strictOddSpace_lower_3 (k l M D : ℕ) (hk : 25≤k) (hl : l=5∨l=7)
    (hM : 0<M) (hlo : ((k:ℤ)-1)*M<(l:ℤ)*D) :
    7<Module.finrank K (strictOddSpace (K:=K) k l 3 M D 0) := by
  have hc := strictOddCap_sum_lower k l 3 M D hM
  rw [strictOddNumerator_sum_3] at hc
  have hM' : (0:ℤ)<M := by exact_mod_cast hM
  rcases hl with rfl|rfl
  · have hdim := strictOddSpace_dimension (K:=K) k 2 3 M D 0
    norm_num at hdim
    have hdim' := Int.ofNat_le.mpr hdim
    push_cast at hdim'
    have hmul := mul_le_mul_of_nonneg_right hdim' hM'.le
    norm_num at hc hlo hmul ⊢
    by_contra! h
    have hh : (Module.finrank K (strictOddSpace (K:=K) k 5 3 M D 0):ℤ)≤7 := by exact_mod_cast h
    have h1 := mul_le_mul_of_nonneg_right hh hM'.le
    have h2 := mul_le_mul_of_nonneg_right (show (25:ℤ)≤k by exact_mod_cast hk) hM'.le
    nlinarith only [hc,hmul,h1,h2,hM']
  · have hdim := strictOddSpace_dimension (K:=K) k 3 3 M D 0
    norm_num at hdim
    have hdim' := Int.ofNat_le.mpr hdim
    push_cast at hdim'
    have hmul := mul_le_mul_of_nonneg_right hdim' hM'.le
    norm_num at hc hlo hmul ⊢
    by_contra! h
    have hh : (Module.finrank K (strictOddSpace (K:=K) k 7 3 M D 0):ℤ)≤7 := by exact_mod_cast h
    have h1 := mul_le_mul_of_nonneg_right hh hM'.le
    have h2 := mul_le_mul_of_nonneg_right (show (25:ℤ)≤k by exact_mod_cast hk) hM'.le
    nlinarith only [hc,hmul,h1,h2,hlo]

/-- q=4, late length 9: strict kernel dimension exceeds 13. -/
theorem strictOddSpace_lower_4 (k M D : ℕ) (hk : 25≤k)
    (hM : 0<M) (hlo : ((k:ℤ)-1)*M<(9:ℤ)*D) :
    13<Module.finrank K (strictOddSpace (K:=K) k 9 4 M D 0) := by
  have hc := strictOddCap_sum_lower k 9 4 M D hM
  rw [strictOddNumerator_sum_4] at hc
  have hM' : (0:ℤ)<M := by exact_mod_cast hM
  have hdim := strictOddSpace_dimension (K:=K) k 4 4 M D 0
  norm_num at hdim
  have hdim' := Int.ofNat_le.mpr hdim
  push_cast at hdim'
  have hmul := mul_le_mul_of_nonneg_right hdim' hM'.le
  norm_num at hc hmul
  by_contra! h
  have hh : (Module.finrank K (strictOddSpace (K:=K) k 9 4 M D 0):ℤ)≤13 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_right hh hM'.le
  have h2 := mul_le_mul_of_nonneg_right (show (25:ℤ)≤k by exact_mod_cast hk) hM'.le
  nlinarith only [hc,hmul,h1,h2,hlo]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddCap_sum_lower
#print axioms Conjectures.Erdos.P931.strictOddNumerator_sum_3
#print axioms Conjectures.Erdos.P931.strictOddNumerator_sum_4
#print axioms Conjectures.Erdos.P931.strictOddSpace_lower_3
#print axioms Conjectures.Erdos.P931.strictOddSpace_lower_4
