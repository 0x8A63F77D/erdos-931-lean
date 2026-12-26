module
public import Erdos931.Geometry.Strict.StrictEvenLinearDimension

@[expose] public section

namespace Conjectures.Erdos.P931
open scoped BigOperators
noncomputable section

def strictEvenSignedNumerator (k l M D : ℕ) (i : StrictShiftIndex 3 (l-2)) : ℤ :=
  if (i.1.val+i.2.val)%2=0 then strictCubicNumerator k l M D i else 0

theorem strictEvenCap_sum_lower (k l M D : ℕ) (hM : 0<M) :
    (∑ i : StrictShiftIndex 3 (l-2),strictEvenSignedNumerator k l M D i)≤
      (∑ i : StrictShiftIndex 3 (l-2),(strictEvenCap k l M D i:ℤ))*M := by
  have hc (i : StrictShiftIndex 3 (l-2)) :
      strictEvenSignedNumerator k l M D i≤(strictEvenCap k l M D i:ℤ)*M := by
    unfold strictEvenSignedNumerator strictEvenCap
    split
    · rename_i hi
      apply le_of_not_gt
      intro h
      exact (lt_irrefl _) ((strictCubicCap_iff k l M D hM i _).mpr h)
    · rename_i hi
      simp
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _=>hc i

theorem strictEvenNumerator_sum_six (k M D : ℕ) :
    (∑ i : StrictShiftIndex 3 (6-2),strictEvenSignedNumerator k 6 M D i)=
      (4*(k:ℤ)-12)*M := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  norm_num [strictEvenSignedNumerator,strictCubicNumerator]
  ring

theorem strictEvenNumerator_sum_eight (k M D : ℕ) :
    (∑ i : StrictShiftIndex 3 (8-2),strictEvenSignedNumerator k 8 M D i)=
      (6*(k:ℤ)-18)*M := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  norm_num [strictEvenSignedNumerator,strictCubicNumerator]
  ring

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
theorem strictEvenSpace_lower_six (k M D : ℕ) (hk : 25≤k) (hM : 0<M) :
    9<Module.finrank K (strictEvenSpace (K:=K) k 6 M D 0) := by
  have hc := strictEvenCap_sum_lower k 6 M D hM
  rw [strictEvenNumerator_sum_six] at hc
  have hM' : (0:ℤ)<M := by exact_mod_cast hM
  have hdim := strictEvenSpace_dimension (K:=K) k 3 M D 0
  norm_num at hdim
  have hdim' := Int.ofNat_le.mpr hdim
  push_cast at hdim'
  have hmul := mul_le_mul_of_nonneg_right hdim' hM'.le
  by_contra! h
  have hh : (Module.finrank K (strictEvenSpace (K:=K) k 6 M D 0):ℤ)≤9 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_right hh hM'.le
  have h2 := mul_le_mul_of_nonneg_right (show (25:ℤ)≤k by exact_mod_cast hk) hM'.le
  nlinarith only [hc,hmul,h1,h2,hM']

theorem strictEvenSpace_lower_eight (k M D : ℕ) (hk : 25≤k) (hM : 0<M) :
    18<Module.finrank K (strictEvenSpace (K:=K) k 8 M D 0) := by
  have hc := strictEvenCap_sum_lower k 8 M D hM
  rw [strictEvenNumerator_sum_eight] at hc
  have hM' : (0:ℤ)<M := by exact_mod_cast hM
  have hdim := strictEvenSpace_dimension (K:=K) k 4 M D 0
  norm_num at hdim
  have hdim' := Int.ofNat_le.mpr hdim
  push_cast at hdim'
  have hmul := mul_le_mul_of_nonneg_right hdim' hM'.le
  by_contra! h
  have hh : (Module.finrank K (strictEvenSpace (K:=K) k 8 M D 0):ℤ)≤18 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_right hh hM'.le
  have h2 := mul_le_mul_of_nonneg_right (show (25:ℤ)≤k by exact_mod_cast hk) hM'.le
  nlinarith only [hc,hmul,h1,h2,hM']

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEvenCap_sum_lower
#print axioms Conjectures.Erdos.P931.strictEvenNumerator_sum_six
#print axioms Conjectures.Erdos.P931.strictEvenNumerator_sum_eight
#print axioms Conjectures.Erdos.P931.strictEvenSpace_lower_six
#print axioms Conjectures.Erdos.P931.strictEvenSpace_lower_eight
