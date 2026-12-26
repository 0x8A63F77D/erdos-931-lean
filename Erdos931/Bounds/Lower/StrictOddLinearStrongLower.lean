module
public import Erdos931.Geometry.Strict.StrictOddLinearScalar

@[expose] public section
namespace Conjectures.Erdos.P931
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem strictOddSpace_strong_lower_3 (k l M D : ℕ) (hk : 25≤k) (hl : l=5∨l=7)
    (hM : 0<M) (hlo : ((k:ℤ)-1)*M<(l:ℤ)*D) :
    9<Module.finrank K (strictOddSpace (K:=K) k l 3 M D 0) := by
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
    have hh : (Module.finrank K (strictOddSpace (K:=K) k 5 3 M D 0):ℤ)≤9 := by exact_mod_cast h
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
    have hh : (Module.finrank K (strictOddSpace (K:=K) k 7 3 M D 0):ℤ)≤9 := by exact_mod_cast h
    have h1 := mul_le_mul_of_nonneg_right hh hM'.le
    have h2 := mul_le_mul_of_nonneg_right (show (25:ℤ)≤k by exact_mod_cast hk) hM'.le
    nlinarith only [hc,hmul,h1,h2,hlo]

theorem strictOddSpace_strong_lower_4_large (k M D : ℕ) (hk : 26≤k)
    (hM : 0<M) (hlo : ((k:ℤ)-1)*M<(9:ℤ)*D) :
    16<Module.finrank K (strictOddSpace (K:=K) k 9 4 M D 0) := by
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
  have hh : (Module.finrank K (strictOddSpace (K:=K) k 9 4 M D 0):ℤ)≤16 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_right hh hM'.le
  have h2 := mul_le_mul_of_nonneg_right (show (26:ℤ)≤k by exact_mod_cast hk) hM'.le
  nlinarith only [hc,hmul,h1,h2,hlo]


/-- Three elementary rational slope boxes handle the sole rounding
corner of the stronger uniform filtration. -/
def strictOddNineLower (b : Fin 3) (i : StrictShiftIndex 4 3) : ℕ :=
  (![ ![![22,0,16],![20,0,14],![17,0,12],![14,0,9],![12,0,6]],
       ![![19,0,13],![19,0,13],![18,0,12],![16,0,10],![14,0,8]],
       ![![18,0,12],![19,0,13],![19,0,13],![19,0,13],![19,0,13]] ] b i.1 i.2)

theorem strictOddNineLower_bound (M D : ℕ) (hM : 0<M) (b : Fin 3)
    (hlo : (![8,11,3] b:ℤ)*(M:ℤ)≤(![3,4,1] b:ℤ)*(D:ℤ))
    (hhi : (![4,1,8] b:ℤ)*(D:ℤ)≤(![11,3,25] b:ℤ)*(M:ℤ))
    (i : StrictShiftIndex 4 3) :
    strictOddNineLower b i≤strictOddCap 25 9 4 M D i := by
  have hM' : (0:ℤ)<M := by exact_mod_cast hM
  by_cases hzero : strictOddNineLower b i=0
  · simp [hzero]
  · have he := (strictOddCap_iff 25 9 4 M D hM i (strictOddNineLower b i-1)).mpr
    have hp : strictOddNineLower b i-1<strictOddCap 25 9 4 M D i := by
      apply he
      obtain ⟨s,v⟩ := i
      fin_cases b <;> fin_cases s <;> fin_cases v <;>
        first | exact False.elim (hzero (by decide)) | (norm_num [strictOddNineLower,strictOddNumerator] at hlo hhi ⊢; linarith only [hlo,hhi,hM'])
    omega

theorem strictOddNineLower_sum (M D : ℕ) (hM : 0<M)
    (hlo : 24*(M:ℤ)<9*(D:ℤ)) (hhi : 8*(D:ℤ)<25*(M:ℤ)) :
    142≤∑ i : StrictShiftIndex 4 3,strictOddCap 25 9 4 M D i := by
  obtain ⟨b,hb1,hb2⟩ : ∃ b : Fin 3,
      (![8,11,3] b:ℤ)*(M:ℤ)≤(![3,4,1] b:ℤ)*(D:ℤ) ∧
      (![4,1,8] b:ℤ)*(D:ℤ)≤(![11,3,25] b:ℤ)*(M:ℤ) := by
    by_cases h1 : 4*(D:ℤ)≤11*M
    · exact ⟨0,by norm_num; omega,by simpa using h1⟩
    by_cases h2 : (D:ℤ)≤3*M
    · exact ⟨1,by norm_num; omega,by simpa using h2⟩
    · exact ⟨2,by norm_num; omega,by norm_num; omega⟩
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>strictOddNineLower_bound M D hM b hb1 hb2 i)
  have htab : 142≤∑ i : StrictShiftIndex 4 3,strictOddNineLower b i := by fin_cases b <;> decide
  exact htab.trans hs

theorem strictOddSpace_strong_lower_4 (k M D : ℕ) (hk : 25≤k)
    (hM : 0<M) (hlo : ((k:ℤ)-1)*M<(9:ℤ)*D) (hhi : 8*(D:ℤ)<(k:ℤ)*M) :
    16<Module.finrank K (strictOddSpace (K:=K) k 9 4 M D 0) := by
  by_cases h : k=25
  · subst k
    have hc := strictOddNineLower_sum M D hM (by norm_num at hlo ⊢; exact hlo) hhi
    have hd := strictOddSpace_dimension (K:=K) 25 4 4 M D 0
    norm_num at hd
    change (∑ i : StrictShiftIndex 4 3,strictOddCap 25 9 4 M D i)≤Module.finrank K (strictOddSpace (K:=K) 25 9 4 M D 0)+125 at hd
    omega
  · exact strictOddSpace_strong_lower_4_large k M D (by omega) hM hlo

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddSpace_strong_lower_3
#print axioms Conjectures.Erdos.P931.strictOddSpace_strong_lower_4_large
#print axioms Conjectures.Erdos.P931.strictOddNineLower_bound
#print axioms Conjectures.Erdos.P931.strictOddNineLower_sum
#print axioms Conjectures.Erdos.P931.strictOddSpace_strong_lower_4
