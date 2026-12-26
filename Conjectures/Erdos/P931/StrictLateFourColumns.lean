module
public import Conjectures.Erdos.P931.StrictInteriorGridDimension

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section

abbrev strictLateFourS (i : Fin 14) : ℕ := i.val/2
abbrev strictLateFourV (i : Fin 14) : ℕ := 2*(i.val%2)+strictLateFourS i%2

def strictLateFourNumerator (k M D : ℕ) (i : Fin 14) : ℤ :=
  (4*(k:ℤ)-6)*M-(8+(strictLateFourV i:ℤ))*D-
    (strictLateFourS i:ℤ)*(((k:ℤ)-1)*M-3*(D:ℤ))

def strictLateFourCap (k M D : ℕ) (i : Fin 14) : ℕ :=
  Int.toNat ((strictLateFourNumerator k M D i-1)/(M:ℤ)+1)

theorem strictLateFourCap_iff (k M D : ℕ) (hM : 0<M) (i : Fin 14) (u : ℕ) :
    u<strictLateFourCap k M D i ↔ (u:ℤ)*(M:ℤ)<strictLateFourNumerator k M D i := by
  unfold strictLateFourCap
  rw [Int.lt_toNat,Int.lt_add_one_iff,Int.le_ediv_iff_mul_le (by exact_mod_cast hM)]
  constructor <;> omega

theorem strictLateFourNumerator_sum (k M D : ℕ) :
    (∑ i : Fin 14,strictLateFourNumerator k M D i)=
      (14*(k:ℤ)-42)*M-6*(D:ℤ) := by
  simp [Fin.sum_univ_succ,strictLateFourNumerator]
  ring

theorem strictLateFourCap_sum_general (k M D : ℕ) (hM : 0<M)
    (h : 3*(D:ℤ)<(k:ℤ)*M) (hk : 26≤k) :
    8*k+60≤∑ i : Fin 14,strictLateFourCap k M D i := by
  have hc (i : Fin 14) : strictLateFourNumerator k M D i≤
      (strictLateFourCap k M D i:ℤ)*M := by
    apply le_of_not_gt
    intro hh
    exact (lt_irrefl _) ((strictLateFourCap_iff k M D hM i _).mpr hh)
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hc i)
  rw [strictLateFourNumerator_sum,← Finset.sum_mul] at hs
  have hm : (0:ℤ)<M := by exact_mod_cast hM
  have hh : ((8*(k:ℤ)+60)*(M:ℤ))≤(∑ i : Fin 14,(strictLateFourCap k M D i:ℤ))*M := by
    have hp : 0≤((k:ℤ)-26)*M := mul_nonneg (by omega) (le_of_lt hm)
    nlinarith only [hs,h,hp,hm]
  have ht := le_of_mul_le_mul_right hh hm
  exact_mod_cast ht

theorem strictLateFourCap_sum_25_low (M D : ℕ) (hM : 0<M) (h : D≤8*M) :
    260≤∑ i : Fin 14,strictLateFourCap 25 M D i := by
  have hc (i : Fin 14) : strictLateFourNumerator 25 M D i≤
      (strictLateFourCap 25 M D i:ℤ)*M := by
    apply le_of_not_gt
    intro hh
    exact (lt_irrefl _) ((strictLateFourCap_iff 25 M D hM i _).mpr hh)
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hc i)
  rw [strictLateFourNumerator_sum,← Finset.sum_mul] at hs
  have hm : (0:ℤ)<M := by exact_mod_cast hM
  have hh : (260:ℤ)*M≤(∑ i : Fin 14,(strictLateFourCap 25 M D i:ℤ))*M := by
    have hh' : (D:ℤ)≤8*M := by exact_mod_cast h
    calc
      (260:ℤ)*M ≤ (14*(25:ℤ)-42)*M-6*D := by linarith only [hh']
      _ ≤ _ := by exact_mod_cast hs
  have ht := le_of_mul_le_mul_right hh hm
  exact_mod_cast ht

/-- Four scalar subintervals of 8<D/M<25/3 suffice for the
strict integer rounding edge at k=25. Entries are lower bounds on
the actual fourteen column caps, not rank certificates. -/
def strictLateFourHighLower : Fin 4→Fin 14→ℕ :=
  ![![30,14,22,6,30,14,22,6,31,15,23,7,31,15],
    ![29,13,21,5,30,14,22,6,31,15,23,7,31,15],
    ![28,12,21,4,30,13,22,6,31,15,24,7,32,16],
    ![28,11,20,4,30,13,22,6,32,15,24,8,33,17]]

theorem strictLateFourHighLower_bound (M D : ℕ) (hM : 0<M) (b : Fin 4)
    (hlo : (96+(b.val:ℤ))*(M:ℤ)<12*(D:ℤ))
    (hhi : 12*(D:ℤ)≤(97+(b.val:ℤ))*(M:ℤ)) (i : Fin 14) :
    strictLateFourHighLower b i≤strictLateFourCap 25 M D i := by
  have he : (0:ℤ)<M := by exact_mod_cast hM
  have hh : strictLateFourHighLower b i-1<strictLateFourCap 25 M D i := by
    apply (strictLateFourCap_iff 25 M D hM i _).mpr
    fin_cases b <;> fin_cases i <;>
      norm_num [strictLateFourHighLower,strictLateFourNumerator] at hlo hhi ⊢ <;>
      linarith only [hlo,hhi,he]
  omega

theorem strictLateFourCap_sum_25_high (M D : ℕ) (hM : 0<M)
    (hlo : 8*M<D) (hhi : 3*D<25*M) :
    260≤∑ i : Fin 14,strictLateFourCap 25 M D i := by
  have hb : ∃ b : Fin 4,(96+(b.val:ℤ))*(M:ℤ)<12*(D:ℤ) ∧
      12*(D:ℤ)≤(97+(b.val:ℤ))*(M:ℤ) := by
    have hlo' : 8*(M:ℤ)<D := by exact_mod_cast hlo
    have hhi' : 3*(D:ℤ)<25*M := by exact_mod_cast hhi
    by_cases h1 : 12*(D:ℤ)≤97*M
    · exact ⟨0,by norm_num; omega,by simpa using h1⟩
    by_cases h2 : 12*(D:ℤ)≤98*M
    · refine ⟨1,?_,?_⟩ <;> norm_num <;> omega
    by_cases h3 : 12*(D:ℤ)≤99*M
    · refine ⟨2,?_,?_⟩ <;> norm_num <;> omega
    · refine ⟨3,?_,?_⟩ <;> norm_num <;> omega
  obtain ⟨b,hb1,hb2⟩ := hb
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>
    strictLateFourHighLower_bound M D hM b hb1 hb2 i)
  have hc : 260≤∑ i : Fin 14,strictLateFourHighLower b i := by
    fin_cases b <;> decide
  exact hc.trans hs

theorem strictLateFourCap_sum (k M D : ℕ) (hM : 0<M) (hk : 25≤k) (hhi : 3*D<k*M) :
    8*k+60≤∑ i : Fin 14,strictLateFourCap k M D i := by
  by_cases he : k=25
  · subst k
    change 260≤_
    by_cases hh : D≤8*M
    · exact strictLateFourCap_sum_25_low M D hM hh
    · exact strictLateFourCap_sum_25_high M D hM (by omega) hhi
  · exact strictLateFourCap_sum_general k M D hM (by exact_mod_cast hhi) (by omega)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFourCap_iff
#print axioms Conjectures.Erdos.P931.strictLateFourNumerator_sum
#print axioms Conjectures.Erdos.P931.strictLateFourCap_sum_general
#print axioms Conjectures.Erdos.P931.strictLateFourCap_sum_25_low

#print axioms Conjectures.Erdos.P931.strictLateFourHighLower_bound
#print axioms Conjectures.Erdos.P931.strictLateFourCap_sum_25_high
#print axioms Conjectures.Erdos.P931.strictLateFourCap_sum
