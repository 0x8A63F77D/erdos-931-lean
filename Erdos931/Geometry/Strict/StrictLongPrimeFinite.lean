module
public import Erdos931.Geometry.Strict.StrictOddLinearPrime
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931

/-- Fixed prime pairs cover the entire moderate range using just
seventeen intervals, with all arithmetic verified by the kernel. -/
theorem strictLongPrime_pair_finite (k : ℕ) (hk : 25≤k) (hK : k≤12000) :
    ∃ p q : ℕ,p<q ∧ strictLongPrime k p ∧ strictLongPrime k q := by
  have hp (p q : ℕ) (hP : p.Prime) (hQ : q.Prime) (hpq : p<q)
      (hp3 : 3≤p) (hpk : q<k) (hwin : k+3≤2*p)
      (hup : 5*(q-1)≤4*(k-1)) (hprod : 9*k<p*(p-1)) :
      ∃ p q : ℕ,p<q ∧ strictLongPrime k p ∧ strictLongPrime k q := by
    have hmul := Nat.mul_le_mul (show p≤q by omega) (show p-1≤q-1 by omega)
    exact ⟨p,q,hpq,⟨hP,hp3,by omega,hwin,by omega,hprod⟩,
      ⟨hQ,by omega,hpk,by omega,hup,by omega⟩⟩
  by_cases h30 : k≤30
  · exact hp 17 19 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h35 : k≤35
  · exact hp 19 23 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h43 : k≤43
  · exact hp 23 29 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h55 : k≤55
  · exact hp 29 31 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h79 : k≤79
  · exact hp 41 43 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h115 : k≤115
  · exact hp 59 61 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h163 : k≤163
  · exact hp 83 89 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h251 : k≤251
  · exact hp 127 131 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h391 : k≤391
  · exact hp 197 199 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h619 : k≤619
  · exact hp 311 313 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h971 : k≤971
  · exact hp 487 491 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h1535 : k≤1535
  · exact hp 769 773 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h2443 : k≤2443
  · exact hp 1223 1229 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h3895 : k≤3895
  · exact hp 1949 1951 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h6175 : k≤6175
  · exact hp 3089 3109 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases h9863 : k≤9863
  · exact hp 4933 4937 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  exact hp 7879 7883 (by norm_num) (by norm_num) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLongPrime_pair_finite
