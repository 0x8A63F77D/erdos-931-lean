module
public import Erdos931.Geometry.Strict.StrictLocalProjectionMinpoly
public import Erdos931.Geometry.Strict.StrictLocalProjectionResultant

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

/-- Exact homogeneous substitution of a/b for the base variable,
with a single degree cap. -/
def strictProjectionCoeff (a b p : K[X]) (n : ℕ) : K[X] :=
  ∑ i∈Finset.range (n+1),C (p.coeff i)*a^i*b^(n-i)

theorem strictProjectionCoeff_eval (a b p : K[X]) (n : ℕ) (hp : p.natDegree≤n) (hb : b≠0) :
    algebraMap K[X] (RatFunc K) (strictProjectionCoeff a b p n)=
      (algebraMap K[X] (RatFunc K) b)^n*aeval (algebraMap K[X] (RatFunc K) a/algebraMap K[X] (RatFunc K) b) p := by
  let ψ := algebraMap K[X] (RatFunc K)
  have hb' : ψ b≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb
  rw [strictProjectionCoeff,map_sum,aeval_def,eval₂_eq_sum_range' _ (show p.natDegree<n+1 by omega)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i≤n := by simpa using hi
  simp only [map_mul,map_pow]
  rw [show ψ (C (p.coeff i))=algebraMap K (RatFunc K) (p.coeff i) from rfl,div_pow]
  have hpow : ψ b^n=ψ b^i*ψ b^(n-i) := by rw [←pow_add,Nat.add_sub_of_le hin]
  rw [hpow]
  dsimp [ψ] at hb' ⊢
  field_simp [hb']

/-- Every homogenized coefficient lies below the same exact base degree. -/
theorem strictProjectionCoeff_degree (a b p : K[X]) (n : ℕ)
    (hab : a.natDegree<b.natDegree) :
    (strictProjectionCoeff a b p n).natDegree≤n*b.natDegree := by
  unfold strictProjectionCoeff
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hin : i≤n := by simpa using hi
  apply (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans
  rw [natDegree_C,natDegree_pow,natDegree_pow,zero_add]
  calc
    i * a.natDegree + (n-i) * b.natDegree ≤ i * b.natDegree + (n-i) * b.natDegree :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hab.le) _
    _=n*b.natDegree := by rw [←Nat.add_mul,Nat.add_sub_of_le hin]

theorem strictProjectionCoeff_top (a b p : K[X]) (n : ℕ)
    (hab : a.natDegree<b.natDegree) (_hb : b≠0) :
    (strictProjectionCoeff a b p n).coeff (n*b.natDegree)=p.coeff 0*b.leadingCoeff^n := by
  unfold strictProjectionCoeff
  rw [finsetSum_coeff,Finset.sum_eq_single 0]
  · simp [coeff_C_mul,←natDegree_pow,coeff_natDegree]
  · intro i hi hn
    have hin : i≤n := by simpa using hi
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _))
    rw [natDegree_C,natDegree_pow,natDegree_pow,zero_add]
    calc
      i * a.natDegree + (n-i) * b.natDegree < i * b.natDegree + (n-i) * b.natDegree :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab (Nat.pos_of_ne_zero hn)) _
      _=n*b.natDegree := by rw [←Nat.add_mul,Nat.add_sub_of_le hin]
  · simp

def strictProjectionLift (P : K[X][X]) (a b : K[X]) (n : ℕ) : K[X][X] :=
  ∑ j∈Finset.range (P.natDegree+1),monomial j (strictProjectionCoeff a b (P.coeff j) n)

theorem strictProjectionLift_coeff (P : K[X][X]) (a b : K[X]) (n j : ℕ) :
    (strictProjectionLift P a b n).coeff j=strictProjectionCoeff a b (P.coeff j) n := by
  unfold strictProjectionLift
  rw [finsetSum_coeff,Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    have hj : P.natDegree<j := by simpa using h
    simp [coeff_eq_zero_of_natDegree_lt hj,strictProjectionCoeff]

theorem strictProjectionLift_degree (P : K[X][X]) (a b : K[X]) (n : ℕ)
    (hab : a.natDegree<b.natDegree) (hb : b≠0)
    (c : K) (hc : c≠0) (hspec : P.map (evalRingHom 0)=C c*X^P.natDegree) :
    (strictProjectionLift P a b n).natDegree=P.natDegree ∧
    strictBaseLeading (strictProjectionLift P a b n)=C (c*b.leadingCoeff^n)*X^P.natDegree := by
  let Q := strictProjectionLift P a b n
  have hb' := leadingCoeff_ne_zero.mpr hb
  have ht : (Bivariate.swap Q).coeff (n*b.natDegree)=C (c*b.leadingCoeff^n)*X^P.natDegree := by
    ext j
    rw [strictLateFour_swap_coeff,strictProjectionLift_coeff,strictProjectionCoeff_top _ _ _ _ hab hb]
    have h := congrArg (fun T : K[X]=>T.coeff j) hspec
    rw [coeff_map] at h
    change (P.coeff j).eval 0=_ at h
    rw [←coeff_zero_eq_eval_zero] at h
    rw [h,coeff_C_mul,coeff_C_mul]
    ring
  have htn : (Bivariate.swap Q).coeff (n*b.natDegree)≠0 := by
    rw [ht]
    exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hc (pow_ne_zero _ hb'))) (pow_ne_zero _ X_ne_zero)
  have hd : (Bivariate.swap Q).natDegree=n*b.natDegree := by
    apply le_antisymm
    · apply (strictLateFour_coeffBound_iff Q _).mp
      intro i
      rw [strictProjectionLift_coeff]
      exact strictProjectionCoeff_degree a b _ n hab
    · exact le_natDegree_of_ne_zero htn
  have hQ : Q.natDegree≤P.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [strictProjectionLift_coeff,coeff_eq_zero_of_natDegree_lt hj]
    simp [strictProjectionCoeff]
  have hlead : strictBaseLeading Q=C (c*b.leadingCoeff^n)*X^P.natDegree := by
    rw [strictBaseLeading,←coeff_natDegree,hd,ht]
  have hrev := strictBaseLeading_degree Q
  rw [hlead,natDegree_C_mul (mul_ne_zero hc (pow_ne_zero _ hb')),natDegree_X_pow] at hrev
  exact ⟨le_antisymm hQ hrev,hlead⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictProjectionCoeff_eval
#print axioms Conjectures.Erdos.P931.strictProjectionLift_degree
