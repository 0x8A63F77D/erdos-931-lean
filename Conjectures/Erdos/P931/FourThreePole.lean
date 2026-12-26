module
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K]

theorem poleJets {o p : LS K} {m d : ℤ}
    (ho : jetOrder (3*m-1) o) (hp : jetOrder (2*d-1) p)
    (a : o.coeff (3*m-1) ≠ 0) (b : p.coeff (2*d-1) ≠ 0) :
    jetOrder (2*d-3*m) (R o p) ∧ (R o p).coeff (2*d-3*m) ≠ 0 ∧
    jetOrder (2*d-6*m) (S o p) ∧
    (S o p).coeff (2*d-6*m) =
      (1 / o.coeff (3*m-1)) * (((2*d-3*m : ℤ):K) * (R o p).coeff (2*d-3*m)) ∧
    (2*d = 3*m → jetOrder (2*d-6*m+1) (S o p)) := by
  have z := coeff_div_at_bound hp ho b a
  rw [show 2*d-1-(3*m-1) = 2*d-3*m by omega] at z
  have v := coeff_div_at_bound (Exclusive.one (K := K)) ho (by simp) a
  have t := jetOrder_derivative z.1
  have w := jetOrder_mul v.1 t
  have c := coeff_mul_at_bound v.1 t
  have e : 0-(3*m-1)+(2*d-3*m-1) = 2*d-6*m := by omega
  rw [e] at w
  rw [e,v.2,coeff_derivative_laurent,sub_add_cancel] at c
  simp only [HahnSeries.coeff_one, ite_true] at c
  refine ⟨z.1, ?_, w, c, ?_⟩
  · unfold R
    rw [z.2]
    exact div_ne_zero b a
  intro he
  apply jetOrder_succ w
  rw [c, show 2*d-3*m = 0 by omega]
  simp

theorem poleForm [CharZero K] {X : LS K} {m : ℤ} (hm : 0 < m)
    (hx : jetOrder (-m) X) (hc : X.coeff (-m) ≠ 0)
    (k : ℕ) {Q : LS K} (hq : jetOrder (-(k:ℤ)*m+1) Q) :
    let o := LaurentSeries.derivative K X / (X^k+Q)
    jetOrder (((k:ℤ)-1)*m-1) o ∧ o.coeff (((k:ℤ)-1)*m-1) ≠ 0 := by
  have hpow : ∀ i : ℕ, (X^i).coeff ((i:ℤ)*(-m)) = X.coeff (-m)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul, coeff_mul_at_bound (power hx i) hx,
        ih, pow_succ]
  rw [neg_mul, ← mul_neg] at hq
  have h := add (power hx k) (lower hq (by omega : (k:ℤ)*(-m) ≤ (k:ℤ)*(-m)+1))
  have nz : (X^k+Q).coeff ((k:ℤ)*(-m)) ≠ 0 := by
    rw [HahnSeries.coeff_add,hpow,hq _ (by omega),add_zero]
    exact pow_ne_zero k hc
  have dc : (LaurentSeries.derivative K X).coeff (-m-1) ≠ 0 := by
    rw [coeff_derivative_laurent,sub_add_cancel]
    exact mul_ne_zero (by exact_mod_cast (show -m ≠ 0 by omega)) hc
  have v := coeff_div_at_bound (jetOrder_derivative hx) h dc nz
  rw [show -m-1-k*(-m) = ((k:ℤ)-1)*m-1 by ring] at v
  exact ⟨v.1,v.2 ▸ div_ne_zero dc nz⟩

#print axioms poleForm
#print axioms poleJets
end Conjectures.Erdos.P931.FourThree
