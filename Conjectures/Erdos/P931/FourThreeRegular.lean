module
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K]

theorem regularQuotient {X Y : LS K} (hx : jetOrder 0 X)
    (hy : jetOrder 0 Y) (hc : Y.coeff 0 ≠ 0) :
    jetOrder 0 (LaurentSeries.derivative K X / Y) := by
  have v := coeff_div_at_bound (Exclusive.one (K := K)) hy (by simp) hc
  rw [sub_zero] at v
  rw [show LaurentSeries.derivative K X / Y =
    LaurentSeries.derivative K X * (1/Y) by rw [one_div,div_eq_mul_inv]]
  exact jetOrder_mul (regularD hx) v.1

theorem regularConstant (x : K) :
    jetOrder 0 (algebraMap K (LS K) x) ∧ (algebraMap K (LS K) x).coeff 0 = x := by
  rw [LaurentSeries.algebraMap_apply]
  exact ⟨seriesConstant_order x,seriesConstant_coeff x⟩

def residue (X : LS K) (x : K) := jetOrder 0 X ∧ X.coeff 0 = x

variable {X Y : LS K} {x y : K}
theorem residue.mul (hx : residue X x) (hy : residue Y y) : residue (X*Y) (x*y) := by
  refine ⟨jetOrder_mul hx.1 hy.1, ?_⟩
  have t := coeff_mul_at_bound hx.1 hy.1
  rw [zero_add,hx.2,hy.2] at t
  exact t

theorem residue.add (hx : residue X x) (hy : residue Y y) : residue (X+Y) (x+y) :=
  ⟨Exclusive.add hx.1 hy.1, by rw [HahnSeries.coeff_add,hx.2,hy.2]⟩

theorem residue.sub (hx : residue X x) (hy : residue Y y) : residue (X-Y) (x-y) :=
  ⟨jetOrder_sub hx.1 hy.1, by rw [HahnSeries.coeff_sub,hx.2,hy.2]⟩

theorem residue.pow (hx : residue X x) (n : ℕ) : residue (X^n) (x^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨Exclusive.one,by simp⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hx

theorem residue.nat (k : ℕ) : residue (k:LS K) (k:K) := by
  have h := regularConstant (k:K)
  rw [map_natCast] at h
  exact h

#print axioms regularQuotient
#print axioms residue.pow
end Conjectures.Erdos.P931.FourThree
