module
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K]

theorem shared (o p : LS K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (ho : jetOrder (-1) o) (hp : jetOrder (-1) p)
    (oa : o.coeff (-1) = a) (pb : p.coeff (-1) = b) :
    let A := R o p - seriesConstant (b/a)
    jetOrder 1 A ∧ jetOrder 2 (S o p - seriesConstant (1/a) * A) := by
  have h := coeff_div_at_bound hp ho (by rwa [pb]) (by rwa [oa])
  have v := coeff_div_at_bound (Exclusive.one (K := K)) ho (by simp) (by rwa [oa])
  norm_num [oa,pb] at h v
  have A : jetOrder 1 (R o p - seriesConstant (b/a)) := by
    apply jetOrder_succ (jetOrder_sub h.1 (seriesConstant_order _))
    rw [HahnSeries.coeff_sub, seriesConstant_coeff, h.2, sub_self]
  refine ⟨A, ?_⟩
  have d := regularD h.1
  have q := jetOrder_mul (seriesConstant_order (1/a)) A
  have u := coeff_mul_at_bound (seriesConstant_order (1/a)) A
  have t := coeff_mul_at_bound v.1 d
  simp only [zero_add, add_zero, one_div] at q u t
  simp only [S, one_div]
  apply jetOrder_succ (jetOrder_sub (jetOrder_mul v.1 d) q)
  norm_num only [add_zero]
  rw [HahnSeries.coeff_sub, t, u, v.2,
    seriesConstant_coeff, coeff_derivative_laurent, HahnSeries.coeff_sub]
  simp [R, seriesConstant]

theorem surviving {X Y a b : LS K} {x y g A B r d c f n : ℤ}
    (hg : 1 ≤ g) (hk : 0 ≤ (A+r)*x+(B+d)*y)
    (support : c+3*f ≤ n) (taylor : n ≤ (A+r)*x+(B+d)*y+c+2*f)
    (hx : jetOrder (g*x) X) (hy : jetOrder (g*y) Y)
    (ha : jetOrder 1 a) (hb : jetOrder (if g = 1 then 2 else 1) b)
    (i j k l : ℕ) (hi : (i : ℤ) = r) (hj : (j : ℤ) = d)
    (he : (k : ℤ) = c) (hl : (l : ℤ) = f) :
    jetOrder (n-A*(g*x)-B*(g*y)) (X^i * Y^j * a^k * b^l) := by
  refine lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power hx i)
    (power hy j)) (power ha k)) (power hb l)) ?_
  rw [hi,hj,he,hl]
  by_cases e : g = 1
  · simp only [e, ↓reduceIte]
    linarith
  simp only [e, ↓reduceIte]
  linarith [mul_nonneg (show 0 ≤ g-2 by omega) hk]

#print axioms shared
#print axioms surviving
end Conjectures.Erdos.P931.FourThree
