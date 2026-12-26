module
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] {n : ℕ}

structure Col (n : ℕ) where
  u : ℕ
  v : ℕ
  s : ℕ
  t : ℕ
  bound : s+3*t ≤ n

def mono (c : Col n) (X Y Z W : LS K) := X^c.u * Y^c.v * Z^c.s * W^c.t

theorem clearSecond (c : Col n) (X Y o p : LS K) (ho : o ≠ 0) :
    o^n * mono c X Y (R o p) (S o p) =
      o^(n-(c.s+3*c.t)) * (X^c.u * Y^c.v) * p^c.s * V o p^c.t := by
  have r : o * R o p = p := mul_div_cancel₀ _ ho
  unfold mono
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel c.bound,pow_add,pow_add,pow_mul]
  rw [← (brackets ho p).1]
  conv_rhs =>
    lhs
    rhs
    rw [← r]
  ring

variable {X Y o p : LS K}
theorem finiteTerm (hn : 0 < n) (c : Col n) (hx : jetOrder 0 X) (hy : jetOrder 0 Y)
    {d : ℤ} (a : jetOrder d o) (b : jetOrder d p) (v : jetOrder (3*d) (V o p)) :
    jetOrder (n*d) (o^n * mono c X Y (R o p) (S o p)) := by
  by_cases h : o = 0
  · rw [h,zero_pow hn.ne',zero_mul]
    exact jetOrder_zero _
  rw [clearSecond c X Y o p h]
  refine lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power a _)
    (jetOrder_mul (power hx _) (power hy _))) (power b _)) (power v _)) ?_
  rw [Nat.cast_sub c.bound]
  push_cast
  exact le_of_eq (by ring)

theorem finiteOrders (hn : 0 < n) (c : Col n) (hx : jetOrder 0 X) (hy : jetOrder 0 Y) :
    let T := o^n * mono c X Y (R o p) (S o p)
    (jetOrder 0 o → jetOrder 0 p → jetOrder 0 T) ∧
    (Mark o p → jetOrder (-(n:ℤ)) T) := by
  constructor
  · intro a b
    have v : jetOrder 0 (V o p) :=
      jetOrder_sub (jetOrder_mul a (regularD b)) (jetOrder_mul b (regularD a))
    simpa using finiteTerm hn c hx hy a b v
  intro h
  obtain ⟨a,b,v,_⟩ := markBounds h
  simpa using finiteTerm hn c hx hy a b (lower v (by decide))

#print axioms clearSecond
#print axioms finiteTerm
#print axioms finiteOrders
end Conjectures.Erdos.P931.FourThree
