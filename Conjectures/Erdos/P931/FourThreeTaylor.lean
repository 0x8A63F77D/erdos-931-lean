module
public import Conjectures.Erdos.P931.FourThreeMarks

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] [CharZero K]

structure Index where
  r : ℕ
  d : ℕ
  c : ℕ
  f : ℕ

def shifted (s : Finset Index) (w : Index → K) (X Y a b : LS K) :=
  ∑ i ∈ s, seriesConstant (w i) * (X^i.r * Y^i.d * a^i.c * b^i.f)

theorem sharedSum (o p X Y : LS K) (η μ : K) (he : η ≠ 0) (hl : μ ≠ 0)
    (g x y : ℕ) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (ho : jetOrder (-1) o) (hp : jetOrder (-1) p)
    (oa : o.coeff (-1) = (g:K)*x/η) (pb : p.coeff (-1) = (g:K)*y/μ)
    (hX : jetOrder ((g:ℤ)*x) X) (hY : jetOrder ((g:ℤ)*y) Y)
    (n A B : ℕ) (s : Finset Index) (w : Index → K)
    (hs : ∀ i ∈ s, i.c+3*i.f ≤ n)
    (ht : ∀ i ∈ s, i.c+2*i.f+(A+i.r)*x+(B+i.d)*y < n → w i = 0) :
    let a := R o p - seriesConstant ((y:K)*η/(x*μ))
    let b := S o p - seriesConstant (η/x) * a
    jetOrder (-(A:ℤ)*(g*x)-B*(g*y)) (o^n * shifted s w X Y a b) := by
  obtain ⟨ha,hb⟩ := reducedCentre o p η μ he hl g x y hg hx hy ho hp oa pb
  dsimp only
  rw [show -(A:ℤ)*(g*x)-B*(g*y) =
    (n:ℤ)*(-1)+(n-A*(g*x)-B*(g*y)) by ring]
  apply jetOrder_mul (power ho n)
  apply sumOrder
  intro i hi
  by_cases e : i.c+2*i.f+(A+i.r)*x+(B+i.d)*y < n
  · rw [ht i hi e]
    simp only [seriesConstant, map_zero, zero_mul]
    exact jetOrder_zero _
  have t := surviving (A := A) (B := B) (n := n) (by omega) (by positivity)
    (by exact_mod_cast hs i hi)
    (by exact_mod_cast (show n ≤ (A+i.r)*x+(B+i.d)*y+i.c+2*i.f by omega))
    hX hY ha hb i.r i.d i.c i.f rfl rfl rfl rfl
  simpa only [zero_add] using jetOrder_mul (seriesConstant_order (w i)) t

#print axioms sharedSum
end Conjectures.Erdos.P931.FourThree
