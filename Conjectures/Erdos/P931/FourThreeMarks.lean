module
public import Conjectures.Erdos.P931.FourThreeLocal

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] [CharZero K]

theorem reducedCentre (o p : LS K) (η μ : K) (he : η ≠ 0) (hl : μ ≠ 0)
    (g x y : ℕ) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (ho : jetOrder (-1) o) (hp : jetOrder (-1) p)
    (oa : o.coeff (-1) = (g:K)*x/η) (pb : p.coeff (-1) = (g:K)*y/μ) :
    let A := R o p - seriesConstant ((y:K)*η/(x*μ))
    jetOrder 1 A ∧ jetOrder (if (g:ℤ) = 1 then 2 else 1)
      (S o p - seriesConstant (η/x) * A) := by
  have gn : (g:K) ≠ 0 := by exact_mod_cast hg.ne'
  have xn : (x:K) ≠ 0 := by exact_mod_cast hx.ne'
  have yn : (y:K) ≠ 0 := by exact_mod_cast hy.ne'
  have h := shared o p _ _ (div_ne_zero (mul_ne_zero gn xn) he)
    (div_ne_zero (mul_ne_zero gn yn) hl) ho hp oa pb
  dsimp only at h ⊢
  rw [show (g:K)*y/μ/(g*x/η) = y*η/(x*μ) by field_simp] at h
  refine ⟨h.1, ?_⟩
  split
  · rename_i e
    have eq : g = 1 := by omega
    rw [show (1:K)/(g*x/η) = η/x by rw [eq]; push_cast; field_simp] at h
    exact h.2
  have q := jetOrder_mul (seriesConstant_order (1/((g:K)*x/η))) h.1
  have u := jetOrder_mul (seriesConstant_order (η/(x:K))) h.1
  simp only [zero_add] at q u
  have s := add (lower h.2 (by decide : (1:ℤ) ≤ 2)) q
  rw [sub_add_cancel] at s
  exact jetOrder_sub s u

theorem markResidue {X Q : LS K} {n : ℤ} (hn : 0 < n)
    (hx : jetOrder n X) (hc : X.coeff n ≠ 0)
    (hq : jetOrder 0 Q) (hu : Q.coeff 0 ≠ 0) :
    let o := LaurentSeries.derivative K X / (X*Q)
    jetOrder (-1) o ∧ o.coeff (-1) = (n:K)/Q.coeff 0 := by
  have h := logarithmicDerivative_root hn hx hc
  have nz : (LaurentSeries.derivative K X / X).coeff (-1) ≠ 0 := by
    rw [h.2]
    exact_mod_cast hn.ne'
  have q := coeff_div_at_bound h.1 hq nz hu
  rw [sub_zero,h.2] at q
  dsimp only
  rw [show LaurentSeries.derivative K X / (X*Q) =
    LaurentSeries.derivative K X / X / Q by simp only [div_eq_mul_inv, mul_inv, mul_assoc]]
  exact q

#print axioms markResidue
#print axioms reducedCentre
end Conjectures.Erdos.P931.FourThree
