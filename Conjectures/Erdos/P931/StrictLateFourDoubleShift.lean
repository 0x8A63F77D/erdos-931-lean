module
public import Conjectures.Erdos.P931.StrictLateFourUpperFiltration

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def strictLateFourDoubleShift (e : ℕ) (h a b : K) (p : Fin 14→K[X]) : Fin 14→K[X] :=
  fun i=>strictShiftLayer e (strictLateFourS i) h a b (p i)

theorem strictLateFour_shiftLayer_eval (e s : ℕ) (h a b x : K) (p : K[X]) :
    (strictShiftLayer e s h a b p).eval x =
      (x-b)^(e-s)*(x-a)^s*p.eval (x+h)-(x-b)^e*p.eval x := by
  simp [strictShiftLayer,taylor_apply]

theorem strictLateFour_shiftLayer_deriv_eval (e s : ℕ) (h a b x : K) (p : K[X]) :
    (strictShiftLayer e s h a b p).derivative.eval x =
      ((e-s:ℕ):K)*(x-b)^(e-s-1)*(x-a)^s*p.eval (x+h) +
      (s:K)*(x-b)^(e-s)*(x-a)^(s-1)*p.eval (x+h) +
      (x-b)^(e-s)*(x-a)^s*p.derivative.eval (x+h) -
      (e:K)*(x-b)^(e-1)*p.eval x - (x-b)^e*p.derivative.eval x := by
  simp only [strictShiftLayer, derivative_sub, derivative_mul, derivative_pow,
    derivative_X, derivative_C, sub_zero, mul_one,taylor_apply,derivative_comp,
    derivative_add,add_zero,eval_sub,eval_add,eval_mul,eval_one,eval_pow,eval_X,
    eval_C,eval_comp]
  ring

theorem strictLateFour_shift_cap (e j k M D : ℕ) (he : 7≤e)
    (h a b : K) (p : Fin 14→K[X])
    (hp : p∈strictRows_cap (K:=K) (fun i=>strictLateFourCap k M D i-(j+e-1))) :
    strictLateFourDoubleShift e h a b p∈strictRows_cap
      (fun i=>strictLateFourCap k M D i-j) := by
  intro i r hr
  by_cases hz : p i=0
  · simp [strictLateFourDoubleShift,strictShiftLayer,hz]
  · have hc : strictLateFourCap k M D i-(j+e-1)≠0 := by
      intro hd
      have hh := hp i (p i).natDegree (by change strictLateFourCap k M D i-(j+e-1)≤_; rw [hd]; exact Nat.zero_le _)
      rw [coeff_natDegree,leadingCoeff_eq_zero] at hh
      exact hz hh
    have hd := strictRows_cap_natDegree _ p hp i
    have ht : (p i).natDegree+e≤r := by
      change strictLateFourCap k M D i-j≤r at hr
      omega
    have hs : strictLateFourS i≤e := by unfold strictLateFourS; have := i.isLt; omega
    apply coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le (strictShiftLayer_degree e (strictLateFourS i) hs h a b (p i) hz)
      (by exact_mod_cast ht)

theorem strictLateFour_power_scale (e s : ℕ) (hs : s≤e) (A B z : K) (hB : B≠0) :
    B^(e-s)*A^s*z^s=B^e*((A/B)*z)^s := by
  rw [mul_pow,div_pow,show B^e=B^(e-s)*B^s by rw [←pow_add,Nat.sub_add_cancel hs]]
  field_simp

theorem strictLateFour_Zscale (e s : ℕ) (hs : s≤e) (A B z : K) (hB : B≠0) :
    B^(e-s)*A^s*((s:K)*z^(s-1))=
      B^e*(A/B)*((s:K)*((A/B)*z)^(s-1)) := by
  cases s with
  | zero => simp
  | succ s =>
    have hh := strictLateFour_power_scale e (s+1) hs A B (1:K) hB
    simp only [one_pow,mul_one] at hh
    simp only [Nat.succ_sub_one]
    rw [mul_pow]
    calc
      _ = (B^(e-(s+1))*A^(s+1))*(s+1:ℕ)*z^s := by push_cast; ring
      _ = B^e*(A/B)^(s+1)*(s+1:ℕ)*z^s := by
        rw [hh]
      _ = _ := by push_cast; rw [pow_succ]; ring

theorem strictLateFour_Xscale (e s : ℕ) (hs : s<e) (A B z : K) (hB : B≠0) :
    (((e-s:ℕ):K)*B^(e-s-1)*A^s+(s:K)*B^(e-s)*A^(s-1))*z^s =
      (e:K)*B^(e-1)*((A/B)*z)^s+
        B^(e-2)*(B-A)*z*((s:K)*((A/B)*z)^(s-1)) := by
  have h1 := strictLateFour_power_scale (e-1) s (by omega) A B z hB
  rw [show e-s-1=e-1-s by omega,add_mul]
  rw [show ((e-s:ℕ):K)*B^(e-1-s)*A^s*z^s=
       ((e-s:ℕ):K)*(B^(e-1-s)*A^s*z^s) by ring,h1]
  cases s with
  | zero => simp
  | succ s =>
    have h2 := strictLateFour_power_scale (e-2) s (by omega) A B z hB
    rw [show e-(s+1)=e-2-s+1 by omega, pow_succ B]
    simp only [Nat.succ_sub_one, pow_succ z, pow_succ ((A/B)*z)]
    rw [show (↑(s+1):K)*(B^(e-2-s)*B)*A^s*(z^s*z)=
      (↑(s+1):K)*B*z*(B^(e-2-s)*A^s*z^s) by ring,h2]
    rw [show e-1=e-2+1 by omega,pow_succ B]
    push_cast [Nat.cast_sub (show s+1≤e by omega)]
    have ht : (↑(e-2-s):K)+(s:K)+2=(e:K) := by
      simpa only [Nat.cast_add,Nat.cast_ofNat] using congrArg (fun n:ℕ=>(n:K)) (show e-2-s+s+2=e by omega)
    rw [show (↑(e-2-s):K)=(e:K)-(s:K)-2 by linear_combination ht]
    field_simp
    ring

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFour_shiftLayer_eval
#print axioms Conjectures.Erdos.P931.strictLateFour_shiftLayer_deriv_eval
#print axioms Conjectures.Erdos.P931.strictLateFour_shift_cap
#print axioms Conjectures.Erdos.P931.strictLateFour_power_scale
#print axioms Conjectures.Erdos.P931.strictLateFour_Zscale
#print axioms Conjectures.Erdos.P931.strictLateFour_Xscale
