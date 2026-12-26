module
public import Conjectures.Erdos.P931.FiberNewtonTrace

/-!
# Residue identity at an actual marked point

The exchanged endpoint identity is a polynomial identity.  Comparing
the first nonzero powers of X-a yields the residue used by the first
trace formula. This compares genuine polynomial factors and derivatives,
not assumed local coefficients. The global endpoint identity is a
separate input, as in the manuscript.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.FiberNewtonTrace
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Evaluate the derivative of p=(X-C a)*q at a. -/
theorem derivative_eval_linear_factor (p q : K[X]) (a : K)
    (hp : p=(X-C a)*q) : p.derivative.eval a=q.eval a := by
  rw [hp,derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,
    eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]

/-- Exact local leading coefficient of the real endpoint identity.  No
simple-ramification assumption on G is needed for the computation. -/
theorem exchangedResidue (H L F G : K[X]) (a j i c : K)
    (hF0 : F-C j≠0) (hej : F.eval a=j)
    (hei : G.eval a=i) (hH : H.IsRoot j) (hL : L.IsRoot i)
    (hID : H.comp F=C c * L.comp G * X * F.derivative) :
    H.derivative.eval j =
      c * L.derivative.eval i * a *
        (rootMultiplicity a (F-C j):K) * G.derivative.eval a := by
  classical
  let e := rootMultiplicity a (F-C j)
  have hrootF : (F-C j).IsRoot a := by
    change (F-C j).eval a=0
    simp [hej]
  have he : 0<e := (rootMultiplicity_pos hF0).2 hrootF
  obtain ⟨n,hn⟩ : ∃ n : ℕ, e=n+1 := ⟨e-1,by omega⟩
  obtain ⟨Q,hQ,hQd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (F-C j) hF0 a
  change F-C j=(X-C a)^e*Q at hQ
  rw [hn] at hQ
  have hQeval : Q.eval a≠0 := by
    intro h
    exact hQd ((dvd_iff_isRoot).2 h)
  obtain ⟨R,hR⟩ := (dvd_iff_isRoot).2 (show (G-C i).IsRoot a by
    change (G-C i).eval a=0
    simp [hei])
  obtain ⟨A,hA⟩ := (dvd_iff_isRoot).2 hH
  obtain ⟨B,hB⟩ := (dvd_iff_isRoot).2 hL
  let Z : K[X] := X-C a
  have hFder : F.derivative = Z^n*(C ((n+1:ℕ):K)*Q+Z*Q.derivative) := by
    have hd := congrArg Polynomial.derivative hQ
    simp only [derivative_sub,derivative_C,sub_zero,derivative_mul,
      derivative_pow_succ,derivative_X,mul_one] at hd
    rw [hd]
    dsimp only [Z]
    rw [pow_succ]
    push_cast
    ring
  have hf : H.comp F = Z^(n+1)*(Q*A.comp F) := by
    rw [hA,mul_comp,sub_comp,X_comp,C_comp,hQ]
    dsimp only [Z]
    ring
  have hg : L.comp G = Z*(R*B.comp G) := by
    rw [hB,mul_comp,sub_comp,X_comp,C_comp,hR]
    dsimp only [Z]
    ring
  have hc : Z^(n+1)*(Q*A.comp F) =
      Z^(n+1)*(C c * (R*B.comp G)*X*(C ((n+1:ℕ):K)*Q+Z*Q.derivative)) := by
    rw [hf,hg,hFder] at hID
    rw [hID,pow_succ]
    ring
  have hz : Z^(n+1)≠0 := pow_ne_zero _ (X_sub_C_ne_zero a)
  have hl := mul_left_cancel₀ hz hc
  have hv := congrArg (Polynomial.eval a) hl
  simp only [eval_mul,eval_comp,hej,hei,eval_C,eval_X,eval_add,Z,eval_sub,
    sub_self,zero_mul,add_zero] at hv
  have hGder : G.derivative.eval a=R.eval a := by
    have h := derivative_eval_linear_factor (G-C i) R a hR
    simpa only [derivative_sub,derivative_C,sub_zero] using h
  have hAd := derivative_eval_linear_factor H A j hA
  have hBd := derivative_eval_linear_factor L B i hB
  rw [hAd,hBd,hGder]
  change A.eval j = c * B.eval i * a * (e:K) * R.eval a
  rw [hn]
  apply mul_left_cancel₀ hQeval
  calc
    _ = c*R.eval a*B.eval i*a*((n+1:ℕ):K)*Q.eval a := by
      linear_combination hv
    _ = _ := by ring

end
end Conjectures.Erdos.P931.FiberNewtonTrace

#print axioms Conjectures.Erdos.P931.FiberNewtonTrace.exchangedResidue
