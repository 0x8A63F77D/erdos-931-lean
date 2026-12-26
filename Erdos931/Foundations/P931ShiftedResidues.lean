module
public import Erdos931.Curves.P931CurveMarks
public import Erdos931.Arithmetic.P931CurveIntegralRadical
import Mathlib.Tactic.FinCases

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four

theorem actual_shifted_residues {F : Type} [Field F] [Algebra K F] [IsCurve F]
    (P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F) (x y : F) (a b u v : ℤ)
    (hx : P.Reg x) (hy : P.Reg y) (hxu : P.res x = integerK u) (hyv : P.res y = integerK v) :
    P.res ∘ shiftedTuple x y (integerK a) (integerK b) =
      (fun i => integerK (intTuple (u-a) (v-b) i)) := by
  let : FunctionFieldTheory := functionFieldTheory
  funext i
  fin_cases i
  · simp [shiftedTuple,intTuple,integerK]
  · change P.res (x-algebraMap K F (integerK a)) = integerK (u-a)
    rw [P.res_sub hx (P.reg_algebraMap _),hxu,P.res_algebraMap]
    simp [integerK]
  · change P.res (y-algebraMap K F (integerK b)) = integerK (v-b)
    rw [P.res_sub hy (P.reg_algebraMap _),hyv,P.res_algebraMap]
    simp [integerK]
  · simp [shiftedTuple,intTuple,integerK]

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.actual_shifted_residues
