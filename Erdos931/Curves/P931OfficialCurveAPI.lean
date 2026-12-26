module
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Places
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorTheory
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightMachine
public import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimate
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification
public import OAI.NumberTheory.Vojta.Unbounded.Four.TripleBound
public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.DegreeEstimate
public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ThreeTerms

/-! Consume the actual upstream curve sufficiency theorem, discharging
its Triple, FunctionFieldTheory and HeightMachine interfaces with the
official proved declarations. This is not yet an integral-point
Sufficiency specialization. -/

public section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.Four

theorem actualSufficiency : Sufficiency := by
  let : FunctionFieldTheory := functionFieldTheory
  let : HeightMachine := heightMachine
  have tr : Triple := triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound (n := 2) le_rfl))
  exact suff tr

end P931.UpstreamCurve

#print axioms OAI.NumberTheory.Vojta.Unbounded.Four.functionFieldTheory
#print axioms OAI.NumberTheory.Vojta.Unbounded.Four.heightMachine
#print axioms OAI.NumberTheory.Vojta.Unbounded.Four.Curve.exists_lift
#print axioms OAI.NumberTheory.Vojta.Unbounded.Four.generic_fiber
#print axioms OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.exists_line
#print axioms OAI.NumberTheory.Vojta.Unbounded.Four.suff
#print axioms P931.UpstreamCurve.actualSufficiency
