module
public import Erdos931.Curves.P931OfficialCurveAPI

public section
noncomputable section
namespace P931.UpstreamCurve

open OAI.NumberTheory.Vojta.Unbounded.Four

@[expose] def integerK (x : ℤ) : K := algebraMap ℚ K (x : ℚ)

theorem integerK_injective : Function.Injective integerK := by
  intro x y h
  have h' : (x:ℚ) = (y:ℚ) := (FaithfulSMul.algebraMap_injective ℚ K) h
  exact_mod_cast h'

@[expose] def inputK (x : Fin 2 → ℤ) : Fin 2 → K := fun i => integerK (x i)

theorem inputK_injective : Function.Injective inputK := by
  intro x y h
  exact funext (fun i => integerK_injective (congrFun h i))

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.integerK_injective
#print axioms P931.UpstreamCurve.inputK_injective
