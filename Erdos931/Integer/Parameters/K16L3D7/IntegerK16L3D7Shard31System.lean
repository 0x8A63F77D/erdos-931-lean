module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard27Kernel8

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 16 3 7 1009 where
  n := 5
  N := 84
  R := 72
  free := 12
  A := 2
  B := 1
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := comb
  cover := exactCover_ok
  pivot := pivot
  pivot_nonzero := det_nonzero_of_mod_inverse 1009 (pivotBlock rowMatrix pivot) inverse inverse_ok
  W := 22
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 84) :=
  topIndices Finset.univ 16 3 7 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 22
theorem top_ok : topColumns=({11,16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK16L3D7
