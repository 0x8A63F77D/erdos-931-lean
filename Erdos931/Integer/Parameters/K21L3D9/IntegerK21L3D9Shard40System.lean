module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard37Kernel8

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 21 3 9 1009 where
  n := 5
  N := 108
  R := 97
  free := 11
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
  W := 30
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 108) :=
  topIndices Finset.univ 21 3 9 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 30
theorem top_ok : topColumns=({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK21L3D9
