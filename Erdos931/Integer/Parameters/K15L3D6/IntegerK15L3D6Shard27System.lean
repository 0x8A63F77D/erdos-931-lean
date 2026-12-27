module
public import Erdos931.Integer.Parameters.K15L3D6.IntegerK15L3D6Shard23Kernel4

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK15L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 15 3 6 1009 where
  n := 5
  N := 78
  R := 70
  free := 8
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

def topColumns : Finset (Fin 78) :=
  topIndices Finset.univ 15 3 6 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 22
theorem top_ok : topColumns=({11,17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK15L3D6
