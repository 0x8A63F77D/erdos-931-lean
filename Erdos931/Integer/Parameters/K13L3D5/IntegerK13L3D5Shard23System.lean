module
public import Erdos931.Integer.Parameters.K13L3D5.IntegerK13L3D5Shard19Kernel0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 13 3 5 1009 where
  n := 5
  N := 60
  R := 56
  free := 4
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
  W := 19
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 60) :=
  topIndices Finset.univ 13 3 5 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 19
theorem top_ok : topColumns=({9,14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK13L3D5
