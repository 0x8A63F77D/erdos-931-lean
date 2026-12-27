module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard40Kernel12

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 19 3 8 1009 where
  n := 5
  N := 102
  R := 88
  free := 14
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
  W := 28
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 102) :=
  topIndices Finset.univ 19 3 8 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 28
theorem top_ok : topColumns=({14,21,35,41,54,59,71,75,86,89,99,101}:Finset (Fin 102)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK19L3D8
