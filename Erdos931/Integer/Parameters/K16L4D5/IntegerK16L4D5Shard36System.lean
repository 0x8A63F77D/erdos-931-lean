module
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5Shard34Kernel4

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 16 4 5 1009 where
  n := 4
  N := 102
  R := 96
  free := 6
  A := 1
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
  W := 24
  hw := by decide
  budget := by decide
  lo := -12
  hi := 4
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 102) :=
  topIndices Finset.univ 16 4 5 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 24
theorem top_ok : topColumns=({12,20,23,33,38,51,59,62,72,77,90,98,101}:Finset (Fin 102)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK16L4D5
