module
public import Erdos931.Integer.Parameters.K13L4D4.IntegerK13L4D4Shard20Kernel0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L4D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 13 4 4 1009 where
  n := 4
  N := 78
  R := 74
  free := 4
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
  W := 19
  hw := by decide
  budget := by decide
  lo := -12
  hi := 4
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 78) :=
  topIndices Finset.univ 13 4 4 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 19
theorem top_ok : topColumns=({9,15,17,25,29,39,45,47,55,59,69,75,77}:Finset (Fin 78)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK13L4D4
