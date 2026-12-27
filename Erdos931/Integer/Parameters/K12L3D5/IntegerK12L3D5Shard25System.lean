module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard23Kernel4

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 12 3 5 1009 where
  n := 5
  N := 60
  R := 54
  free := 6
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
  W := 16
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 60) :=
  topIndices Finset.univ 12 3 5 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 16
theorem top_ok : topColumns=({8,12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK12L3D5
