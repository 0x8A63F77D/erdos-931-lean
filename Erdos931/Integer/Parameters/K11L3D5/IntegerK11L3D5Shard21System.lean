module
public import Erdos931.Integer.Parameters.K11L3D5.IntegerK11L3D5Shard19Kernel0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK11L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 11 3 5 1009 where
  n := 5
  N := 54
  R := 52
  free := 2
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
  W := 12
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 54) :=
  topIndices Finset.univ 11 3 5 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 12
theorem top_ok : topColumns=({6,8,15,17,24,26,33,35,42,44,51,53}:Finset (Fin 54)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK11L3D5
