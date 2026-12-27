module
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3Shard19Kernel0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def system : MonomialSystem 10 4 3 1009 where
  n := 4
  N := 63
  R := 60
  free := 3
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
  W := 14
  hw := by decide
  budget := by decide
  lo := -12
  hi := 4
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 63) :=
  topIndices Finset.univ 10 4 3 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 14
theorem top_ok : topColumns=({7,12,14,20,23,31,36,38,44,47,55,60,62}:Finset (Fin 63)) := by decide +kernel

end
end Conjectures.Erdos.P931.IntegerK10L4D3
