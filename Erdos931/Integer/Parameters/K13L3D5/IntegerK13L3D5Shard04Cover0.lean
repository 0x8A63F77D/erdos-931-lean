module
public import Erdos931.Integer.IntegerShardCover
public import Erdos931.Integer.Parameters.K13L3D5.IntegerK13L3D5Shard03CoverData

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem coverPart0 : coverChunk0.all (fun a : Need => decide (∀ j : Fin 60,(intEntry 13 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true :=
  IntegerShardCover.verify (by decide +kernel)
theorem coverPart1 : coverChunk1.all (fun a : Need => decide (∀ j : Fin 60,(intEntry 13 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true :=
  IntegerShardCover.verify (by decide +kernel)
end
end Conjectures.Erdos.P931.IntegerK13L3D5
