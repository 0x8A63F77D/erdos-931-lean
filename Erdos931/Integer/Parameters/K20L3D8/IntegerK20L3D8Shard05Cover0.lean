module
public import Erdos931.Integer.IntegerShardCover
public import Erdos931.Integer.Parameters.K20L3D8.IntegerK20L3D8Shard04CoverData

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK20L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem coverPart0 : coverChunk0.all (fun a : Need => decide (∀ j : Fin 96,(intEntry 20 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true :=
  IntegerShardCover.verify (by decide +kernel)
end
end Conjectures.Erdos.P931.IntegerK20L3D8
