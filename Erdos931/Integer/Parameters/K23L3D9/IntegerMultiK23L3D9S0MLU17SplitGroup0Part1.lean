module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU17SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU17Helpers

theorem lChk_17_0_part1 :
    ((List.range 2).all fun off => checkLRowAt_17 (203 + off)) = true := by decide +kernel
theorem luChk_17_0_part1 :
    ((List.range 2).all fun off => checkLURowAt_17 (203 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_17 203 2 (by decide +kernel)

end SplitLU17Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
