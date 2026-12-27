module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU17SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU17Helpers

theorem lChk_17_0_part0 :
    ((List.range 2).all fun off => checkLRowAt_17 (201 + off)) = true := by decide +kernel
theorem luChk_17_0_part0 :
    ((List.range 2).all fun off => checkLURowAt_17 (201 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_17 201 2 (by decide +kernel)

end SplitLU17Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
