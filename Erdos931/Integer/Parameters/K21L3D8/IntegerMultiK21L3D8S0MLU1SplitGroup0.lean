module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU1SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU1Helpers

theorem lChk_1_0 :
    ((List.range 8).all fun off => checkLRowAt_1 (32 + off)) = true := by decide +kernel
theorem luChk_1_0 :
    ((List.range 8).all fun off => checkLURowAt_1 (32 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 32 8 (by decide +kernel)


end SplitLU1Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
