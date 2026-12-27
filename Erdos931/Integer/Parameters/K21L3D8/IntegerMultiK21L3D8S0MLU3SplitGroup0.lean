module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU3SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU3Helpers

theorem lChk_3_0 :
    ((List.range 5).all fun off => checkLRowAt_3 (85 + off)) = true := by decide +kernel
theorem luChk_3_0 :
    ((List.range 5).all fun off => checkLURowAt_3 (85 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 85 5 (by decide +kernel)


end SplitLU3Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
