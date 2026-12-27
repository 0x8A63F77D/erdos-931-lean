module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU9SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU9Helpers

theorem lChk_9_1 :
    ((List.range 2).all fun off => checkLRowAt_9 (161 + off)) = true := by decide +kernel
theorem luChk_9_1 :
    ((List.range 2).all fun off => checkLURowAt_9 (161 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_9 161 2 (by decide +kernel)


end SplitLU9Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
