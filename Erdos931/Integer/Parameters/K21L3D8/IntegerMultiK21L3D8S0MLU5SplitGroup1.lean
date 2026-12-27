module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU5SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU5Helpers

theorem lChk_5_1 :
    ((List.range 4).all fun off => checkLRowAt_5 (120 + off)) = true := by decide +kernel
theorem luChk_5_1 :
    ((List.range 4).all fun off => checkLURowAt_5 (120 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_5 120 4 (by decide +kernel)


end SplitLU5Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
