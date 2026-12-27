module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU12SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU12Helpers

theorem lChk_12_1 :
    ((List.range 2).all fun off => checkLRowAt_12 (181 + off)) = true := by decide +kernel
theorem luChk_12_1 :
    ((List.range 2).all fun off => checkLURowAt_12 (181 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_12 181 2 (by decide +kernel)


end SplitLU12Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
