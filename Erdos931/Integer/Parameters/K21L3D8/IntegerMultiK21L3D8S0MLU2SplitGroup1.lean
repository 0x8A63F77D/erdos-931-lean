module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU2SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU2Helpers

theorem lChk_2_1 :
    ((List.range 6).all fun off => checkLRowAt_2 (70 + off)) = true := by decide +kernel
theorem luChk_2_1 :
    ((List.range 6).all fun off => checkLURowAt_2 (70 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 70 6 (by decide +kernel)


end SplitLU2Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
