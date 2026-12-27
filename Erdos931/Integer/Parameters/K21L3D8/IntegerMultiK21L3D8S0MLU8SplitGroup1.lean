module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU8SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU8Helpers

theorem lChk_8_1 :
    ((List.range 2).all fun off => checkLRowAt_8 (155 + off)) = true := by decide +kernel
theorem luChk_8_1 :
    ((List.range 2).all fun off => checkLURowAt_8 (155 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_8 155 2 (by decide +kernel)


end SplitLU8Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
