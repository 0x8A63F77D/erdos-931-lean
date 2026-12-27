module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU8SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU8Helpers

theorem lChk_8_0 :
    ((List.range 4).all fun off => checkLRowAt_8 (151 + off)) = true := by decide +kernel
theorem luChk_8_0 :
    ((List.range 4).all fun off => checkLURowAt_8 (151 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_8 151 4 (by decide +kernel)


end SplitLU8Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
