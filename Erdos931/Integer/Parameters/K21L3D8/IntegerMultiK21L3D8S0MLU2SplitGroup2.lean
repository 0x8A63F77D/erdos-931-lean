module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU2SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU2Helpers

theorem lChk_2_2 :
    ((List.range 6).all fun off => checkLRowAt_2 (76 + off)) = true := by decide +kernel
theorem luChk_2_2 :
    ((List.range 6).all fun off => checkLURowAt_2 (76 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 76 6 (by decide +kernel)


end SplitLU2Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
