module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU11SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU11Helpers

theorem lChk_11_1 :
    ((List.range 3).all fun off => checkLRowAt_11 (174 + off)) = true := by decide +kernel
theorem luChk_11_1 :
    ((List.range 3).all fun off => checkLURowAt_11 (174 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_11 174 3 (by decide +kernel)


end SplitLU11Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
