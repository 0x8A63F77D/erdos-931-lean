module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU6SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU6Helpers

theorem lChk_6_0 :
    ((List.range 4).all fun off => checkLRowAt_6 (129 + off)) = true := by decide +kernel
theorem luChk_6_0 :
    ((List.range 4).all fun off => checkLURowAt_6 (129 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_6 129 4 (by decide +kernel)


end SplitLU6Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
