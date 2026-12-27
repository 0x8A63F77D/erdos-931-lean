module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU7SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU7Helpers

theorem lChk_7_0 :
    ((List.range 4).all fun off => checkLRowAt_7 (142 + off)) = true := by decide +kernel
theorem luChk_7_0 :
    ((List.range 4).all fun off => checkLURowAt_7 (142 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_7 142 4 (by decide +kernel)


end SplitLU7Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
