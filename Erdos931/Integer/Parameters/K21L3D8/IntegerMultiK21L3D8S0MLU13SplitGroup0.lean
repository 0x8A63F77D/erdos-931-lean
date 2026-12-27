module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU13SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU13Helpers

theorem lChk_13_0 :
    ((List.range 4).all fun off => checkLRowAt_13 (183 + off)) = true := by decide +kernel
theorem luChk_13_0 :
    ((List.range 4).all fun off => checkLURowAt_13 (183 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_13 183 4 (by decide +kernel)


end SplitLU13Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
