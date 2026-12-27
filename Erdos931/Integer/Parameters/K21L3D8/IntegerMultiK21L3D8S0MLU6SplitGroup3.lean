module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU6SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU6Helpers

theorem lChk_6_3 :
    ((List.range 1).all fun off => checkLRowAt_6 (141 + off)) = true := by decide +kernel
theorem luChk_6_3 :
    ((List.range 1).all fun off => checkLURowAt_6 (141 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_6 141 1 (by decide +kernel)


end SplitLU6Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
