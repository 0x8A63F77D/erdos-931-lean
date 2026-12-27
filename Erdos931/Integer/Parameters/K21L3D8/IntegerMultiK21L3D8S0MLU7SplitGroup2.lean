module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU7SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU7Helpers

theorem lChk_7_2 :
    ((List.range 1).all fun off => checkLRowAt_7 (150 + off)) = true := by decide +kernel
theorem luChk_7_2 :
    ((List.range 1).all fun off => checkLURowAt_7 (150 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_7 150 1 (by decide +kernel)


end SplitLU7Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
