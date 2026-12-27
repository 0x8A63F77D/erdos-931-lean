module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU4SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU4Helpers

theorem lChk_4_2 :
    ((List.range 4).all fun off => checkLRowAt_4 (111 + off)) = true := by decide +kernel
theorem luChk_4_2 :
    ((List.range 4).all fun off => checkLURowAt_4 (111 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_4 111 4 (by decide +kernel)


end SplitLU4Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
