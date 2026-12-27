module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU7SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU7Helpers

theorem lChk_7_1 :
    ((List.range 4).all fun off => checkLRowAt_7 (137 + off)) = true := by decide +kernel
theorem luChk_7_1 :
    ((List.range 4).all fun off => checkLURowAt_7 (137 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_7 137 4 (by decide +kernel)


end SplitLU7Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
