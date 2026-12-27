module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU12SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU12Helpers

theorem lChk_12_1 :
    ((List.range 1).all fun off => checkLRowAt_12 (179 + off)) = true := by decide +kernel
theorem luChk_12_1 :
    ((List.range 1).all fun off => checkLURowAt_12 (179 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_12 179 1 (by decide +kernel)


end SplitLU12Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
