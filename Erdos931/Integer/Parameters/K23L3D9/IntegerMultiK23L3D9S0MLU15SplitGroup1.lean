module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU15SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU15Helpers

theorem lChk_15_1 :
    ((List.range 1).all fun off => checkLRowAt_15 (195 + off)) = true := by decide +kernel
theorem luChk_15_1 :
    ((List.range 1).all fun off => checkLURowAt_15 (195 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_15 195 1 (by decide +kernel)


end SplitLU15Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
