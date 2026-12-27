module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU18SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU18Helpers

theorem lChk_18_1 :
    ((List.range 1).all fun off => checkLRowAt_18 (209 + off)) = true := by decide +kernel
theorem luChk_18_1 :
    ((List.range 1).all fun off => checkLURowAt_18 (209 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_18 209 1 (by decide +kernel)


end SplitLU18Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
