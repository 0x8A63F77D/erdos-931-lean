module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU1SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU1Helpers

theorem lChk_1_1 :
    ((List.range 8).all fun off => checkLRowAt_1 (40 + off)) = true := by decide +kernel
theorem luChk_1_1 :
    ((List.range 8).all fun off => checkLURowAt_1 (40 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 40 8 (by decide +kernel)


end SplitLU1Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
