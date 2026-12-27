module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU16SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU16Helpers

theorem lChk_16_1 :
    ((List.range 1).all fun off => checkLRowAt_16 (200 + off)) = true := by decide +kernel
theorem luChk_16_1 :
    ((List.range 1).all fun off => checkLURowAt_16 (200 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_16 200 1 (by decide +kernel)


end SplitLU16Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
