module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU8SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU8Helpers

theorem lChk_8_1 :
    ((List.range 4).all fun off => checkLRowAt_8 (151 + off)) = true := by decide +kernel
theorem luChk_8_1 :
    ((List.range 4).all fun off => checkLURowAt_8 (151 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_8 151 4 (by decide +kernel)


end SplitLU8Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
