module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU5SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU5Helpers

theorem lChk_5_1 :
    ((List.range 4).all fun off => checkLRowAt_5 (119 + off)) = true := by decide +kernel
theorem luChk_5_1 :
    ((List.range 4).all fun off => checkLURowAt_5 (119 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_5 119 4 (by decide +kernel)


end SplitLU5Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
