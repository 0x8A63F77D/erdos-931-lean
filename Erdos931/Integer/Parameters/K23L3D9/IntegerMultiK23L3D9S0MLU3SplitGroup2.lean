module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU3SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU3Helpers

theorem lChk_3_2 :
    ((List.range 4).all fun off => checkLRowAt_3 (93 + off)) = true := by decide +kernel
theorem luChk_3_2 :
    ((List.range 4).all fun off => checkLURowAt_3 (93 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 93 4 (by decide +kernel)


end SplitLU3Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
