module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU2SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU2Helpers

theorem lChk_2_3 :
    ((List.range 3).all fun off => checkLRowAt_2 (82 + off)) = true := by decide +kernel
theorem luChk_2_3 :
    ((List.range 3).all fun off => checkLURowAt_2 (82 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 82 3 (by decide +kernel)


end SplitLU2Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
