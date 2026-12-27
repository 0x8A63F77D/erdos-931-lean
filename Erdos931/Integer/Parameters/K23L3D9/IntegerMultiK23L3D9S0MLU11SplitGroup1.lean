module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU11SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU11Helpers

theorem lChk_11_1 :
    ((List.range 2).all fun off => checkLRowAt_11 (173 + off)) = true := by decide +kernel
theorem luChk_11_1 :
    ((List.range 2).all fun off => checkLURowAt_11 (173 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_11 173 2 (by decide +kernel)


end SplitLU11Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
