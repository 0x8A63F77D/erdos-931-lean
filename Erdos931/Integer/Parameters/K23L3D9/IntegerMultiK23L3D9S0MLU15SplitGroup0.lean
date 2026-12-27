module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU15SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU15Helpers

theorem lChk_15_0 :
    ((List.range 4).all fun off => checkLRowAt_15 (191 + off)) = true := by decide +kernel
theorem luChk_15_0 :
    ((List.range 4).all fun off => checkLURowAt_15 (191 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_15 191 4 (by decide +kernel)


end SplitLU15Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
