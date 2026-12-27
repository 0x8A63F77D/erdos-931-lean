module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU13SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU13Helpers

theorem lChk_13_0 :
    ((List.range 4).all fun off => checkLRowAt_13 (180 + off)) = true := by decide +kernel
theorem luChk_13_0 :
    ((List.range 4).all fun off => checkLURowAt_13 (180 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_13 180 4 (by decide +kernel)


end SplitLU13Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
