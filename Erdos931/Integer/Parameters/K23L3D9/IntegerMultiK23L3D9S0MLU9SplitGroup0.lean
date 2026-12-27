module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU9SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU9Helpers

theorem lChk_9_0 :
    ((List.range 4).all fun off => checkLRowAt_9 (155 + off)) = true := by decide +kernel
theorem luChk_9_0 :
    ((List.range 4).all fun off => checkLURowAt_9 (155 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_9 155 4 (by decide +kernel)


end SplitLU9Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
