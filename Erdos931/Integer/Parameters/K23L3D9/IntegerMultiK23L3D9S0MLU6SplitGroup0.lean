module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU6SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU6Helpers

theorem lChk_6_0 :
    ((List.range 4).all fun off => checkLRowAt_6 (125 + off)) = true := by decide +kernel
theorem luChk_6_0 :
    ((List.range 4).all fun off => checkLURowAt_6 (125 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_6 125 4 (by decide +kernel)


end SplitLU6Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
