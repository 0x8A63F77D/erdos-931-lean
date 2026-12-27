module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU14SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU14Helpers

theorem lChk_14_0 :
    ((List.range 4).all fun off => checkLRowAt_14 (186 + off)) = true := by decide +kernel
theorem luChk_14_0 :
    ((List.range 4).all fun off => checkLURowAt_14 (186 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_14 186 4 (by decide +kernel)


end SplitLU14Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
