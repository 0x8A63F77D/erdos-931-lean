module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU12SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU12Helpers

theorem lChk_12_0 :
    ((List.range 4).all fun off => checkLRowAt_12 (175 + off)) = true := by decide +kernel
theorem luChk_12_0 :
    ((List.range 4).all fun off => checkLURowAt_12 (175 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_12 175 4 (by decide +kernel)


end SplitLU12Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
