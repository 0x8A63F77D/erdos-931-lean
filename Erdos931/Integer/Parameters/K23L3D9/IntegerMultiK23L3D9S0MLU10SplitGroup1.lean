module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU10SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU10Helpers

theorem lChk_10_1 :
    ((List.range 3).all fun off => checkLRowAt_10 (166 + off)) = true := by decide +kernel
theorem luChk_10_1 :
    ((List.range 3).all fun off => checkLURowAt_10 (166 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_10 166 3 (by decide +kernel)


end SplitLU10Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
