module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU10SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU10Helpers

theorem lChk_10_1 :
    ((List.range 3).all fun off => checkLRowAt_10 (167 + off)) = true := by decide +kernel
theorem luChk_10_1 :
    ((List.range 3).all fun off => checkLURowAt_10 (167 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_10 167 3 (by decide +kernel)


end SplitLU10Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
