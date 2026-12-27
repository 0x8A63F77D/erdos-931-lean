module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU14SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU14Helpers

theorem lChk_14_1 :
    ((List.range 1).all fun off => checkLRowAt_14 (190 + off)) = true := by decide +kernel
theorem luChk_14_1 :
    ((List.range 1).all fun off => checkLURowAt_14 (190 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_14 190 1 (by decide +kernel)


end SplitLU14Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
