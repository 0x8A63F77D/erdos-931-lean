module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU19SplitShared

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU19Helpers

theorem lChk_19_0_part0 :
    ((List.range 2).all fun off => checkLRowAt_19 (210 + off)) = true := by decide +kernel
theorem luChk_19_0_part0 :
    ((List.range 2).all fun off => checkLURowAt_19 (210 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_19 210 2 (by decide +kernel)

end SplitLU19Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
