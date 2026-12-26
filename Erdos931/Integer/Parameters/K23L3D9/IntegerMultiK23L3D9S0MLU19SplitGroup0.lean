module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU19SplitGroup0Part0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU19SplitGroup0Part1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

namespace SplitLU19Helpers

theorem lChk_19_0 :
    ((List.range 4).all fun off => checkLRowAt_19 (210 + off)) = true := by
  apply List.all_eq_true.mpr
  intro off hoff
  rw [List.mem_range] at hoff
  by_cases h : off < 2
  · exact List.all_eq_true.mp lChk_19_0_part0 off (List.mem_range.mpr h)
  · have hc := List.all_eq_true.mp lChk_19_0_part1 (off - 2)
      (List.mem_range.mpr (by omega))
    rw [show 212 + (off - 2) = 210 + off by omega] at hc
    exact hc
theorem luChk_19_0 :
    ((List.range 4).all fun off => checkLURowAt_19 (210 + off)) = true := by
  apply List.all_eq_true.mpr
  intro off hoff
  rw [List.mem_range] at hoff
  by_cases h : off < 2
  · exact List.all_eq_true.mp luChk_19_0_part0 off (List.mem_range.mpr h)
  · have hc := List.all_eq_true.mp luChk_19_0_part1 (off - 2)
      (List.mem_range.mpr (by omega))
    rw [show 212 + (off - 2) = 210 + off by omega] at hc
    exact hc

end SplitLU19Helpers

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
