module
public import Erdos931.FiveThree.Case12.FiveThreeCase12Check0
public import Erdos931.FiveThree.Case12.FiveThreeCase12Check1
public import Erdos931.FiveThree.Case12.FiveThreeCase12Check2
public import Erdos931.FiveThree.Case12.FiveThreeCase12Check3
public import Erdos931.FiveThree.Case12.FiveThreeCase12Check4
public import Erdos931.FiveThree.Case12.FiveThreeCase12Check5

@[expose] public section

/-!
# Verified Case 12 (`(9/4, 5/2)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 6 kernel-checked mod-1009 inverse chunks (372×372,
`B=30`-bit limbs) with `FiveThreeGenBridge`, `FiveThreeFirstOrder`,
and `FiveThreeWeights`. Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case12MRows_0 : List (List ℕ) := [
  case12MRow_0, case12MRow_1, case12MRow_2, case12MRow_3, case12MRow_4, case12MRow_5, case12MRow_6, case12MRow_7,
  case12MRow_8, case12MRow_9, case12MRow_10, case12MRow_11, case12MRow_12, case12MRow_13, case12MRow_14, case12MRow_15,
  case12MRow_16, case12MRow_17, case12MRow_18, case12MRow_19, case12MRow_20, case12MRow_21, case12MRow_22, case12MRow_23,
  case12MRow_24, case12MRow_25, case12MRow_26, case12MRow_27, case12MRow_28, case12MRow_29, case12MRow_30, case12MRow_31,
  case12MRow_32, case12MRow_33, case12MRow_34, case12MRow_35, case12MRow_36, case12MRow_37, case12MRow_38, case12MRow_39,
  case12MRow_40, case12MRow_41, case12MRow_42, case12MRow_43, case12MRow_44, case12MRow_45, case12MRow_46, case12MRow_47,
  case12MRow_48, case12MRow_49, case12MRow_50, case12MRow_51, case12MRow_52, case12MRow_53, case12MRow_54, case12MRow_55,
  case12MRow_56, case12MRow_57, case12MRow_58, case12MRow_59, case12MRow_60, case12MRow_61
]
private theorem case12MRows_0_len : case12MRows_0.length = 62 := by simp only [case12MRows_0, List.length_cons, List.length_nil]

private def case12MRows_1 : List (List ℕ) := [
  case12MRow_62, case12MRow_63, case12MRow_64, case12MRow_65, case12MRow_66, case12MRow_67, case12MRow_68, case12MRow_69,
  case12MRow_70, case12MRow_71, case12MRow_72, case12MRow_73, case12MRow_74, case12MRow_75, case12MRow_76, case12MRow_77,
  case12MRow_78, case12MRow_79, case12MRow_80, case12MRow_81, case12MRow_82, case12MRow_83, case12MRow_84, case12MRow_85,
  case12MRow_86, case12MRow_87, case12MRow_88, case12MRow_89, case12MRow_90, case12MRow_91, case12MRow_92, case12MRow_93,
  case12MRow_94, case12MRow_95, case12MRow_96, case12MRow_97, case12MRow_98, case12MRow_99, case12MRow_100, case12MRow_101,
  case12MRow_102, case12MRow_103, case12MRow_104, case12MRow_105, case12MRow_106, case12MRow_107, case12MRow_108, case12MRow_109,
  case12MRow_110, case12MRow_111, case12MRow_112, case12MRow_113, case12MRow_114, case12MRow_115, case12MRow_116, case12MRow_117,
  case12MRow_118, case12MRow_119, case12MRow_120, case12MRow_121, case12MRow_122, case12MRow_123
]
private theorem case12MRows_1_len : case12MRows_1.length = 62 := by simp only [case12MRows_1, List.length_cons, List.length_nil]

private def case12MRows_2 : List (List ℕ) := [
  case12MRow_124, case12MRow_125, case12MRow_126, case12MRow_127, case12MRow_128, case12MRow_129, case12MRow_130, case12MRow_131,
  case12MRow_132, case12MRow_133, case12MRow_134, case12MRow_135, case12MRow_136, case12MRow_137, case12MRow_138, case12MRow_139,
  case12MRow_140, case12MRow_141, case12MRow_142, case12MRow_143, case12MRow_144, case12MRow_145, case12MRow_146, case12MRow_147,
  case12MRow_148, case12MRow_149, case12MRow_150, case12MRow_151, case12MRow_152, case12MRow_153, case12MRow_154, case12MRow_155,
  case12MRow_156, case12MRow_157, case12MRow_158, case12MRow_159, case12MRow_160, case12MRow_161, case12MRow_162, case12MRow_163,
  case12MRow_164, case12MRow_165, case12MRow_166, case12MRow_167, case12MRow_168, case12MRow_169, case12MRow_170, case12MRow_171,
  case12MRow_172, case12MRow_173, case12MRow_174, case12MRow_175, case12MRow_176, case12MRow_177, case12MRow_178, case12MRow_179,
  case12MRow_180, case12MRow_181, case12MRow_182, case12MRow_183, case12MRow_184, case12MRow_185
]
private theorem case12MRows_2_len : case12MRows_2.length = 62 := by simp only [case12MRows_2, List.length_cons, List.length_nil]

private def case12MRows_3 : List (List ℕ) := [
  case12MRow_186, case12MRow_187, case12MRow_188, case12MRow_189, case12MRow_190, case12MRow_191, case12MRow_192, case12MRow_193,
  case12MRow_194, case12MRow_195, case12MRow_196, case12MRow_197, case12MRow_198, case12MRow_199, case12MRow_200, case12MRow_201,
  case12MRow_202, case12MRow_203, case12MRow_204, case12MRow_205, case12MRow_206, case12MRow_207, case12MRow_208, case12MRow_209,
  case12MRow_210, case12MRow_211, case12MRow_212, case12MRow_213, case12MRow_214, case12MRow_215, case12MRow_216, case12MRow_217,
  case12MRow_218, case12MRow_219, case12MRow_220, case12MRow_221, case12MRow_222, case12MRow_223, case12MRow_224, case12MRow_225,
  case12MRow_226, case12MRow_227, case12MRow_228, case12MRow_229, case12MRow_230, case12MRow_231, case12MRow_232, case12MRow_233,
  case12MRow_234, case12MRow_235, case12MRow_236, case12MRow_237, case12MRow_238, case12MRow_239, case12MRow_240, case12MRow_241,
  case12MRow_242, case12MRow_243, case12MRow_244, case12MRow_245, case12MRow_246, case12MRow_247
]
private theorem case12MRows_3_len : case12MRows_3.length = 62 := by simp only [case12MRows_3, List.length_cons, List.length_nil]

private def case12MRows_4 : List (List ℕ) := [
  case12MRow_248, case12MRow_249, case12MRow_250, case12MRow_251, case12MRow_252, case12MRow_253, case12MRow_254, case12MRow_255,
  case12MRow_256, case12MRow_257, case12MRow_258, case12MRow_259, case12MRow_260, case12MRow_261, case12MRow_262, case12MRow_263,
  case12MRow_264, case12MRow_265, case12MRow_266, case12MRow_267, case12MRow_268, case12MRow_269, case12MRow_270, case12MRow_271,
  case12MRow_272, case12MRow_273, case12MRow_274, case12MRow_275, case12MRow_276, case12MRow_277, case12MRow_278, case12MRow_279,
  case12MRow_280, case12MRow_281, case12MRow_282, case12MRow_283, case12MRow_284, case12MRow_285, case12MRow_286, case12MRow_287,
  case12MRow_288, case12MRow_289, case12MRow_290, case12MRow_291, case12MRow_292, case12MRow_293, case12MRow_294, case12MRow_295,
  case12MRow_296, case12MRow_297, case12MRow_298, case12MRow_299, case12MRow_300, case12MRow_301, case12MRow_302, case12MRow_303,
  case12MRow_304, case12MRow_305, case12MRow_306, case12MRow_307, case12MRow_308, case12MRow_309
]
private theorem case12MRows_4_len : case12MRows_4.length = 62 := by simp only [case12MRows_4, List.length_cons, List.length_nil]

private def case12MRows_5 : List (List ℕ) := [
  case12MRow_310, case12MRow_311, case12MRow_312, case12MRow_313, case12MRow_314, case12MRow_315, case12MRow_316, case12MRow_317,
  case12MRow_318, case12MRow_319, case12MRow_320, case12MRow_321, case12MRow_322, case12MRow_323, case12MRow_324, case12MRow_325,
  case12MRow_326, case12MRow_327, case12MRow_328, case12MRow_329, case12MRow_330, case12MRow_331, case12MRow_332, case12MRow_333,
  case12MRow_334, case12MRow_335, case12MRow_336, case12MRow_337, case12MRow_338, case12MRow_339, case12MRow_340, case12MRow_341,
  case12MRow_342, case12MRow_343, case12MRow_344, case12MRow_345, case12MRow_346, case12MRow_347, case12MRow_348, case12MRow_349,
  case12MRow_350, case12MRow_351, case12MRow_352, case12MRow_353, case12MRow_354, case12MRow_355, case12MRow_356, case12MRow_357,
  case12MRow_358, case12MRow_359, case12MRow_360, case12MRow_361, case12MRow_362, case12MRow_363, case12MRow_364, case12MRow_365,
  case12MRow_366, case12MRow_367, case12MRow_368, case12MRow_369, case12MRow_370, case12MRow_371
]
private theorem case12MRows_5_len : case12MRows_5.length = 62 := by simp only [case12MRows_5, List.length_cons, List.length_nil]

private def case12MTree_1_3 : List (List ℕ) := case12MRows_1 ++ case12MRows_2
private theorem case12MTree_1_3_len : case12MTree_1_3.length = 124 := by simp only [case12MTree_1_3, List.length_append, case12MRows_1_len, case12MRows_2_len]
private def case12MTree_0_3 : List (List ℕ) := case12MRows_0 ++ case12MTree_1_3
private theorem case12MTree_0_3_len : case12MTree_0_3.length = 186 := by simp only [case12MTree_0_3, List.length_append, case12MRows_0_len, case12MTree_1_3_len]
private def case12MTree_4_6 : List (List ℕ) := case12MRows_4 ++ case12MRows_5
private theorem case12MTree_4_6_len : case12MTree_4_6.length = 124 := by simp only [case12MTree_4_6, List.length_append, case12MRows_4_len, case12MRows_5_len]
private def case12MTree_3_6 : List (List ℕ) := case12MRows_3 ++ case12MTree_4_6
private theorem case12MTree_3_6_len : case12MTree_3_6.length = 186 := by simp only [case12MTree_3_6, List.length_append, case12MRows_3_len, case12MTree_4_6_len]
private def case12MTree_0_6 : List (List ℕ) := case12MTree_0_3 ++ case12MTree_3_6
private theorem case12MTree_0_6_len : case12MTree_0_6.length = 372 := by simp only [case12MTree_0_6, List.length_append, case12MTree_0_3_len, case12MTree_3_6_len]

private abbrev case12MRows : List (List ℕ) := case12MTree_0_6
private theorem case12MRows_length : case12MRows.length = 372 := case12MTree_0_6_len

private theorem case12NBound_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 62) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  exact if h : i < 31 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case12NBound_0_ok)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case12NBound_1_ok)
          else
            (by rw [show i = 2 by omega]; exact case12NBound_2_ok)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case12NBound_3_ok)
          else
            (by rw [show i = 4 by omega]; exact case12NBound_4_ok)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case12NBound_5_ok)
          else
            (by rw [show i = 6 by omega]; exact case12NBound_6_ok)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case12NBound_7_ok)
          else
            (by rw [show i = 8 by omega]; exact case12NBound_8_ok)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case12NBound_9_ok)
          else
            (by rw [show i = 10 by omega]; exact case12NBound_10_ok)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case12NBound_11_ok)
          else
            (by rw [show i = 12 by omega]; exact case12NBound_12_ok)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case12NBound_13_ok)
          else
            (by rw [show i = 14 by omega]; exact case12NBound_14_ok)
  else
    if h : i < 23 then
      if h : i < 19 then
        if h : i < 17 then
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case12NBound_15_ok)
          else
            (by rw [show i = 16 by omega]; exact case12NBound_16_ok)
        else
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case12NBound_17_ok)
          else
            (by rw [show i = 18 by omega]; exact case12NBound_18_ok)
      else
        if h : i < 21 then
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case12NBound_19_ok)
          else
            (by rw [show i = 20 by omega]; exact case12NBound_20_ok)
        else
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case12NBound_21_ok)
          else
            (by rw [show i = 22 by omega]; exact case12NBound_22_ok)
    else
      if h : i < 27 then
        if h : i < 25 then
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case12NBound_23_ok)
          else
            (by rw [show i = 24 by omega]; exact case12NBound_24_ok)
        else
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case12NBound_25_ok)
          else
            (by rw [show i = 26 by omega]; exact case12NBound_26_ok)
      else
        if h : i < 29 then
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case12NBound_27_ok)
          else
            (by rw [show i = 28 by omega]; exact case12NBound_28_ok)
        else
          if h : i < 30 then
            (by rw [show i = 29 by omega]; exact case12NBound_29_ok)
          else
            (by rw [show i = 30 by omega]; exact case12NBound_30_ok)
else
  if h : i < 46 then
    if h : i < 38 then
      if h : i < 34 then
        if h : i < 32 then
          (by rw [show i = 31 by omega]; exact case12NBound_31_ok)
        else
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case12NBound_32_ok)
          else
            (by rw [show i = 33 by omega]; exact case12NBound_33_ok)
      else
        if h : i < 36 then
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case12NBound_34_ok)
          else
            (by rw [show i = 35 by omega]; exact case12NBound_35_ok)
        else
          if h : i < 37 then
            (by rw [show i = 36 by omega]; exact case12NBound_36_ok)
          else
            (by rw [show i = 37 by omega]; exact case12NBound_37_ok)
    else
      if h : i < 42 then
        if h : i < 40 then
          if h : i < 39 then
            (by rw [show i = 38 by omega]; exact case12NBound_38_ok)
          else
            (by rw [show i = 39 by omega]; exact case12NBound_39_ok)
        else
          if h : i < 41 then
            (by rw [show i = 40 by omega]; exact case12NBound_40_ok)
          else
            (by rw [show i = 41 by omega]; exact case12NBound_41_ok)
      else
        if h : i < 44 then
          if h : i < 43 then
            (by rw [show i = 42 by omega]; exact case12NBound_42_ok)
          else
            (by rw [show i = 43 by omega]; exact case12NBound_43_ok)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case12NBound_44_ok)
          else
            (by rw [show i = 45 by omega]; exact case12NBound_45_ok)
  else
    if h : i < 54 then
      if h : i < 50 then
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case12NBound_46_ok)
          else
            (by rw [show i = 47 by omega]; exact case12NBound_47_ok)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case12NBound_48_ok)
          else
            (by rw [show i = 49 by omega]; exact case12NBound_49_ok)
      else
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case12NBound_50_ok)
          else
            (by rw [show i = 51 by omega]; exact case12NBound_51_ok)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case12NBound_52_ok)
          else
            (by rw [show i = 53 by omega]; exact case12NBound_53_ok)
    else
      if h : i < 58 then
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case12NBound_54_ok)
          else
            (by rw [show i = 55 by omega]; exact case12NBound_55_ok)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case12NBound_56_ok)
          else
            (by rw [show i = 57 by omega]; exact case12NBound_57_ok)
      else
        if h : i < 60 then
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case12NBound_58_ok)
          else
            (by rw [show i = 59 by omega]; exact case12NBound_59_ok)
        else
          if h : i < 61 then
            (by rw [show i = 60 by omega]; exact case12NBound_60_ok)
          else
            (by rw [show i = 61 by omega]; exact case12NBound_61_ok)

private theorem case12MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 62) :
    case12MRows_0.getD (i - 0) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 31 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case12MRow_0_bind)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case12MRow_1_bind)
          else
            (by rw [show i = 2 by omega]; exact case12MRow_2_bind)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case12MRow_3_bind)
          else
            (by rw [show i = 4 by omega]; exact case12MRow_4_bind)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case12MRow_5_bind)
          else
            (by rw [show i = 6 by omega]; exact case12MRow_6_bind)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case12MRow_7_bind)
          else
            (by rw [show i = 8 by omega]; exact case12MRow_8_bind)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case12MRow_9_bind)
          else
            (by rw [show i = 10 by omega]; exact case12MRow_10_bind)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case12MRow_11_bind)
          else
            (by rw [show i = 12 by omega]; exact case12MRow_12_bind)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case12MRow_13_bind)
          else
            (by rw [show i = 14 by omega]; exact case12MRow_14_bind)
  else
    if h : i < 23 then
      if h : i < 19 then
        if h : i < 17 then
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case12MRow_15_bind)
          else
            (by rw [show i = 16 by omega]; exact case12MRow_16_bind)
        else
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case12MRow_17_bind)
          else
            (by rw [show i = 18 by omega]; exact case12MRow_18_bind)
      else
        if h : i < 21 then
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case12MRow_19_bind)
          else
            (by rw [show i = 20 by omega]; exact case12MRow_20_bind)
        else
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case12MRow_21_bind)
          else
            (by rw [show i = 22 by omega]; exact case12MRow_22_bind)
    else
      if h : i < 27 then
        if h : i < 25 then
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case12MRow_23_bind)
          else
            (by rw [show i = 24 by omega]; exact case12MRow_24_bind)
        else
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case12MRow_25_bind)
          else
            (by rw [show i = 26 by omega]; exact case12MRow_26_bind)
      else
        if h : i < 29 then
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case12MRow_27_bind)
          else
            (by rw [show i = 28 by omega]; exact case12MRow_28_bind)
        else
          if h : i < 30 then
            (by rw [show i = 29 by omega]; exact case12MRow_29_bind)
          else
            (by rw [show i = 30 by omega]; exact case12MRow_30_bind)
else
  if h : i < 46 then
    if h : i < 38 then
      if h : i < 34 then
        if h : i < 32 then
          (by rw [show i = 31 by omega]; exact case12MRow_31_bind)
        else
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case12MRow_32_bind)
          else
            (by rw [show i = 33 by omega]; exact case12MRow_33_bind)
      else
        if h : i < 36 then
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case12MRow_34_bind)
          else
            (by rw [show i = 35 by omega]; exact case12MRow_35_bind)
        else
          if h : i < 37 then
            (by rw [show i = 36 by omega]; exact case12MRow_36_bind)
          else
            (by rw [show i = 37 by omega]; exact case12MRow_37_bind)
    else
      if h : i < 42 then
        if h : i < 40 then
          if h : i < 39 then
            (by rw [show i = 38 by omega]; exact case12MRow_38_bind)
          else
            (by rw [show i = 39 by omega]; exact case12MRow_39_bind)
        else
          if h : i < 41 then
            (by rw [show i = 40 by omega]; exact case12MRow_40_bind)
          else
            (by rw [show i = 41 by omega]; exact case12MRow_41_bind)
      else
        if h : i < 44 then
          if h : i < 43 then
            (by rw [show i = 42 by omega]; exact case12MRow_42_bind)
          else
            (by rw [show i = 43 by omega]; exact case12MRow_43_bind)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case12MRow_44_bind)
          else
            (by rw [show i = 45 by omega]; exact case12MRow_45_bind)
  else
    if h : i < 54 then
      if h : i < 50 then
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case12MRow_46_bind)
          else
            (by rw [show i = 47 by omega]; exact case12MRow_47_bind)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case12MRow_48_bind)
          else
            (by rw [show i = 49 by omega]; exact case12MRow_49_bind)
      else
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case12MRow_50_bind)
          else
            (by rw [show i = 51 by omega]; exact case12MRow_51_bind)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case12MRow_52_bind)
          else
            (by rw [show i = 53 by omega]; exact case12MRow_53_bind)
    else
      if h : i < 58 then
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case12MRow_54_bind)
          else
            (by rw [show i = 55 by omega]; exact case12MRow_55_bind)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case12MRow_56_bind)
          else
            (by rw [show i = 57 by omega]; exact case12MRow_57_bind)
      else
        if h : i < 60 then
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case12MRow_58_bind)
          else
            (by rw [show i = 59 by omega]; exact case12MRow_59_bind)
        else
          if h : i < 61 then
            (by rw [show i = 60 by omega]; exact case12MRow_60_bind)
          else
            (by rw [show i = 61 by omega]; exact case12MRow_61_bind)

private theorem case12Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 62) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_0.getD (i - 0) []) case12NPacked) = true := by
  exact if h : i < 31 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case12Row_0_ok)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case12Row_1_ok)
          else
            (by rw [show i = 2 by omega]; exact case12Row_2_ok)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case12Row_3_ok)
          else
            (by rw [show i = 4 by omega]; exact case12Row_4_ok)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case12Row_5_ok)
          else
            (by rw [show i = 6 by omega]; exact case12Row_6_ok)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case12Row_7_ok)
          else
            (by rw [show i = 8 by omega]; exact case12Row_8_ok)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case12Row_9_ok)
          else
            (by rw [show i = 10 by omega]; exact case12Row_10_ok)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case12Row_11_ok)
          else
            (by rw [show i = 12 by omega]; exact case12Row_12_ok)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case12Row_13_ok)
          else
            (by rw [show i = 14 by omega]; exact case12Row_14_ok)
  else
    if h : i < 23 then
      if h : i < 19 then
        if h : i < 17 then
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case12Row_15_ok)
          else
            (by rw [show i = 16 by omega]; exact case12Row_16_ok)
        else
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case12Row_17_ok)
          else
            (by rw [show i = 18 by omega]; exact case12Row_18_ok)
      else
        if h : i < 21 then
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case12Row_19_ok)
          else
            (by rw [show i = 20 by omega]; exact case12Row_20_ok)
        else
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case12Row_21_ok)
          else
            (by rw [show i = 22 by omega]; exact case12Row_22_ok)
    else
      if h : i < 27 then
        if h : i < 25 then
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case12Row_23_ok)
          else
            (by rw [show i = 24 by omega]; exact case12Row_24_ok)
        else
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case12Row_25_ok)
          else
            (by rw [show i = 26 by omega]; exact case12Row_26_ok)
      else
        if h : i < 29 then
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case12Row_27_ok)
          else
            (by rw [show i = 28 by omega]; exact case12Row_28_ok)
        else
          if h : i < 30 then
            (by rw [show i = 29 by omega]; exact case12Row_29_ok)
          else
            (by rw [show i = 30 by omega]; exact case12Row_30_ok)
else
  if h : i < 46 then
    if h : i < 38 then
      if h : i < 34 then
        if h : i < 32 then
          (by rw [show i = 31 by omega]; exact case12Row_31_ok)
        else
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case12Row_32_ok)
          else
            (by rw [show i = 33 by omega]; exact case12Row_33_ok)
      else
        if h : i < 36 then
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case12Row_34_ok)
          else
            (by rw [show i = 35 by omega]; exact case12Row_35_ok)
        else
          if h : i < 37 then
            (by rw [show i = 36 by omega]; exact case12Row_36_ok)
          else
            (by rw [show i = 37 by omega]; exact case12Row_37_ok)
    else
      if h : i < 42 then
        if h : i < 40 then
          if h : i < 39 then
            (by rw [show i = 38 by omega]; exact case12Row_38_ok)
          else
            (by rw [show i = 39 by omega]; exact case12Row_39_ok)
        else
          if h : i < 41 then
            (by rw [show i = 40 by omega]; exact case12Row_40_ok)
          else
            (by rw [show i = 41 by omega]; exact case12Row_41_ok)
      else
        if h : i < 44 then
          if h : i < 43 then
            (by rw [show i = 42 by omega]; exact case12Row_42_ok)
          else
            (by rw [show i = 43 by omega]; exact case12Row_43_ok)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case12Row_44_ok)
          else
            (by rw [show i = 45 by omega]; exact case12Row_45_ok)
  else
    if h : i < 54 then
      if h : i < 50 then
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case12Row_46_ok)
          else
            (by rw [show i = 47 by omega]; exact case12Row_47_ok)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case12Row_48_ok)
          else
            (by rw [show i = 49 by omega]; exact case12Row_49_ok)
      else
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case12Row_50_ok)
          else
            (by rw [show i = 51 by omega]; exact case12Row_51_ok)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case12Row_52_ok)
          else
            (by rw [show i = 53 by omega]; exact case12Row_53_ok)
    else
      if h : i < 58 then
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case12Row_54_ok)
          else
            (by rw [show i = 55 by omega]; exact case12Row_55_ok)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case12Row_56_ok)
          else
            (by rw [show i = 57 by omega]; exact case12Row_57_ok)
      else
        if h : i < 60 then
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case12Row_58_ok)
          else
            (by rw [show i = 59 by omega]; exact case12Row_59_ok)
        else
          if h : i < 61 then
            (by rw [show i = 60 by omega]; exact case12Row_60_ok)
          else
            (by rw [show i = 61 by omega]; exact case12Row_61_ok)

private theorem case12NBound_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  exact if h : i < 93 then
  if h : i < 77 then
    if h : i < 69 then
      if h : i < 65 then
        if h : i < 63 then
          (by rw [show i = 62 by omega]; exact case12NBound_62_ok)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case12NBound_63_ok)
          else
            (by rw [show i = 64 by omega]; exact case12NBound_64_ok)
      else
        if h : i < 67 then
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case12NBound_65_ok)
          else
            (by rw [show i = 66 by omega]; exact case12NBound_66_ok)
        else
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case12NBound_67_ok)
          else
            (by rw [show i = 68 by omega]; exact case12NBound_68_ok)
    else
      if h : i < 73 then
        if h : i < 71 then
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case12NBound_69_ok)
          else
            (by rw [show i = 70 by omega]; exact case12NBound_70_ok)
        else
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case12NBound_71_ok)
          else
            (by rw [show i = 72 by omega]; exact case12NBound_72_ok)
      else
        if h : i < 75 then
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case12NBound_73_ok)
          else
            (by rw [show i = 74 by omega]; exact case12NBound_74_ok)
        else
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case12NBound_75_ok)
          else
            (by rw [show i = 76 by omega]; exact case12NBound_76_ok)
  else
    if h : i < 85 then
      if h : i < 81 then
        if h : i < 79 then
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case12NBound_77_ok)
          else
            (by rw [show i = 78 by omega]; exact case12NBound_78_ok)
        else
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case12NBound_79_ok)
          else
            (by rw [show i = 80 by omega]; exact case12NBound_80_ok)
      else
        if h : i < 83 then
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case12NBound_81_ok)
          else
            (by rw [show i = 82 by omega]; exact case12NBound_82_ok)
        else
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case12NBound_83_ok)
          else
            (by rw [show i = 84 by omega]; exact case12NBound_84_ok)
    else
      if h : i < 89 then
        if h : i < 87 then
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case12NBound_85_ok)
          else
            (by rw [show i = 86 by omega]; exact case12NBound_86_ok)
        else
          if h : i < 88 then
            (by rw [show i = 87 by omega]; exact case12NBound_87_ok)
          else
            (by rw [show i = 88 by omega]; exact case12NBound_88_ok)
      else
        if h : i < 91 then
          if h : i < 90 then
            (by rw [show i = 89 by omega]; exact case12NBound_89_ok)
          else
            (by rw [show i = 90 by omega]; exact case12NBound_90_ok)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case12NBound_91_ok)
          else
            (by rw [show i = 92 by omega]; exact case12NBound_92_ok)
else
  if h : i < 108 then
    if h : i < 100 then
      if h : i < 96 then
        if h : i < 94 then
          (by rw [show i = 93 by omega]; exact case12NBound_93_ok)
        else
          if h : i < 95 then
            (by rw [show i = 94 by omega]; exact case12NBound_94_ok)
          else
            (by rw [show i = 95 by omega]; exact case12NBound_95_ok)
      else
        if h : i < 98 then
          if h : i < 97 then
            (by rw [show i = 96 by omega]; exact case12NBound_96_ok)
          else
            (by rw [show i = 97 by omega]; exact case12NBound_97_ok)
        else
          if h : i < 99 then
            (by rw [show i = 98 by omega]; exact case12NBound_98_ok)
          else
            (by rw [show i = 99 by omega]; exact case12NBound_99_ok)
    else
      if h : i < 104 then
        if h : i < 102 then
          if h : i < 101 then
            (by rw [show i = 100 by omega]; exact case12NBound_100_ok)
          else
            (by rw [show i = 101 by omega]; exact case12NBound_101_ok)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case12NBound_102_ok)
          else
            (by rw [show i = 103 by omega]; exact case12NBound_103_ok)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case12NBound_104_ok)
          else
            (by rw [show i = 105 by omega]; exact case12NBound_105_ok)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case12NBound_106_ok)
          else
            (by rw [show i = 107 by omega]; exact case12NBound_107_ok)
  else
    if h : i < 116 then
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case12NBound_108_ok)
          else
            (by rw [show i = 109 by omega]; exact case12NBound_109_ok)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case12NBound_110_ok)
          else
            (by rw [show i = 111 by omega]; exact case12NBound_111_ok)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case12NBound_112_ok)
          else
            (by rw [show i = 113 by omega]; exact case12NBound_113_ok)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case12NBound_114_ok)
          else
            (by rw [show i = 115 by omega]; exact case12NBound_115_ok)
    else
      if h : i < 120 then
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case12NBound_116_ok)
          else
            (by rw [show i = 117 by omega]; exact case12NBound_117_ok)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case12NBound_118_ok)
          else
            (by rw [show i = 119 by omega]; exact case12NBound_119_ok)
      else
        if h : i < 122 then
          if h : i < 121 then
            (by rw [show i = 120 by omega]; exact case12NBound_120_ok)
          else
            (by rw [show i = 121 by omega]; exact case12NBound_121_ok)
        else
          if h : i < 123 then
            (by rw [show i = 122 by omega]; exact case12NBound_122_ok)
          else
            (by rw [show i = 123 by omega]; exact case12NBound_123_ok)

private theorem case12MRow_bind_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    case12MRows_1.getD (i - 62) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 93 then
  if h : i < 77 then
    if h : i < 69 then
      if h : i < 65 then
        if h : i < 63 then
          (by rw [show i = 62 by omega]; exact case12MRow_62_bind)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case12MRow_63_bind)
          else
            (by rw [show i = 64 by omega]; exact case12MRow_64_bind)
      else
        if h : i < 67 then
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case12MRow_65_bind)
          else
            (by rw [show i = 66 by omega]; exact case12MRow_66_bind)
        else
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case12MRow_67_bind)
          else
            (by rw [show i = 68 by omega]; exact case12MRow_68_bind)
    else
      if h : i < 73 then
        if h : i < 71 then
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case12MRow_69_bind)
          else
            (by rw [show i = 70 by omega]; exact case12MRow_70_bind)
        else
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case12MRow_71_bind)
          else
            (by rw [show i = 72 by omega]; exact case12MRow_72_bind)
      else
        if h : i < 75 then
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case12MRow_73_bind)
          else
            (by rw [show i = 74 by omega]; exact case12MRow_74_bind)
        else
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case12MRow_75_bind)
          else
            (by rw [show i = 76 by omega]; exact case12MRow_76_bind)
  else
    if h : i < 85 then
      if h : i < 81 then
        if h : i < 79 then
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case12MRow_77_bind)
          else
            (by rw [show i = 78 by omega]; exact case12MRow_78_bind)
        else
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case12MRow_79_bind)
          else
            (by rw [show i = 80 by omega]; exact case12MRow_80_bind)
      else
        if h : i < 83 then
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case12MRow_81_bind)
          else
            (by rw [show i = 82 by omega]; exact case12MRow_82_bind)
        else
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case12MRow_83_bind)
          else
            (by rw [show i = 84 by omega]; exact case12MRow_84_bind)
    else
      if h : i < 89 then
        if h : i < 87 then
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case12MRow_85_bind)
          else
            (by rw [show i = 86 by omega]; exact case12MRow_86_bind)
        else
          if h : i < 88 then
            (by rw [show i = 87 by omega]; exact case12MRow_87_bind)
          else
            (by rw [show i = 88 by omega]; exact case12MRow_88_bind)
      else
        if h : i < 91 then
          if h : i < 90 then
            (by rw [show i = 89 by omega]; exact case12MRow_89_bind)
          else
            (by rw [show i = 90 by omega]; exact case12MRow_90_bind)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case12MRow_91_bind)
          else
            (by rw [show i = 92 by omega]; exact case12MRow_92_bind)
else
  if h : i < 108 then
    if h : i < 100 then
      if h : i < 96 then
        if h : i < 94 then
          (by rw [show i = 93 by omega]; exact case12MRow_93_bind)
        else
          if h : i < 95 then
            (by rw [show i = 94 by omega]; exact case12MRow_94_bind)
          else
            (by rw [show i = 95 by omega]; exact case12MRow_95_bind)
      else
        if h : i < 98 then
          if h : i < 97 then
            (by rw [show i = 96 by omega]; exact case12MRow_96_bind)
          else
            (by rw [show i = 97 by omega]; exact case12MRow_97_bind)
        else
          if h : i < 99 then
            (by rw [show i = 98 by omega]; exact case12MRow_98_bind)
          else
            (by rw [show i = 99 by omega]; exact case12MRow_99_bind)
    else
      if h : i < 104 then
        if h : i < 102 then
          if h : i < 101 then
            (by rw [show i = 100 by omega]; exact case12MRow_100_bind)
          else
            (by rw [show i = 101 by omega]; exact case12MRow_101_bind)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case12MRow_102_bind)
          else
            (by rw [show i = 103 by omega]; exact case12MRow_103_bind)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case12MRow_104_bind)
          else
            (by rw [show i = 105 by omega]; exact case12MRow_105_bind)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case12MRow_106_bind)
          else
            (by rw [show i = 107 by omega]; exact case12MRow_107_bind)
  else
    if h : i < 116 then
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case12MRow_108_bind)
          else
            (by rw [show i = 109 by omega]; exact case12MRow_109_bind)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case12MRow_110_bind)
          else
            (by rw [show i = 111 by omega]; exact case12MRow_111_bind)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case12MRow_112_bind)
          else
            (by rw [show i = 113 by omega]; exact case12MRow_113_bind)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case12MRow_114_bind)
          else
            (by rw [show i = 115 by omega]; exact case12MRow_115_bind)
    else
      if h : i < 120 then
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case12MRow_116_bind)
          else
            (by rw [show i = 117 by omega]; exact case12MRow_117_bind)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case12MRow_118_bind)
          else
            (by rw [show i = 119 by omega]; exact case12MRow_119_bind)
      else
        if h : i < 122 then
          if h : i < 121 then
            (by rw [show i = 120 by omega]; exact case12MRow_120_bind)
          else
            (by rw [show i = 121 by omega]; exact case12MRow_121_bind)
        else
          if h : i < 123 then
            (by rw [show i = 122 by omega]; exact case12MRow_122_bind)
          else
            (by rw [show i = 123 by omega]; exact case12MRow_123_bind)

private theorem case12Row_ok_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_1.getD (i - 62) []) case12NPacked) = true := by
  exact if h : i < 93 then
  if h : i < 77 then
    if h : i < 69 then
      if h : i < 65 then
        if h : i < 63 then
          (by rw [show i = 62 by omega]; exact case12Row_62_ok)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case12Row_63_ok)
          else
            (by rw [show i = 64 by omega]; exact case12Row_64_ok)
      else
        if h : i < 67 then
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case12Row_65_ok)
          else
            (by rw [show i = 66 by omega]; exact case12Row_66_ok)
        else
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case12Row_67_ok)
          else
            (by rw [show i = 68 by omega]; exact case12Row_68_ok)
    else
      if h : i < 73 then
        if h : i < 71 then
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case12Row_69_ok)
          else
            (by rw [show i = 70 by omega]; exact case12Row_70_ok)
        else
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case12Row_71_ok)
          else
            (by rw [show i = 72 by omega]; exact case12Row_72_ok)
      else
        if h : i < 75 then
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case12Row_73_ok)
          else
            (by rw [show i = 74 by omega]; exact case12Row_74_ok)
        else
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case12Row_75_ok)
          else
            (by rw [show i = 76 by omega]; exact case12Row_76_ok)
  else
    if h : i < 85 then
      if h : i < 81 then
        if h : i < 79 then
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case12Row_77_ok)
          else
            (by rw [show i = 78 by omega]; exact case12Row_78_ok)
        else
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case12Row_79_ok)
          else
            (by rw [show i = 80 by omega]; exact case12Row_80_ok)
      else
        if h : i < 83 then
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case12Row_81_ok)
          else
            (by rw [show i = 82 by omega]; exact case12Row_82_ok)
        else
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case12Row_83_ok)
          else
            (by rw [show i = 84 by omega]; exact case12Row_84_ok)
    else
      if h : i < 89 then
        if h : i < 87 then
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case12Row_85_ok)
          else
            (by rw [show i = 86 by omega]; exact case12Row_86_ok)
        else
          if h : i < 88 then
            (by rw [show i = 87 by omega]; exact case12Row_87_ok)
          else
            (by rw [show i = 88 by omega]; exact case12Row_88_ok)
      else
        if h : i < 91 then
          if h : i < 90 then
            (by rw [show i = 89 by omega]; exact case12Row_89_ok)
          else
            (by rw [show i = 90 by omega]; exact case12Row_90_ok)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case12Row_91_ok)
          else
            (by rw [show i = 92 by omega]; exact case12Row_92_ok)
else
  if h : i < 108 then
    if h : i < 100 then
      if h : i < 96 then
        if h : i < 94 then
          (by rw [show i = 93 by omega]; exact case12Row_93_ok)
        else
          if h : i < 95 then
            (by rw [show i = 94 by omega]; exact case12Row_94_ok)
          else
            (by rw [show i = 95 by omega]; exact case12Row_95_ok)
      else
        if h : i < 98 then
          if h : i < 97 then
            (by rw [show i = 96 by omega]; exact case12Row_96_ok)
          else
            (by rw [show i = 97 by omega]; exact case12Row_97_ok)
        else
          if h : i < 99 then
            (by rw [show i = 98 by omega]; exact case12Row_98_ok)
          else
            (by rw [show i = 99 by omega]; exact case12Row_99_ok)
    else
      if h : i < 104 then
        if h : i < 102 then
          if h : i < 101 then
            (by rw [show i = 100 by omega]; exact case12Row_100_ok)
          else
            (by rw [show i = 101 by omega]; exact case12Row_101_ok)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case12Row_102_ok)
          else
            (by rw [show i = 103 by omega]; exact case12Row_103_ok)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case12Row_104_ok)
          else
            (by rw [show i = 105 by omega]; exact case12Row_105_ok)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case12Row_106_ok)
          else
            (by rw [show i = 107 by omega]; exact case12Row_107_ok)
  else
    if h : i < 116 then
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case12Row_108_ok)
          else
            (by rw [show i = 109 by omega]; exact case12Row_109_ok)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case12Row_110_ok)
          else
            (by rw [show i = 111 by omega]; exact case12Row_111_ok)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case12Row_112_ok)
          else
            (by rw [show i = 113 by omega]; exact case12Row_113_ok)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case12Row_114_ok)
          else
            (by rw [show i = 115 by omega]; exact case12Row_115_ok)
    else
      if h : i < 120 then
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case12Row_116_ok)
          else
            (by rw [show i = 117 by omega]; exact case12Row_117_ok)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case12Row_118_ok)
          else
            (by rw [show i = 119 by omega]; exact case12Row_119_ok)
      else
        if h : i < 122 then
          if h : i < 121 then
            (by rw [show i = 120 by omega]; exact case12Row_120_ok)
          else
            (by rw [show i = 121 by omega]; exact case12Row_121_ok)
        else
          if h : i < 123 then
            (by rw [show i = 122 by omega]; exact case12Row_122_ok)
          else
            (by rw [show i = 123 by omega]; exact case12Row_123_ok)

private theorem case12NBound_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  exact if h : i < 155 then
  if h : i < 139 then
    if h : i < 131 then
      if h : i < 127 then
        if h : i < 125 then
          (by rw [show i = 124 by omega]; exact case12NBound_124_ok)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case12NBound_125_ok)
          else
            (by rw [show i = 126 by omega]; exact case12NBound_126_ok)
      else
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case12NBound_127_ok)
          else
            (by rw [show i = 128 by omega]; exact case12NBound_128_ok)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case12NBound_129_ok)
          else
            (by rw [show i = 130 by omega]; exact case12NBound_130_ok)
    else
      if h : i < 135 then
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case12NBound_131_ok)
          else
            (by rw [show i = 132 by omega]; exact case12NBound_132_ok)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case12NBound_133_ok)
          else
            (by rw [show i = 134 by omega]; exact case12NBound_134_ok)
      else
        if h : i < 137 then
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case12NBound_135_ok)
          else
            (by rw [show i = 136 by omega]; exact case12NBound_136_ok)
        else
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case12NBound_137_ok)
          else
            (by rw [show i = 138 by omega]; exact case12NBound_138_ok)
  else
    if h : i < 147 then
      if h : i < 143 then
        if h : i < 141 then
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case12NBound_139_ok)
          else
            (by rw [show i = 140 by omega]; exact case12NBound_140_ok)
        else
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case12NBound_141_ok)
          else
            (by rw [show i = 142 by omega]; exact case12NBound_142_ok)
      else
        if h : i < 145 then
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case12NBound_143_ok)
          else
            (by rw [show i = 144 by omega]; exact case12NBound_144_ok)
        else
          if h : i < 146 then
            (by rw [show i = 145 by omega]; exact case12NBound_145_ok)
          else
            (by rw [show i = 146 by omega]; exact case12NBound_146_ok)
    else
      if h : i < 151 then
        if h : i < 149 then
          if h : i < 148 then
            (by rw [show i = 147 by omega]; exact case12NBound_147_ok)
          else
            (by rw [show i = 148 by omega]; exact case12NBound_148_ok)
        else
          if h : i < 150 then
            (by rw [show i = 149 by omega]; exact case12NBound_149_ok)
          else
            (by rw [show i = 150 by omega]; exact case12NBound_150_ok)
      else
        if h : i < 153 then
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case12NBound_151_ok)
          else
            (by rw [show i = 152 by omega]; exact case12NBound_152_ok)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case12NBound_153_ok)
          else
            (by rw [show i = 154 by omega]; exact case12NBound_154_ok)
else
  if h : i < 170 then
    if h : i < 162 then
      if h : i < 158 then
        if h : i < 156 then
          (by rw [show i = 155 by omega]; exact case12NBound_155_ok)
        else
          if h : i < 157 then
            (by rw [show i = 156 by omega]; exact case12NBound_156_ok)
          else
            (by rw [show i = 157 by omega]; exact case12NBound_157_ok)
      else
        if h : i < 160 then
          if h : i < 159 then
            (by rw [show i = 158 by omega]; exact case12NBound_158_ok)
          else
            (by rw [show i = 159 by omega]; exact case12NBound_159_ok)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case12NBound_160_ok)
          else
            (by rw [show i = 161 by omega]; exact case12NBound_161_ok)
    else
      if h : i < 166 then
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case12NBound_162_ok)
          else
            (by rw [show i = 163 by omega]; exact case12NBound_163_ok)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case12NBound_164_ok)
          else
            (by rw [show i = 165 by omega]; exact case12NBound_165_ok)
      else
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case12NBound_166_ok)
          else
            (by rw [show i = 167 by omega]; exact case12NBound_167_ok)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case12NBound_168_ok)
          else
            (by rw [show i = 169 by omega]; exact case12NBound_169_ok)
  else
    if h : i < 178 then
      if h : i < 174 then
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case12NBound_170_ok)
          else
            (by rw [show i = 171 by omega]; exact case12NBound_171_ok)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case12NBound_172_ok)
          else
            (by rw [show i = 173 by omega]; exact case12NBound_173_ok)
      else
        if h : i < 176 then
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case12NBound_174_ok)
          else
            (by rw [show i = 175 by omega]; exact case12NBound_175_ok)
        else
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case12NBound_176_ok)
          else
            (by rw [show i = 177 by omega]; exact case12NBound_177_ok)
    else
      if h : i < 182 then
        if h : i < 180 then
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case12NBound_178_ok)
          else
            (by rw [show i = 179 by omega]; exact case12NBound_179_ok)
        else
          if h : i < 181 then
            (by rw [show i = 180 by omega]; exact case12NBound_180_ok)
          else
            (by rw [show i = 181 by omega]; exact case12NBound_181_ok)
      else
        if h : i < 184 then
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case12NBound_182_ok)
          else
            (by rw [show i = 183 by omega]; exact case12NBound_183_ok)
        else
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case12NBound_184_ok)
          else
            (by rw [show i = 185 by omega]; exact case12NBound_185_ok)

private theorem case12MRow_bind_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    case12MRows_2.getD (i - 124) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 155 then
  if h : i < 139 then
    if h : i < 131 then
      if h : i < 127 then
        if h : i < 125 then
          (by rw [show i = 124 by omega]; exact case12MRow_124_bind)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case12MRow_125_bind)
          else
            (by rw [show i = 126 by omega]; exact case12MRow_126_bind)
      else
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case12MRow_127_bind)
          else
            (by rw [show i = 128 by omega]; exact case12MRow_128_bind)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case12MRow_129_bind)
          else
            (by rw [show i = 130 by omega]; exact case12MRow_130_bind)
    else
      if h : i < 135 then
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case12MRow_131_bind)
          else
            (by rw [show i = 132 by omega]; exact case12MRow_132_bind)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case12MRow_133_bind)
          else
            (by rw [show i = 134 by omega]; exact case12MRow_134_bind)
      else
        if h : i < 137 then
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case12MRow_135_bind)
          else
            (by rw [show i = 136 by omega]; exact case12MRow_136_bind)
        else
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case12MRow_137_bind)
          else
            (by rw [show i = 138 by omega]; exact case12MRow_138_bind)
  else
    if h : i < 147 then
      if h : i < 143 then
        if h : i < 141 then
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case12MRow_139_bind)
          else
            (by rw [show i = 140 by omega]; exact case12MRow_140_bind)
        else
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case12MRow_141_bind)
          else
            (by rw [show i = 142 by omega]; exact case12MRow_142_bind)
      else
        if h : i < 145 then
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case12MRow_143_bind)
          else
            (by rw [show i = 144 by omega]; exact case12MRow_144_bind)
        else
          if h : i < 146 then
            (by rw [show i = 145 by omega]; exact case12MRow_145_bind)
          else
            (by rw [show i = 146 by omega]; exact case12MRow_146_bind)
    else
      if h : i < 151 then
        if h : i < 149 then
          if h : i < 148 then
            (by rw [show i = 147 by omega]; exact case12MRow_147_bind)
          else
            (by rw [show i = 148 by omega]; exact case12MRow_148_bind)
        else
          if h : i < 150 then
            (by rw [show i = 149 by omega]; exact case12MRow_149_bind)
          else
            (by rw [show i = 150 by omega]; exact case12MRow_150_bind)
      else
        if h : i < 153 then
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case12MRow_151_bind)
          else
            (by rw [show i = 152 by omega]; exact case12MRow_152_bind)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case12MRow_153_bind)
          else
            (by rw [show i = 154 by omega]; exact case12MRow_154_bind)
else
  if h : i < 170 then
    if h : i < 162 then
      if h : i < 158 then
        if h : i < 156 then
          (by rw [show i = 155 by omega]; exact case12MRow_155_bind)
        else
          if h : i < 157 then
            (by rw [show i = 156 by omega]; exact case12MRow_156_bind)
          else
            (by rw [show i = 157 by omega]; exact case12MRow_157_bind)
      else
        if h : i < 160 then
          if h : i < 159 then
            (by rw [show i = 158 by omega]; exact case12MRow_158_bind)
          else
            (by rw [show i = 159 by omega]; exact case12MRow_159_bind)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case12MRow_160_bind)
          else
            (by rw [show i = 161 by omega]; exact case12MRow_161_bind)
    else
      if h : i < 166 then
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case12MRow_162_bind)
          else
            (by rw [show i = 163 by omega]; exact case12MRow_163_bind)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case12MRow_164_bind)
          else
            (by rw [show i = 165 by omega]; exact case12MRow_165_bind)
      else
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case12MRow_166_bind)
          else
            (by rw [show i = 167 by omega]; exact case12MRow_167_bind)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case12MRow_168_bind)
          else
            (by rw [show i = 169 by omega]; exact case12MRow_169_bind)
  else
    if h : i < 178 then
      if h : i < 174 then
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case12MRow_170_bind)
          else
            (by rw [show i = 171 by omega]; exact case12MRow_171_bind)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case12MRow_172_bind)
          else
            (by rw [show i = 173 by omega]; exact case12MRow_173_bind)
      else
        if h : i < 176 then
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case12MRow_174_bind)
          else
            (by rw [show i = 175 by omega]; exact case12MRow_175_bind)
        else
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case12MRow_176_bind)
          else
            (by rw [show i = 177 by omega]; exact case12MRow_177_bind)
    else
      if h : i < 182 then
        if h : i < 180 then
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case12MRow_178_bind)
          else
            (by rw [show i = 179 by omega]; exact case12MRow_179_bind)
        else
          if h : i < 181 then
            (by rw [show i = 180 by omega]; exact case12MRow_180_bind)
          else
            (by rw [show i = 181 by omega]; exact case12MRow_181_bind)
      else
        if h : i < 184 then
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case12MRow_182_bind)
          else
            (by rw [show i = 183 by omega]; exact case12MRow_183_bind)
        else
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case12MRow_184_bind)
          else
            (by rw [show i = 185 by omega]; exact case12MRow_185_bind)

private theorem case12Row_ok_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_2.getD (i - 124) []) case12NPacked) = true := by
  exact if h : i < 155 then
  if h : i < 139 then
    if h : i < 131 then
      if h : i < 127 then
        if h : i < 125 then
          (by rw [show i = 124 by omega]; exact case12Row_124_ok)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case12Row_125_ok)
          else
            (by rw [show i = 126 by omega]; exact case12Row_126_ok)
      else
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case12Row_127_ok)
          else
            (by rw [show i = 128 by omega]; exact case12Row_128_ok)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case12Row_129_ok)
          else
            (by rw [show i = 130 by omega]; exact case12Row_130_ok)
    else
      if h : i < 135 then
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case12Row_131_ok)
          else
            (by rw [show i = 132 by omega]; exact case12Row_132_ok)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case12Row_133_ok)
          else
            (by rw [show i = 134 by omega]; exact case12Row_134_ok)
      else
        if h : i < 137 then
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case12Row_135_ok)
          else
            (by rw [show i = 136 by omega]; exact case12Row_136_ok)
        else
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case12Row_137_ok)
          else
            (by rw [show i = 138 by omega]; exact case12Row_138_ok)
  else
    if h : i < 147 then
      if h : i < 143 then
        if h : i < 141 then
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case12Row_139_ok)
          else
            (by rw [show i = 140 by omega]; exact case12Row_140_ok)
        else
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case12Row_141_ok)
          else
            (by rw [show i = 142 by omega]; exact case12Row_142_ok)
      else
        if h : i < 145 then
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case12Row_143_ok)
          else
            (by rw [show i = 144 by omega]; exact case12Row_144_ok)
        else
          if h : i < 146 then
            (by rw [show i = 145 by omega]; exact case12Row_145_ok)
          else
            (by rw [show i = 146 by omega]; exact case12Row_146_ok)
    else
      if h : i < 151 then
        if h : i < 149 then
          if h : i < 148 then
            (by rw [show i = 147 by omega]; exact case12Row_147_ok)
          else
            (by rw [show i = 148 by omega]; exact case12Row_148_ok)
        else
          if h : i < 150 then
            (by rw [show i = 149 by omega]; exact case12Row_149_ok)
          else
            (by rw [show i = 150 by omega]; exact case12Row_150_ok)
      else
        if h : i < 153 then
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case12Row_151_ok)
          else
            (by rw [show i = 152 by omega]; exact case12Row_152_ok)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case12Row_153_ok)
          else
            (by rw [show i = 154 by omega]; exact case12Row_154_ok)
else
  if h : i < 170 then
    if h : i < 162 then
      if h : i < 158 then
        if h : i < 156 then
          (by rw [show i = 155 by omega]; exact case12Row_155_ok)
        else
          if h : i < 157 then
            (by rw [show i = 156 by omega]; exact case12Row_156_ok)
          else
            (by rw [show i = 157 by omega]; exact case12Row_157_ok)
      else
        if h : i < 160 then
          if h : i < 159 then
            (by rw [show i = 158 by omega]; exact case12Row_158_ok)
          else
            (by rw [show i = 159 by omega]; exact case12Row_159_ok)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case12Row_160_ok)
          else
            (by rw [show i = 161 by omega]; exact case12Row_161_ok)
    else
      if h : i < 166 then
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case12Row_162_ok)
          else
            (by rw [show i = 163 by omega]; exact case12Row_163_ok)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case12Row_164_ok)
          else
            (by rw [show i = 165 by omega]; exact case12Row_165_ok)
      else
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case12Row_166_ok)
          else
            (by rw [show i = 167 by omega]; exact case12Row_167_ok)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case12Row_168_ok)
          else
            (by rw [show i = 169 by omega]; exact case12Row_169_ok)
  else
    if h : i < 178 then
      if h : i < 174 then
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case12Row_170_ok)
          else
            (by rw [show i = 171 by omega]; exact case12Row_171_ok)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case12Row_172_ok)
          else
            (by rw [show i = 173 by omega]; exact case12Row_173_ok)
      else
        if h : i < 176 then
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case12Row_174_ok)
          else
            (by rw [show i = 175 by omega]; exact case12Row_175_ok)
        else
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case12Row_176_ok)
          else
            (by rw [show i = 177 by omega]; exact case12Row_177_ok)
    else
      if h : i < 182 then
        if h : i < 180 then
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case12Row_178_ok)
          else
            (by rw [show i = 179 by omega]; exact case12Row_179_ok)
        else
          if h : i < 181 then
            (by rw [show i = 180 by omega]; exact case12Row_180_ok)
          else
            (by rw [show i = 181 by omega]; exact case12Row_181_ok)
      else
        if h : i < 184 then
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case12Row_182_ok)
          else
            (by rw [show i = 183 by omega]; exact case12Row_183_ok)
        else
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case12Row_184_ok)
          else
            (by rw [show i = 185 by omega]; exact case12Row_185_ok)

private theorem case12NBound_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  exact if h : i < 217 then
  if h : i < 201 then
    if h : i < 193 then
      if h : i < 189 then
        if h : i < 187 then
          (by rw [show i = 186 by omega]; exact case12NBound_186_ok)
        else
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case12NBound_187_ok)
          else
            (by rw [show i = 188 by omega]; exact case12NBound_188_ok)
      else
        if h : i < 191 then
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case12NBound_189_ok)
          else
            (by rw [show i = 190 by omega]; exact case12NBound_190_ok)
        else
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case12NBound_191_ok)
          else
            (by rw [show i = 192 by omega]; exact case12NBound_192_ok)
    else
      if h : i < 197 then
        if h : i < 195 then
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case12NBound_193_ok)
          else
            (by rw [show i = 194 by omega]; exact case12NBound_194_ok)
        else
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case12NBound_195_ok)
          else
            (by rw [show i = 196 by omega]; exact case12NBound_196_ok)
      else
        if h : i < 199 then
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case12NBound_197_ok)
          else
            (by rw [show i = 198 by omega]; exact case12NBound_198_ok)
        else
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case12NBound_199_ok)
          else
            (by rw [show i = 200 by omega]; exact case12NBound_200_ok)
  else
    if h : i < 209 then
      if h : i < 205 then
        if h : i < 203 then
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case12NBound_201_ok)
          else
            (by rw [show i = 202 by omega]; exact case12NBound_202_ok)
        else
          if h : i < 204 then
            (by rw [show i = 203 by omega]; exact case12NBound_203_ok)
          else
            (by rw [show i = 204 by omega]; exact case12NBound_204_ok)
      else
        if h : i < 207 then
          if h : i < 206 then
            (by rw [show i = 205 by omega]; exact case12NBound_205_ok)
          else
            (by rw [show i = 206 by omega]; exact case12NBound_206_ok)
        else
          if h : i < 208 then
            (by rw [show i = 207 by omega]; exact case12NBound_207_ok)
          else
            (by rw [show i = 208 by omega]; exact case12NBound_208_ok)
    else
      if h : i < 213 then
        if h : i < 211 then
          if h : i < 210 then
            (by rw [show i = 209 by omega]; exact case12NBound_209_ok)
          else
            (by rw [show i = 210 by omega]; exact case12NBound_210_ok)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case12NBound_211_ok)
          else
            (by rw [show i = 212 by omega]; exact case12NBound_212_ok)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case12NBound_213_ok)
          else
            (by rw [show i = 214 by omega]; exact case12NBound_214_ok)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case12NBound_215_ok)
          else
            (by rw [show i = 216 by omega]; exact case12NBound_216_ok)
else
  if h : i < 232 then
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case12NBound_217_ok)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case12NBound_218_ok)
          else
            (by rw [show i = 219 by omega]; exact case12NBound_219_ok)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case12NBound_220_ok)
          else
            (by rw [show i = 221 by omega]; exact case12NBound_221_ok)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case12NBound_222_ok)
          else
            (by rw [show i = 223 by omega]; exact case12NBound_223_ok)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case12NBound_224_ok)
          else
            (by rw [show i = 225 by omega]; exact case12NBound_225_ok)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case12NBound_226_ok)
          else
            (by rw [show i = 227 by omega]; exact case12NBound_227_ok)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case12NBound_228_ok)
          else
            (by rw [show i = 229 by omega]; exact case12NBound_229_ok)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case12NBound_230_ok)
          else
            (by rw [show i = 231 by omega]; exact case12NBound_231_ok)
  else
    if h : i < 240 then
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case12NBound_232_ok)
          else
            (by rw [show i = 233 by omega]; exact case12NBound_233_ok)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case12NBound_234_ok)
          else
            (by rw [show i = 235 by omega]; exact case12NBound_235_ok)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case12NBound_236_ok)
          else
            (by rw [show i = 237 by omega]; exact case12NBound_237_ok)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case12NBound_238_ok)
          else
            (by rw [show i = 239 by omega]; exact case12NBound_239_ok)
    else
      if h : i < 244 then
        if h : i < 242 then
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case12NBound_240_ok)
          else
            (by rw [show i = 241 by omega]; exact case12NBound_241_ok)
        else
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case12NBound_242_ok)
          else
            (by rw [show i = 243 by omega]; exact case12NBound_243_ok)
      else
        if h : i < 246 then
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case12NBound_244_ok)
          else
            (by rw [show i = 245 by omega]; exact case12NBound_245_ok)
        else
          if h : i < 247 then
            (by rw [show i = 246 by omega]; exact case12NBound_246_ok)
          else
            (by rw [show i = 247 by omega]; exact case12NBound_247_ok)

private theorem case12MRow_bind_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    case12MRows_3.getD (i - 186) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 217 then
  if h : i < 201 then
    if h : i < 193 then
      if h : i < 189 then
        if h : i < 187 then
          (by rw [show i = 186 by omega]; exact case12MRow_186_bind)
        else
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case12MRow_187_bind)
          else
            (by rw [show i = 188 by omega]; exact case12MRow_188_bind)
      else
        if h : i < 191 then
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case12MRow_189_bind)
          else
            (by rw [show i = 190 by omega]; exact case12MRow_190_bind)
        else
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case12MRow_191_bind)
          else
            (by rw [show i = 192 by omega]; exact case12MRow_192_bind)
    else
      if h : i < 197 then
        if h : i < 195 then
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case12MRow_193_bind)
          else
            (by rw [show i = 194 by omega]; exact case12MRow_194_bind)
        else
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case12MRow_195_bind)
          else
            (by rw [show i = 196 by omega]; exact case12MRow_196_bind)
      else
        if h : i < 199 then
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case12MRow_197_bind)
          else
            (by rw [show i = 198 by omega]; exact case12MRow_198_bind)
        else
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case12MRow_199_bind)
          else
            (by rw [show i = 200 by omega]; exact case12MRow_200_bind)
  else
    if h : i < 209 then
      if h : i < 205 then
        if h : i < 203 then
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case12MRow_201_bind)
          else
            (by rw [show i = 202 by omega]; exact case12MRow_202_bind)
        else
          if h : i < 204 then
            (by rw [show i = 203 by omega]; exact case12MRow_203_bind)
          else
            (by rw [show i = 204 by omega]; exact case12MRow_204_bind)
      else
        if h : i < 207 then
          if h : i < 206 then
            (by rw [show i = 205 by omega]; exact case12MRow_205_bind)
          else
            (by rw [show i = 206 by omega]; exact case12MRow_206_bind)
        else
          if h : i < 208 then
            (by rw [show i = 207 by omega]; exact case12MRow_207_bind)
          else
            (by rw [show i = 208 by omega]; exact case12MRow_208_bind)
    else
      if h : i < 213 then
        if h : i < 211 then
          if h : i < 210 then
            (by rw [show i = 209 by omega]; exact case12MRow_209_bind)
          else
            (by rw [show i = 210 by omega]; exact case12MRow_210_bind)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case12MRow_211_bind)
          else
            (by rw [show i = 212 by omega]; exact case12MRow_212_bind)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case12MRow_213_bind)
          else
            (by rw [show i = 214 by omega]; exact case12MRow_214_bind)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case12MRow_215_bind)
          else
            (by rw [show i = 216 by omega]; exact case12MRow_216_bind)
else
  if h : i < 232 then
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case12MRow_217_bind)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case12MRow_218_bind)
          else
            (by rw [show i = 219 by omega]; exact case12MRow_219_bind)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case12MRow_220_bind)
          else
            (by rw [show i = 221 by omega]; exact case12MRow_221_bind)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case12MRow_222_bind)
          else
            (by rw [show i = 223 by omega]; exact case12MRow_223_bind)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case12MRow_224_bind)
          else
            (by rw [show i = 225 by omega]; exact case12MRow_225_bind)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case12MRow_226_bind)
          else
            (by rw [show i = 227 by omega]; exact case12MRow_227_bind)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case12MRow_228_bind)
          else
            (by rw [show i = 229 by omega]; exact case12MRow_229_bind)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case12MRow_230_bind)
          else
            (by rw [show i = 231 by omega]; exact case12MRow_231_bind)
  else
    if h : i < 240 then
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case12MRow_232_bind)
          else
            (by rw [show i = 233 by omega]; exact case12MRow_233_bind)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case12MRow_234_bind)
          else
            (by rw [show i = 235 by omega]; exact case12MRow_235_bind)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case12MRow_236_bind)
          else
            (by rw [show i = 237 by omega]; exact case12MRow_237_bind)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case12MRow_238_bind)
          else
            (by rw [show i = 239 by omega]; exact case12MRow_239_bind)
    else
      if h : i < 244 then
        if h : i < 242 then
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case12MRow_240_bind)
          else
            (by rw [show i = 241 by omega]; exact case12MRow_241_bind)
        else
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case12MRow_242_bind)
          else
            (by rw [show i = 243 by omega]; exact case12MRow_243_bind)
      else
        if h : i < 246 then
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case12MRow_244_bind)
          else
            (by rw [show i = 245 by omega]; exact case12MRow_245_bind)
        else
          if h : i < 247 then
            (by rw [show i = 246 by omega]; exact case12MRow_246_bind)
          else
            (by rw [show i = 247 by omega]; exact case12MRow_247_bind)

private theorem case12Row_ok_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_3.getD (i - 186) []) case12NPacked) = true := by
  exact if h : i < 217 then
  if h : i < 201 then
    if h : i < 193 then
      if h : i < 189 then
        if h : i < 187 then
          (by rw [show i = 186 by omega]; exact case12Row_186_ok)
        else
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case12Row_187_ok)
          else
            (by rw [show i = 188 by omega]; exact case12Row_188_ok)
      else
        if h : i < 191 then
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case12Row_189_ok)
          else
            (by rw [show i = 190 by omega]; exact case12Row_190_ok)
        else
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case12Row_191_ok)
          else
            (by rw [show i = 192 by omega]; exact case12Row_192_ok)
    else
      if h : i < 197 then
        if h : i < 195 then
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case12Row_193_ok)
          else
            (by rw [show i = 194 by omega]; exact case12Row_194_ok)
        else
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case12Row_195_ok)
          else
            (by rw [show i = 196 by omega]; exact case12Row_196_ok)
      else
        if h : i < 199 then
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case12Row_197_ok)
          else
            (by rw [show i = 198 by omega]; exact case12Row_198_ok)
        else
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case12Row_199_ok)
          else
            (by rw [show i = 200 by omega]; exact case12Row_200_ok)
  else
    if h : i < 209 then
      if h : i < 205 then
        if h : i < 203 then
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case12Row_201_ok)
          else
            (by rw [show i = 202 by omega]; exact case12Row_202_ok)
        else
          if h : i < 204 then
            (by rw [show i = 203 by omega]; exact case12Row_203_ok)
          else
            (by rw [show i = 204 by omega]; exact case12Row_204_ok)
      else
        if h : i < 207 then
          if h : i < 206 then
            (by rw [show i = 205 by omega]; exact case12Row_205_ok)
          else
            (by rw [show i = 206 by omega]; exact case12Row_206_ok)
        else
          if h : i < 208 then
            (by rw [show i = 207 by omega]; exact case12Row_207_ok)
          else
            (by rw [show i = 208 by omega]; exact case12Row_208_ok)
    else
      if h : i < 213 then
        if h : i < 211 then
          if h : i < 210 then
            (by rw [show i = 209 by omega]; exact case12Row_209_ok)
          else
            (by rw [show i = 210 by omega]; exact case12Row_210_ok)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case12Row_211_ok)
          else
            (by rw [show i = 212 by omega]; exact case12Row_212_ok)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case12Row_213_ok)
          else
            (by rw [show i = 214 by omega]; exact case12Row_214_ok)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case12Row_215_ok)
          else
            (by rw [show i = 216 by omega]; exact case12Row_216_ok)
else
  if h : i < 232 then
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case12Row_217_ok)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case12Row_218_ok)
          else
            (by rw [show i = 219 by omega]; exact case12Row_219_ok)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case12Row_220_ok)
          else
            (by rw [show i = 221 by omega]; exact case12Row_221_ok)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case12Row_222_ok)
          else
            (by rw [show i = 223 by omega]; exact case12Row_223_ok)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case12Row_224_ok)
          else
            (by rw [show i = 225 by omega]; exact case12Row_225_ok)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case12Row_226_ok)
          else
            (by rw [show i = 227 by omega]; exact case12Row_227_ok)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case12Row_228_ok)
          else
            (by rw [show i = 229 by omega]; exact case12Row_229_ok)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case12Row_230_ok)
          else
            (by rw [show i = 231 by omega]; exact case12Row_231_ok)
  else
    if h : i < 240 then
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case12Row_232_ok)
          else
            (by rw [show i = 233 by omega]; exact case12Row_233_ok)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case12Row_234_ok)
          else
            (by rw [show i = 235 by omega]; exact case12Row_235_ok)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case12Row_236_ok)
          else
            (by rw [show i = 237 by omega]; exact case12Row_237_ok)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case12Row_238_ok)
          else
            (by rw [show i = 239 by omega]; exact case12Row_239_ok)
    else
      if h : i < 244 then
        if h : i < 242 then
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case12Row_240_ok)
          else
            (by rw [show i = 241 by omega]; exact case12Row_241_ok)
        else
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case12Row_242_ok)
          else
            (by rw [show i = 243 by omega]; exact case12Row_243_ok)
      else
        if h : i < 246 then
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case12Row_244_ok)
          else
            (by rw [show i = 245 by omega]; exact case12Row_245_ok)
        else
          if h : i < 247 then
            (by rw [show i = 246 by omega]; exact case12Row_246_ok)
          else
            (by rw [show i = 247 by omega]; exact case12Row_247_ok)

private theorem case12NBound_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  exact if h : i < 279 then
  if h : i < 263 then
    if h : i < 255 then
      if h : i < 251 then
        if h : i < 249 then
          (by rw [show i = 248 by omega]; exact case12NBound_248_ok)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case12NBound_249_ok)
          else
            (by rw [show i = 250 by omega]; exact case12NBound_250_ok)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case12NBound_251_ok)
          else
            (by rw [show i = 252 by omega]; exact case12NBound_252_ok)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case12NBound_253_ok)
          else
            (by rw [show i = 254 by omega]; exact case12NBound_254_ok)
    else
      if h : i < 259 then
        if h : i < 257 then
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case12NBound_255_ok)
          else
            (by rw [show i = 256 by omega]; exact case12NBound_256_ok)
        else
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case12NBound_257_ok)
          else
            (by rw [show i = 258 by omega]; exact case12NBound_258_ok)
      else
        if h : i < 261 then
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case12NBound_259_ok)
          else
            (by rw [show i = 260 by omega]; exact case12NBound_260_ok)
        else
          if h : i < 262 then
            (by rw [show i = 261 by omega]; exact case12NBound_261_ok)
          else
            (by rw [show i = 262 by omega]; exact case12NBound_262_ok)
  else
    if h : i < 271 then
      if h : i < 267 then
        if h : i < 265 then
          if h : i < 264 then
            (by rw [show i = 263 by omega]; exact case12NBound_263_ok)
          else
            (by rw [show i = 264 by omega]; exact case12NBound_264_ok)
        else
          if h : i < 266 then
            (by rw [show i = 265 by omega]; exact case12NBound_265_ok)
          else
            (by rw [show i = 266 by omega]; exact case12NBound_266_ok)
      else
        if h : i < 269 then
          if h : i < 268 then
            (by rw [show i = 267 by omega]; exact case12NBound_267_ok)
          else
            (by rw [show i = 268 by omega]; exact case12NBound_268_ok)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case12NBound_269_ok)
          else
            (by rw [show i = 270 by omega]; exact case12NBound_270_ok)
    else
      if h : i < 275 then
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case12NBound_271_ok)
          else
            (by rw [show i = 272 by omega]; exact case12NBound_272_ok)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case12NBound_273_ok)
          else
            (by rw [show i = 274 by omega]; exact case12NBound_274_ok)
      else
        if h : i < 277 then
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case12NBound_275_ok)
          else
            (by rw [show i = 276 by omega]; exact case12NBound_276_ok)
        else
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case12NBound_277_ok)
          else
            (by rw [show i = 278 by omega]; exact case12NBound_278_ok)
else
  if h : i < 294 then
    if h : i < 286 then
      if h : i < 282 then
        if h : i < 280 then
          (by rw [show i = 279 by omega]; exact case12NBound_279_ok)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case12NBound_280_ok)
          else
            (by rw [show i = 281 by omega]; exact case12NBound_281_ok)
      else
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case12NBound_282_ok)
          else
            (by rw [show i = 283 by omega]; exact case12NBound_283_ok)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case12NBound_284_ok)
          else
            (by rw [show i = 285 by omega]; exact case12NBound_285_ok)
    else
      if h : i < 290 then
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case12NBound_286_ok)
          else
            (by rw [show i = 287 by omega]; exact case12NBound_287_ok)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case12NBound_288_ok)
          else
            (by rw [show i = 289 by omega]; exact case12NBound_289_ok)
      else
        if h : i < 292 then
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case12NBound_290_ok)
          else
            (by rw [show i = 291 by omega]; exact case12NBound_291_ok)
        else
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case12NBound_292_ok)
          else
            (by rw [show i = 293 by omega]; exact case12NBound_293_ok)
  else
    if h : i < 302 then
      if h : i < 298 then
        if h : i < 296 then
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case12NBound_294_ok)
          else
            (by rw [show i = 295 by omega]; exact case12NBound_295_ok)
        else
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case12NBound_296_ok)
          else
            (by rw [show i = 297 by omega]; exact case12NBound_297_ok)
      else
        if h : i < 300 then
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case12NBound_298_ok)
          else
            (by rw [show i = 299 by omega]; exact case12NBound_299_ok)
        else
          if h : i < 301 then
            (by rw [show i = 300 by omega]; exact case12NBound_300_ok)
          else
            (by rw [show i = 301 by omega]; exact case12NBound_301_ok)
    else
      if h : i < 306 then
        if h : i < 304 then
          if h : i < 303 then
            (by rw [show i = 302 by omega]; exact case12NBound_302_ok)
          else
            (by rw [show i = 303 by omega]; exact case12NBound_303_ok)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case12NBound_304_ok)
          else
            (by rw [show i = 305 by omega]; exact case12NBound_305_ok)
      else
        if h : i < 308 then
          if h : i < 307 then
            (by rw [show i = 306 by omega]; exact case12NBound_306_ok)
          else
            (by rw [show i = 307 by omega]; exact case12NBound_307_ok)
        else
          if h : i < 309 then
            (by rw [show i = 308 by omega]; exact case12NBound_308_ok)
          else
            (by rw [show i = 309 by omega]; exact case12NBound_309_ok)

private theorem case12MRow_bind_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    case12MRows_4.getD (i - 248) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 279 then
  if h : i < 263 then
    if h : i < 255 then
      if h : i < 251 then
        if h : i < 249 then
          (by rw [show i = 248 by omega]; exact case12MRow_248_bind)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case12MRow_249_bind)
          else
            (by rw [show i = 250 by omega]; exact case12MRow_250_bind)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case12MRow_251_bind)
          else
            (by rw [show i = 252 by omega]; exact case12MRow_252_bind)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case12MRow_253_bind)
          else
            (by rw [show i = 254 by omega]; exact case12MRow_254_bind)
    else
      if h : i < 259 then
        if h : i < 257 then
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case12MRow_255_bind)
          else
            (by rw [show i = 256 by omega]; exact case12MRow_256_bind)
        else
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case12MRow_257_bind)
          else
            (by rw [show i = 258 by omega]; exact case12MRow_258_bind)
      else
        if h : i < 261 then
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case12MRow_259_bind)
          else
            (by rw [show i = 260 by omega]; exact case12MRow_260_bind)
        else
          if h : i < 262 then
            (by rw [show i = 261 by omega]; exact case12MRow_261_bind)
          else
            (by rw [show i = 262 by omega]; exact case12MRow_262_bind)
  else
    if h : i < 271 then
      if h : i < 267 then
        if h : i < 265 then
          if h : i < 264 then
            (by rw [show i = 263 by omega]; exact case12MRow_263_bind)
          else
            (by rw [show i = 264 by omega]; exact case12MRow_264_bind)
        else
          if h : i < 266 then
            (by rw [show i = 265 by omega]; exact case12MRow_265_bind)
          else
            (by rw [show i = 266 by omega]; exact case12MRow_266_bind)
      else
        if h : i < 269 then
          if h : i < 268 then
            (by rw [show i = 267 by omega]; exact case12MRow_267_bind)
          else
            (by rw [show i = 268 by omega]; exact case12MRow_268_bind)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case12MRow_269_bind)
          else
            (by rw [show i = 270 by omega]; exact case12MRow_270_bind)
    else
      if h : i < 275 then
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case12MRow_271_bind)
          else
            (by rw [show i = 272 by omega]; exact case12MRow_272_bind)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case12MRow_273_bind)
          else
            (by rw [show i = 274 by omega]; exact case12MRow_274_bind)
      else
        if h : i < 277 then
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case12MRow_275_bind)
          else
            (by rw [show i = 276 by omega]; exact case12MRow_276_bind)
        else
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case12MRow_277_bind)
          else
            (by rw [show i = 278 by omega]; exact case12MRow_278_bind)
else
  if h : i < 294 then
    if h : i < 286 then
      if h : i < 282 then
        if h : i < 280 then
          (by rw [show i = 279 by omega]; exact case12MRow_279_bind)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case12MRow_280_bind)
          else
            (by rw [show i = 281 by omega]; exact case12MRow_281_bind)
      else
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case12MRow_282_bind)
          else
            (by rw [show i = 283 by omega]; exact case12MRow_283_bind)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case12MRow_284_bind)
          else
            (by rw [show i = 285 by omega]; exact case12MRow_285_bind)
    else
      if h : i < 290 then
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case12MRow_286_bind)
          else
            (by rw [show i = 287 by omega]; exact case12MRow_287_bind)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case12MRow_288_bind)
          else
            (by rw [show i = 289 by omega]; exact case12MRow_289_bind)
      else
        if h : i < 292 then
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case12MRow_290_bind)
          else
            (by rw [show i = 291 by omega]; exact case12MRow_291_bind)
        else
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case12MRow_292_bind)
          else
            (by rw [show i = 293 by omega]; exact case12MRow_293_bind)
  else
    if h : i < 302 then
      if h : i < 298 then
        if h : i < 296 then
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case12MRow_294_bind)
          else
            (by rw [show i = 295 by omega]; exact case12MRow_295_bind)
        else
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case12MRow_296_bind)
          else
            (by rw [show i = 297 by omega]; exact case12MRow_297_bind)
      else
        if h : i < 300 then
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case12MRow_298_bind)
          else
            (by rw [show i = 299 by omega]; exact case12MRow_299_bind)
        else
          if h : i < 301 then
            (by rw [show i = 300 by omega]; exact case12MRow_300_bind)
          else
            (by rw [show i = 301 by omega]; exact case12MRow_301_bind)
    else
      if h : i < 306 then
        if h : i < 304 then
          if h : i < 303 then
            (by rw [show i = 302 by omega]; exact case12MRow_302_bind)
          else
            (by rw [show i = 303 by omega]; exact case12MRow_303_bind)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case12MRow_304_bind)
          else
            (by rw [show i = 305 by omega]; exact case12MRow_305_bind)
      else
        if h : i < 308 then
          if h : i < 307 then
            (by rw [show i = 306 by omega]; exact case12MRow_306_bind)
          else
            (by rw [show i = 307 by omega]; exact case12MRow_307_bind)
        else
          if h : i < 309 then
            (by rw [show i = 308 by omega]; exact case12MRow_308_bind)
          else
            (by rw [show i = 309 by omega]; exact case12MRow_309_bind)

private theorem case12Row_ok_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_4.getD (i - 248) []) case12NPacked) = true := by
  exact if h : i < 279 then
  if h : i < 263 then
    if h : i < 255 then
      if h : i < 251 then
        if h : i < 249 then
          (by rw [show i = 248 by omega]; exact case12Row_248_ok)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case12Row_249_ok)
          else
            (by rw [show i = 250 by omega]; exact case12Row_250_ok)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case12Row_251_ok)
          else
            (by rw [show i = 252 by omega]; exact case12Row_252_ok)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case12Row_253_ok)
          else
            (by rw [show i = 254 by omega]; exact case12Row_254_ok)
    else
      if h : i < 259 then
        if h : i < 257 then
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case12Row_255_ok)
          else
            (by rw [show i = 256 by omega]; exact case12Row_256_ok)
        else
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case12Row_257_ok)
          else
            (by rw [show i = 258 by omega]; exact case12Row_258_ok)
      else
        if h : i < 261 then
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case12Row_259_ok)
          else
            (by rw [show i = 260 by omega]; exact case12Row_260_ok)
        else
          if h : i < 262 then
            (by rw [show i = 261 by omega]; exact case12Row_261_ok)
          else
            (by rw [show i = 262 by omega]; exact case12Row_262_ok)
  else
    if h : i < 271 then
      if h : i < 267 then
        if h : i < 265 then
          if h : i < 264 then
            (by rw [show i = 263 by omega]; exact case12Row_263_ok)
          else
            (by rw [show i = 264 by omega]; exact case12Row_264_ok)
        else
          if h : i < 266 then
            (by rw [show i = 265 by omega]; exact case12Row_265_ok)
          else
            (by rw [show i = 266 by omega]; exact case12Row_266_ok)
      else
        if h : i < 269 then
          if h : i < 268 then
            (by rw [show i = 267 by omega]; exact case12Row_267_ok)
          else
            (by rw [show i = 268 by omega]; exact case12Row_268_ok)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case12Row_269_ok)
          else
            (by rw [show i = 270 by omega]; exact case12Row_270_ok)
    else
      if h : i < 275 then
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case12Row_271_ok)
          else
            (by rw [show i = 272 by omega]; exact case12Row_272_ok)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case12Row_273_ok)
          else
            (by rw [show i = 274 by omega]; exact case12Row_274_ok)
      else
        if h : i < 277 then
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case12Row_275_ok)
          else
            (by rw [show i = 276 by omega]; exact case12Row_276_ok)
        else
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case12Row_277_ok)
          else
            (by rw [show i = 278 by omega]; exact case12Row_278_ok)
else
  if h : i < 294 then
    if h : i < 286 then
      if h : i < 282 then
        if h : i < 280 then
          (by rw [show i = 279 by omega]; exact case12Row_279_ok)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case12Row_280_ok)
          else
            (by rw [show i = 281 by omega]; exact case12Row_281_ok)
      else
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case12Row_282_ok)
          else
            (by rw [show i = 283 by omega]; exact case12Row_283_ok)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case12Row_284_ok)
          else
            (by rw [show i = 285 by omega]; exact case12Row_285_ok)
    else
      if h : i < 290 then
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case12Row_286_ok)
          else
            (by rw [show i = 287 by omega]; exact case12Row_287_ok)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case12Row_288_ok)
          else
            (by rw [show i = 289 by omega]; exact case12Row_289_ok)
      else
        if h : i < 292 then
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case12Row_290_ok)
          else
            (by rw [show i = 291 by omega]; exact case12Row_291_ok)
        else
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case12Row_292_ok)
          else
            (by rw [show i = 293 by omega]; exact case12Row_293_ok)
  else
    if h : i < 302 then
      if h : i < 298 then
        if h : i < 296 then
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case12Row_294_ok)
          else
            (by rw [show i = 295 by omega]; exact case12Row_295_ok)
        else
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case12Row_296_ok)
          else
            (by rw [show i = 297 by omega]; exact case12Row_297_ok)
      else
        if h : i < 300 then
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case12Row_298_ok)
          else
            (by rw [show i = 299 by omega]; exact case12Row_299_ok)
        else
          if h : i < 301 then
            (by rw [show i = 300 by omega]; exact case12Row_300_ok)
          else
            (by rw [show i = 301 by omega]; exact case12Row_301_ok)
    else
      if h : i < 306 then
        if h : i < 304 then
          if h : i < 303 then
            (by rw [show i = 302 by omega]; exact case12Row_302_ok)
          else
            (by rw [show i = 303 by omega]; exact case12Row_303_ok)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case12Row_304_ok)
          else
            (by rw [show i = 305 by omega]; exact case12Row_305_ok)
      else
        if h : i < 308 then
          if h : i < 307 then
            (by rw [show i = 306 by omega]; exact case12Row_306_ok)
          else
            (by rw [show i = 307 by omega]; exact case12Row_307_ok)
        else
          if h : i < 309 then
            (by rw [show i = 308 by omega]; exact case12Row_308_ok)
          else
            (by rw [show i = 309 by omega]; exact case12Row_309_ok)

private theorem case12NBound_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 372) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  exact if h : i < 341 then
  if h : i < 325 then
    if h : i < 317 then
      if h : i < 313 then
        if h : i < 311 then
          (by rw [show i = 310 by omega]; exact case12NBound_310_ok)
        else
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case12NBound_311_ok)
          else
            (by rw [show i = 312 by omega]; exact case12NBound_312_ok)
      else
        if h : i < 315 then
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case12NBound_313_ok)
          else
            (by rw [show i = 314 by omega]; exact case12NBound_314_ok)
        else
          if h : i < 316 then
            (by rw [show i = 315 by omega]; exact case12NBound_315_ok)
          else
            (by rw [show i = 316 by omega]; exact case12NBound_316_ok)
    else
      if h : i < 321 then
        if h : i < 319 then
          if h : i < 318 then
            (by rw [show i = 317 by omega]; exact case12NBound_317_ok)
          else
            (by rw [show i = 318 by omega]; exact case12NBound_318_ok)
        else
          if h : i < 320 then
            (by rw [show i = 319 by omega]; exact case12NBound_319_ok)
          else
            (by rw [show i = 320 by omega]; exact case12NBound_320_ok)
      else
        if h : i < 323 then
          if h : i < 322 then
            (by rw [show i = 321 by omega]; exact case12NBound_321_ok)
          else
            (by rw [show i = 322 by omega]; exact case12NBound_322_ok)
        else
          if h : i < 324 then
            (by rw [show i = 323 by omega]; exact case12NBound_323_ok)
          else
            (by rw [show i = 324 by omega]; exact case12NBound_324_ok)
  else
    if h : i < 333 then
      if h : i < 329 then
        if h : i < 327 then
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case12NBound_325_ok)
          else
            (by rw [show i = 326 by omega]; exact case12NBound_326_ok)
        else
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case12NBound_327_ok)
          else
            (by rw [show i = 328 by omega]; exact case12NBound_328_ok)
      else
        if h : i < 331 then
          if h : i < 330 then
            (by rw [show i = 329 by omega]; exact case12NBound_329_ok)
          else
            (by rw [show i = 330 by omega]; exact case12NBound_330_ok)
        else
          if h : i < 332 then
            (by rw [show i = 331 by omega]; exact case12NBound_331_ok)
          else
            (by rw [show i = 332 by omega]; exact case12NBound_332_ok)
    else
      if h : i < 337 then
        if h : i < 335 then
          if h : i < 334 then
            (by rw [show i = 333 by omega]; exact case12NBound_333_ok)
          else
            (by rw [show i = 334 by omega]; exact case12NBound_334_ok)
        else
          if h : i < 336 then
            (by rw [show i = 335 by omega]; exact case12NBound_335_ok)
          else
            (by rw [show i = 336 by omega]; exact case12NBound_336_ok)
      else
        if h : i < 339 then
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case12NBound_337_ok)
          else
            (by rw [show i = 338 by omega]; exact case12NBound_338_ok)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case12NBound_339_ok)
          else
            (by rw [show i = 340 by omega]; exact case12NBound_340_ok)
else
  if h : i < 356 then
    if h : i < 348 then
      if h : i < 344 then
        if h : i < 342 then
          (by rw [show i = 341 by omega]; exact case12NBound_341_ok)
        else
          if h : i < 343 then
            (by rw [show i = 342 by omega]; exact case12NBound_342_ok)
          else
            (by rw [show i = 343 by omega]; exact case12NBound_343_ok)
      else
        if h : i < 346 then
          if h : i < 345 then
            (by rw [show i = 344 by omega]; exact case12NBound_344_ok)
          else
            (by rw [show i = 345 by omega]; exact case12NBound_345_ok)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case12NBound_346_ok)
          else
            (by rw [show i = 347 by omega]; exact case12NBound_347_ok)
    else
      if h : i < 352 then
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case12NBound_348_ok)
          else
            (by rw [show i = 349 by omega]; exact case12NBound_349_ok)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case12NBound_350_ok)
          else
            (by rw [show i = 351 by omega]; exact case12NBound_351_ok)
      else
        if h : i < 354 then
          if h : i < 353 then
            (by rw [show i = 352 by omega]; exact case12NBound_352_ok)
          else
            (by rw [show i = 353 by omega]; exact case12NBound_353_ok)
        else
          if h : i < 355 then
            (by rw [show i = 354 by omega]; exact case12NBound_354_ok)
          else
            (by rw [show i = 355 by omega]; exact case12NBound_355_ok)
  else
    if h : i < 364 then
      if h : i < 360 then
        if h : i < 358 then
          if h : i < 357 then
            (by rw [show i = 356 by omega]; exact case12NBound_356_ok)
          else
            (by rw [show i = 357 by omega]; exact case12NBound_357_ok)
        else
          if h : i < 359 then
            (by rw [show i = 358 by omega]; exact case12NBound_358_ok)
          else
            (by rw [show i = 359 by omega]; exact case12NBound_359_ok)
      else
        if h : i < 362 then
          if h : i < 361 then
            (by rw [show i = 360 by omega]; exact case12NBound_360_ok)
          else
            (by rw [show i = 361 by omega]; exact case12NBound_361_ok)
        else
          if h : i < 363 then
            (by rw [show i = 362 by omega]; exact case12NBound_362_ok)
          else
            (by rw [show i = 363 by omega]; exact case12NBound_363_ok)
    else
      if h : i < 368 then
        if h : i < 366 then
          if h : i < 365 then
            (by rw [show i = 364 by omega]; exact case12NBound_364_ok)
          else
            (by rw [show i = 365 by omega]; exact case12NBound_365_ok)
        else
          if h : i < 367 then
            (by rw [show i = 366 by omega]; exact case12NBound_366_ok)
          else
            (by rw [show i = 367 by omega]; exact case12NBound_367_ok)
      else
        if h : i < 370 then
          if h : i < 369 then
            (by rw [show i = 368 by omega]; exact case12NBound_368_ok)
          else
            (by rw [show i = 369 by omega]; exact case12NBound_369_ok)
        else
          if h : i < 371 then
            (by rw [show i = 370 by omega]; exact case12NBound_370_ok)
          else
            (by rw [show i = 371 by omega]; exact case12NBound_371_ok)

private theorem case12MRow_bind_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 372) :
    case12MRows_5.getD (i - 310) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 341 then
  if h : i < 325 then
    if h : i < 317 then
      if h : i < 313 then
        if h : i < 311 then
          (by rw [show i = 310 by omega]; exact case12MRow_310_bind)
        else
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case12MRow_311_bind)
          else
            (by rw [show i = 312 by omega]; exact case12MRow_312_bind)
      else
        if h : i < 315 then
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case12MRow_313_bind)
          else
            (by rw [show i = 314 by omega]; exact case12MRow_314_bind)
        else
          if h : i < 316 then
            (by rw [show i = 315 by omega]; exact case12MRow_315_bind)
          else
            (by rw [show i = 316 by omega]; exact case12MRow_316_bind)
    else
      if h : i < 321 then
        if h : i < 319 then
          if h : i < 318 then
            (by rw [show i = 317 by omega]; exact case12MRow_317_bind)
          else
            (by rw [show i = 318 by omega]; exact case12MRow_318_bind)
        else
          if h : i < 320 then
            (by rw [show i = 319 by omega]; exact case12MRow_319_bind)
          else
            (by rw [show i = 320 by omega]; exact case12MRow_320_bind)
      else
        if h : i < 323 then
          if h : i < 322 then
            (by rw [show i = 321 by omega]; exact case12MRow_321_bind)
          else
            (by rw [show i = 322 by omega]; exact case12MRow_322_bind)
        else
          if h : i < 324 then
            (by rw [show i = 323 by omega]; exact case12MRow_323_bind)
          else
            (by rw [show i = 324 by omega]; exact case12MRow_324_bind)
  else
    if h : i < 333 then
      if h : i < 329 then
        if h : i < 327 then
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case12MRow_325_bind)
          else
            (by rw [show i = 326 by omega]; exact case12MRow_326_bind)
        else
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case12MRow_327_bind)
          else
            (by rw [show i = 328 by omega]; exact case12MRow_328_bind)
      else
        if h : i < 331 then
          if h : i < 330 then
            (by rw [show i = 329 by omega]; exact case12MRow_329_bind)
          else
            (by rw [show i = 330 by omega]; exact case12MRow_330_bind)
        else
          if h : i < 332 then
            (by rw [show i = 331 by omega]; exact case12MRow_331_bind)
          else
            (by rw [show i = 332 by omega]; exact case12MRow_332_bind)
    else
      if h : i < 337 then
        if h : i < 335 then
          if h : i < 334 then
            (by rw [show i = 333 by omega]; exact case12MRow_333_bind)
          else
            (by rw [show i = 334 by omega]; exact case12MRow_334_bind)
        else
          if h : i < 336 then
            (by rw [show i = 335 by omega]; exact case12MRow_335_bind)
          else
            (by rw [show i = 336 by omega]; exact case12MRow_336_bind)
      else
        if h : i < 339 then
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case12MRow_337_bind)
          else
            (by rw [show i = 338 by omega]; exact case12MRow_338_bind)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case12MRow_339_bind)
          else
            (by rw [show i = 340 by omega]; exact case12MRow_340_bind)
else
  if h : i < 356 then
    if h : i < 348 then
      if h : i < 344 then
        if h : i < 342 then
          (by rw [show i = 341 by omega]; exact case12MRow_341_bind)
        else
          if h : i < 343 then
            (by rw [show i = 342 by omega]; exact case12MRow_342_bind)
          else
            (by rw [show i = 343 by omega]; exact case12MRow_343_bind)
      else
        if h : i < 346 then
          if h : i < 345 then
            (by rw [show i = 344 by omega]; exact case12MRow_344_bind)
          else
            (by rw [show i = 345 by omega]; exact case12MRow_345_bind)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case12MRow_346_bind)
          else
            (by rw [show i = 347 by omega]; exact case12MRow_347_bind)
    else
      if h : i < 352 then
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case12MRow_348_bind)
          else
            (by rw [show i = 349 by omega]; exact case12MRow_349_bind)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case12MRow_350_bind)
          else
            (by rw [show i = 351 by omega]; exact case12MRow_351_bind)
      else
        if h : i < 354 then
          if h : i < 353 then
            (by rw [show i = 352 by omega]; exact case12MRow_352_bind)
          else
            (by rw [show i = 353 by omega]; exact case12MRow_353_bind)
        else
          if h : i < 355 then
            (by rw [show i = 354 by omega]; exact case12MRow_354_bind)
          else
            (by rw [show i = 355 by omega]; exact case12MRow_355_bind)
  else
    if h : i < 364 then
      if h : i < 360 then
        if h : i < 358 then
          if h : i < 357 then
            (by rw [show i = 356 by omega]; exact case12MRow_356_bind)
          else
            (by rw [show i = 357 by omega]; exact case12MRow_357_bind)
        else
          if h : i < 359 then
            (by rw [show i = 358 by omega]; exact case12MRow_358_bind)
          else
            (by rw [show i = 359 by omega]; exact case12MRow_359_bind)
      else
        if h : i < 362 then
          if h : i < 361 then
            (by rw [show i = 360 by omega]; exact case12MRow_360_bind)
          else
            (by rw [show i = 361 by omega]; exact case12MRow_361_bind)
        else
          if h : i < 363 then
            (by rw [show i = 362 by omega]; exact case12MRow_362_bind)
          else
            (by rw [show i = 363 by omega]; exact case12MRow_363_bind)
    else
      if h : i < 368 then
        if h : i < 366 then
          if h : i < 365 then
            (by rw [show i = 364 by omega]; exact case12MRow_364_bind)
          else
            (by rw [show i = 365 by omega]; exact case12MRow_365_bind)
        else
          if h : i < 367 then
            (by rw [show i = 366 by omega]; exact case12MRow_366_bind)
          else
            (by rw [show i = 367 by omega]; exact case12MRow_367_bind)
      else
        if h : i < 370 then
          if h : i < 369 then
            (by rw [show i = 368 by omega]; exact case12MRow_368_bind)
          else
            (by rw [show i = 369 by omega]; exact case12MRow_369_bind)
        else
          if h : i < 371 then
            (by rw [show i = 370 by omega]; exact case12MRow_370_bind)
          else
            (by rw [show i = 371 by omega]; exact case12MRow_371_bind)

private theorem case12Row_ok_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 372) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_5.getD (i - 310) []) case12NPacked) = true := by
  exact if h : i < 341 then
  if h : i < 325 then
    if h : i < 317 then
      if h : i < 313 then
        if h : i < 311 then
          (by rw [show i = 310 by omega]; exact case12Row_310_ok)
        else
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case12Row_311_ok)
          else
            (by rw [show i = 312 by omega]; exact case12Row_312_ok)
      else
        if h : i < 315 then
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case12Row_313_ok)
          else
            (by rw [show i = 314 by omega]; exact case12Row_314_ok)
        else
          if h : i < 316 then
            (by rw [show i = 315 by omega]; exact case12Row_315_ok)
          else
            (by rw [show i = 316 by omega]; exact case12Row_316_ok)
    else
      if h : i < 321 then
        if h : i < 319 then
          if h : i < 318 then
            (by rw [show i = 317 by omega]; exact case12Row_317_ok)
          else
            (by rw [show i = 318 by omega]; exact case12Row_318_ok)
        else
          if h : i < 320 then
            (by rw [show i = 319 by omega]; exact case12Row_319_ok)
          else
            (by rw [show i = 320 by omega]; exact case12Row_320_ok)
      else
        if h : i < 323 then
          if h : i < 322 then
            (by rw [show i = 321 by omega]; exact case12Row_321_ok)
          else
            (by rw [show i = 322 by omega]; exact case12Row_322_ok)
        else
          if h : i < 324 then
            (by rw [show i = 323 by omega]; exact case12Row_323_ok)
          else
            (by rw [show i = 324 by omega]; exact case12Row_324_ok)
  else
    if h : i < 333 then
      if h : i < 329 then
        if h : i < 327 then
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case12Row_325_ok)
          else
            (by rw [show i = 326 by omega]; exact case12Row_326_ok)
        else
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case12Row_327_ok)
          else
            (by rw [show i = 328 by omega]; exact case12Row_328_ok)
      else
        if h : i < 331 then
          if h : i < 330 then
            (by rw [show i = 329 by omega]; exact case12Row_329_ok)
          else
            (by rw [show i = 330 by omega]; exact case12Row_330_ok)
        else
          if h : i < 332 then
            (by rw [show i = 331 by omega]; exact case12Row_331_ok)
          else
            (by rw [show i = 332 by omega]; exact case12Row_332_ok)
    else
      if h : i < 337 then
        if h : i < 335 then
          if h : i < 334 then
            (by rw [show i = 333 by omega]; exact case12Row_333_ok)
          else
            (by rw [show i = 334 by omega]; exact case12Row_334_ok)
        else
          if h : i < 336 then
            (by rw [show i = 335 by omega]; exact case12Row_335_ok)
          else
            (by rw [show i = 336 by omega]; exact case12Row_336_ok)
      else
        if h : i < 339 then
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case12Row_337_ok)
          else
            (by rw [show i = 338 by omega]; exact case12Row_338_ok)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case12Row_339_ok)
          else
            (by rw [show i = 340 by omega]; exact case12Row_340_ok)
else
  if h : i < 356 then
    if h : i < 348 then
      if h : i < 344 then
        if h : i < 342 then
          (by rw [show i = 341 by omega]; exact case12Row_341_ok)
        else
          if h : i < 343 then
            (by rw [show i = 342 by omega]; exact case12Row_342_ok)
          else
            (by rw [show i = 343 by omega]; exact case12Row_343_ok)
      else
        if h : i < 346 then
          if h : i < 345 then
            (by rw [show i = 344 by omega]; exact case12Row_344_ok)
          else
            (by rw [show i = 345 by omega]; exact case12Row_345_ok)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case12Row_346_ok)
          else
            (by rw [show i = 347 by omega]; exact case12Row_347_ok)
    else
      if h : i < 352 then
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case12Row_348_ok)
          else
            (by rw [show i = 349 by omega]; exact case12Row_349_ok)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case12Row_350_ok)
          else
            (by rw [show i = 351 by omega]; exact case12Row_351_ok)
      else
        if h : i < 354 then
          if h : i < 353 then
            (by rw [show i = 352 by omega]; exact case12Row_352_ok)
          else
            (by rw [show i = 353 by omega]; exact case12Row_353_ok)
        else
          if h : i < 355 then
            (by rw [show i = 354 by omega]; exact case12Row_354_ok)
          else
            (by rw [show i = 355 by omega]; exact case12Row_355_ok)
  else
    if h : i < 364 then
      if h : i < 360 then
        if h : i < 358 then
          if h : i < 357 then
            (by rw [show i = 356 by omega]; exact case12Row_356_ok)
          else
            (by rw [show i = 357 by omega]; exact case12Row_357_ok)
        else
          if h : i < 359 then
            (by rw [show i = 358 by omega]; exact case12Row_358_ok)
          else
            (by rw [show i = 359 by omega]; exact case12Row_359_ok)
      else
        if h : i < 362 then
          if h : i < 361 then
            (by rw [show i = 360 by omega]; exact case12Row_360_ok)
          else
            (by rw [show i = 361 by omega]; exact case12Row_361_ok)
        else
          if h : i < 363 then
            (by rw [show i = 362 by omega]; exact case12Row_362_ok)
          else
            (by rw [show i = 363 by omega]; exact case12Row_363_ok)
    else
      if h : i < 368 then
        if h : i < 366 then
          if h : i < 365 then
            (by rw [show i = 364 by omega]; exact case12Row_364_ok)
          else
            (by rw [show i = 365 by omega]; exact case12Row_365_ok)
        else
          if h : i < 367 then
            (by rw [show i = 366 by omega]; exact case12Row_366_ok)
          else
            (by rw [show i = 367 by omega]; exact case12Row_367_ok)
      else
        if h : i < 370 then
          if h : i < 369 then
            (by rw [show i = 368 by omega]; exact case12Row_368_ok)
          else
            (by rw [show i = 369 by omega]; exact case12Row_369_ok)
        else
          if h : i < 371 then
            (by rw [show i = 370 by omega]; exact case12Row_370_ok)
          else
            (by rw [show i = 371 by omega]; exact case12Row_371_ok)

private theorem case12MTree_1_3_nb (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 186) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true :=
  if h : i < 124 then case12NBound_c1 i h1 h else case12NBound_c2 i (by omega) h2

private theorem case12MTree_1_3_mb (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 186) :
    case12MTree_1_3.getD (i - 62) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case12MTree_1_3
  by_cases h : i < 124
  · rw [getD_append_left_eq _ _ _ (by rw [case12MRows_1_len]; omega)]; exact case12MRow_bind_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MRows_1_len]; omega), case12MRows_1_len, Nat.sub_sub]
    simpa [show 62 + (124 - 62) = 124 by omega] using case12MRow_bind_c2 i (by omega) h2

private theorem case12MTree_1_3_rk (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 186) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MTree_1_3.getD (i - 62) []) case12NPacked) = true := by
  unfold case12MTree_1_3
  by_cases h : i < 124
  · rw [getD_append_left_eq _ _ _ (by rw [case12MRows_1_len]; omega)]; exact case12Row_ok_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MRows_1_len]; omega), case12MRows_1_len, Nat.sub_sub]
    simpa [show 62 + (124 - 62) = 124 by omega] using case12Row_ok_c2 i (by omega) h2

private theorem case12MTree_0_3_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 186) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true :=
  if h : i < 62 then case12NBound_c0 i h1 h else case12MTree_1_3_nb i (by omega) h2

private theorem case12MTree_0_3_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 186) :
    case12MTree_0_3.getD (i - 0) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case12MTree_0_3
  by_cases h : i < 62
  · rw [getD_append_left_eq _ _ _ (by rw [case12MRows_0_len]; omega)]; exact case12MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MRows_0_len]; omega), case12MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (62 - 0) = 62 by omega] using case12MTree_1_3_mb i (by omega) h2

private theorem case12MTree_0_3_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 186) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MTree_0_3.getD (i - 0) []) case12NPacked) = true := by
  unfold case12MTree_0_3
  by_cases h : i < 62
  · rw [getD_append_left_eq _ _ _ (by rw [case12MRows_0_len]; omega)]; exact case12Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MRows_0_len]; omega), case12MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (62 - 0) = 62 by omega] using case12MTree_1_3_rk i (by omega) h2

private theorem case12MTree_4_6_nb (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 372) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true :=
  if h : i < 310 then case12NBound_c4 i h1 h else case12NBound_c5 i (by omega) h2

private theorem case12MTree_4_6_mb (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 372) :
    case12MTree_4_6.getD (i - 248) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case12MTree_4_6
  by_cases h : i < 310
  · rw [getD_append_left_eq _ _ _ (by rw [case12MRows_4_len]; omega)]; exact case12MRow_bind_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MRows_4_len]; omega), case12MRows_4_len, Nat.sub_sub]
    simpa [show 248 + (310 - 248) = 310 by omega] using case12MRow_bind_c5 i (by omega) h2

private theorem case12MTree_4_6_rk (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 372) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MTree_4_6.getD (i - 248) []) case12NPacked) = true := by
  unfold case12MTree_4_6
  by_cases h : i < 310
  · rw [getD_append_left_eq _ _ _ (by rw [case12MRows_4_len]; omega)]; exact case12Row_ok_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MRows_4_len]; omega), case12MRows_4_len, Nat.sub_sub]
    simpa [show 248 + (310 - 248) = 310 by omega] using case12Row_ok_c5 i (by omega) h2

private theorem case12MTree_3_6_nb (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 372) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true :=
  if h : i < 248 then case12NBound_c3 i h1 h else case12MTree_4_6_nb i (by omega) h2

private theorem case12MTree_3_6_mb (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 372) :
    case12MTree_3_6.getD (i - 186) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case12MTree_3_6
  by_cases h : i < 248
  · rw [getD_append_left_eq _ _ _ (by rw [case12MRows_3_len]; omega)]; exact case12MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MRows_3_len]; omega), case12MRows_3_len, Nat.sub_sub]
    simpa [show 186 + (248 - 186) = 248 by omega] using case12MTree_4_6_mb i (by omega) h2

private theorem case12MTree_3_6_rk (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 372) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MTree_3_6.getD (i - 186) []) case12NPacked) = true := by
  unfold case12MTree_3_6
  by_cases h : i < 248
  · rw [getD_append_left_eq _ _ _ (by rw [case12MRows_3_len]; omega)]; exact case12Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MRows_3_len]; omega), case12MRows_3_len, Nat.sub_sub]
    simpa [show 186 + (248 - 186) = 248 by omega] using case12MTree_4_6_rk i (by omega) h2

private theorem case12MTree_0_6_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 372) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true :=
  if h : i < 186 then case12MTree_0_3_nb i h1 h else case12MTree_3_6_nb i (by omega) h2

private theorem case12MTree_0_6_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 372) :
    case12MTree_0_6.getD (i - 0) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case12MTree_0_6
  by_cases h : i < 186
  · rw [getD_append_left_eq _ _ _ (by rw [case12MTree_0_3_len]; omega)]; exact case12MTree_0_3_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MTree_0_3_len]; omega), case12MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (186 - 0) = 186 by omega] using case12MTree_3_6_mb i (by omega) h2

private theorem case12MTree_0_6_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 372) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MTree_0_6.getD (i - 0) []) case12NPacked) = true := by
  unfold case12MTree_0_6
  by_cases h : i < 186
  · rw [getD_append_left_eq _ _ _ (by rw [case12MTree_0_3_len]; omega)]; exact case12MTree_0_3_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case12MTree_0_3_len]; omega), case12MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (186 - 0) = 186 by omega] using case12MTree_3_6_rk i (by omega) h2

private theorem case12NPacked_all_ok : ∀ x ∈ case12NPacked, checkLimbBoundB 30 1073741824 1009 372 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 372 := by simpa [case12NPacked_length] using hi
  have hx_eq : x = case12NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case12MTree_0_6_nb i (Nat.zero_le _) hi'

private theorem case12N_bound : ∀ r ∈ case12N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 30 1073741824 1009 (by norm_num) (by omega) (by omega) 372 x (case12NPacked_all_ok x hx)).1 j

private theorem case12NPacked_eq_map : case12NPacked = case12N.map (packLimbs 30) := by
  unfold case12N
  rw [List.map_map]
  have hcongr : case12NPacked.map (packLimbs 30 ∘ fun x => (List.range 372).map (getLimb 30 x)) =
      case12NPacked.map id :=
    List.map_congr_left fun x hx =>
      packLimbs_getLimb_eq_B 30 372 x
        (checkLimbBoundB_sound 30 1073741824 1009 (by norm_num) (by omega) (by omega) 372 x (case12NPacked_all_ok x hx)).2
  rw [List.map_id] at hcongr
  exact hcongr.symm

private theorem case12MRow_getD_bind (i : ℕ) (hi : i < 372) :
    case12MRows.getD i [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case12MTree_0_6_mb i (Nat.zero_le _) hi

private theorem case12_row_checks : ∀ i : ℕ, i < 372 →
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows.getD i []) case12NPacked) = true := fun i hi => by
  simpa using case12MTree_0_6_rk i (Nat.zero_le _) hi

private theorem case12MRows_len : ∀ r ∈ case12MRows, r.length ≤ 372 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 372 := by simpa [case12MRows_length] using hi
  have hr_eq : r = case12MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case12MRow_getD_bind i hi', List.length_map, case12PivLow_length]

private theorem case12MRows_bound : ∀ r ∈ case12MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 372 := by simpa [case12MRows_length] using hi
  have hr_eq : r = case12MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case12MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case12M_bind (i j : Fin 372) :
    (case12MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case12.n case12.V (case12Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case12Low.getD (case12Cols j).val ⟨0, 0, 0⟩) := by
  rw [case12MRow_getD_bind i.val i.isLt]
  have hj : j.val < case12PivLow.length := by rw [case12PivLow_length]; exact j.isLt
  simp only [case12]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case12PivLow ⟨0, 0, 0⟩ hj, case12PivLow_getD j]

/-- O(R) exact equality check binding `case12Rows` to `expectedAllRows53`. -/
private theorem case12Rows_eq_expected :
    expectedAllRows53 case12.n case12.A case12.B case12.V (case12.C.emod 2).toNat (case12.E.emod 2).toNat = case12Rows := by
  decide +kernel

theorem fiveThreeWitness_case12 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case12 :=
  fiveThreeWitness_of_row_checks_B case12_valid (R := 372) (N := 374) (p := 1009) (B := 30) (base := 1073741824)
    (by omega) (by norm_num) case12Cols case12Cols_inj
    case12Low case12Low_length case12Low_nodup case12Low_all_lower
    case12Rows case12Rows_length (expectedAllRows53_cover case12_valid case12Rows_eq_expected)
    case12MRows case12N case12MRows_length case12N_length case12MRows_len
    case12MRows_bound case12N_bound (by norm_num)
    case12M_bind case12NPacked case12NPacked_eq_map case12_row_checks

/-- Unconditional exclusion of slope cell `(9/4, 5/2)` for 5+3. -/
theorem fiveThree_case12_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case12.left case12.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case12.left case12.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case12_mem fiveThreeWitness_case12 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case12
#print axioms Conjectures.Erdos.P931.fiveThree_case12_excludes
