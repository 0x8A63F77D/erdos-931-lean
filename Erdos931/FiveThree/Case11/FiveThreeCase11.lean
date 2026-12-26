module
public import Erdos931.FiveThree.Case11.FiveThreeCase11Check0
public import Erdos931.FiveThree.Case11.FiveThreeCase11Check1
public import Erdos931.FiveThree.Case11.FiveThreeCase11Check2
public import Erdos931.FiveThree.Case11.FiveThreeCase11Check3
public import Erdos931.FiveThree.Case11.FiveThreeCase11Check4
public import Erdos931.FiveThree.Case11.FiveThreeCase11Check5

@[expose] public section

/-!
# Verified Case 11 (`(9/4, 9/4)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 6 kernel-checked mod-1009 inverse chunks (343×343,
`B=30`-bit limbs) with `FiveThreeGenBridge`, `FiveThreeFirstOrder`,
and `FiveThreeWeights`. Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case11MRows_0 : List (List ℕ) := [
  case11MRow_0, case11MRow_1, case11MRow_2, case11MRow_3, case11MRow_4, case11MRow_5, case11MRow_6, case11MRow_7,
  case11MRow_8, case11MRow_9, case11MRow_10, case11MRow_11, case11MRow_12, case11MRow_13, case11MRow_14, case11MRow_15,
  case11MRow_16, case11MRow_17, case11MRow_18, case11MRow_19, case11MRow_20, case11MRow_21, case11MRow_22, case11MRow_23,
  case11MRow_24, case11MRow_25, case11MRow_26, case11MRow_27, case11MRow_28, case11MRow_29, case11MRow_30, case11MRow_31,
  case11MRow_32, case11MRow_33, case11MRow_34, case11MRow_35, case11MRow_36, case11MRow_37, case11MRow_38, case11MRow_39,
  case11MRow_40, case11MRow_41, case11MRow_42, case11MRow_43, case11MRow_44, case11MRow_45, case11MRow_46, case11MRow_47,
  case11MRow_48, case11MRow_49, case11MRow_50, case11MRow_51, case11MRow_52, case11MRow_53, case11MRow_54, case11MRow_55,
  case11MRow_56, case11MRow_57
]
private theorem case11MRows_0_len : case11MRows_0.length = 58 := by simp only [case11MRows_0, List.length_cons, List.length_nil]

private def case11MRows_1 : List (List ℕ) := [
  case11MRow_58, case11MRow_59, case11MRow_60, case11MRow_61, case11MRow_62, case11MRow_63, case11MRow_64, case11MRow_65,
  case11MRow_66, case11MRow_67, case11MRow_68, case11MRow_69, case11MRow_70, case11MRow_71, case11MRow_72, case11MRow_73,
  case11MRow_74, case11MRow_75, case11MRow_76, case11MRow_77, case11MRow_78, case11MRow_79, case11MRow_80, case11MRow_81,
  case11MRow_82, case11MRow_83, case11MRow_84, case11MRow_85, case11MRow_86, case11MRow_87, case11MRow_88, case11MRow_89,
  case11MRow_90, case11MRow_91, case11MRow_92, case11MRow_93, case11MRow_94, case11MRow_95, case11MRow_96, case11MRow_97,
  case11MRow_98, case11MRow_99, case11MRow_100, case11MRow_101, case11MRow_102, case11MRow_103, case11MRow_104, case11MRow_105,
  case11MRow_106, case11MRow_107, case11MRow_108, case11MRow_109, case11MRow_110, case11MRow_111, case11MRow_112, case11MRow_113,
  case11MRow_114, case11MRow_115
]
private theorem case11MRows_1_len : case11MRows_1.length = 58 := by simp only [case11MRows_1, List.length_cons, List.length_nil]

private def case11MRows_2 : List (List ℕ) := [
  case11MRow_116, case11MRow_117, case11MRow_118, case11MRow_119, case11MRow_120, case11MRow_121, case11MRow_122, case11MRow_123,
  case11MRow_124, case11MRow_125, case11MRow_126, case11MRow_127, case11MRow_128, case11MRow_129, case11MRow_130, case11MRow_131,
  case11MRow_132, case11MRow_133, case11MRow_134, case11MRow_135, case11MRow_136, case11MRow_137, case11MRow_138, case11MRow_139,
  case11MRow_140, case11MRow_141, case11MRow_142, case11MRow_143, case11MRow_144, case11MRow_145, case11MRow_146, case11MRow_147,
  case11MRow_148, case11MRow_149, case11MRow_150, case11MRow_151, case11MRow_152, case11MRow_153, case11MRow_154, case11MRow_155,
  case11MRow_156, case11MRow_157, case11MRow_158, case11MRow_159, case11MRow_160, case11MRow_161, case11MRow_162, case11MRow_163,
  case11MRow_164, case11MRow_165, case11MRow_166, case11MRow_167, case11MRow_168, case11MRow_169, case11MRow_170, case11MRow_171,
  case11MRow_172, case11MRow_173
]
private theorem case11MRows_2_len : case11MRows_2.length = 58 := by simp only [case11MRows_2, List.length_cons, List.length_nil]

private def case11MRows_3 : List (List ℕ) := [
  case11MRow_174, case11MRow_175, case11MRow_176, case11MRow_177, case11MRow_178, case11MRow_179, case11MRow_180, case11MRow_181,
  case11MRow_182, case11MRow_183, case11MRow_184, case11MRow_185, case11MRow_186, case11MRow_187, case11MRow_188, case11MRow_189,
  case11MRow_190, case11MRow_191, case11MRow_192, case11MRow_193, case11MRow_194, case11MRow_195, case11MRow_196, case11MRow_197,
  case11MRow_198, case11MRow_199, case11MRow_200, case11MRow_201, case11MRow_202, case11MRow_203, case11MRow_204, case11MRow_205,
  case11MRow_206, case11MRow_207, case11MRow_208, case11MRow_209, case11MRow_210, case11MRow_211, case11MRow_212, case11MRow_213,
  case11MRow_214, case11MRow_215, case11MRow_216, case11MRow_217, case11MRow_218, case11MRow_219, case11MRow_220, case11MRow_221,
  case11MRow_222, case11MRow_223, case11MRow_224, case11MRow_225, case11MRow_226, case11MRow_227, case11MRow_228, case11MRow_229,
  case11MRow_230, case11MRow_231
]
private theorem case11MRows_3_len : case11MRows_3.length = 58 := by simp only [case11MRows_3, List.length_cons, List.length_nil]

private def case11MRows_4 : List (List ℕ) := [
  case11MRow_232, case11MRow_233, case11MRow_234, case11MRow_235, case11MRow_236, case11MRow_237, case11MRow_238, case11MRow_239,
  case11MRow_240, case11MRow_241, case11MRow_242, case11MRow_243, case11MRow_244, case11MRow_245, case11MRow_246, case11MRow_247,
  case11MRow_248, case11MRow_249, case11MRow_250, case11MRow_251, case11MRow_252, case11MRow_253, case11MRow_254, case11MRow_255,
  case11MRow_256, case11MRow_257, case11MRow_258, case11MRow_259, case11MRow_260, case11MRow_261, case11MRow_262, case11MRow_263,
  case11MRow_264, case11MRow_265, case11MRow_266, case11MRow_267, case11MRow_268, case11MRow_269, case11MRow_270, case11MRow_271,
  case11MRow_272, case11MRow_273, case11MRow_274, case11MRow_275, case11MRow_276, case11MRow_277, case11MRow_278, case11MRow_279,
  case11MRow_280, case11MRow_281, case11MRow_282, case11MRow_283, case11MRow_284, case11MRow_285, case11MRow_286, case11MRow_287,
  case11MRow_288, case11MRow_289
]
private theorem case11MRows_4_len : case11MRows_4.length = 58 := by simp only [case11MRows_4, List.length_cons, List.length_nil]

private def case11MRows_5 : List (List ℕ) := [
  case11MRow_290, case11MRow_291, case11MRow_292, case11MRow_293, case11MRow_294, case11MRow_295, case11MRow_296, case11MRow_297,
  case11MRow_298, case11MRow_299, case11MRow_300, case11MRow_301, case11MRow_302, case11MRow_303, case11MRow_304, case11MRow_305,
  case11MRow_306, case11MRow_307, case11MRow_308, case11MRow_309, case11MRow_310, case11MRow_311, case11MRow_312, case11MRow_313,
  case11MRow_314, case11MRow_315, case11MRow_316, case11MRow_317, case11MRow_318, case11MRow_319, case11MRow_320, case11MRow_321,
  case11MRow_322, case11MRow_323, case11MRow_324, case11MRow_325, case11MRow_326, case11MRow_327, case11MRow_328, case11MRow_329,
  case11MRow_330, case11MRow_331, case11MRow_332, case11MRow_333, case11MRow_334, case11MRow_335, case11MRow_336, case11MRow_337,
  case11MRow_338, case11MRow_339, case11MRow_340, case11MRow_341, case11MRow_342
]
private theorem case11MRows_5_len : case11MRows_5.length = 53 := by simp only [case11MRows_5, List.length_cons, List.length_nil]

private def case11MTree_1_3 : List (List ℕ) := case11MRows_1 ++ case11MRows_2
private theorem case11MTree_1_3_len : case11MTree_1_3.length = 116 := by simp only [case11MTree_1_3, List.length_append, case11MRows_1_len, case11MRows_2_len]
private def case11MTree_0_3 : List (List ℕ) := case11MRows_0 ++ case11MTree_1_3
private theorem case11MTree_0_3_len : case11MTree_0_3.length = 174 := by simp only [case11MTree_0_3, List.length_append, case11MRows_0_len, case11MTree_1_3_len]
private def case11MTree_4_6 : List (List ℕ) := case11MRows_4 ++ case11MRows_5
private theorem case11MTree_4_6_len : case11MTree_4_6.length = 111 := by simp only [case11MTree_4_6, List.length_append, case11MRows_4_len, case11MRows_5_len]
private def case11MTree_3_6 : List (List ℕ) := case11MRows_3 ++ case11MTree_4_6
private theorem case11MTree_3_6_len : case11MTree_3_6.length = 169 := by simp only [case11MTree_3_6, List.length_append, case11MRows_3_len, case11MTree_4_6_len]
private def case11MTree_0_6 : List (List ℕ) := case11MTree_0_3 ++ case11MTree_3_6
private theorem case11MTree_0_6_len : case11MTree_0_6.length = 343 := by simp only [case11MTree_0_6, List.length_append, case11MTree_0_3_len, case11MTree_3_6_len]

private abbrev case11MRows : List (List ℕ) := case11MTree_0_6
private theorem case11MRows_length : case11MRows.length = 343 := case11MTree_0_6_len

private theorem case11NBound_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 58) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  exact if h : i < 29 then
  if h : i < 14 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case11NBound_0_ok)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case11NBound_1_ok)
          else
            (by rw [show i = 2 by omega]; exact case11NBound_2_ok)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case11NBound_3_ok)
          else
            (by rw [show i = 4 by omega]; exact case11NBound_4_ok)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case11NBound_5_ok)
          else
            (by rw [show i = 6 by omega]; exact case11NBound_6_ok)
    else
      if h : i < 10 then
        if h : i < 8 then
          (by rw [show i = 7 by omega]; exact case11NBound_7_ok)
        else
          if h : i < 9 then
            (by rw [show i = 8 by omega]; exact case11NBound_8_ok)
          else
            (by rw [show i = 9 by omega]; exact case11NBound_9_ok)
      else
        if h : i < 12 then
          if h : i < 11 then
            (by rw [show i = 10 by omega]; exact case11NBound_10_ok)
          else
            (by rw [show i = 11 by omega]; exact case11NBound_11_ok)
        else
          if h : i < 13 then
            (by rw [show i = 12 by omega]; exact case11NBound_12_ok)
          else
            (by rw [show i = 13 by omega]; exact case11NBound_13_ok)
  else
    if h : i < 21 then
      if h : i < 17 then
        if h : i < 15 then
          (by rw [show i = 14 by omega]; exact case11NBound_14_ok)
        else
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case11NBound_15_ok)
          else
            (by rw [show i = 16 by omega]; exact case11NBound_16_ok)
      else
        if h : i < 19 then
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case11NBound_17_ok)
          else
            (by rw [show i = 18 by omega]; exact case11NBound_18_ok)
        else
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case11NBound_19_ok)
          else
            (by rw [show i = 20 by omega]; exact case11NBound_20_ok)
    else
      if h : i < 25 then
        if h : i < 23 then
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case11NBound_21_ok)
          else
            (by rw [show i = 22 by omega]; exact case11NBound_22_ok)
        else
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case11NBound_23_ok)
          else
            (by rw [show i = 24 by omega]; exact case11NBound_24_ok)
      else
        if h : i < 27 then
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case11NBound_25_ok)
          else
            (by rw [show i = 26 by omega]; exact case11NBound_26_ok)
        else
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case11NBound_27_ok)
          else
            (by rw [show i = 28 by omega]; exact case11NBound_28_ok)
else
  if h : i < 43 then
    if h : i < 36 then
      if h : i < 32 then
        if h : i < 30 then
          (by rw [show i = 29 by omega]; exact case11NBound_29_ok)
        else
          if h : i < 31 then
            (by rw [show i = 30 by omega]; exact case11NBound_30_ok)
          else
            (by rw [show i = 31 by omega]; exact case11NBound_31_ok)
      else
        if h : i < 34 then
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case11NBound_32_ok)
          else
            (by rw [show i = 33 by omega]; exact case11NBound_33_ok)
        else
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case11NBound_34_ok)
          else
            (by rw [show i = 35 by omega]; exact case11NBound_35_ok)
    else
      if h : i < 39 then
        if h : i < 37 then
          (by rw [show i = 36 by omega]; exact case11NBound_36_ok)
        else
          if h : i < 38 then
            (by rw [show i = 37 by omega]; exact case11NBound_37_ok)
          else
            (by rw [show i = 38 by omega]; exact case11NBound_38_ok)
      else
        if h : i < 41 then
          if h : i < 40 then
            (by rw [show i = 39 by omega]; exact case11NBound_39_ok)
          else
            (by rw [show i = 40 by omega]; exact case11NBound_40_ok)
        else
          if h : i < 42 then
            (by rw [show i = 41 by omega]; exact case11NBound_41_ok)
          else
            (by rw [show i = 42 by omega]; exact case11NBound_42_ok)
  else
    if h : i < 50 then
      if h : i < 46 then
        if h : i < 44 then
          (by rw [show i = 43 by omega]; exact case11NBound_43_ok)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case11NBound_44_ok)
          else
            (by rw [show i = 45 by omega]; exact case11NBound_45_ok)
      else
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case11NBound_46_ok)
          else
            (by rw [show i = 47 by omega]; exact case11NBound_47_ok)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case11NBound_48_ok)
          else
            (by rw [show i = 49 by omega]; exact case11NBound_49_ok)
    else
      if h : i < 54 then
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case11NBound_50_ok)
          else
            (by rw [show i = 51 by omega]; exact case11NBound_51_ok)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case11NBound_52_ok)
          else
            (by rw [show i = 53 by omega]; exact case11NBound_53_ok)
      else
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case11NBound_54_ok)
          else
            (by rw [show i = 55 by omega]; exact case11NBound_55_ok)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case11NBound_56_ok)
          else
            (by rw [show i = 57 by omega]; exact case11NBound_57_ok)

private theorem case11MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 58) :
    case11MRows_0.getD (i - 0) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 29 then
  if h : i < 14 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case11MRow_0_bind)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case11MRow_1_bind)
          else
            (by rw [show i = 2 by omega]; exact case11MRow_2_bind)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case11MRow_3_bind)
          else
            (by rw [show i = 4 by omega]; exact case11MRow_4_bind)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case11MRow_5_bind)
          else
            (by rw [show i = 6 by omega]; exact case11MRow_6_bind)
    else
      if h : i < 10 then
        if h : i < 8 then
          (by rw [show i = 7 by omega]; exact case11MRow_7_bind)
        else
          if h : i < 9 then
            (by rw [show i = 8 by omega]; exact case11MRow_8_bind)
          else
            (by rw [show i = 9 by omega]; exact case11MRow_9_bind)
      else
        if h : i < 12 then
          if h : i < 11 then
            (by rw [show i = 10 by omega]; exact case11MRow_10_bind)
          else
            (by rw [show i = 11 by omega]; exact case11MRow_11_bind)
        else
          if h : i < 13 then
            (by rw [show i = 12 by omega]; exact case11MRow_12_bind)
          else
            (by rw [show i = 13 by omega]; exact case11MRow_13_bind)
  else
    if h : i < 21 then
      if h : i < 17 then
        if h : i < 15 then
          (by rw [show i = 14 by omega]; exact case11MRow_14_bind)
        else
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case11MRow_15_bind)
          else
            (by rw [show i = 16 by omega]; exact case11MRow_16_bind)
      else
        if h : i < 19 then
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case11MRow_17_bind)
          else
            (by rw [show i = 18 by omega]; exact case11MRow_18_bind)
        else
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case11MRow_19_bind)
          else
            (by rw [show i = 20 by omega]; exact case11MRow_20_bind)
    else
      if h : i < 25 then
        if h : i < 23 then
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case11MRow_21_bind)
          else
            (by rw [show i = 22 by omega]; exact case11MRow_22_bind)
        else
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case11MRow_23_bind)
          else
            (by rw [show i = 24 by omega]; exact case11MRow_24_bind)
      else
        if h : i < 27 then
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case11MRow_25_bind)
          else
            (by rw [show i = 26 by omega]; exact case11MRow_26_bind)
        else
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case11MRow_27_bind)
          else
            (by rw [show i = 28 by omega]; exact case11MRow_28_bind)
else
  if h : i < 43 then
    if h : i < 36 then
      if h : i < 32 then
        if h : i < 30 then
          (by rw [show i = 29 by omega]; exact case11MRow_29_bind)
        else
          if h : i < 31 then
            (by rw [show i = 30 by omega]; exact case11MRow_30_bind)
          else
            (by rw [show i = 31 by omega]; exact case11MRow_31_bind)
      else
        if h : i < 34 then
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case11MRow_32_bind)
          else
            (by rw [show i = 33 by omega]; exact case11MRow_33_bind)
        else
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case11MRow_34_bind)
          else
            (by rw [show i = 35 by omega]; exact case11MRow_35_bind)
    else
      if h : i < 39 then
        if h : i < 37 then
          (by rw [show i = 36 by omega]; exact case11MRow_36_bind)
        else
          if h : i < 38 then
            (by rw [show i = 37 by omega]; exact case11MRow_37_bind)
          else
            (by rw [show i = 38 by omega]; exact case11MRow_38_bind)
      else
        if h : i < 41 then
          if h : i < 40 then
            (by rw [show i = 39 by omega]; exact case11MRow_39_bind)
          else
            (by rw [show i = 40 by omega]; exact case11MRow_40_bind)
        else
          if h : i < 42 then
            (by rw [show i = 41 by omega]; exact case11MRow_41_bind)
          else
            (by rw [show i = 42 by omega]; exact case11MRow_42_bind)
  else
    if h : i < 50 then
      if h : i < 46 then
        if h : i < 44 then
          (by rw [show i = 43 by omega]; exact case11MRow_43_bind)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case11MRow_44_bind)
          else
            (by rw [show i = 45 by omega]; exact case11MRow_45_bind)
      else
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case11MRow_46_bind)
          else
            (by rw [show i = 47 by omega]; exact case11MRow_47_bind)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case11MRow_48_bind)
          else
            (by rw [show i = 49 by omega]; exact case11MRow_49_bind)
    else
      if h : i < 54 then
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case11MRow_50_bind)
          else
            (by rw [show i = 51 by omega]; exact case11MRow_51_bind)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case11MRow_52_bind)
          else
            (by rw [show i = 53 by omega]; exact case11MRow_53_bind)
      else
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case11MRow_54_bind)
          else
            (by rw [show i = 55 by omega]; exact case11MRow_55_bind)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case11MRow_56_bind)
          else
            (by rw [show i = 57 by omega]; exact case11MRow_57_bind)

private theorem case11Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 58) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_0.getD (i - 0) []) case11NPacked) = true := by
  exact if h : i < 29 then
  if h : i < 14 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case11Row_0_ok)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case11Row_1_ok)
          else
            (by rw [show i = 2 by omega]; exact case11Row_2_ok)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case11Row_3_ok)
          else
            (by rw [show i = 4 by omega]; exact case11Row_4_ok)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case11Row_5_ok)
          else
            (by rw [show i = 6 by omega]; exact case11Row_6_ok)
    else
      if h : i < 10 then
        if h : i < 8 then
          (by rw [show i = 7 by omega]; exact case11Row_7_ok)
        else
          if h : i < 9 then
            (by rw [show i = 8 by omega]; exact case11Row_8_ok)
          else
            (by rw [show i = 9 by omega]; exact case11Row_9_ok)
      else
        if h : i < 12 then
          if h : i < 11 then
            (by rw [show i = 10 by omega]; exact case11Row_10_ok)
          else
            (by rw [show i = 11 by omega]; exact case11Row_11_ok)
        else
          if h : i < 13 then
            (by rw [show i = 12 by omega]; exact case11Row_12_ok)
          else
            (by rw [show i = 13 by omega]; exact case11Row_13_ok)
  else
    if h : i < 21 then
      if h : i < 17 then
        if h : i < 15 then
          (by rw [show i = 14 by omega]; exact case11Row_14_ok)
        else
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case11Row_15_ok)
          else
            (by rw [show i = 16 by omega]; exact case11Row_16_ok)
      else
        if h : i < 19 then
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case11Row_17_ok)
          else
            (by rw [show i = 18 by omega]; exact case11Row_18_ok)
        else
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case11Row_19_ok)
          else
            (by rw [show i = 20 by omega]; exact case11Row_20_ok)
    else
      if h : i < 25 then
        if h : i < 23 then
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case11Row_21_ok)
          else
            (by rw [show i = 22 by omega]; exact case11Row_22_ok)
        else
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case11Row_23_ok)
          else
            (by rw [show i = 24 by omega]; exact case11Row_24_ok)
      else
        if h : i < 27 then
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case11Row_25_ok)
          else
            (by rw [show i = 26 by omega]; exact case11Row_26_ok)
        else
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case11Row_27_ok)
          else
            (by rw [show i = 28 by omega]; exact case11Row_28_ok)
else
  if h : i < 43 then
    if h : i < 36 then
      if h : i < 32 then
        if h : i < 30 then
          (by rw [show i = 29 by omega]; exact case11Row_29_ok)
        else
          if h : i < 31 then
            (by rw [show i = 30 by omega]; exact case11Row_30_ok)
          else
            (by rw [show i = 31 by omega]; exact case11Row_31_ok)
      else
        if h : i < 34 then
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case11Row_32_ok)
          else
            (by rw [show i = 33 by omega]; exact case11Row_33_ok)
        else
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case11Row_34_ok)
          else
            (by rw [show i = 35 by omega]; exact case11Row_35_ok)
    else
      if h : i < 39 then
        if h : i < 37 then
          (by rw [show i = 36 by omega]; exact case11Row_36_ok)
        else
          if h : i < 38 then
            (by rw [show i = 37 by omega]; exact case11Row_37_ok)
          else
            (by rw [show i = 38 by omega]; exact case11Row_38_ok)
      else
        if h : i < 41 then
          if h : i < 40 then
            (by rw [show i = 39 by omega]; exact case11Row_39_ok)
          else
            (by rw [show i = 40 by omega]; exact case11Row_40_ok)
        else
          if h : i < 42 then
            (by rw [show i = 41 by omega]; exact case11Row_41_ok)
          else
            (by rw [show i = 42 by omega]; exact case11Row_42_ok)
  else
    if h : i < 50 then
      if h : i < 46 then
        if h : i < 44 then
          (by rw [show i = 43 by omega]; exact case11Row_43_ok)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case11Row_44_ok)
          else
            (by rw [show i = 45 by omega]; exact case11Row_45_ok)
      else
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case11Row_46_ok)
          else
            (by rw [show i = 47 by omega]; exact case11Row_47_ok)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case11Row_48_ok)
          else
            (by rw [show i = 49 by omega]; exact case11Row_49_ok)
    else
      if h : i < 54 then
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case11Row_50_ok)
          else
            (by rw [show i = 51 by omega]; exact case11Row_51_ok)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case11Row_52_ok)
          else
            (by rw [show i = 53 by omega]; exact case11Row_53_ok)
      else
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case11Row_54_ok)
          else
            (by rw [show i = 55 by omega]; exact case11Row_55_ok)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case11Row_56_ok)
          else
            (by rw [show i = 57 by omega]; exact case11Row_57_ok)

private theorem case11NBound_c1 (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 116) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  exact if h : i < 87 then
  if h : i < 72 then
    if h : i < 65 then
      if h : i < 61 then
        if h : i < 59 then
          (by rw [show i = 58 by omega]; exact case11NBound_58_ok)
        else
          if h : i < 60 then
            (by rw [show i = 59 by omega]; exact case11NBound_59_ok)
          else
            (by rw [show i = 60 by omega]; exact case11NBound_60_ok)
      else
        if h : i < 63 then
          if h : i < 62 then
            (by rw [show i = 61 by omega]; exact case11NBound_61_ok)
          else
            (by rw [show i = 62 by omega]; exact case11NBound_62_ok)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case11NBound_63_ok)
          else
            (by rw [show i = 64 by omega]; exact case11NBound_64_ok)
    else
      if h : i < 68 then
        if h : i < 66 then
          (by rw [show i = 65 by omega]; exact case11NBound_65_ok)
        else
          if h : i < 67 then
            (by rw [show i = 66 by omega]; exact case11NBound_66_ok)
          else
            (by rw [show i = 67 by omega]; exact case11NBound_67_ok)
      else
        if h : i < 70 then
          if h : i < 69 then
            (by rw [show i = 68 by omega]; exact case11NBound_68_ok)
          else
            (by rw [show i = 69 by omega]; exact case11NBound_69_ok)
        else
          if h : i < 71 then
            (by rw [show i = 70 by omega]; exact case11NBound_70_ok)
          else
            (by rw [show i = 71 by omega]; exact case11NBound_71_ok)
  else
    if h : i < 79 then
      if h : i < 75 then
        if h : i < 73 then
          (by rw [show i = 72 by omega]; exact case11NBound_72_ok)
        else
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case11NBound_73_ok)
          else
            (by rw [show i = 74 by omega]; exact case11NBound_74_ok)
      else
        if h : i < 77 then
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case11NBound_75_ok)
          else
            (by rw [show i = 76 by omega]; exact case11NBound_76_ok)
        else
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case11NBound_77_ok)
          else
            (by rw [show i = 78 by omega]; exact case11NBound_78_ok)
    else
      if h : i < 83 then
        if h : i < 81 then
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case11NBound_79_ok)
          else
            (by rw [show i = 80 by omega]; exact case11NBound_80_ok)
        else
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case11NBound_81_ok)
          else
            (by rw [show i = 82 by omega]; exact case11NBound_82_ok)
      else
        if h : i < 85 then
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case11NBound_83_ok)
          else
            (by rw [show i = 84 by omega]; exact case11NBound_84_ok)
        else
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case11NBound_85_ok)
          else
            (by rw [show i = 86 by omega]; exact case11NBound_86_ok)
else
  if h : i < 101 then
    if h : i < 94 then
      if h : i < 90 then
        if h : i < 88 then
          (by rw [show i = 87 by omega]; exact case11NBound_87_ok)
        else
          if h : i < 89 then
            (by rw [show i = 88 by omega]; exact case11NBound_88_ok)
          else
            (by rw [show i = 89 by omega]; exact case11NBound_89_ok)
      else
        if h : i < 92 then
          if h : i < 91 then
            (by rw [show i = 90 by omega]; exact case11NBound_90_ok)
          else
            (by rw [show i = 91 by omega]; exact case11NBound_91_ok)
        else
          if h : i < 93 then
            (by rw [show i = 92 by omega]; exact case11NBound_92_ok)
          else
            (by rw [show i = 93 by omega]; exact case11NBound_93_ok)
    else
      if h : i < 97 then
        if h : i < 95 then
          (by rw [show i = 94 by omega]; exact case11NBound_94_ok)
        else
          if h : i < 96 then
            (by rw [show i = 95 by omega]; exact case11NBound_95_ok)
          else
            (by rw [show i = 96 by omega]; exact case11NBound_96_ok)
      else
        if h : i < 99 then
          if h : i < 98 then
            (by rw [show i = 97 by omega]; exact case11NBound_97_ok)
          else
            (by rw [show i = 98 by omega]; exact case11NBound_98_ok)
        else
          if h : i < 100 then
            (by rw [show i = 99 by omega]; exact case11NBound_99_ok)
          else
            (by rw [show i = 100 by omega]; exact case11NBound_100_ok)
  else
    if h : i < 108 then
      if h : i < 104 then
        if h : i < 102 then
          (by rw [show i = 101 by omega]; exact case11NBound_101_ok)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case11NBound_102_ok)
          else
            (by rw [show i = 103 by omega]; exact case11NBound_103_ok)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case11NBound_104_ok)
          else
            (by rw [show i = 105 by omega]; exact case11NBound_105_ok)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case11NBound_106_ok)
          else
            (by rw [show i = 107 by omega]; exact case11NBound_107_ok)
    else
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case11NBound_108_ok)
          else
            (by rw [show i = 109 by omega]; exact case11NBound_109_ok)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case11NBound_110_ok)
          else
            (by rw [show i = 111 by omega]; exact case11NBound_111_ok)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case11NBound_112_ok)
          else
            (by rw [show i = 113 by omega]; exact case11NBound_113_ok)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case11NBound_114_ok)
          else
            (by rw [show i = 115 by omega]; exact case11NBound_115_ok)

private theorem case11MRow_bind_c1 (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 116) :
    case11MRows_1.getD (i - 58) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 87 then
  if h : i < 72 then
    if h : i < 65 then
      if h : i < 61 then
        if h : i < 59 then
          (by rw [show i = 58 by omega]; exact case11MRow_58_bind)
        else
          if h : i < 60 then
            (by rw [show i = 59 by omega]; exact case11MRow_59_bind)
          else
            (by rw [show i = 60 by omega]; exact case11MRow_60_bind)
      else
        if h : i < 63 then
          if h : i < 62 then
            (by rw [show i = 61 by omega]; exact case11MRow_61_bind)
          else
            (by rw [show i = 62 by omega]; exact case11MRow_62_bind)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case11MRow_63_bind)
          else
            (by rw [show i = 64 by omega]; exact case11MRow_64_bind)
    else
      if h : i < 68 then
        if h : i < 66 then
          (by rw [show i = 65 by omega]; exact case11MRow_65_bind)
        else
          if h : i < 67 then
            (by rw [show i = 66 by omega]; exact case11MRow_66_bind)
          else
            (by rw [show i = 67 by omega]; exact case11MRow_67_bind)
      else
        if h : i < 70 then
          if h : i < 69 then
            (by rw [show i = 68 by omega]; exact case11MRow_68_bind)
          else
            (by rw [show i = 69 by omega]; exact case11MRow_69_bind)
        else
          if h : i < 71 then
            (by rw [show i = 70 by omega]; exact case11MRow_70_bind)
          else
            (by rw [show i = 71 by omega]; exact case11MRow_71_bind)
  else
    if h : i < 79 then
      if h : i < 75 then
        if h : i < 73 then
          (by rw [show i = 72 by omega]; exact case11MRow_72_bind)
        else
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case11MRow_73_bind)
          else
            (by rw [show i = 74 by omega]; exact case11MRow_74_bind)
      else
        if h : i < 77 then
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case11MRow_75_bind)
          else
            (by rw [show i = 76 by omega]; exact case11MRow_76_bind)
        else
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case11MRow_77_bind)
          else
            (by rw [show i = 78 by omega]; exact case11MRow_78_bind)
    else
      if h : i < 83 then
        if h : i < 81 then
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case11MRow_79_bind)
          else
            (by rw [show i = 80 by omega]; exact case11MRow_80_bind)
        else
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case11MRow_81_bind)
          else
            (by rw [show i = 82 by omega]; exact case11MRow_82_bind)
      else
        if h : i < 85 then
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case11MRow_83_bind)
          else
            (by rw [show i = 84 by omega]; exact case11MRow_84_bind)
        else
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case11MRow_85_bind)
          else
            (by rw [show i = 86 by omega]; exact case11MRow_86_bind)
else
  if h : i < 101 then
    if h : i < 94 then
      if h : i < 90 then
        if h : i < 88 then
          (by rw [show i = 87 by omega]; exact case11MRow_87_bind)
        else
          if h : i < 89 then
            (by rw [show i = 88 by omega]; exact case11MRow_88_bind)
          else
            (by rw [show i = 89 by omega]; exact case11MRow_89_bind)
      else
        if h : i < 92 then
          if h : i < 91 then
            (by rw [show i = 90 by omega]; exact case11MRow_90_bind)
          else
            (by rw [show i = 91 by omega]; exact case11MRow_91_bind)
        else
          if h : i < 93 then
            (by rw [show i = 92 by omega]; exact case11MRow_92_bind)
          else
            (by rw [show i = 93 by omega]; exact case11MRow_93_bind)
    else
      if h : i < 97 then
        if h : i < 95 then
          (by rw [show i = 94 by omega]; exact case11MRow_94_bind)
        else
          if h : i < 96 then
            (by rw [show i = 95 by omega]; exact case11MRow_95_bind)
          else
            (by rw [show i = 96 by omega]; exact case11MRow_96_bind)
      else
        if h : i < 99 then
          if h : i < 98 then
            (by rw [show i = 97 by omega]; exact case11MRow_97_bind)
          else
            (by rw [show i = 98 by omega]; exact case11MRow_98_bind)
        else
          if h : i < 100 then
            (by rw [show i = 99 by omega]; exact case11MRow_99_bind)
          else
            (by rw [show i = 100 by omega]; exact case11MRow_100_bind)
  else
    if h : i < 108 then
      if h : i < 104 then
        if h : i < 102 then
          (by rw [show i = 101 by omega]; exact case11MRow_101_bind)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case11MRow_102_bind)
          else
            (by rw [show i = 103 by omega]; exact case11MRow_103_bind)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case11MRow_104_bind)
          else
            (by rw [show i = 105 by omega]; exact case11MRow_105_bind)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case11MRow_106_bind)
          else
            (by rw [show i = 107 by omega]; exact case11MRow_107_bind)
    else
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case11MRow_108_bind)
          else
            (by rw [show i = 109 by omega]; exact case11MRow_109_bind)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case11MRow_110_bind)
          else
            (by rw [show i = 111 by omega]; exact case11MRow_111_bind)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case11MRow_112_bind)
          else
            (by rw [show i = 113 by omega]; exact case11MRow_113_bind)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case11MRow_114_bind)
          else
            (by rw [show i = 115 by omega]; exact case11MRow_115_bind)

private theorem case11Row_ok_c1 (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 116) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_1.getD (i - 58) []) case11NPacked) = true := by
  exact if h : i < 87 then
  if h : i < 72 then
    if h : i < 65 then
      if h : i < 61 then
        if h : i < 59 then
          (by rw [show i = 58 by omega]; exact case11Row_58_ok)
        else
          if h : i < 60 then
            (by rw [show i = 59 by omega]; exact case11Row_59_ok)
          else
            (by rw [show i = 60 by omega]; exact case11Row_60_ok)
      else
        if h : i < 63 then
          if h : i < 62 then
            (by rw [show i = 61 by omega]; exact case11Row_61_ok)
          else
            (by rw [show i = 62 by omega]; exact case11Row_62_ok)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case11Row_63_ok)
          else
            (by rw [show i = 64 by omega]; exact case11Row_64_ok)
    else
      if h : i < 68 then
        if h : i < 66 then
          (by rw [show i = 65 by omega]; exact case11Row_65_ok)
        else
          if h : i < 67 then
            (by rw [show i = 66 by omega]; exact case11Row_66_ok)
          else
            (by rw [show i = 67 by omega]; exact case11Row_67_ok)
      else
        if h : i < 70 then
          if h : i < 69 then
            (by rw [show i = 68 by omega]; exact case11Row_68_ok)
          else
            (by rw [show i = 69 by omega]; exact case11Row_69_ok)
        else
          if h : i < 71 then
            (by rw [show i = 70 by omega]; exact case11Row_70_ok)
          else
            (by rw [show i = 71 by omega]; exact case11Row_71_ok)
  else
    if h : i < 79 then
      if h : i < 75 then
        if h : i < 73 then
          (by rw [show i = 72 by omega]; exact case11Row_72_ok)
        else
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case11Row_73_ok)
          else
            (by rw [show i = 74 by omega]; exact case11Row_74_ok)
      else
        if h : i < 77 then
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case11Row_75_ok)
          else
            (by rw [show i = 76 by omega]; exact case11Row_76_ok)
        else
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case11Row_77_ok)
          else
            (by rw [show i = 78 by omega]; exact case11Row_78_ok)
    else
      if h : i < 83 then
        if h : i < 81 then
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case11Row_79_ok)
          else
            (by rw [show i = 80 by omega]; exact case11Row_80_ok)
        else
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case11Row_81_ok)
          else
            (by rw [show i = 82 by omega]; exact case11Row_82_ok)
      else
        if h : i < 85 then
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case11Row_83_ok)
          else
            (by rw [show i = 84 by omega]; exact case11Row_84_ok)
        else
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case11Row_85_ok)
          else
            (by rw [show i = 86 by omega]; exact case11Row_86_ok)
else
  if h : i < 101 then
    if h : i < 94 then
      if h : i < 90 then
        if h : i < 88 then
          (by rw [show i = 87 by omega]; exact case11Row_87_ok)
        else
          if h : i < 89 then
            (by rw [show i = 88 by omega]; exact case11Row_88_ok)
          else
            (by rw [show i = 89 by omega]; exact case11Row_89_ok)
      else
        if h : i < 92 then
          if h : i < 91 then
            (by rw [show i = 90 by omega]; exact case11Row_90_ok)
          else
            (by rw [show i = 91 by omega]; exact case11Row_91_ok)
        else
          if h : i < 93 then
            (by rw [show i = 92 by omega]; exact case11Row_92_ok)
          else
            (by rw [show i = 93 by omega]; exact case11Row_93_ok)
    else
      if h : i < 97 then
        if h : i < 95 then
          (by rw [show i = 94 by omega]; exact case11Row_94_ok)
        else
          if h : i < 96 then
            (by rw [show i = 95 by omega]; exact case11Row_95_ok)
          else
            (by rw [show i = 96 by omega]; exact case11Row_96_ok)
      else
        if h : i < 99 then
          if h : i < 98 then
            (by rw [show i = 97 by omega]; exact case11Row_97_ok)
          else
            (by rw [show i = 98 by omega]; exact case11Row_98_ok)
        else
          if h : i < 100 then
            (by rw [show i = 99 by omega]; exact case11Row_99_ok)
          else
            (by rw [show i = 100 by omega]; exact case11Row_100_ok)
  else
    if h : i < 108 then
      if h : i < 104 then
        if h : i < 102 then
          (by rw [show i = 101 by omega]; exact case11Row_101_ok)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case11Row_102_ok)
          else
            (by rw [show i = 103 by omega]; exact case11Row_103_ok)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case11Row_104_ok)
          else
            (by rw [show i = 105 by omega]; exact case11Row_105_ok)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case11Row_106_ok)
          else
            (by rw [show i = 107 by omega]; exact case11Row_107_ok)
    else
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case11Row_108_ok)
          else
            (by rw [show i = 109 by omega]; exact case11Row_109_ok)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case11Row_110_ok)
          else
            (by rw [show i = 111 by omega]; exact case11Row_111_ok)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case11Row_112_ok)
          else
            (by rw [show i = 113 by omega]; exact case11Row_113_ok)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case11Row_114_ok)
          else
            (by rw [show i = 115 by omega]; exact case11Row_115_ok)

private theorem case11NBound_c2 (i : ℕ) (h1 : 116 ≤ i) (h2 : i < 174) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  exact if h : i < 145 then
  if h : i < 130 then
    if h : i < 123 then
      if h : i < 119 then
        if h : i < 117 then
          (by rw [show i = 116 by omega]; exact case11NBound_116_ok)
        else
          if h : i < 118 then
            (by rw [show i = 117 by omega]; exact case11NBound_117_ok)
          else
            (by rw [show i = 118 by omega]; exact case11NBound_118_ok)
      else
        if h : i < 121 then
          if h : i < 120 then
            (by rw [show i = 119 by omega]; exact case11NBound_119_ok)
          else
            (by rw [show i = 120 by omega]; exact case11NBound_120_ok)
        else
          if h : i < 122 then
            (by rw [show i = 121 by omega]; exact case11NBound_121_ok)
          else
            (by rw [show i = 122 by omega]; exact case11NBound_122_ok)
    else
      if h : i < 126 then
        if h : i < 124 then
          (by rw [show i = 123 by omega]; exact case11NBound_123_ok)
        else
          if h : i < 125 then
            (by rw [show i = 124 by omega]; exact case11NBound_124_ok)
          else
            (by rw [show i = 125 by omega]; exact case11NBound_125_ok)
      else
        if h : i < 128 then
          if h : i < 127 then
            (by rw [show i = 126 by omega]; exact case11NBound_126_ok)
          else
            (by rw [show i = 127 by omega]; exact case11NBound_127_ok)
        else
          if h : i < 129 then
            (by rw [show i = 128 by omega]; exact case11NBound_128_ok)
          else
            (by rw [show i = 129 by omega]; exact case11NBound_129_ok)
  else
    if h : i < 137 then
      if h : i < 133 then
        if h : i < 131 then
          (by rw [show i = 130 by omega]; exact case11NBound_130_ok)
        else
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case11NBound_131_ok)
          else
            (by rw [show i = 132 by omega]; exact case11NBound_132_ok)
      else
        if h : i < 135 then
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case11NBound_133_ok)
          else
            (by rw [show i = 134 by omega]; exact case11NBound_134_ok)
        else
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case11NBound_135_ok)
          else
            (by rw [show i = 136 by omega]; exact case11NBound_136_ok)
    else
      if h : i < 141 then
        if h : i < 139 then
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case11NBound_137_ok)
          else
            (by rw [show i = 138 by omega]; exact case11NBound_138_ok)
        else
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case11NBound_139_ok)
          else
            (by rw [show i = 140 by omega]; exact case11NBound_140_ok)
      else
        if h : i < 143 then
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case11NBound_141_ok)
          else
            (by rw [show i = 142 by omega]; exact case11NBound_142_ok)
        else
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case11NBound_143_ok)
          else
            (by rw [show i = 144 by omega]; exact case11NBound_144_ok)
else
  if h : i < 159 then
    if h : i < 152 then
      if h : i < 148 then
        if h : i < 146 then
          (by rw [show i = 145 by omega]; exact case11NBound_145_ok)
        else
          if h : i < 147 then
            (by rw [show i = 146 by omega]; exact case11NBound_146_ok)
          else
            (by rw [show i = 147 by omega]; exact case11NBound_147_ok)
      else
        if h : i < 150 then
          if h : i < 149 then
            (by rw [show i = 148 by omega]; exact case11NBound_148_ok)
          else
            (by rw [show i = 149 by omega]; exact case11NBound_149_ok)
        else
          if h : i < 151 then
            (by rw [show i = 150 by omega]; exact case11NBound_150_ok)
          else
            (by rw [show i = 151 by omega]; exact case11NBound_151_ok)
    else
      if h : i < 155 then
        if h : i < 153 then
          (by rw [show i = 152 by omega]; exact case11NBound_152_ok)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case11NBound_153_ok)
          else
            (by rw [show i = 154 by omega]; exact case11NBound_154_ok)
      else
        if h : i < 157 then
          if h : i < 156 then
            (by rw [show i = 155 by omega]; exact case11NBound_155_ok)
          else
            (by rw [show i = 156 by omega]; exact case11NBound_156_ok)
        else
          if h : i < 158 then
            (by rw [show i = 157 by omega]; exact case11NBound_157_ok)
          else
            (by rw [show i = 158 by omega]; exact case11NBound_158_ok)
  else
    if h : i < 166 then
      if h : i < 162 then
        if h : i < 160 then
          (by rw [show i = 159 by omega]; exact case11NBound_159_ok)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case11NBound_160_ok)
          else
            (by rw [show i = 161 by omega]; exact case11NBound_161_ok)
      else
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case11NBound_162_ok)
          else
            (by rw [show i = 163 by omega]; exact case11NBound_163_ok)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case11NBound_164_ok)
          else
            (by rw [show i = 165 by omega]; exact case11NBound_165_ok)
    else
      if h : i < 170 then
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case11NBound_166_ok)
          else
            (by rw [show i = 167 by omega]; exact case11NBound_167_ok)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case11NBound_168_ok)
          else
            (by rw [show i = 169 by omega]; exact case11NBound_169_ok)
      else
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case11NBound_170_ok)
          else
            (by rw [show i = 171 by omega]; exact case11NBound_171_ok)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case11NBound_172_ok)
          else
            (by rw [show i = 173 by omega]; exact case11NBound_173_ok)

private theorem case11MRow_bind_c2 (i : ℕ) (h1 : 116 ≤ i) (h2 : i < 174) :
    case11MRows_2.getD (i - 116) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 145 then
  if h : i < 130 then
    if h : i < 123 then
      if h : i < 119 then
        if h : i < 117 then
          (by rw [show i = 116 by omega]; exact case11MRow_116_bind)
        else
          if h : i < 118 then
            (by rw [show i = 117 by omega]; exact case11MRow_117_bind)
          else
            (by rw [show i = 118 by omega]; exact case11MRow_118_bind)
      else
        if h : i < 121 then
          if h : i < 120 then
            (by rw [show i = 119 by omega]; exact case11MRow_119_bind)
          else
            (by rw [show i = 120 by omega]; exact case11MRow_120_bind)
        else
          if h : i < 122 then
            (by rw [show i = 121 by omega]; exact case11MRow_121_bind)
          else
            (by rw [show i = 122 by omega]; exact case11MRow_122_bind)
    else
      if h : i < 126 then
        if h : i < 124 then
          (by rw [show i = 123 by omega]; exact case11MRow_123_bind)
        else
          if h : i < 125 then
            (by rw [show i = 124 by omega]; exact case11MRow_124_bind)
          else
            (by rw [show i = 125 by omega]; exact case11MRow_125_bind)
      else
        if h : i < 128 then
          if h : i < 127 then
            (by rw [show i = 126 by omega]; exact case11MRow_126_bind)
          else
            (by rw [show i = 127 by omega]; exact case11MRow_127_bind)
        else
          if h : i < 129 then
            (by rw [show i = 128 by omega]; exact case11MRow_128_bind)
          else
            (by rw [show i = 129 by omega]; exact case11MRow_129_bind)
  else
    if h : i < 137 then
      if h : i < 133 then
        if h : i < 131 then
          (by rw [show i = 130 by omega]; exact case11MRow_130_bind)
        else
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case11MRow_131_bind)
          else
            (by rw [show i = 132 by omega]; exact case11MRow_132_bind)
      else
        if h : i < 135 then
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case11MRow_133_bind)
          else
            (by rw [show i = 134 by omega]; exact case11MRow_134_bind)
        else
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case11MRow_135_bind)
          else
            (by rw [show i = 136 by omega]; exact case11MRow_136_bind)
    else
      if h : i < 141 then
        if h : i < 139 then
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case11MRow_137_bind)
          else
            (by rw [show i = 138 by omega]; exact case11MRow_138_bind)
        else
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case11MRow_139_bind)
          else
            (by rw [show i = 140 by omega]; exact case11MRow_140_bind)
      else
        if h : i < 143 then
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case11MRow_141_bind)
          else
            (by rw [show i = 142 by omega]; exact case11MRow_142_bind)
        else
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case11MRow_143_bind)
          else
            (by rw [show i = 144 by omega]; exact case11MRow_144_bind)
else
  if h : i < 159 then
    if h : i < 152 then
      if h : i < 148 then
        if h : i < 146 then
          (by rw [show i = 145 by omega]; exact case11MRow_145_bind)
        else
          if h : i < 147 then
            (by rw [show i = 146 by omega]; exact case11MRow_146_bind)
          else
            (by rw [show i = 147 by omega]; exact case11MRow_147_bind)
      else
        if h : i < 150 then
          if h : i < 149 then
            (by rw [show i = 148 by omega]; exact case11MRow_148_bind)
          else
            (by rw [show i = 149 by omega]; exact case11MRow_149_bind)
        else
          if h : i < 151 then
            (by rw [show i = 150 by omega]; exact case11MRow_150_bind)
          else
            (by rw [show i = 151 by omega]; exact case11MRow_151_bind)
    else
      if h : i < 155 then
        if h : i < 153 then
          (by rw [show i = 152 by omega]; exact case11MRow_152_bind)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case11MRow_153_bind)
          else
            (by rw [show i = 154 by omega]; exact case11MRow_154_bind)
      else
        if h : i < 157 then
          if h : i < 156 then
            (by rw [show i = 155 by omega]; exact case11MRow_155_bind)
          else
            (by rw [show i = 156 by omega]; exact case11MRow_156_bind)
        else
          if h : i < 158 then
            (by rw [show i = 157 by omega]; exact case11MRow_157_bind)
          else
            (by rw [show i = 158 by omega]; exact case11MRow_158_bind)
  else
    if h : i < 166 then
      if h : i < 162 then
        if h : i < 160 then
          (by rw [show i = 159 by omega]; exact case11MRow_159_bind)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case11MRow_160_bind)
          else
            (by rw [show i = 161 by omega]; exact case11MRow_161_bind)
      else
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case11MRow_162_bind)
          else
            (by rw [show i = 163 by omega]; exact case11MRow_163_bind)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case11MRow_164_bind)
          else
            (by rw [show i = 165 by omega]; exact case11MRow_165_bind)
    else
      if h : i < 170 then
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case11MRow_166_bind)
          else
            (by rw [show i = 167 by omega]; exact case11MRow_167_bind)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case11MRow_168_bind)
          else
            (by rw [show i = 169 by omega]; exact case11MRow_169_bind)
      else
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case11MRow_170_bind)
          else
            (by rw [show i = 171 by omega]; exact case11MRow_171_bind)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case11MRow_172_bind)
          else
            (by rw [show i = 173 by omega]; exact case11MRow_173_bind)

private theorem case11Row_ok_c2 (i : ℕ) (h1 : 116 ≤ i) (h2 : i < 174) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_2.getD (i - 116) []) case11NPacked) = true := by
  exact if h : i < 145 then
  if h : i < 130 then
    if h : i < 123 then
      if h : i < 119 then
        if h : i < 117 then
          (by rw [show i = 116 by omega]; exact case11Row_116_ok)
        else
          if h : i < 118 then
            (by rw [show i = 117 by omega]; exact case11Row_117_ok)
          else
            (by rw [show i = 118 by omega]; exact case11Row_118_ok)
      else
        if h : i < 121 then
          if h : i < 120 then
            (by rw [show i = 119 by omega]; exact case11Row_119_ok)
          else
            (by rw [show i = 120 by omega]; exact case11Row_120_ok)
        else
          if h : i < 122 then
            (by rw [show i = 121 by omega]; exact case11Row_121_ok)
          else
            (by rw [show i = 122 by omega]; exact case11Row_122_ok)
    else
      if h : i < 126 then
        if h : i < 124 then
          (by rw [show i = 123 by omega]; exact case11Row_123_ok)
        else
          if h : i < 125 then
            (by rw [show i = 124 by omega]; exact case11Row_124_ok)
          else
            (by rw [show i = 125 by omega]; exact case11Row_125_ok)
      else
        if h : i < 128 then
          if h : i < 127 then
            (by rw [show i = 126 by omega]; exact case11Row_126_ok)
          else
            (by rw [show i = 127 by omega]; exact case11Row_127_ok)
        else
          if h : i < 129 then
            (by rw [show i = 128 by omega]; exact case11Row_128_ok)
          else
            (by rw [show i = 129 by omega]; exact case11Row_129_ok)
  else
    if h : i < 137 then
      if h : i < 133 then
        if h : i < 131 then
          (by rw [show i = 130 by omega]; exact case11Row_130_ok)
        else
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case11Row_131_ok)
          else
            (by rw [show i = 132 by omega]; exact case11Row_132_ok)
      else
        if h : i < 135 then
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case11Row_133_ok)
          else
            (by rw [show i = 134 by omega]; exact case11Row_134_ok)
        else
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case11Row_135_ok)
          else
            (by rw [show i = 136 by omega]; exact case11Row_136_ok)
    else
      if h : i < 141 then
        if h : i < 139 then
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case11Row_137_ok)
          else
            (by rw [show i = 138 by omega]; exact case11Row_138_ok)
        else
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case11Row_139_ok)
          else
            (by rw [show i = 140 by omega]; exact case11Row_140_ok)
      else
        if h : i < 143 then
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case11Row_141_ok)
          else
            (by rw [show i = 142 by omega]; exact case11Row_142_ok)
        else
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case11Row_143_ok)
          else
            (by rw [show i = 144 by omega]; exact case11Row_144_ok)
else
  if h : i < 159 then
    if h : i < 152 then
      if h : i < 148 then
        if h : i < 146 then
          (by rw [show i = 145 by omega]; exact case11Row_145_ok)
        else
          if h : i < 147 then
            (by rw [show i = 146 by omega]; exact case11Row_146_ok)
          else
            (by rw [show i = 147 by omega]; exact case11Row_147_ok)
      else
        if h : i < 150 then
          if h : i < 149 then
            (by rw [show i = 148 by omega]; exact case11Row_148_ok)
          else
            (by rw [show i = 149 by omega]; exact case11Row_149_ok)
        else
          if h : i < 151 then
            (by rw [show i = 150 by omega]; exact case11Row_150_ok)
          else
            (by rw [show i = 151 by omega]; exact case11Row_151_ok)
    else
      if h : i < 155 then
        if h : i < 153 then
          (by rw [show i = 152 by omega]; exact case11Row_152_ok)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case11Row_153_ok)
          else
            (by rw [show i = 154 by omega]; exact case11Row_154_ok)
      else
        if h : i < 157 then
          if h : i < 156 then
            (by rw [show i = 155 by omega]; exact case11Row_155_ok)
          else
            (by rw [show i = 156 by omega]; exact case11Row_156_ok)
        else
          if h : i < 158 then
            (by rw [show i = 157 by omega]; exact case11Row_157_ok)
          else
            (by rw [show i = 158 by omega]; exact case11Row_158_ok)
  else
    if h : i < 166 then
      if h : i < 162 then
        if h : i < 160 then
          (by rw [show i = 159 by omega]; exact case11Row_159_ok)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case11Row_160_ok)
          else
            (by rw [show i = 161 by omega]; exact case11Row_161_ok)
      else
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case11Row_162_ok)
          else
            (by rw [show i = 163 by omega]; exact case11Row_163_ok)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case11Row_164_ok)
          else
            (by rw [show i = 165 by omega]; exact case11Row_165_ok)
    else
      if h : i < 170 then
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case11Row_166_ok)
          else
            (by rw [show i = 167 by omega]; exact case11Row_167_ok)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case11Row_168_ok)
          else
            (by rw [show i = 169 by omega]; exact case11Row_169_ok)
      else
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case11Row_170_ok)
          else
            (by rw [show i = 171 by omega]; exact case11Row_171_ok)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case11Row_172_ok)
          else
            (by rw [show i = 173 by omega]; exact case11Row_173_ok)

private theorem case11NBound_c3 (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 232) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  exact if h : i < 203 then
  if h : i < 188 then
    if h : i < 181 then
      if h : i < 177 then
        if h : i < 175 then
          (by rw [show i = 174 by omega]; exact case11NBound_174_ok)
        else
          if h : i < 176 then
            (by rw [show i = 175 by omega]; exact case11NBound_175_ok)
          else
            (by rw [show i = 176 by omega]; exact case11NBound_176_ok)
      else
        if h : i < 179 then
          if h : i < 178 then
            (by rw [show i = 177 by omega]; exact case11NBound_177_ok)
          else
            (by rw [show i = 178 by omega]; exact case11NBound_178_ok)
        else
          if h : i < 180 then
            (by rw [show i = 179 by omega]; exact case11NBound_179_ok)
          else
            (by rw [show i = 180 by omega]; exact case11NBound_180_ok)
    else
      if h : i < 184 then
        if h : i < 182 then
          (by rw [show i = 181 by omega]; exact case11NBound_181_ok)
        else
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case11NBound_182_ok)
          else
            (by rw [show i = 183 by omega]; exact case11NBound_183_ok)
      else
        if h : i < 186 then
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case11NBound_184_ok)
          else
            (by rw [show i = 185 by omega]; exact case11NBound_185_ok)
        else
          if h : i < 187 then
            (by rw [show i = 186 by omega]; exact case11NBound_186_ok)
          else
            (by rw [show i = 187 by omega]; exact case11NBound_187_ok)
  else
    if h : i < 195 then
      if h : i < 191 then
        if h : i < 189 then
          (by rw [show i = 188 by omega]; exact case11NBound_188_ok)
        else
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case11NBound_189_ok)
          else
            (by rw [show i = 190 by omega]; exact case11NBound_190_ok)
      else
        if h : i < 193 then
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case11NBound_191_ok)
          else
            (by rw [show i = 192 by omega]; exact case11NBound_192_ok)
        else
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case11NBound_193_ok)
          else
            (by rw [show i = 194 by omega]; exact case11NBound_194_ok)
    else
      if h : i < 199 then
        if h : i < 197 then
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case11NBound_195_ok)
          else
            (by rw [show i = 196 by omega]; exact case11NBound_196_ok)
        else
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case11NBound_197_ok)
          else
            (by rw [show i = 198 by omega]; exact case11NBound_198_ok)
      else
        if h : i < 201 then
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case11NBound_199_ok)
          else
            (by rw [show i = 200 by omega]; exact case11NBound_200_ok)
        else
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case11NBound_201_ok)
          else
            (by rw [show i = 202 by omega]; exact case11NBound_202_ok)
else
  if h : i < 217 then
    if h : i < 210 then
      if h : i < 206 then
        if h : i < 204 then
          (by rw [show i = 203 by omega]; exact case11NBound_203_ok)
        else
          if h : i < 205 then
            (by rw [show i = 204 by omega]; exact case11NBound_204_ok)
          else
            (by rw [show i = 205 by omega]; exact case11NBound_205_ok)
      else
        if h : i < 208 then
          if h : i < 207 then
            (by rw [show i = 206 by omega]; exact case11NBound_206_ok)
          else
            (by rw [show i = 207 by omega]; exact case11NBound_207_ok)
        else
          if h : i < 209 then
            (by rw [show i = 208 by omega]; exact case11NBound_208_ok)
          else
            (by rw [show i = 209 by omega]; exact case11NBound_209_ok)
    else
      if h : i < 213 then
        if h : i < 211 then
          (by rw [show i = 210 by omega]; exact case11NBound_210_ok)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case11NBound_211_ok)
          else
            (by rw [show i = 212 by omega]; exact case11NBound_212_ok)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case11NBound_213_ok)
          else
            (by rw [show i = 214 by omega]; exact case11NBound_214_ok)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case11NBound_215_ok)
          else
            (by rw [show i = 216 by omega]; exact case11NBound_216_ok)
  else
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case11NBound_217_ok)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case11NBound_218_ok)
          else
            (by rw [show i = 219 by omega]; exact case11NBound_219_ok)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case11NBound_220_ok)
          else
            (by rw [show i = 221 by omega]; exact case11NBound_221_ok)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case11NBound_222_ok)
          else
            (by rw [show i = 223 by omega]; exact case11NBound_223_ok)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case11NBound_224_ok)
          else
            (by rw [show i = 225 by omega]; exact case11NBound_225_ok)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case11NBound_226_ok)
          else
            (by rw [show i = 227 by omega]; exact case11NBound_227_ok)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case11NBound_228_ok)
          else
            (by rw [show i = 229 by omega]; exact case11NBound_229_ok)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case11NBound_230_ok)
          else
            (by rw [show i = 231 by omega]; exact case11NBound_231_ok)

private theorem case11MRow_bind_c3 (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 232) :
    case11MRows_3.getD (i - 174) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 203 then
  if h : i < 188 then
    if h : i < 181 then
      if h : i < 177 then
        if h : i < 175 then
          (by rw [show i = 174 by omega]; exact case11MRow_174_bind)
        else
          if h : i < 176 then
            (by rw [show i = 175 by omega]; exact case11MRow_175_bind)
          else
            (by rw [show i = 176 by omega]; exact case11MRow_176_bind)
      else
        if h : i < 179 then
          if h : i < 178 then
            (by rw [show i = 177 by omega]; exact case11MRow_177_bind)
          else
            (by rw [show i = 178 by omega]; exact case11MRow_178_bind)
        else
          if h : i < 180 then
            (by rw [show i = 179 by omega]; exact case11MRow_179_bind)
          else
            (by rw [show i = 180 by omega]; exact case11MRow_180_bind)
    else
      if h : i < 184 then
        if h : i < 182 then
          (by rw [show i = 181 by omega]; exact case11MRow_181_bind)
        else
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case11MRow_182_bind)
          else
            (by rw [show i = 183 by omega]; exact case11MRow_183_bind)
      else
        if h : i < 186 then
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case11MRow_184_bind)
          else
            (by rw [show i = 185 by omega]; exact case11MRow_185_bind)
        else
          if h : i < 187 then
            (by rw [show i = 186 by omega]; exact case11MRow_186_bind)
          else
            (by rw [show i = 187 by omega]; exact case11MRow_187_bind)
  else
    if h : i < 195 then
      if h : i < 191 then
        if h : i < 189 then
          (by rw [show i = 188 by omega]; exact case11MRow_188_bind)
        else
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case11MRow_189_bind)
          else
            (by rw [show i = 190 by omega]; exact case11MRow_190_bind)
      else
        if h : i < 193 then
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case11MRow_191_bind)
          else
            (by rw [show i = 192 by omega]; exact case11MRow_192_bind)
        else
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case11MRow_193_bind)
          else
            (by rw [show i = 194 by omega]; exact case11MRow_194_bind)
    else
      if h : i < 199 then
        if h : i < 197 then
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case11MRow_195_bind)
          else
            (by rw [show i = 196 by omega]; exact case11MRow_196_bind)
        else
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case11MRow_197_bind)
          else
            (by rw [show i = 198 by omega]; exact case11MRow_198_bind)
      else
        if h : i < 201 then
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case11MRow_199_bind)
          else
            (by rw [show i = 200 by omega]; exact case11MRow_200_bind)
        else
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case11MRow_201_bind)
          else
            (by rw [show i = 202 by omega]; exact case11MRow_202_bind)
else
  if h : i < 217 then
    if h : i < 210 then
      if h : i < 206 then
        if h : i < 204 then
          (by rw [show i = 203 by omega]; exact case11MRow_203_bind)
        else
          if h : i < 205 then
            (by rw [show i = 204 by omega]; exact case11MRow_204_bind)
          else
            (by rw [show i = 205 by omega]; exact case11MRow_205_bind)
      else
        if h : i < 208 then
          if h : i < 207 then
            (by rw [show i = 206 by omega]; exact case11MRow_206_bind)
          else
            (by rw [show i = 207 by omega]; exact case11MRow_207_bind)
        else
          if h : i < 209 then
            (by rw [show i = 208 by omega]; exact case11MRow_208_bind)
          else
            (by rw [show i = 209 by omega]; exact case11MRow_209_bind)
    else
      if h : i < 213 then
        if h : i < 211 then
          (by rw [show i = 210 by omega]; exact case11MRow_210_bind)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case11MRow_211_bind)
          else
            (by rw [show i = 212 by omega]; exact case11MRow_212_bind)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case11MRow_213_bind)
          else
            (by rw [show i = 214 by omega]; exact case11MRow_214_bind)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case11MRow_215_bind)
          else
            (by rw [show i = 216 by omega]; exact case11MRow_216_bind)
  else
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case11MRow_217_bind)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case11MRow_218_bind)
          else
            (by rw [show i = 219 by omega]; exact case11MRow_219_bind)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case11MRow_220_bind)
          else
            (by rw [show i = 221 by omega]; exact case11MRow_221_bind)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case11MRow_222_bind)
          else
            (by rw [show i = 223 by omega]; exact case11MRow_223_bind)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case11MRow_224_bind)
          else
            (by rw [show i = 225 by omega]; exact case11MRow_225_bind)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case11MRow_226_bind)
          else
            (by rw [show i = 227 by omega]; exact case11MRow_227_bind)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case11MRow_228_bind)
          else
            (by rw [show i = 229 by omega]; exact case11MRow_229_bind)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case11MRow_230_bind)
          else
            (by rw [show i = 231 by omega]; exact case11MRow_231_bind)

private theorem case11Row_ok_c3 (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 232) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_3.getD (i - 174) []) case11NPacked) = true := by
  exact if h : i < 203 then
  if h : i < 188 then
    if h : i < 181 then
      if h : i < 177 then
        if h : i < 175 then
          (by rw [show i = 174 by omega]; exact case11Row_174_ok)
        else
          if h : i < 176 then
            (by rw [show i = 175 by omega]; exact case11Row_175_ok)
          else
            (by rw [show i = 176 by omega]; exact case11Row_176_ok)
      else
        if h : i < 179 then
          if h : i < 178 then
            (by rw [show i = 177 by omega]; exact case11Row_177_ok)
          else
            (by rw [show i = 178 by omega]; exact case11Row_178_ok)
        else
          if h : i < 180 then
            (by rw [show i = 179 by omega]; exact case11Row_179_ok)
          else
            (by rw [show i = 180 by omega]; exact case11Row_180_ok)
    else
      if h : i < 184 then
        if h : i < 182 then
          (by rw [show i = 181 by omega]; exact case11Row_181_ok)
        else
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case11Row_182_ok)
          else
            (by rw [show i = 183 by omega]; exact case11Row_183_ok)
      else
        if h : i < 186 then
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case11Row_184_ok)
          else
            (by rw [show i = 185 by omega]; exact case11Row_185_ok)
        else
          if h : i < 187 then
            (by rw [show i = 186 by omega]; exact case11Row_186_ok)
          else
            (by rw [show i = 187 by omega]; exact case11Row_187_ok)
  else
    if h : i < 195 then
      if h : i < 191 then
        if h : i < 189 then
          (by rw [show i = 188 by omega]; exact case11Row_188_ok)
        else
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case11Row_189_ok)
          else
            (by rw [show i = 190 by omega]; exact case11Row_190_ok)
      else
        if h : i < 193 then
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case11Row_191_ok)
          else
            (by rw [show i = 192 by omega]; exact case11Row_192_ok)
        else
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case11Row_193_ok)
          else
            (by rw [show i = 194 by omega]; exact case11Row_194_ok)
    else
      if h : i < 199 then
        if h : i < 197 then
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case11Row_195_ok)
          else
            (by rw [show i = 196 by omega]; exact case11Row_196_ok)
        else
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case11Row_197_ok)
          else
            (by rw [show i = 198 by omega]; exact case11Row_198_ok)
      else
        if h : i < 201 then
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case11Row_199_ok)
          else
            (by rw [show i = 200 by omega]; exact case11Row_200_ok)
        else
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case11Row_201_ok)
          else
            (by rw [show i = 202 by omega]; exact case11Row_202_ok)
else
  if h : i < 217 then
    if h : i < 210 then
      if h : i < 206 then
        if h : i < 204 then
          (by rw [show i = 203 by omega]; exact case11Row_203_ok)
        else
          if h : i < 205 then
            (by rw [show i = 204 by omega]; exact case11Row_204_ok)
          else
            (by rw [show i = 205 by omega]; exact case11Row_205_ok)
      else
        if h : i < 208 then
          if h : i < 207 then
            (by rw [show i = 206 by omega]; exact case11Row_206_ok)
          else
            (by rw [show i = 207 by omega]; exact case11Row_207_ok)
        else
          if h : i < 209 then
            (by rw [show i = 208 by omega]; exact case11Row_208_ok)
          else
            (by rw [show i = 209 by omega]; exact case11Row_209_ok)
    else
      if h : i < 213 then
        if h : i < 211 then
          (by rw [show i = 210 by omega]; exact case11Row_210_ok)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case11Row_211_ok)
          else
            (by rw [show i = 212 by omega]; exact case11Row_212_ok)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case11Row_213_ok)
          else
            (by rw [show i = 214 by omega]; exact case11Row_214_ok)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case11Row_215_ok)
          else
            (by rw [show i = 216 by omega]; exact case11Row_216_ok)
  else
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case11Row_217_ok)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case11Row_218_ok)
          else
            (by rw [show i = 219 by omega]; exact case11Row_219_ok)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case11Row_220_ok)
          else
            (by rw [show i = 221 by omega]; exact case11Row_221_ok)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case11Row_222_ok)
          else
            (by rw [show i = 223 by omega]; exact case11Row_223_ok)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case11Row_224_ok)
          else
            (by rw [show i = 225 by omega]; exact case11Row_225_ok)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case11Row_226_ok)
          else
            (by rw [show i = 227 by omega]; exact case11Row_227_ok)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case11Row_228_ok)
          else
            (by rw [show i = 229 by omega]; exact case11Row_229_ok)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case11Row_230_ok)
          else
            (by rw [show i = 231 by omega]; exact case11Row_231_ok)

private theorem case11NBound_c4 (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 290) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  exact if h : i < 261 then
  if h : i < 246 then
    if h : i < 239 then
      if h : i < 235 then
        if h : i < 233 then
          (by rw [show i = 232 by omega]; exact case11NBound_232_ok)
        else
          if h : i < 234 then
            (by rw [show i = 233 by omega]; exact case11NBound_233_ok)
          else
            (by rw [show i = 234 by omega]; exact case11NBound_234_ok)
      else
        if h : i < 237 then
          if h : i < 236 then
            (by rw [show i = 235 by omega]; exact case11NBound_235_ok)
          else
            (by rw [show i = 236 by omega]; exact case11NBound_236_ok)
        else
          if h : i < 238 then
            (by rw [show i = 237 by omega]; exact case11NBound_237_ok)
          else
            (by rw [show i = 238 by omega]; exact case11NBound_238_ok)
    else
      if h : i < 242 then
        if h : i < 240 then
          (by rw [show i = 239 by omega]; exact case11NBound_239_ok)
        else
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case11NBound_240_ok)
          else
            (by rw [show i = 241 by omega]; exact case11NBound_241_ok)
      else
        if h : i < 244 then
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case11NBound_242_ok)
          else
            (by rw [show i = 243 by omega]; exact case11NBound_243_ok)
        else
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case11NBound_244_ok)
          else
            (by rw [show i = 245 by omega]; exact case11NBound_245_ok)
  else
    if h : i < 253 then
      if h : i < 249 then
        if h : i < 247 then
          (by rw [show i = 246 by omega]; exact case11NBound_246_ok)
        else
          if h : i < 248 then
            (by rw [show i = 247 by omega]; exact case11NBound_247_ok)
          else
            (by rw [show i = 248 by omega]; exact case11NBound_248_ok)
      else
        if h : i < 251 then
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case11NBound_249_ok)
          else
            (by rw [show i = 250 by omega]; exact case11NBound_250_ok)
        else
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case11NBound_251_ok)
          else
            (by rw [show i = 252 by omega]; exact case11NBound_252_ok)
    else
      if h : i < 257 then
        if h : i < 255 then
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case11NBound_253_ok)
          else
            (by rw [show i = 254 by omega]; exact case11NBound_254_ok)
        else
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case11NBound_255_ok)
          else
            (by rw [show i = 256 by omega]; exact case11NBound_256_ok)
      else
        if h : i < 259 then
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case11NBound_257_ok)
          else
            (by rw [show i = 258 by omega]; exact case11NBound_258_ok)
        else
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case11NBound_259_ok)
          else
            (by rw [show i = 260 by omega]; exact case11NBound_260_ok)
else
  if h : i < 275 then
    if h : i < 268 then
      if h : i < 264 then
        if h : i < 262 then
          (by rw [show i = 261 by omega]; exact case11NBound_261_ok)
        else
          if h : i < 263 then
            (by rw [show i = 262 by omega]; exact case11NBound_262_ok)
          else
            (by rw [show i = 263 by omega]; exact case11NBound_263_ok)
      else
        if h : i < 266 then
          if h : i < 265 then
            (by rw [show i = 264 by omega]; exact case11NBound_264_ok)
          else
            (by rw [show i = 265 by omega]; exact case11NBound_265_ok)
        else
          if h : i < 267 then
            (by rw [show i = 266 by omega]; exact case11NBound_266_ok)
          else
            (by rw [show i = 267 by omega]; exact case11NBound_267_ok)
    else
      if h : i < 271 then
        if h : i < 269 then
          (by rw [show i = 268 by omega]; exact case11NBound_268_ok)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case11NBound_269_ok)
          else
            (by rw [show i = 270 by omega]; exact case11NBound_270_ok)
      else
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case11NBound_271_ok)
          else
            (by rw [show i = 272 by omega]; exact case11NBound_272_ok)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case11NBound_273_ok)
          else
            (by rw [show i = 274 by omega]; exact case11NBound_274_ok)
  else
    if h : i < 282 then
      if h : i < 278 then
        if h : i < 276 then
          (by rw [show i = 275 by omega]; exact case11NBound_275_ok)
        else
          if h : i < 277 then
            (by rw [show i = 276 by omega]; exact case11NBound_276_ok)
          else
            (by rw [show i = 277 by omega]; exact case11NBound_277_ok)
      else
        if h : i < 280 then
          if h : i < 279 then
            (by rw [show i = 278 by omega]; exact case11NBound_278_ok)
          else
            (by rw [show i = 279 by omega]; exact case11NBound_279_ok)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case11NBound_280_ok)
          else
            (by rw [show i = 281 by omega]; exact case11NBound_281_ok)
    else
      if h : i < 286 then
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case11NBound_282_ok)
          else
            (by rw [show i = 283 by omega]; exact case11NBound_283_ok)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case11NBound_284_ok)
          else
            (by rw [show i = 285 by omega]; exact case11NBound_285_ok)
      else
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case11NBound_286_ok)
          else
            (by rw [show i = 287 by omega]; exact case11NBound_287_ok)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case11NBound_288_ok)
          else
            (by rw [show i = 289 by omega]; exact case11NBound_289_ok)

private theorem case11MRow_bind_c4 (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 290) :
    case11MRows_4.getD (i - 232) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 261 then
  if h : i < 246 then
    if h : i < 239 then
      if h : i < 235 then
        if h : i < 233 then
          (by rw [show i = 232 by omega]; exact case11MRow_232_bind)
        else
          if h : i < 234 then
            (by rw [show i = 233 by omega]; exact case11MRow_233_bind)
          else
            (by rw [show i = 234 by omega]; exact case11MRow_234_bind)
      else
        if h : i < 237 then
          if h : i < 236 then
            (by rw [show i = 235 by omega]; exact case11MRow_235_bind)
          else
            (by rw [show i = 236 by omega]; exact case11MRow_236_bind)
        else
          if h : i < 238 then
            (by rw [show i = 237 by omega]; exact case11MRow_237_bind)
          else
            (by rw [show i = 238 by omega]; exact case11MRow_238_bind)
    else
      if h : i < 242 then
        if h : i < 240 then
          (by rw [show i = 239 by omega]; exact case11MRow_239_bind)
        else
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case11MRow_240_bind)
          else
            (by rw [show i = 241 by omega]; exact case11MRow_241_bind)
      else
        if h : i < 244 then
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case11MRow_242_bind)
          else
            (by rw [show i = 243 by omega]; exact case11MRow_243_bind)
        else
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case11MRow_244_bind)
          else
            (by rw [show i = 245 by omega]; exact case11MRow_245_bind)
  else
    if h : i < 253 then
      if h : i < 249 then
        if h : i < 247 then
          (by rw [show i = 246 by omega]; exact case11MRow_246_bind)
        else
          if h : i < 248 then
            (by rw [show i = 247 by omega]; exact case11MRow_247_bind)
          else
            (by rw [show i = 248 by omega]; exact case11MRow_248_bind)
      else
        if h : i < 251 then
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case11MRow_249_bind)
          else
            (by rw [show i = 250 by omega]; exact case11MRow_250_bind)
        else
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case11MRow_251_bind)
          else
            (by rw [show i = 252 by omega]; exact case11MRow_252_bind)
    else
      if h : i < 257 then
        if h : i < 255 then
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case11MRow_253_bind)
          else
            (by rw [show i = 254 by omega]; exact case11MRow_254_bind)
        else
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case11MRow_255_bind)
          else
            (by rw [show i = 256 by omega]; exact case11MRow_256_bind)
      else
        if h : i < 259 then
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case11MRow_257_bind)
          else
            (by rw [show i = 258 by omega]; exact case11MRow_258_bind)
        else
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case11MRow_259_bind)
          else
            (by rw [show i = 260 by omega]; exact case11MRow_260_bind)
else
  if h : i < 275 then
    if h : i < 268 then
      if h : i < 264 then
        if h : i < 262 then
          (by rw [show i = 261 by omega]; exact case11MRow_261_bind)
        else
          if h : i < 263 then
            (by rw [show i = 262 by omega]; exact case11MRow_262_bind)
          else
            (by rw [show i = 263 by omega]; exact case11MRow_263_bind)
      else
        if h : i < 266 then
          if h : i < 265 then
            (by rw [show i = 264 by omega]; exact case11MRow_264_bind)
          else
            (by rw [show i = 265 by omega]; exact case11MRow_265_bind)
        else
          if h : i < 267 then
            (by rw [show i = 266 by omega]; exact case11MRow_266_bind)
          else
            (by rw [show i = 267 by omega]; exact case11MRow_267_bind)
    else
      if h : i < 271 then
        if h : i < 269 then
          (by rw [show i = 268 by omega]; exact case11MRow_268_bind)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case11MRow_269_bind)
          else
            (by rw [show i = 270 by omega]; exact case11MRow_270_bind)
      else
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case11MRow_271_bind)
          else
            (by rw [show i = 272 by omega]; exact case11MRow_272_bind)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case11MRow_273_bind)
          else
            (by rw [show i = 274 by omega]; exact case11MRow_274_bind)
  else
    if h : i < 282 then
      if h : i < 278 then
        if h : i < 276 then
          (by rw [show i = 275 by omega]; exact case11MRow_275_bind)
        else
          if h : i < 277 then
            (by rw [show i = 276 by omega]; exact case11MRow_276_bind)
          else
            (by rw [show i = 277 by omega]; exact case11MRow_277_bind)
      else
        if h : i < 280 then
          if h : i < 279 then
            (by rw [show i = 278 by omega]; exact case11MRow_278_bind)
          else
            (by rw [show i = 279 by omega]; exact case11MRow_279_bind)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case11MRow_280_bind)
          else
            (by rw [show i = 281 by omega]; exact case11MRow_281_bind)
    else
      if h : i < 286 then
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case11MRow_282_bind)
          else
            (by rw [show i = 283 by omega]; exact case11MRow_283_bind)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case11MRow_284_bind)
          else
            (by rw [show i = 285 by omega]; exact case11MRow_285_bind)
      else
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case11MRow_286_bind)
          else
            (by rw [show i = 287 by omega]; exact case11MRow_287_bind)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case11MRow_288_bind)
          else
            (by rw [show i = 289 by omega]; exact case11MRow_289_bind)

private theorem case11Row_ok_c4 (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 290) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_4.getD (i - 232) []) case11NPacked) = true := by
  exact if h : i < 261 then
  if h : i < 246 then
    if h : i < 239 then
      if h : i < 235 then
        if h : i < 233 then
          (by rw [show i = 232 by omega]; exact case11Row_232_ok)
        else
          if h : i < 234 then
            (by rw [show i = 233 by omega]; exact case11Row_233_ok)
          else
            (by rw [show i = 234 by omega]; exact case11Row_234_ok)
      else
        if h : i < 237 then
          if h : i < 236 then
            (by rw [show i = 235 by omega]; exact case11Row_235_ok)
          else
            (by rw [show i = 236 by omega]; exact case11Row_236_ok)
        else
          if h : i < 238 then
            (by rw [show i = 237 by omega]; exact case11Row_237_ok)
          else
            (by rw [show i = 238 by omega]; exact case11Row_238_ok)
    else
      if h : i < 242 then
        if h : i < 240 then
          (by rw [show i = 239 by omega]; exact case11Row_239_ok)
        else
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case11Row_240_ok)
          else
            (by rw [show i = 241 by omega]; exact case11Row_241_ok)
      else
        if h : i < 244 then
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case11Row_242_ok)
          else
            (by rw [show i = 243 by omega]; exact case11Row_243_ok)
        else
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case11Row_244_ok)
          else
            (by rw [show i = 245 by omega]; exact case11Row_245_ok)
  else
    if h : i < 253 then
      if h : i < 249 then
        if h : i < 247 then
          (by rw [show i = 246 by omega]; exact case11Row_246_ok)
        else
          if h : i < 248 then
            (by rw [show i = 247 by omega]; exact case11Row_247_ok)
          else
            (by rw [show i = 248 by omega]; exact case11Row_248_ok)
      else
        if h : i < 251 then
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case11Row_249_ok)
          else
            (by rw [show i = 250 by omega]; exact case11Row_250_ok)
        else
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case11Row_251_ok)
          else
            (by rw [show i = 252 by omega]; exact case11Row_252_ok)
    else
      if h : i < 257 then
        if h : i < 255 then
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case11Row_253_ok)
          else
            (by rw [show i = 254 by omega]; exact case11Row_254_ok)
        else
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case11Row_255_ok)
          else
            (by rw [show i = 256 by omega]; exact case11Row_256_ok)
      else
        if h : i < 259 then
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case11Row_257_ok)
          else
            (by rw [show i = 258 by omega]; exact case11Row_258_ok)
        else
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case11Row_259_ok)
          else
            (by rw [show i = 260 by omega]; exact case11Row_260_ok)
else
  if h : i < 275 then
    if h : i < 268 then
      if h : i < 264 then
        if h : i < 262 then
          (by rw [show i = 261 by omega]; exact case11Row_261_ok)
        else
          if h : i < 263 then
            (by rw [show i = 262 by omega]; exact case11Row_262_ok)
          else
            (by rw [show i = 263 by omega]; exact case11Row_263_ok)
      else
        if h : i < 266 then
          if h : i < 265 then
            (by rw [show i = 264 by omega]; exact case11Row_264_ok)
          else
            (by rw [show i = 265 by omega]; exact case11Row_265_ok)
        else
          if h : i < 267 then
            (by rw [show i = 266 by omega]; exact case11Row_266_ok)
          else
            (by rw [show i = 267 by omega]; exact case11Row_267_ok)
    else
      if h : i < 271 then
        if h : i < 269 then
          (by rw [show i = 268 by omega]; exact case11Row_268_ok)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case11Row_269_ok)
          else
            (by rw [show i = 270 by omega]; exact case11Row_270_ok)
      else
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case11Row_271_ok)
          else
            (by rw [show i = 272 by omega]; exact case11Row_272_ok)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case11Row_273_ok)
          else
            (by rw [show i = 274 by omega]; exact case11Row_274_ok)
  else
    if h : i < 282 then
      if h : i < 278 then
        if h : i < 276 then
          (by rw [show i = 275 by omega]; exact case11Row_275_ok)
        else
          if h : i < 277 then
            (by rw [show i = 276 by omega]; exact case11Row_276_ok)
          else
            (by rw [show i = 277 by omega]; exact case11Row_277_ok)
      else
        if h : i < 280 then
          if h : i < 279 then
            (by rw [show i = 278 by omega]; exact case11Row_278_ok)
          else
            (by rw [show i = 279 by omega]; exact case11Row_279_ok)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case11Row_280_ok)
          else
            (by rw [show i = 281 by omega]; exact case11Row_281_ok)
    else
      if h : i < 286 then
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case11Row_282_ok)
          else
            (by rw [show i = 283 by omega]; exact case11Row_283_ok)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case11Row_284_ok)
          else
            (by rw [show i = 285 by omega]; exact case11Row_285_ok)
      else
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case11Row_286_ok)
          else
            (by rw [show i = 287 by omega]; exact case11Row_287_ok)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case11Row_288_ok)
          else
            (by rw [show i = 289 by omega]; exact case11Row_289_ok)

private theorem case11NBound_c5 (i : ℕ) (h1 : 290 ≤ i) (h2 : i < 343) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  exact if h : i < 316 then
  if h : i < 303 then
    if h : i < 296 then
      if h : i < 293 then
        if h : i < 291 then
          (by rw [show i = 290 by omega]; exact case11NBound_290_ok)
        else
          if h : i < 292 then
            (by rw [show i = 291 by omega]; exact case11NBound_291_ok)
          else
            (by rw [show i = 292 by omega]; exact case11NBound_292_ok)
      else
        if h : i < 294 then
          (by rw [show i = 293 by omega]; exact case11NBound_293_ok)
        else
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case11NBound_294_ok)
          else
            (by rw [show i = 295 by omega]; exact case11NBound_295_ok)
    else
      if h : i < 299 then
        if h : i < 297 then
          (by rw [show i = 296 by omega]; exact case11NBound_296_ok)
        else
          if h : i < 298 then
            (by rw [show i = 297 by omega]; exact case11NBound_297_ok)
          else
            (by rw [show i = 298 by omega]; exact case11NBound_298_ok)
      else
        if h : i < 301 then
          if h : i < 300 then
            (by rw [show i = 299 by omega]; exact case11NBound_299_ok)
          else
            (by rw [show i = 300 by omega]; exact case11NBound_300_ok)
        else
          if h : i < 302 then
            (by rw [show i = 301 by omega]; exact case11NBound_301_ok)
          else
            (by rw [show i = 302 by omega]; exact case11NBound_302_ok)
  else
    if h : i < 309 then
      if h : i < 306 then
        if h : i < 304 then
          (by rw [show i = 303 by omega]; exact case11NBound_303_ok)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case11NBound_304_ok)
          else
            (by rw [show i = 305 by omega]; exact case11NBound_305_ok)
      else
        if h : i < 307 then
          (by rw [show i = 306 by omega]; exact case11NBound_306_ok)
        else
          if h : i < 308 then
            (by rw [show i = 307 by omega]; exact case11NBound_307_ok)
          else
            (by rw [show i = 308 by omega]; exact case11NBound_308_ok)
    else
      if h : i < 312 then
        if h : i < 310 then
          (by rw [show i = 309 by omega]; exact case11NBound_309_ok)
        else
          if h : i < 311 then
            (by rw [show i = 310 by omega]; exact case11NBound_310_ok)
          else
            (by rw [show i = 311 by omega]; exact case11NBound_311_ok)
      else
        if h : i < 314 then
          if h : i < 313 then
            (by rw [show i = 312 by omega]; exact case11NBound_312_ok)
          else
            (by rw [show i = 313 by omega]; exact case11NBound_313_ok)
        else
          if h : i < 315 then
            (by rw [show i = 314 by omega]; exact case11NBound_314_ok)
          else
            (by rw [show i = 315 by omega]; exact case11NBound_315_ok)
else
  if h : i < 329 then
    if h : i < 322 then
      if h : i < 319 then
        if h : i < 317 then
          (by rw [show i = 316 by omega]; exact case11NBound_316_ok)
        else
          if h : i < 318 then
            (by rw [show i = 317 by omega]; exact case11NBound_317_ok)
          else
            (by rw [show i = 318 by omega]; exact case11NBound_318_ok)
      else
        if h : i < 320 then
          (by rw [show i = 319 by omega]; exact case11NBound_319_ok)
        else
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case11NBound_320_ok)
          else
            (by rw [show i = 321 by omega]; exact case11NBound_321_ok)
    else
      if h : i < 325 then
        if h : i < 323 then
          (by rw [show i = 322 by omega]; exact case11NBound_322_ok)
        else
          if h : i < 324 then
            (by rw [show i = 323 by omega]; exact case11NBound_323_ok)
          else
            (by rw [show i = 324 by omega]; exact case11NBound_324_ok)
      else
        if h : i < 327 then
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case11NBound_325_ok)
          else
            (by rw [show i = 326 by omega]; exact case11NBound_326_ok)
        else
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case11NBound_327_ok)
          else
            (by rw [show i = 328 by omega]; exact case11NBound_328_ok)
  else
    if h : i < 336 then
      if h : i < 332 then
        if h : i < 330 then
          (by rw [show i = 329 by omega]; exact case11NBound_329_ok)
        else
          if h : i < 331 then
            (by rw [show i = 330 by omega]; exact case11NBound_330_ok)
          else
            (by rw [show i = 331 by omega]; exact case11NBound_331_ok)
      else
        if h : i < 334 then
          if h : i < 333 then
            (by rw [show i = 332 by omega]; exact case11NBound_332_ok)
          else
            (by rw [show i = 333 by omega]; exact case11NBound_333_ok)
        else
          if h : i < 335 then
            (by rw [show i = 334 by omega]; exact case11NBound_334_ok)
          else
            (by rw [show i = 335 by omega]; exact case11NBound_335_ok)
    else
      if h : i < 339 then
        if h : i < 337 then
          (by rw [show i = 336 by omega]; exact case11NBound_336_ok)
        else
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case11NBound_337_ok)
          else
            (by rw [show i = 338 by omega]; exact case11NBound_338_ok)
      else
        if h : i < 341 then
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case11NBound_339_ok)
          else
            (by rw [show i = 340 by omega]; exact case11NBound_340_ok)
        else
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case11NBound_341_ok)
          else
            (by rw [show i = 342 by omega]; exact case11NBound_342_ok)

private theorem case11MRow_bind_c5 (i : ℕ) (h1 : 290 ≤ i) (h2 : i < 343) :
    case11MRows_5.getD (i - 290) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 316 then
  if h : i < 303 then
    if h : i < 296 then
      if h : i < 293 then
        if h : i < 291 then
          (by rw [show i = 290 by omega]; exact case11MRow_290_bind)
        else
          if h : i < 292 then
            (by rw [show i = 291 by omega]; exact case11MRow_291_bind)
          else
            (by rw [show i = 292 by omega]; exact case11MRow_292_bind)
      else
        if h : i < 294 then
          (by rw [show i = 293 by omega]; exact case11MRow_293_bind)
        else
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case11MRow_294_bind)
          else
            (by rw [show i = 295 by omega]; exact case11MRow_295_bind)
    else
      if h : i < 299 then
        if h : i < 297 then
          (by rw [show i = 296 by omega]; exact case11MRow_296_bind)
        else
          if h : i < 298 then
            (by rw [show i = 297 by omega]; exact case11MRow_297_bind)
          else
            (by rw [show i = 298 by omega]; exact case11MRow_298_bind)
      else
        if h : i < 301 then
          if h : i < 300 then
            (by rw [show i = 299 by omega]; exact case11MRow_299_bind)
          else
            (by rw [show i = 300 by omega]; exact case11MRow_300_bind)
        else
          if h : i < 302 then
            (by rw [show i = 301 by omega]; exact case11MRow_301_bind)
          else
            (by rw [show i = 302 by omega]; exact case11MRow_302_bind)
  else
    if h : i < 309 then
      if h : i < 306 then
        if h : i < 304 then
          (by rw [show i = 303 by omega]; exact case11MRow_303_bind)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case11MRow_304_bind)
          else
            (by rw [show i = 305 by omega]; exact case11MRow_305_bind)
      else
        if h : i < 307 then
          (by rw [show i = 306 by omega]; exact case11MRow_306_bind)
        else
          if h : i < 308 then
            (by rw [show i = 307 by omega]; exact case11MRow_307_bind)
          else
            (by rw [show i = 308 by omega]; exact case11MRow_308_bind)
    else
      if h : i < 312 then
        if h : i < 310 then
          (by rw [show i = 309 by omega]; exact case11MRow_309_bind)
        else
          if h : i < 311 then
            (by rw [show i = 310 by omega]; exact case11MRow_310_bind)
          else
            (by rw [show i = 311 by omega]; exact case11MRow_311_bind)
      else
        if h : i < 314 then
          if h : i < 313 then
            (by rw [show i = 312 by omega]; exact case11MRow_312_bind)
          else
            (by rw [show i = 313 by omega]; exact case11MRow_313_bind)
        else
          if h : i < 315 then
            (by rw [show i = 314 by omega]; exact case11MRow_314_bind)
          else
            (by rw [show i = 315 by omega]; exact case11MRow_315_bind)
else
  if h : i < 329 then
    if h : i < 322 then
      if h : i < 319 then
        if h : i < 317 then
          (by rw [show i = 316 by omega]; exact case11MRow_316_bind)
        else
          if h : i < 318 then
            (by rw [show i = 317 by omega]; exact case11MRow_317_bind)
          else
            (by rw [show i = 318 by omega]; exact case11MRow_318_bind)
      else
        if h : i < 320 then
          (by rw [show i = 319 by omega]; exact case11MRow_319_bind)
        else
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case11MRow_320_bind)
          else
            (by rw [show i = 321 by omega]; exact case11MRow_321_bind)
    else
      if h : i < 325 then
        if h : i < 323 then
          (by rw [show i = 322 by omega]; exact case11MRow_322_bind)
        else
          if h : i < 324 then
            (by rw [show i = 323 by omega]; exact case11MRow_323_bind)
          else
            (by rw [show i = 324 by omega]; exact case11MRow_324_bind)
      else
        if h : i < 327 then
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case11MRow_325_bind)
          else
            (by rw [show i = 326 by omega]; exact case11MRow_326_bind)
        else
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case11MRow_327_bind)
          else
            (by rw [show i = 328 by omega]; exact case11MRow_328_bind)
  else
    if h : i < 336 then
      if h : i < 332 then
        if h : i < 330 then
          (by rw [show i = 329 by omega]; exact case11MRow_329_bind)
        else
          if h : i < 331 then
            (by rw [show i = 330 by omega]; exact case11MRow_330_bind)
          else
            (by rw [show i = 331 by omega]; exact case11MRow_331_bind)
      else
        if h : i < 334 then
          if h : i < 333 then
            (by rw [show i = 332 by omega]; exact case11MRow_332_bind)
          else
            (by rw [show i = 333 by omega]; exact case11MRow_333_bind)
        else
          if h : i < 335 then
            (by rw [show i = 334 by omega]; exact case11MRow_334_bind)
          else
            (by rw [show i = 335 by omega]; exact case11MRow_335_bind)
    else
      if h : i < 339 then
        if h : i < 337 then
          (by rw [show i = 336 by omega]; exact case11MRow_336_bind)
        else
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case11MRow_337_bind)
          else
            (by rw [show i = 338 by omega]; exact case11MRow_338_bind)
      else
        if h : i < 341 then
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case11MRow_339_bind)
          else
            (by rw [show i = 340 by omega]; exact case11MRow_340_bind)
        else
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case11MRow_341_bind)
          else
            (by rw [show i = 342 by omega]; exact case11MRow_342_bind)

private theorem case11Row_ok_c5 (i : ℕ) (h1 : 290 ≤ i) (h2 : i < 343) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_5.getD (i - 290) []) case11NPacked) = true := by
  exact if h : i < 316 then
  if h : i < 303 then
    if h : i < 296 then
      if h : i < 293 then
        if h : i < 291 then
          (by rw [show i = 290 by omega]; exact case11Row_290_ok)
        else
          if h : i < 292 then
            (by rw [show i = 291 by omega]; exact case11Row_291_ok)
          else
            (by rw [show i = 292 by omega]; exact case11Row_292_ok)
      else
        if h : i < 294 then
          (by rw [show i = 293 by omega]; exact case11Row_293_ok)
        else
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case11Row_294_ok)
          else
            (by rw [show i = 295 by omega]; exact case11Row_295_ok)
    else
      if h : i < 299 then
        if h : i < 297 then
          (by rw [show i = 296 by omega]; exact case11Row_296_ok)
        else
          if h : i < 298 then
            (by rw [show i = 297 by omega]; exact case11Row_297_ok)
          else
            (by rw [show i = 298 by omega]; exact case11Row_298_ok)
      else
        if h : i < 301 then
          if h : i < 300 then
            (by rw [show i = 299 by omega]; exact case11Row_299_ok)
          else
            (by rw [show i = 300 by omega]; exact case11Row_300_ok)
        else
          if h : i < 302 then
            (by rw [show i = 301 by omega]; exact case11Row_301_ok)
          else
            (by rw [show i = 302 by omega]; exact case11Row_302_ok)
  else
    if h : i < 309 then
      if h : i < 306 then
        if h : i < 304 then
          (by rw [show i = 303 by omega]; exact case11Row_303_ok)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case11Row_304_ok)
          else
            (by rw [show i = 305 by omega]; exact case11Row_305_ok)
      else
        if h : i < 307 then
          (by rw [show i = 306 by omega]; exact case11Row_306_ok)
        else
          if h : i < 308 then
            (by rw [show i = 307 by omega]; exact case11Row_307_ok)
          else
            (by rw [show i = 308 by omega]; exact case11Row_308_ok)
    else
      if h : i < 312 then
        if h : i < 310 then
          (by rw [show i = 309 by omega]; exact case11Row_309_ok)
        else
          if h : i < 311 then
            (by rw [show i = 310 by omega]; exact case11Row_310_ok)
          else
            (by rw [show i = 311 by omega]; exact case11Row_311_ok)
      else
        if h : i < 314 then
          if h : i < 313 then
            (by rw [show i = 312 by omega]; exact case11Row_312_ok)
          else
            (by rw [show i = 313 by omega]; exact case11Row_313_ok)
        else
          if h : i < 315 then
            (by rw [show i = 314 by omega]; exact case11Row_314_ok)
          else
            (by rw [show i = 315 by omega]; exact case11Row_315_ok)
else
  if h : i < 329 then
    if h : i < 322 then
      if h : i < 319 then
        if h : i < 317 then
          (by rw [show i = 316 by omega]; exact case11Row_316_ok)
        else
          if h : i < 318 then
            (by rw [show i = 317 by omega]; exact case11Row_317_ok)
          else
            (by rw [show i = 318 by omega]; exact case11Row_318_ok)
      else
        if h : i < 320 then
          (by rw [show i = 319 by omega]; exact case11Row_319_ok)
        else
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case11Row_320_ok)
          else
            (by rw [show i = 321 by omega]; exact case11Row_321_ok)
    else
      if h : i < 325 then
        if h : i < 323 then
          (by rw [show i = 322 by omega]; exact case11Row_322_ok)
        else
          if h : i < 324 then
            (by rw [show i = 323 by omega]; exact case11Row_323_ok)
          else
            (by rw [show i = 324 by omega]; exact case11Row_324_ok)
      else
        if h : i < 327 then
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case11Row_325_ok)
          else
            (by rw [show i = 326 by omega]; exact case11Row_326_ok)
        else
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case11Row_327_ok)
          else
            (by rw [show i = 328 by omega]; exact case11Row_328_ok)
  else
    if h : i < 336 then
      if h : i < 332 then
        if h : i < 330 then
          (by rw [show i = 329 by omega]; exact case11Row_329_ok)
        else
          if h : i < 331 then
            (by rw [show i = 330 by omega]; exact case11Row_330_ok)
          else
            (by rw [show i = 331 by omega]; exact case11Row_331_ok)
      else
        if h : i < 334 then
          if h : i < 333 then
            (by rw [show i = 332 by omega]; exact case11Row_332_ok)
          else
            (by rw [show i = 333 by omega]; exact case11Row_333_ok)
        else
          if h : i < 335 then
            (by rw [show i = 334 by omega]; exact case11Row_334_ok)
          else
            (by rw [show i = 335 by omega]; exact case11Row_335_ok)
    else
      if h : i < 339 then
        if h : i < 337 then
          (by rw [show i = 336 by omega]; exact case11Row_336_ok)
        else
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case11Row_337_ok)
          else
            (by rw [show i = 338 by omega]; exact case11Row_338_ok)
      else
        if h : i < 341 then
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case11Row_339_ok)
          else
            (by rw [show i = 340 by omega]; exact case11Row_340_ok)
        else
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case11Row_341_ok)
          else
            (by rw [show i = 342 by omega]; exact case11Row_342_ok)

private theorem case11MTree_1_3_nb (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 174) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true :=
  if h : i < 116 then case11NBound_c1 i h1 h else case11NBound_c2 i (by omega) h2

private theorem case11MTree_1_3_mb (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 174) :
    case11MTree_1_3.getD (i - 58) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case11MTree_1_3
  by_cases h : i < 116
  · rw [getD_append_left_eq _ _ _ (by rw [case11MRows_1_len]; omega)]; exact case11MRow_bind_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MRows_1_len]; omega), case11MRows_1_len, Nat.sub_sub]
    simpa [show 58 + (116 - 58) = 116 by omega] using case11MRow_bind_c2 i (by omega) h2

private theorem case11MTree_1_3_rk (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 174) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MTree_1_3.getD (i - 58) []) case11NPacked) = true := by
  unfold case11MTree_1_3
  by_cases h : i < 116
  · rw [getD_append_left_eq _ _ _ (by rw [case11MRows_1_len]; omega)]; exact case11Row_ok_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MRows_1_len]; omega), case11MRows_1_len, Nat.sub_sub]
    simpa [show 58 + (116 - 58) = 116 by omega] using case11Row_ok_c2 i (by omega) h2

private theorem case11MTree_0_3_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 174) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true :=
  if h : i < 58 then case11NBound_c0 i h1 h else case11MTree_1_3_nb i (by omega) h2

private theorem case11MTree_0_3_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 174) :
    case11MTree_0_3.getD (i - 0) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case11MTree_0_3
  by_cases h : i < 58
  · rw [getD_append_left_eq _ _ _ (by rw [case11MRows_0_len]; omega)]; exact case11MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MRows_0_len]; omega), case11MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (58 - 0) = 58 by omega] using case11MTree_1_3_mb i (by omega) h2

private theorem case11MTree_0_3_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 174) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MTree_0_3.getD (i - 0) []) case11NPacked) = true := by
  unfold case11MTree_0_3
  by_cases h : i < 58
  · rw [getD_append_left_eq _ _ _ (by rw [case11MRows_0_len]; omega)]; exact case11Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MRows_0_len]; omega), case11MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (58 - 0) = 58 by omega] using case11MTree_1_3_rk i (by omega) h2

private theorem case11MTree_4_6_nb (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 343) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true :=
  if h : i < 290 then case11NBound_c4 i h1 h else case11NBound_c5 i (by omega) h2

private theorem case11MTree_4_6_mb (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 343) :
    case11MTree_4_6.getD (i - 232) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case11MTree_4_6
  by_cases h : i < 290
  · rw [getD_append_left_eq _ _ _ (by rw [case11MRows_4_len]; omega)]; exact case11MRow_bind_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MRows_4_len]; omega), case11MRows_4_len, Nat.sub_sub]
    simpa [show 232 + (290 - 232) = 290 by omega] using case11MRow_bind_c5 i (by omega) h2

private theorem case11MTree_4_6_rk (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 343) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MTree_4_6.getD (i - 232) []) case11NPacked) = true := by
  unfold case11MTree_4_6
  by_cases h : i < 290
  · rw [getD_append_left_eq _ _ _ (by rw [case11MRows_4_len]; omega)]; exact case11Row_ok_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MRows_4_len]; omega), case11MRows_4_len, Nat.sub_sub]
    simpa [show 232 + (290 - 232) = 290 by omega] using case11Row_ok_c5 i (by omega) h2

private theorem case11MTree_3_6_nb (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 343) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true :=
  if h : i < 232 then case11NBound_c3 i h1 h else case11MTree_4_6_nb i (by omega) h2

private theorem case11MTree_3_6_mb (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 343) :
    case11MTree_3_6.getD (i - 174) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case11MTree_3_6
  by_cases h : i < 232
  · rw [getD_append_left_eq _ _ _ (by rw [case11MRows_3_len]; omega)]; exact case11MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MRows_3_len]; omega), case11MRows_3_len, Nat.sub_sub]
    simpa [show 174 + (232 - 174) = 232 by omega] using case11MTree_4_6_mb i (by omega) h2

private theorem case11MTree_3_6_rk (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 343) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MTree_3_6.getD (i - 174) []) case11NPacked) = true := by
  unfold case11MTree_3_6
  by_cases h : i < 232
  · rw [getD_append_left_eq _ _ _ (by rw [case11MRows_3_len]; omega)]; exact case11Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MRows_3_len]; omega), case11MRows_3_len, Nat.sub_sub]
    simpa [show 174 + (232 - 174) = 232 by omega] using case11MTree_4_6_rk i (by omega) h2

private theorem case11MTree_0_6_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 343) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true :=
  if h : i < 174 then case11MTree_0_3_nb i h1 h else case11MTree_3_6_nb i (by omega) h2

private theorem case11MTree_0_6_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 343) :
    case11MTree_0_6.getD (i - 0) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case11MTree_0_6
  by_cases h : i < 174
  · rw [getD_append_left_eq _ _ _ (by rw [case11MTree_0_3_len]; omega)]; exact case11MTree_0_3_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MTree_0_3_len]; omega), case11MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (174 - 0) = 174 by omega] using case11MTree_3_6_mb i (by omega) h2

private theorem case11MTree_0_6_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 343) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MTree_0_6.getD (i - 0) []) case11NPacked) = true := by
  unfold case11MTree_0_6
  by_cases h : i < 174
  · rw [getD_append_left_eq _ _ _ (by rw [case11MTree_0_3_len]; omega)]; exact case11MTree_0_3_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case11MTree_0_3_len]; omega), case11MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (174 - 0) = 174 by omega] using case11MTree_3_6_rk i (by omega) h2

private theorem case11NPacked_all_ok : ∀ x ∈ case11NPacked, checkLimbBoundB 30 1073741824 1009 343 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 343 := by simpa [case11NPacked_length] using hi
  have hx_eq : x = case11NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case11MTree_0_6_nb i (Nat.zero_le _) hi'

private theorem case11N_bound : ∀ r ∈ case11N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 30 1073741824 1009 (by norm_num) (by omega) (by omega) 343 x (case11NPacked_all_ok x hx)).1 j

private theorem case11NPacked_eq_map : case11NPacked = case11N.map (packLimbs 30) := by
  unfold case11N
  rw [List.map_map]
  have hcongr : case11NPacked.map (packLimbs 30 ∘ fun x => (List.range 343).map (getLimb 30 x)) =
      case11NPacked.map id :=
    List.map_congr_left fun x hx =>
      packLimbs_getLimb_eq_B 30 343 x
        (checkLimbBoundB_sound 30 1073741824 1009 (by norm_num) (by omega) (by omega) 343 x (case11NPacked_all_ok x hx)).2
  rw [List.map_id] at hcongr
  exact hcongr.symm

private theorem case11MRow_getD_bind (i : ℕ) (hi : i < 343) :
    case11MRows.getD i [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case11MTree_0_6_mb i (Nat.zero_le _) hi

private theorem case11_row_checks : ∀ i : ℕ, i < 343 →
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows.getD i []) case11NPacked) = true := fun i hi => by
  simpa using case11MTree_0_6_rk i (Nat.zero_le _) hi

private theorem case11MRows_len : ∀ r ∈ case11MRows, r.length ≤ 343 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 343 := by simpa [case11MRows_length] using hi
  have hr_eq : r = case11MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case11MRow_getD_bind i hi', List.length_map, case11PivLow_length]

private theorem case11MRows_bound : ∀ r ∈ case11MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 343 := by simpa [case11MRows_length] using hi
  have hr_eq : r = case11MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case11MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case11M_bind (i j : Fin 343) :
    (case11MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case11.n case11.V (case11Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case11Low.getD (case11Cols j).val ⟨0, 0, 0⟩) := by
  rw [case11MRow_getD_bind i.val i.isLt]
  have hj : j.val < case11PivLow.length := by rw [case11PivLow_length]; exact j.isLt
  simp only [case11]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case11PivLow ⟨0, 0, 0⟩ hj, case11PivLow_getD j]

/-- O(R) exact equality check binding `case11Rows` to `expectedAllRows53`. -/
private theorem case11Rows_eq_expected :
    expectedAllRows53 case11.n case11.A case11.B case11.V (case11.C.emod 2).toNat (case11.E.emod 2).toNat = case11Rows := by
  decide +kernel

theorem fiveThreeWitness_case11 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case11 :=
  fiveThreeWitness_of_row_checks_B case11_valid (R := 343) (N := 344) (p := 1009) (B := 30) (base := 1073741824)
    (by omega) (by norm_num) case11Cols case11Cols_inj
    case11Low case11Low_length case11Low_nodup case11Low_all_lower
    case11Rows case11Rows_length (expectedAllRows53_cover case11_valid case11Rows_eq_expected)
    case11MRows case11N case11MRows_length case11N_length case11MRows_len
    case11MRows_bound case11N_bound (by norm_num)
    case11M_bind case11NPacked case11NPacked_eq_map case11_row_checks

/-- Unconditional exclusion of slope cell `(9/4, 9/4)` for 5+3. -/
theorem fiveThree_case11_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case11.left case11.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case11.left case11.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case11_mem fiveThreeWitness_case11 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case11
#print axioms Conjectures.Erdos.P931.fiveThree_case11_excludes
