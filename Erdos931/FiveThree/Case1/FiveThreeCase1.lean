module
public import Erdos931.FiveThree.Case1.FiveThreeCase1Check0
public import Erdos931.FiveThree.Case1.FiveThreeCase1Check1
public import Erdos931.FiveThree.Case1.FiveThreeCase1Check2
public import Erdos931.FiveThree.Case1.FiveThreeCase1Check3
public import Erdos931.FiveThree.Case1.FiveThreeCase1Check4
public import Erdos931.FiveThree.Case1.FiveThreeCase1Check5

@[expose] public section

/-!
# Verified Case 1 (`4/3 < z < 3/2`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles the kernel-checked `367 × 367` mod-1009 inverse of the actual
Bernstein Taylor matrix (`Check0..Check5`, each ~31–39s, ~2.92–3.04 GiB RSS)
with `FiveThreeCase1Bridge`, `FiveThreeBridge`, `FiveThreeFirstOrder`, and
`FiveThreeWeights`. Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case1MRows_0 : List (List ℕ) := [
  case1MRow_0, case1MRow_1, case1MRow_2, case1MRow_3, case1MRow_4, case1MRow_5, case1MRow_6, case1MRow_7,
  case1MRow_8, case1MRow_9, case1MRow_10, case1MRow_11, case1MRow_12, case1MRow_13, case1MRow_14, case1MRow_15,
  case1MRow_16, case1MRow_17, case1MRow_18, case1MRow_19, case1MRow_20, case1MRow_21, case1MRow_22, case1MRow_23,
  case1MRow_24, case1MRow_25, case1MRow_26, case1MRow_27, case1MRow_28, case1MRow_29, case1MRow_30, case1MRow_31,
  case1MRow_32, case1MRow_33, case1MRow_34, case1MRow_35, case1MRow_36, case1MRow_37, case1MRow_38, case1MRow_39,
  case1MRow_40, case1MRow_41, case1MRow_42, case1MRow_43, case1MRow_44, case1MRow_45, case1MRow_46, case1MRow_47,
  case1MRow_48, case1MRow_49, case1MRow_50, case1MRow_51, case1MRow_52, case1MRow_53, case1MRow_54, case1MRow_55,
  case1MRow_56, case1MRow_57, case1MRow_58, case1MRow_59, case1MRow_60, case1MRow_61
]

private def case1MRows_1 : List (List ℕ) := [
  case1MRow_62, case1MRow_63, case1MRow_64, case1MRow_65, case1MRow_66, case1MRow_67, case1MRow_68, case1MRow_69,
  case1MRow_70, case1MRow_71, case1MRow_72, case1MRow_73, case1MRow_74, case1MRow_75, case1MRow_76, case1MRow_77,
  case1MRow_78, case1MRow_79, case1MRow_80, case1MRow_81, case1MRow_82, case1MRow_83, case1MRow_84, case1MRow_85,
  case1MRow_86, case1MRow_87, case1MRow_88, case1MRow_89, case1MRow_90, case1MRow_91, case1MRow_92, case1MRow_93,
  case1MRow_94, case1MRow_95, case1MRow_96, case1MRow_97, case1MRow_98, case1MRow_99, case1MRow_100, case1MRow_101,
  case1MRow_102, case1MRow_103, case1MRow_104, case1MRow_105, case1MRow_106, case1MRow_107, case1MRow_108, case1MRow_109,
  case1MRow_110, case1MRow_111, case1MRow_112, case1MRow_113, case1MRow_114, case1MRow_115, case1MRow_116, case1MRow_117,
  case1MRow_118, case1MRow_119, case1MRow_120, case1MRow_121, case1MRow_122, case1MRow_123
]

private def case1MRows_2 : List (List ℕ) := [
  case1MRow_124, case1MRow_125, case1MRow_126, case1MRow_127, case1MRow_128, case1MRow_129, case1MRow_130, case1MRow_131,
  case1MRow_132, case1MRow_133, case1MRow_134, case1MRow_135, case1MRow_136, case1MRow_137, case1MRow_138, case1MRow_139,
  case1MRow_140, case1MRow_141, case1MRow_142, case1MRow_143, case1MRow_144, case1MRow_145, case1MRow_146, case1MRow_147,
  case1MRow_148, case1MRow_149, case1MRow_150, case1MRow_151, case1MRow_152, case1MRow_153, case1MRow_154, case1MRow_155,
  case1MRow_156, case1MRow_157, case1MRow_158, case1MRow_159, case1MRow_160, case1MRow_161, case1MRow_162, case1MRow_163,
  case1MRow_164, case1MRow_165, case1MRow_166, case1MRow_167, case1MRow_168, case1MRow_169, case1MRow_170, case1MRow_171,
  case1MRow_172, case1MRow_173, case1MRow_174, case1MRow_175, case1MRow_176, case1MRow_177, case1MRow_178, case1MRow_179,
  case1MRow_180, case1MRow_181, case1MRow_182, case1MRow_183, case1MRow_184, case1MRow_185
]

private def case1MRows_3 : List (List ℕ) := [
  case1MRow_186, case1MRow_187, case1MRow_188, case1MRow_189, case1MRow_190, case1MRow_191, case1MRow_192, case1MRow_193,
  case1MRow_194, case1MRow_195, case1MRow_196, case1MRow_197, case1MRow_198, case1MRow_199, case1MRow_200, case1MRow_201,
  case1MRow_202, case1MRow_203, case1MRow_204, case1MRow_205, case1MRow_206, case1MRow_207, case1MRow_208, case1MRow_209,
  case1MRow_210, case1MRow_211, case1MRow_212, case1MRow_213, case1MRow_214, case1MRow_215, case1MRow_216, case1MRow_217,
  case1MRow_218, case1MRow_219, case1MRow_220, case1MRow_221, case1MRow_222, case1MRow_223, case1MRow_224, case1MRow_225,
  case1MRow_226, case1MRow_227, case1MRow_228, case1MRow_229, case1MRow_230, case1MRow_231, case1MRow_232, case1MRow_233,
  case1MRow_234, case1MRow_235, case1MRow_236, case1MRow_237, case1MRow_238, case1MRow_239, case1MRow_240, case1MRow_241,
  case1MRow_242, case1MRow_243, case1MRow_244, case1MRow_245, case1MRow_246, case1MRow_247
]

private def case1MRows_4 : List (List ℕ) := [
  case1MRow_248, case1MRow_249, case1MRow_250, case1MRow_251, case1MRow_252, case1MRow_253, case1MRow_254, case1MRow_255,
  case1MRow_256, case1MRow_257, case1MRow_258, case1MRow_259, case1MRow_260, case1MRow_261, case1MRow_262, case1MRow_263,
  case1MRow_264, case1MRow_265, case1MRow_266, case1MRow_267, case1MRow_268, case1MRow_269, case1MRow_270, case1MRow_271,
  case1MRow_272, case1MRow_273, case1MRow_274, case1MRow_275, case1MRow_276, case1MRow_277, case1MRow_278, case1MRow_279,
  case1MRow_280, case1MRow_281, case1MRow_282, case1MRow_283, case1MRow_284, case1MRow_285, case1MRow_286, case1MRow_287,
  case1MRow_288, case1MRow_289, case1MRow_290, case1MRow_291, case1MRow_292, case1MRow_293, case1MRow_294, case1MRow_295,
  case1MRow_296, case1MRow_297, case1MRow_298, case1MRow_299, case1MRow_300, case1MRow_301, case1MRow_302, case1MRow_303,
  case1MRow_304, case1MRow_305, case1MRow_306, case1MRow_307, case1MRow_308, case1MRow_309
]

private def case1MRows_5 : List (List ℕ) := [
  case1MRow_310, case1MRow_311, case1MRow_312, case1MRow_313, case1MRow_314, case1MRow_315, case1MRow_316, case1MRow_317,
  case1MRow_318, case1MRow_319, case1MRow_320, case1MRow_321, case1MRow_322, case1MRow_323, case1MRow_324, case1MRow_325,
  case1MRow_326, case1MRow_327, case1MRow_328, case1MRow_329, case1MRow_330, case1MRow_331, case1MRow_332, case1MRow_333,
  case1MRow_334, case1MRow_335, case1MRow_336, case1MRow_337, case1MRow_338, case1MRow_339, case1MRow_340, case1MRow_341,
  case1MRow_342, case1MRow_343, case1MRow_344, case1MRow_345, case1MRow_346, case1MRow_347, case1MRow_348, case1MRow_349,
  case1MRow_350, case1MRow_351, case1MRow_352, case1MRow_353, case1MRow_354, case1MRow_355, case1MRow_356, case1MRow_357,
  case1MRow_358, case1MRow_359, case1MRow_360, case1MRow_361, case1MRow_362, case1MRow_363, case1MRow_364, case1MRow_365,
  case1MRow_366
]

private def case1MRows : List (List ℕ) :=
  case1MRows_0 ++ case1MRows_1 ++ case1MRows_2 ++ case1MRows_3 ++ case1MRows_4 ++ case1MRows_5

private theorem case1MRows_0_len : case1MRows_0.length = 62 := by simp only [case1MRows_0, List.length_cons, List.length_nil]
private theorem case1MRows_1_len : case1MRows_1.length = 62 := by simp only [case1MRows_1, List.length_cons, List.length_nil]
private theorem case1MRows_2_len : case1MRows_2.length = 62 := by simp only [case1MRows_2, List.length_cons, List.length_nil]
private theorem case1MRows_3_len : case1MRows_3.length = 62 := by simp only [case1MRows_3, List.length_cons, List.length_nil]
private theorem case1MRows_4_len : case1MRows_4.length = 62 := by simp only [case1MRows_4, List.length_cons, List.length_nil]
private theorem case1MRows_5_len : case1MRows_5.length = 57 := by simp only [case1MRows_5, List.length_cons, List.length_nil]
private theorem case1MRows_length : case1MRows.length = 367 := by
  simp only [case1MRows, List.length_append, case1MRows_0_len, case1MRows_1_len,
    case1MRows_2_len, case1MRows_3_len, case1MRows_4_len, case1MRows_5_len]

private theorem case1NBound_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 62) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  exact if h : i < 31 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case1NBound_0_ok)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case1NBound_1_ok)
          else
            (by rw [show i = 2 by omega]; exact case1NBound_2_ok)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case1NBound_3_ok)
          else
            (by rw [show i = 4 by omega]; exact case1NBound_4_ok)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case1NBound_5_ok)
          else
            (by rw [show i = 6 by omega]; exact case1NBound_6_ok)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case1NBound_7_ok)
          else
            (by rw [show i = 8 by omega]; exact case1NBound_8_ok)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case1NBound_9_ok)
          else
            (by rw [show i = 10 by omega]; exact case1NBound_10_ok)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case1NBound_11_ok)
          else
            (by rw [show i = 12 by omega]; exact case1NBound_12_ok)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case1NBound_13_ok)
          else
            (by rw [show i = 14 by omega]; exact case1NBound_14_ok)
  else
    if h : i < 23 then
      if h : i < 19 then
        if h : i < 17 then
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case1NBound_15_ok)
          else
            (by rw [show i = 16 by omega]; exact case1NBound_16_ok)
        else
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case1NBound_17_ok)
          else
            (by rw [show i = 18 by omega]; exact case1NBound_18_ok)
      else
        if h : i < 21 then
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case1NBound_19_ok)
          else
            (by rw [show i = 20 by omega]; exact case1NBound_20_ok)
        else
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case1NBound_21_ok)
          else
            (by rw [show i = 22 by omega]; exact case1NBound_22_ok)
    else
      if h : i < 27 then
        if h : i < 25 then
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case1NBound_23_ok)
          else
            (by rw [show i = 24 by omega]; exact case1NBound_24_ok)
        else
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case1NBound_25_ok)
          else
            (by rw [show i = 26 by omega]; exact case1NBound_26_ok)
      else
        if h : i < 29 then
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case1NBound_27_ok)
          else
            (by rw [show i = 28 by omega]; exact case1NBound_28_ok)
        else
          if h : i < 30 then
            (by rw [show i = 29 by omega]; exact case1NBound_29_ok)
          else
            (by rw [show i = 30 by omega]; exact case1NBound_30_ok)
else
  if h : i < 46 then
    if h : i < 38 then
      if h : i < 34 then
        if h : i < 32 then
          (by rw [show i = 31 by omega]; exact case1NBound_31_ok)
        else
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case1NBound_32_ok)
          else
            (by rw [show i = 33 by omega]; exact case1NBound_33_ok)
      else
        if h : i < 36 then
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case1NBound_34_ok)
          else
            (by rw [show i = 35 by omega]; exact case1NBound_35_ok)
        else
          if h : i < 37 then
            (by rw [show i = 36 by omega]; exact case1NBound_36_ok)
          else
            (by rw [show i = 37 by omega]; exact case1NBound_37_ok)
    else
      if h : i < 42 then
        if h : i < 40 then
          if h : i < 39 then
            (by rw [show i = 38 by omega]; exact case1NBound_38_ok)
          else
            (by rw [show i = 39 by omega]; exact case1NBound_39_ok)
        else
          if h : i < 41 then
            (by rw [show i = 40 by omega]; exact case1NBound_40_ok)
          else
            (by rw [show i = 41 by omega]; exact case1NBound_41_ok)
      else
        if h : i < 44 then
          if h : i < 43 then
            (by rw [show i = 42 by omega]; exact case1NBound_42_ok)
          else
            (by rw [show i = 43 by omega]; exact case1NBound_43_ok)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case1NBound_44_ok)
          else
            (by rw [show i = 45 by omega]; exact case1NBound_45_ok)
  else
    if h : i < 54 then
      if h : i < 50 then
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case1NBound_46_ok)
          else
            (by rw [show i = 47 by omega]; exact case1NBound_47_ok)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case1NBound_48_ok)
          else
            (by rw [show i = 49 by omega]; exact case1NBound_49_ok)
      else
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case1NBound_50_ok)
          else
            (by rw [show i = 51 by omega]; exact case1NBound_51_ok)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case1NBound_52_ok)
          else
            (by rw [show i = 53 by omega]; exact case1NBound_53_ok)
    else
      if h : i < 58 then
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case1NBound_54_ok)
          else
            (by rw [show i = 55 by omega]; exact case1NBound_55_ok)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case1NBound_56_ok)
          else
            (by rw [show i = 57 by omega]; exact case1NBound_57_ok)
      else
        if h : i < 60 then
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case1NBound_58_ok)
          else
            (by rw [show i = 59 by omega]; exact case1NBound_59_ok)
        else
          if h : i < 61 then
            (by rw [show i = 60 by omega]; exact case1NBound_60_ok)
          else
            (by rw [show i = 61 by omega]; exact case1NBound_61_ok)

private theorem case1NBound_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  exact if h : i < 93 then
  if h : i < 77 then
    if h : i < 69 then
      if h : i < 65 then
        if h : i < 63 then
          (by rw [show i = 62 by omega]; exact case1NBound_62_ok)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case1NBound_63_ok)
          else
            (by rw [show i = 64 by omega]; exact case1NBound_64_ok)
      else
        if h : i < 67 then
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case1NBound_65_ok)
          else
            (by rw [show i = 66 by omega]; exact case1NBound_66_ok)
        else
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case1NBound_67_ok)
          else
            (by rw [show i = 68 by omega]; exact case1NBound_68_ok)
    else
      if h : i < 73 then
        if h : i < 71 then
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case1NBound_69_ok)
          else
            (by rw [show i = 70 by omega]; exact case1NBound_70_ok)
        else
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case1NBound_71_ok)
          else
            (by rw [show i = 72 by omega]; exact case1NBound_72_ok)
      else
        if h : i < 75 then
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case1NBound_73_ok)
          else
            (by rw [show i = 74 by omega]; exact case1NBound_74_ok)
        else
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case1NBound_75_ok)
          else
            (by rw [show i = 76 by omega]; exact case1NBound_76_ok)
  else
    if h : i < 85 then
      if h : i < 81 then
        if h : i < 79 then
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case1NBound_77_ok)
          else
            (by rw [show i = 78 by omega]; exact case1NBound_78_ok)
        else
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case1NBound_79_ok)
          else
            (by rw [show i = 80 by omega]; exact case1NBound_80_ok)
      else
        if h : i < 83 then
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case1NBound_81_ok)
          else
            (by rw [show i = 82 by omega]; exact case1NBound_82_ok)
        else
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case1NBound_83_ok)
          else
            (by rw [show i = 84 by omega]; exact case1NBound_84_ok)
    else
      if h : i < 89 then
        if h : i < 87 then
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case1NBound_85_ok)
          else
            (by rw [show i = 86 by omega]; exact case1NBound_86_ok)
        else
          if h : i < 88 then
            (by rw [show i = 87 by omega]; exact case1NBound_87_ok)
          else
            (by rw [show i = 88 by omega]; exact case1NBound_88_ok)
      else
        if h : i < 91 then
          if h : i < 90 then
            (by rw [show i = 89 by omega]; exact case1NBound_89_ok)
          else
            (by rw [show i = 90 by omega]; exact case1NBound_90_ok)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case1NBound_91_ok)
          else
            (by rw [show i = 92 by omega]; exact case1NBound_92_ok)
else
  if h : i < 108 then
    if h : i < 100 then
      if h : i < 96 then
        if h : i < 94 then
          (by rw [show i = 93 by omega]; exact case1NBound_93_ok)
        else
          if h : i < 95 then
            (by rw [show i = 94 by omega]; exact case1NBound_94_ok)
          else
            (by rw [show i = 95 by omega]; exact case1NBound_95_ok)
      else
        if h : i < 98 then
          if h : i < 97 then
            (by rw [show i = 96 by omega]; exact case1NBound_96_ok)
          else
            (by rw [show i = 97 by omega]; exact case1NBound_97_ok)
        else
          if h : i < 99 then
            (by rw [show i = 98 by omega]; exact case1NBound_98_ok)
          else
            (by rw [show i = 99 by omega]; exact case1NBound_99_ok)
    else
      if h : i < 104 then
        if h : i < 102 then
          if h : i < 101 then
            (by rw [show i = 100 by omega]; exact case1NBound_100_ok)
          else
            (by rw [show i = 101 by omega]; exact case1NBound_101_ok)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case1NBound_102_ok)
          else
            (by rw [show i = 103 by omega]; exact case1NBound_103_ok)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case1NBound_104_ok)
          else
            (by rw [show i = 105 by omega]; exact case1NBound_105_ok)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case1NBound_106_ok)
          else
            (by rw [show i = 107 by omega]; exact case1NBound_107_ok)
  else
    if h : i < 116 then
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case1NBound_108_ok)
          else
            (by rw [show i = 109 by omega]; exact case1NBound_109_ok)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case1NBound_110_ok)
          else
            (by rw [show i = 111 by omega]; exact case1NBound_111_ok)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case1NBound_112_ok)
          else
            (by rw [show i = 113 by omega]; exact case1NBound_113_ok)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case1NBound_114_ok)
          else
            (by rw [show i = 115 by omega]; exact case1NBound_115_ok)
    else
      if h : i < 120 then
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case1NBound_116_ok)
          else
            (by rw [show i = 117 by omega]; exact case1NBound_117_ok)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case1NBound_118_ok)
          else
            (by rw [show i = 119 by omega]; exact case1NBound_119_ok)
      else
        if h : i < 122 then
          if h : i < 121 then
            (by rw [show i = 120 by omega]; exact case1NBound_120_ok)
          else
            (by rw [show i = 121 by omega]; exact case1NBound_121_ok)
        else
          if h : i < 123 then
            (by rw [show i = 122 by omega]; exact case1NBound_122_ok)
          else
            (by rw [show i = 123 by omega]; exact case1NBound_123_ok)

private theorem case1NBound_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  exact if h : i < 155 then
  if h : i < 139 then
    if h : i < 131 then
      if h : i < 127 then
        if h : i < 125 then
          (by rw [show i = 124 by omega]; exact case1NBound_124_ok)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case1NBound_125_ok)
          else
            (by rw [show i = 126 by omega]; exact case1NBound_126_ok)
      else
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case1NBound_127_ok)
          else
            (by rw [show i = 128 by omega]; exact case1NBound_128_ok)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case1NBound_129_ok)
          else
            (by rw [show i = 130 by omega]; exact case1NBound_130_ok)
    else
      if h : i < 135 then
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case1NBound_131_ok)
          else
            (by rw [show i = 132 by omega]; exact case1NBound_132_ok)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case1NBound_133_ok)
          else
            (by rw [show i = 134 by omega]; exact case1NBound_134_ok)
      else
        if h : i < 137 then
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case1NBound_135_ok)
          else
            (by rw [show i = 136 by omega]; exact case1NBound_136_ok)
        else
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case1NBound_137_ok)
          else
            (by rw [show i = 138 by omega]; exact case1NBound_138_ok)
  else
    if h : i < 147 then
      if h : i < 143 then
        if h : i < 141 then
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case1NBound_139_ok)
          else
            (by rw [show i = 140 by omega]; exact case1NBound_140_ok)
        else
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case1NBound_141_ok)
          else
            (by rw [show i = 142 by omega]; exact case1NBound_142_ok)
      else
        if h : i < 145 then
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case1NBound_143_ok)
          else
            (by rw [show i = 144 by omega]; exact case1NBound_144_ok)
        else
          if h : i < 146 then
            (by rw [show i = 145 by omega]; exact case1NBound_145_ok)
          else
            (by rw [show i = 146 by omega]; exact case1NBound_146_ok)
    else
      if h : i < 151 then
        if h : i < 149 then
          if h : i < 148 then
            (by rw [show i = 147 by omega]; exact case1NBound_147_ok)
          else
            (by rw [show i = 148 by omega]; exact case1NBound_148_ok)
        else
          if h : i < 150 then
            (by rw [show i = 149 by omega]; exact case1NBound_149_ok)
          else
            (by rw [show i = 150 by omega]; exact case1NBound_150_ok)
      else
        if h : i < 153 then
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case1NBound_151_ok)
          else
            (by rw [show i = 152 by omega]; exact case1NBound_152_ok)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case1NBound_153_ok)
          else
            (by rw [show i = 154 by omega]; exact case1NBound_154_ok)
else
  if h : i < 170 then
    if h : i < 162 then
      if h : i < 158 then
        if h : i < 156 then
          (by rw [show i = 155 by omega]; exact case1NBound_155_ok)
        else
          if h : i < 157 then
            (by rw [show i = 156 by omega]; exact case1NBound_156_ok)
          else
            (by rw [show i = 157 by omega]; exact case1NBound_157_ok)
      else
        if h : i < 160 then
          if h : i < 159 then
            (by rw [show i = 158 by omega]; exact case1NBound_158_ok)
          else
            (by rw [show i = 159 by omega]; exact case1NBound_159_ok)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case1NBound_160_ok)
          else
            (by rw [show i = 161 by omega]; exact case1NBound_161_ok)
    else
      if h : i < 166 then
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case1NBound_162_ok)
          else
            (by rw [show i = 163 by omega]; exact case1NBound_163_ok)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case1NBound_164_ok)
          else
            (by rw [show i = 165 by omega]; exact case1NBound_165_ok)
      else
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case1NBound_166_ok)
          else
            (by rw [show i = 167 by omega]; exact case1NBound_167_ok)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case1NBound_168_ok)
          else
            (by rw [show i = 169 by omega]; exact case1NBound_169_ok)
  else
    if h : i < 178 then
      if h : i < 174 then
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case1NBound_170_ok)
          else
            (by rw [show i = 171 by omega]; exact case1NBound_171_ok)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case1NBound_172_ok)
          else
            (by rw [show i = 173 by omega]; exact case1NBound_173_ok)
      else
        if h : i < 176 then
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case1NBound_174_ok)
          else
            (by rw [show i = 175 by omega]; exact case1NBound_175_ok)
        else
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case1NBound_176_ok)
          else
            (by rw [show i = 177 by omega]; exact case1NBound_177_ok)
    else
      if h : i < 182 then
        if h : i < 180 then
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case1NBound_178_ok)
          else
            (by rw [show i = 179 by omega]; exact case1NBound_179_ok)
        else
          if h : i < 181 then
            (by rw [show i = 180 by omega]; exact case1NBound_180_ok)
          else
            (by rw [show i = 181 by omega]; exact case1NBound_181_ok)
      else
        if h : i < 184 then
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case1NBound_182_ok)
          else
            (by rw [show i = 183 by omega]; exact case1NBound_183_ok)
        else
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case1NBound_184_ok)
          else
            (by rw [show i = 185 by omega]; exact case1NBound_185_ok)

private theorem case1NBound_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  exact if h : i < 217 then
  if h : i < 201 then
    if h : i < 193 then
      if h : i < 189 then
        if h : i < 187 then
          (by rw [show i = 186 by omega]; exact case1NBound_186_ok)
        else
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case1NBound_187_ok)
          else
            (by rw [show i = 188 by omega]; exact case1NBound_188_ok)
      else
        if h : i < 191 then
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case1NBound_189_ok)
          else
            (by rw [show i = 190 by omega]; exact case1NBound_190_ok)
        else
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case1NBound_191_ok)
          else
            (by rw [show i = 192 by omega]; exact case1NBound_192_ok)
    else
      if h : i < 197 then
        if h : i < 195 then
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case1NBound_193_ok)
          else
            (by rw [show i = 194 by omega]; exact case1NBound_194_ok)
        else
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case1NBound_195_ok)
          else
            (by rw [show i = 196 by omega]; exact case1NBound_196_ok)
      else
        if h : i < 199 then
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case1NBound_197_ok)
          else
            (by rw [show i = 198 by omega]; exact case1NBound_198_ok)
        else
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case1NBound_199_ok)
          else
            (by rw [show i = 200 by omega]; exact case1NBound_200_ok)
  else
    if h : i < 209 then
      if h : i < 205 then
        if h : i < 203 then
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case1NBound_201_ok)
          else
            (by rw [show i = 202 by omega]; exact case1NBound_202_ok)
        else
          if h : i < 204 then
            (by rw [show i = 203 by omega]; exact case1NBound_203_ok)
          else
            (by rw [show i = 204 by omega]; exact case1NBound_204_ok)
      else
        if h : i < 207 then
          if h : i < 206 then
            (by rw [show i = 205 by omega]; exact case1NBound_205_ok)
          else
            (by rw [show i = 206 by omega]; exact case1NBound_206_ok)
        else
          if h : i < 208 then
            (by rw [show i = 207 by omega]; exact case1NBound_207_ok)
          else
            (by rw [show i = 208 by omega]; exact case1NBound_208_ok)
    else
      if h : i < 213 then
        if h : i < 211 then
          if h : i < 210 then
            (by rw [show i = 209 by omega]; exact case1NBound_209_ok)
          else
            (by rw [show i = 210 by omega]; exact case1NBound_210_ok)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case1NBound_211_ok)
          else
            (by rw [show i = 212 by omega]; exact case1NBound_212_ok)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case1NBound_213_ok)
          else
            (by rw [show i = 214 by omega]; exact case1NBound_214_ok)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case1NBound_215_ok)
          else
            (by rw [show i = 216 by omega]; exact case1NBound_216_ok)
else
  if h : i < 232 then
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case1NBound_217_ok)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case1NBound_218_ok)
          else
            (by rw [show i = 219 by omega]; exact case1NBound_219_ok)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case1NBound_220_ok)
          else
            (by rw [show i = 221 by omega]; exact case1NBound_221_ok)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case1NBound_222_ok)
          else
            (by rw [show i = 223 by omega]; exact case1NBound_223_ok)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case1NBound_224_ok)
          else
            (by rw [show i = 225 by omega]; exact case1NBound_225_ok)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case1NBound_226_ok)
          else
            (by rw [show i = 227 by omega]; exact case1NBound_227_ok)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case1NBound_228_ok)
          else
            (by rw [show i = 229 by omega]; exact case1NBound_229_ok)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case1NBound_230_ok)
          else
            (by rw [show i = 231 by omega]; exact case1NBound_231_ok)
  else
    if h : i < 240 then
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case1NBound_232_ok)
          else
            (by rw [show i = 233 by omega]; exact case1NBound_233_ok)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case1NBound_234_ok)
          else
            (by rw [show i = 235 by omega]; exact case1NBound_235_ok)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case1NBound_236_ok)
          else
            (by rw [show i = 237 by omega]; exact case1NBound_237_ok)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case1NBound_238_ok)
          else
            (by rw [show i = 239 by omega]; exact case1NBound_239_ok)
    else
      if h : i < 244 then
        if h : i < 242 then
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case1NBound_240_ok)
          else
            (by rw [show i = 241 by omega]; exact case1NBound_241_ok)
        else
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case1NBound_242_ok)
          else
            (by rw [show i = 243 by omega]; exact case1NBound_243_ok)
      else
        if h : i < 246 then
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case1NBound_244_ok)
          else
            (by rw [show i = 245 by omega]; exact case1NBound_245_ok)
        else
          if h : i < 247 then
            (by rw [show i = 246 by omega]; exact case1NBound_246_ok)
          else
            (by rw [show i = 247 by omega]; exact case1NBound_247_ok)

private theorem case1NBound_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  exact if h : i < 279 then
  if h : i < 263 then
    if h : i < 255 then
      if h : i < 251 then
        if h : i < 249 then
          (by rw [show i = 248 by omega]; exact case1NBound_248_ok)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case1NBound_249_ok)
          else
            (by rw [show i = 250 by omega]; exact case1NBound_250_ok)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case1NBound_251_ok)
          else
            (by rw [show i = 252 by omega]; exact case1NBound_252_ok)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case1NBound_253_ok)
          else
            (by rw [show i = 254 by omega]; exact case1NBound_254_ok)
    else
      if h : i < 259 then
        if h : i < 257 then
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case1NBound_255_ok)
          else
            (by rw [show i = 256 by omega]; exact case1NBound_256_ok)
        else
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case1NBound_257_ok)
          else
            (by rw [show i = 258 by omega]; exact case1NBound_258_ok)
      else
        if h : i < 261 then
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case1NBound_259_ok)
          else
            (by rw [show i = 260 by omega]; exact case1NBound_260_ok)
        else
          if h : i < 262 then
            (by rw [show i = 261 by omega]; exact case1NBound_261_ok)
          else
            (by rw [show i = 262 by omega]; exact case1NBound_262_ok)
  else
    if h : i < 271 then
      if h : i < 267 then
        if h : i < 265 then
          if h : i < 264 then
            (by rw [show i = 263 by omega]; exact case1NBound_263_ok)
          else
            (by rw [show i = 264 by omega]; exact case1NBound_264_ok)
        else
          if h : i < 266 then
            (by rw [show i = 265 by omega]; exact case1NBound_265_ok)
          else
            (by rw [show i = 266 by omega]; exact case1NBound_266_ok)
      else
        if h : i < 269 then
          if h : i < 268 then
            (by rw [show i = 267 by omega]; exact case1NBound_267_ok)
          else
            (by rw [show i = 268 by omega]; exact case1NBound_268_ok)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case1NBound_269_ok)
          else
            (by rw [show i = 270 by omega]; exact case1NBound_270_ok)
    else
      if h : i < 275 then
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case1NBound_271_ok)
          else
            (by rw [show i = 272 by omega]; exact case1NBound_272_ok)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case1NBound_273_ok)
          else
            (by rw [show i = 274 by omega]; exact case1NBound_274_ok)
      else
        if h : i < 277 then
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case1NBound_275_ok)
          else
            (by rw [show i = 276 by omega]; exact case1NBound_276_ok)
        else
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case1NBound_277_ok)
          else
            (by rw [show i = 278 by omega]; exact case1NBound_278_ok)
else
  if h : i < 294 then
    if h : i < 286 then
      if h : i < 282 then
        if h : i < 280 then
          (by rw [show i = 279 by omega]; exact case1NBound_279_ok)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case1NBound_280_ok)
          else
            (by rw [show i = 281 by omega]; exact case1NBound_281_ok)
      else
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case1NBound_282_ok)
          else
            (by rw [show i = 283 by omega]; exact case1NBound_283_ok)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case1NBound_284_ok)
          else
            (by rw [show i = 285 by omega]; exact case1NBound_285_ok)
    else
      if h : i < 290 then
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case1NBound_286_ok)
          else
            (by rw [show i = 287 by omega]; exact case1NBound_287_ok)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case1NBound_288_ok)
          else
            (by rw [show i = 289 by omega]; exact case1NBound_289_ok)
      else
        if h : i < 292 then
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case1NBound_290_ok)
          else
            (by rw [show i = 291 by omega]; exact case1NBound_291_ok)
        else
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case1NBound_292_ok)
          else
            (by rw [show i = 293 by omega]; exact case1NBound_293_ok)
  else
    if h : i < 302 then
      if h : i < 298 then
        if h : i < 296 then
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case1NBound_294_ok)
          else
            (by rw [show i = 295 by omega]; exact case1NBound_295_ok)
        else
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case1NBound_296_ok)
          else
            (by rw [show i = 297 by omega]; exact case1NBound_297_ok)
      else
        if h : i < 300 then
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case1NBound_298_ok)
          else
            (by rw [show i = 299 by omega]; exact case1NBound_299_ok)
        else
          if h : i < 301 then
            (by rw [show i = 300 by omega]; exact case1NBound_300_ok)
          else
            (by rw [show i = 301 by omega]; exact case1NBound_301_ok)
    else
      if h : i < 306 then
        if h : i < 304 then
          if h : i < 303 then
            (by rw [show i = 302 by omega]; exact case1NBound_302_ok)
          else
            (by rw [show i = 303 by omega]; exact case1NBound_303_ok)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case1NBound_304_ok)
          else
            (by rw [show i = 305 by omega]; exact case1NBound_305_ok)
      else
        if h : i < 308 then
          if h : i < 307 then
            (by rw [show i = 306 by omega]; exact case1NBound_306_ok)
          else
            (by rw [show i = 307 by omega]; exact case1NBound_307_ok)
        else
          if h : i < 309 then
            (by rw [show i = 308 by omega]; exact case1NBound_308_ok)
          else
            (by rw [show i = 309 by omega]; exact case1NBound_309_ok)

private theorem case1NBound_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 367) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  exact if h : i < 338 then
  if h : i < 324 then
    if h : i < 317 then
      if h : i < 313 then
        if h : i < 311 then
          (by rw [show i = 310 by omega]; exact case1NBound_310_ok)
        else
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case1NBound_311_ok)
          else
            (by rw [show i = 312 by omega]; exact case1NBound_312_ok)
      else
        if h : i < 315 then
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case1NBound_313_ok)
          else
            (by rw [show i = 314 by omega]; exact case1NBound_314_ok)
        else
          if h : i < 316 then
            (by rw [show i = 315 by omega]; exact case1NBound_315_ok)
          else
            (by rw [show i = 316 by omega]; exact case1NBound_316_ok)
    else
      if h : i < 320 then
        if h : i < 318 then
          (by rw [show i = 317 by omega]; exact case1NBound_317_ok)
        else
          if h : i < 319 then
            (by rw [show i = 318 by omega]; exact case1NBound_318_ok)
          else
            (by rw [show i = 319 by omega]; exact case1NBound_319_ok)
      else
        if h : i < 322 then
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case1NBound_320_ok)
          else
            (by rw [show i = 321 by omega]; exact case1NBound_321_ok)
        else
          if h : i < 323 then
            (by rw [show i = 322 by omega]; exact case1NBound_322_ok)
          else
            (by rw [show i = 323 by omega]; exact case1NBound_323_ok)
  else
    if h : i < 331 then
      if h : i < 327 then
        if h : i < 325 then
          (by rw [show i = 324 by omega]; exact case1NBound_324_ok)
        else
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case1NBound_325_ok)
          else
            (by rw [show i = 326 by omega]; exact case1NBound_326_ok)
      else
        if h : i < 329 then
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case1NBound_327_ok)
          else
            (by rw [show i = 328 by omega]; exact case1NBound_328_ok)
        else
          if h : i < 330 then
            (by rw [show i = 329 by omega]; exact case1NBound_329_ok)
          else
            (by rw [show i = 330 by omega]; exact case1NBound_330_ok)
    else
      if h : i < 334 then
        if h : i < 332 then
          (by rw [show i = 331 by omega]; exact case1NBound_331_ok)
        else
          if h : i < 333 then
            (by rw [show i = 332 by omega]; exact case1NBound_332_ok)
          else
            (by rw [show i = 333 by omega]; exact case1NBound_333_ok)
      else
        if h : i < 336 then
          if h : i < 335 then
            (by rw [show i = 334 by omega]; exact case1NBound_334_ok)
          else
            (by rw [show i = 335 by omega]; exact case1NBound_335_ok)
        else
          if h : i < 337 then
            (by rw [show i = 336 by omega]; exact case1NBound_336_ok)
          else
            (by rw [show i = 337 by omega]; exact case1NBound_337_ok)
else
  if h : i < 352 then
    if h : i < 345 then
      if h : i < 341 then
        if h : i < 339 then
          (by rw [show i = 338 by omega]; exact case1NBound_338_ok)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case1NBound_339_ok)
          else
            (by rw [show i = 340 by omega]; exact case1NBound_340_ok)
      else
        if h : i < 343 then
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case1NBound_341_ok)
          else
            (by rw [show i = 342 by omega]; exact case1NBound_342_ok)
        else
          if h : i < 344 then
            (by rw [show i = 343 by omega]; exact case1NBound_343_ok)
          else
            (by rw [show i = 344 by omega]; exact case1NBound_344_ok)
    else
      if h : i < 348 then
        if h : i < 346 then
          (by rw [show i = 345 by omega]; exact case1NBound_345_ok)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case1NBound_346_ok)
          else
            (by rw [show i = 347 by omega]; exact case1NBound_347_ok)
      else
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case1NBound_348_ok)
          else
            (by rw [show i = 349 by omega]; exact case1NBound_349_ok)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case1NBound_350_ok)
          else
            (by rw [show i = 351 by omega]; exact case1NBound_351_ok)
  else
    if h : i < 359 then
      if h : i < 355 then
        if h : i < 353 then
          (by rw [show i = 352 by omega]; exact case1NBound_352_ok)
        else
          if h : i < 354 then
            (by rw [show i = 353 by omega]; exact case1NBound_353_ok)
          else
            (by rw [show i = 354 by omega]; exact case1NBound_354_ok)
      else
        if h : i < 357 then
          if h : i < 356 then
            (by rw [show i = 355 by omega]; exact case1NBound_355_ok)
          else
            (by rw [show i = 356 by omega]; exact case1NBound_356_ok)
        else
          if h : i < 358 then
            (by rw [show i = 357 by omega]; exact case1NBound_357_ok)
          else
            (by rw [show i = 358 by omega]; exact case1NBound_358_ok)
    else
      if h : i < 363 then
        if h : i < 361 then
          if h : i < 360 then
            (by rw [show i = 359 by omega]; exact case1NBound_359_ok)
          else
            (by rw [show i = 360 by omega]; exact case1NBound_360_ok)
        else
          if h : i < 362 then
            (by rw [show i = 361 by omega]; exact case1NBound_361_ok)
          else
            (by rw [show i = 362 by omega]; exact case1NBound_362_ok)
      else
        if h : i < 365 then
          if h : i < 364 then
            (by rw [show i = 363 by omega]; exact case1NBound_363_ok)
          else
            (by rw [show i = 364 by omega]; exact case1NBound_364_ok)
        else
          if h : i < 366 then
            (by rw [show i = 365 by omega]; exact case1NBound_365_ok)
          else
            (by rw [show i = 366 by omega]; exact case1NBound_366_ok)

private theorem case1NPacked_all_ok : ∀ x ∈ case1NPacked, checkLimbBound 1009 367 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 367 := by simpa [case1NPacked_length] using hi
  have hx_eq : x = case1NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]
  by_cases h0 : i < 62; · exact case1NBound_c0 i (by omega) h0
  by_cases h1 : i < 124; · exact case1NBound_c1 i (by omega) h1
  by_cases h2 : i < 186; · exact case1NBound_c2 i (by omega) h2
  by_cases h3 : i < 248; · exact case1NBound_c3 i (by omega) h3
  by_cases h4 : i < 310; · exact case1NBound_c4 i (by omega) h4
  exact case1NBound_c5 i (by omega) hi'

private theorem case1N_bound : ∀ r ∈ case1N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBound_sound 1009 (by omega) (by omega) 367 x (case1NPacked_all_ok x hx)).1 j

private theorem case1NPacked_eq_map : case1NPacked = case1N.map (packLimbs 30) := by
  unfold case1N
  rw [List.map_map]
  have hcongr : case1NPacked.map (packLimbs 30 ∘ fun x => (List.range 367).map (getLimb 30 x)) =
      case1NPacked.map id :=
    List.map_congr_left fun x hx =>
      packLimbs_getLimb_eq 30 367 x
        (checkLimbBound_sound 1009 (by omega) (by omega) 367 x (case1NPacked_all_ok x hx)).2
  rw [List.map_id] at hcongr
  exact hcongr.symm

private theorem case1MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 62) :
    case1MRows_0.getD (i - 0) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 31 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case1MRow_0_bind)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case1MRow_1_bind)
          else
            (by rw [show i = 2 by omega]; exact case1MRow_2_bind)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case1MRow_3_bind)
          else
            (by rw [show i = 4 by omega]; exact case1MRow_4_bind)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case1MRow_5_bind)
          else
            (by rw [show i = 6 by omega]; exact case1MRow_6_bind)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case1MRow_7_bind)
          else
            (by rw [show i = 8 by omega]; exact case1MRow_8_bind)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case1MRow_9_bind)
          else
            (by rw [show i = 10 by omega]; exact case1MRow_10_bind)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case1MRow_11_bind)
          else
            (by rw [show i = 12 by omega]; exact case1MRow_12_bind)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case1MRow_13_bind)
          else
            (by rw [show i = 14 by omega]; exact case1MRow_14_bind)
  else
    if h : i < 23 then
      if h : i < 19 then
        if h : i < 17 then
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case1MRow_15_bind)
          else
            (by rw [show i = 16 by omega]; exact case1MRow_16_bind)
        else
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case1MRow_17_bind)
          else
            (by rw [show i = 18 by omega]; exact case1MRow_18_bind)
      else
        if h : i < 21 then
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case1MRow_19_bind)
          else
            (by rw [show i = 20 by omega]; exact case1MRow_20_bind)
        else
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case1MRow_21_bind)
          else
            (by rw [show i = 22 by omega]; exact case1MRow_22_bind)
    else
      if h : i < 27 then
        if h : i < 25 then
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case1MRow_23_bind)
          else
            (by rw [show i = 24 by omega]; exact case1MRow_24_bind)
        else
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case1MRow_25_bind)
          else
            (by rw [show i = 26 by omega]; exact case1MRow_26_bind)
      else
        if h : i < 29 then
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case1MRow_27_bind)
          else
            (by rw [show i = 28 by omega]; exact case1MRow_28_bind)
        else
          if h : i < 30 then
            (by rw [show i = 29 by omega]; exact case1MRow_29_bind)
          else
            (by rw [show i = 30 by omega]; exact case1MRow_30_bind)
else
  if h : i < 46 then
    if h : i < 38 then
      if h : i < 34 then
        if h : i < 32 then
          (by rw [show i = 31 by omega]; exact case1MRow_31_bind)
        else
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case1MRow_32_bind)
          else
            (by rw [show i = 33 by omega]; exact case1MRow_33_bind)
      else
        if h : i < 36 then
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case1MRow_34_bind)
          else
            (by rw [show i = 35 by omega]; exact case1MRow_35_bind)
        else
          if h : i < 37 then
            (by rw [show i = 36 by omega]; exact case1MRow_36_bind)
          else
            (by rw [show i = 37 by omega]; exact case1MRow_37_bind)
    else
      if h : i < 42 then
        if h : i < 40 then
          if h : i < 39 then
            (by rw [show i = 38 by omega]; exact case1MRow_38_bind)
          else
            (by rw [show i = 39 by omega]; exact case1MRow_39_bind)
        else
          if h : i < 41 then
            (by rw [show i = 40 by omega]; exact case1MRow_40_bind)
          else
            (by rw [show i = 41 by omega]; exact case1MRow_41_bind)
      else
        if h : i < 44 then
          if h : i < 43 then
            (by rw [show i = 42 by omega]; exact case1MRow_42_bind)
          else
            (by rw [show i = 43 by omega]; exact case1MRow_43_bind)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case1MRow_44_bind)
          else
            (by rw [show i = 45 by omega]; exact case1MRow_45_bind)
  else
    if h : i < 54 then
      if h : i < 50 then
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case1MRow_46_bind)
          else
            (by rw [show i = 47 by omega]; exact case1MRow_47_bind)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case1MRow_48_bind)
          else
            (by rw [show i = 49 by omega]; exact case1MRow_49_bind)
      else
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case1MRow_50_bind)
          else
            (by rw [show i = 51 by omega]; exact case1MRow_51_bind)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case1MRow_52_bind)
          else
            (by rw [show i = 53 by omega]; exact case1MRow_53_bind)
    else
      if h : i < 58 then
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case1MRow_54_bind)
          else
            (by rw [show i = 55 by omega]; exact case1MRow_55_bind)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case1MRow_56_bind)
          else
            (by rw [show i = 57 by omega]; exact case1MRow_57_bind)
      else
        if h : i < 60 then
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case1MRow_58_bind)
          else
            (by rw [show i = 59 by omega]; exact case1MRow_59_bind)
        else
          if h : i < 61 then
            (by rw [show i = 60 by omega]; exact case1MRow_60_bind)
          else
            (by rw [show i = 61 by omega]; exact case1MRow_61_bind)

private theorem case1MRow_bind_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    case1MRows_1.getD (i - 62) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 93 then
  if h : i < 77 then
    if h : i < 69 then
      if h : i < 65 then
        if h : i < 63 then
          (by rw [show i = 62 by omega]; exact case1MRow_62_bind)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case1MRow_63_bind)
          else
            (by rw [show i = 64 by omega]; exact case1MRow_64_bind)
      else
        if h : i < 67 then
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case1MRow_65_bind)
          else
            (by rw [show i = 66 by omega]; exact case1MRow_66_bind)
        else
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case1MRow_67_bind)
          else
            (by rw [show i = 68 by omega]; exact case1MRow_68_bind)
    else
      if h : i < 73 then
        if h : i < 71 then
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case1MRow_69_bind)
          else
            (by rw [show i = 70 by omega]; exact case1MRow_70_bind)
        else
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case1MRow_71_bind)
          else
            (by rw [show i = 72 by omega]; exact case1MRow_72_bind)
      else
        if h : i < 75 then
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case1MRow_73_bind)
          else
            (by rw [show i = 74 by omega]; exact case1MRow_74_bind)
        else
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case1MRow_75_bind)
          else
            (by rw [show i = 76 by omega]; exact case1MRow_76_bind)
  else
    if h : i < 85 then
      if h : i < 81 then
        if h : i < 79 then
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case1MRow_77_bind)
          else
            (by rw [show i = 78 by omega]; exact case1MRow_78_bind)
        else
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case1MRow_79_bind)
          else
            (by rw [show i = 80 by omega]; exact case1MRow_80_bind)
      else
        if h : i < 83 then
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case1MRow_81_bind)
          else
            (by rw [show i = 82 by omega]; exact case1MRow_82_bind)
        else
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case1MRow_83_bind)
          else
            (by rw [show i = 84 by omega]; exact case1MRow_84_bind)
    else
      if h : i < 89 then
        if h : i < 87 then
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case1MRow_85_bind)
          else
            (by rw [show i = 86 by omega]; exact case1MRow_86_bind)
        else
          if h : i < 88 then
            (by rw [show i = 87 by omega]; exact case1MRow_87_bind)
          else
            (by rw [show i = 88 by omega]; exact case1MRow_88_bind)
      else
        if h : i < 91 then
          if h : i < 90 then
            (by rw [show i = 89 by omega]; exact case1MRow_89_bind)
          else
            (by rw [show i = 90 by omega]; exact case1MRow_90_bind)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case1MRow_91_bind)
          else
            (by rw [show i = 92 by omega]; exact case1MRow_92_bind)
else
  if h : i < 108 then
    if h : i < 100 then
      if h : i < 96 then
        if h : i < 94 then
          (by rw [show i = 93 by omega]; exact case1MRow_93_bind)
        else
          if h : i < 95 then
            (by rw [show i = 94 by omega]; exact case1MRow_94_bind)
          else
            (by rw [show i = 95 by omega]; exact case1MRow_95_bind)
      else
        if h : i < 98 then
          if h : i < 97 then
            (by rw [show i = 96 by omega]; exact case1MRow_96_bind)
          else
            (by rw [show i = 97 by omega]; exact case1MRow_97_bind)
        else
          if h : i < 99 then
            (by rw [show i = 98 by omega]; exact case1MRow_98_bind)
          else
            (by rw [show i = 99 by omega]; exact case1MRow_99_bind)
    else
      if h : i < 104 then
        if h : i < 102 then
          if h : i < 101 then
            (by rw [show i = 100 by omega]; exact case1MRow_100_bind)
          else
            (by rw [show i = 101 by omega]; exact case1MRow_101_bind)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case1MRow_102_bind)
          else
            (by rw [show i = 103 by omega]; exact case1MRow_103_bind)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case1MRow_104_bind)
          else
            (by rw [show i = 105 by omega]; exact case1MRow_105_bind)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case1MRow_106_bind)
          else
            (by rw [show i = 107 by omega]; exact case1MRow_107_bind)
  else
    if h : i < 116 then
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case1MRow_108_bind)
          else
            (by rw [show i = 109 by omega]; exact case1MRow_109_bind)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case1MRow_110_bind)
          else
            (by rw [show i = 111 by omega]; exact case1MRow_111_bind)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case1MRow_112_bind)
          else
            (by rw [show i = 113 by omega]; exact case1MRow_113_bind)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case1MRow_114_bind)
          else
            (by rw [show i = 115 by omega]; exact case1MRow_115_bind)
    else
      if h : i < 120 then
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case1MRow_116_bind)
          else
            (by rw [show i = 117 by omega]; exact case1MRow_117_bind)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case1MRow_118_bind)
          else
            (by rw [show i = 119 by omega]; exact case1MRow_119_bind)
      else
        if h : i < 122 then
          if h : i < 121 then
            (by rw [show i = 120 by omega]; exact case1MRow_120_bind)
          else
            (by rw [show i = 121 by omega]; exact case1MRow_121_bind)
        else
          if h : i < 123 then
            (by rw [show i = 122 by omega]; exact case1MRow_122_bind)
          else
            (by rw [show i = 123 by omega]; exact case1MRow_123_bind)

private theorem case1MRow_bind_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    case1MRows_2.getD (i - 124) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 155 then
  if h : i < 139 then
    if h : i < 131 then
      if h : i < 127 then
        if h : i < 125 then
          (by rw [show i = 124 by omega]; exact case1MRow_124_bind)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case1MRow_125_bind)
          else
            (by rw [show i = 126 by omega]; exact case1MRow_126_bind)
      else
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case1MRow_127_bind)
          else
            (by rw [show i = 128 by omega]; exact case1MRow_128_bind)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case1MRow_129_bind)
          else
            (by rw [show i = 130 by omega]; exact case1MRow_130_bind)
    else
      if h : i < 135 then
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case1MRow_131_bind)
          else
            (by rw [show i = 132 by omega]; exact case1MRow_132_bind)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case1MRow_133_bind)
          else
            (by rw [show i = 134 by omega]; exact case1MRow_134_bind)
      else
        if h : i < 137 then
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case1MRow_135_bind)
          else
            (by rw [show i = 136 by omega]; exact case1MRow_136_bind)
        else
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case1MRow_137_bind)
          else
            (by rw [show i = 138 by omega]; exact case1MRow_138_bind)
  else
    if h : i < 147 then
      if h : i < 143 then
        if h : i < 141 then
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case1MRow_139_bind)
          else
            (by rw [show i = 140 by omega]; exact case1MRow_140_bind)
        else
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case1MRow_141_bind)
          else
            (by rw [show i = 142 by omega]; exact case1MRow_142_bind)
      else
        if h : i < 145 then
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case1MRow_143_bind)
          else
            (by rw [show i = 144 by omega]; exact case1MRow_144_bind)
        else
          if h : i < 146 then
            (by rw [show i = 145 by omega]; exact case1MRow_145_bind)
          else
            (by rw [show i = 146 by omega]; exact case1MRow_146_bind)
    else
      if h : i < 151 then
        if h : i < 149 then
          if h : i < 148 then
            (by rw [show i = 147 by omega]; exact case1MRow_147_bind)
          else
            (by rw [show i = 148 by omega]; exact case1MRow_148_bind)
        else
          if h : i < 150 then
            (by rw [show i = 149 by omega]; exact case1MRow_149_bind)
          else
            (by rw [show i = 150 by omega]; exact case1MRow_150_bind)
      else
        if h : i < 153 then
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case1MRow_151_bind)
          else
            (by rw [show i = 152 by omega]; exact case1MRow_152_bind)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case1MRow_153_bind)
          else
            (by rw [show i = 154 by omega]; exact case1MRow_154_bind)
else
  if h : i < 170 then
    if h : i < 162 then
      if h : i < 158 then
        if h : i < 156 then
          (by rw [show i = 155 by omega]; exact case1MRow_155_bind)
        else
          if h : i < 157 then
            (by rw [show i = 156 by omega]; exact case1MRow_156_bind)
          else
            (by rw [show i = 157 by omega]; exact case1MRow_157_bind)
      else
        if h : i < 160 then
          if h : i < 159 then
            (by rw [show i = 158 by omega]; exact case1MRow_158_bind)
          else
            (by rw [show i = 159 by omega]; exact case1MRow_159_bind)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case1MRow_160_bind)
          else
            (by rw [show i = 161 by omega]; exact case1MRow_161_bind)
    else
      if h : i < 166 then
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case1MRow_162_bind)
          else
            (by rw [show i = 163 by omega]; exact case1MRow_163_bind)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case1MRow_164_bind)
          else
            (by rw [show i = 165 by omega]; exact case1MRow_165_bind)
      else
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case1MRow_166_bind)
          else
            (by rw [show i = 167 by omega]; exact case1MRow_167_bind)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case1MRow_168_bind)
          else
            (by rw [show i = 169 by omega]; exact case1MRow_169_bind)
  else
    if h : i < 178 then
      if h : i < 174 then
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case1MRow_170_bind)
          else
            (by rw [show i = 171 by omega]; exact case1MRow_171_bind)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case1MRow_172_bind)
          else
            (by rw [show i = 173 by omega]; exact case1MRow_173_bind)
      else
        if h : i < 176 then
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case1MRow_174_bind)
          else
            (by rw [show i = 175 by omega]; exact case1MRow_175_bind)
        else
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case1MRow_176_bind)
          else
            (by rw [show i = 177 by omega]; exact case1MRow_177_bind)
    else
      if h : i < 182 then
        if h : i < 180 then
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case1MRow_178_bind)
          else
            (by rw [show i = 179 by omega]; exact case1MRow_179_bind)
        else
          if h : i < 181 then
            (by rw [show i = 180 by omega]; exact case1MRow_180_bind)
          else
            (by rw [show i = 181 by omega]; exact case1MRow_181_bind)
      else
        if h : i < 184 then
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case1MRow_182_bind)
          else
            (by rw [show i = 183 by omega]; exact case1MRow_183_bind)
        else
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case1MRow_184_bind)
          else
            (by rw [show i = 185 by omega]; exact case1MRow_185_bind)

private theorem case1MRow_bind_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    case1MRows_3.getD (i - 186) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 217 then
  if h : i < 201 then
    if h : i < 193 then
      if h : i < 189 then
        if h : i < 187 then
          (by rw [show i = 186 by omega]; exact case1MRow_186_bind)
        else
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case1MRow_187_bind)
          else
            (by rw [show i = 188 by omega]; exact case1MRow_188_bind)
      else
        if h : i < 191 then
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case1MRow_189_bind)
          else
            (by rw [show i = 190 by omega]; exact case1MRow_190_bind)
        else
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case1MRow_191_bind)
          else
            (by rw [show i = 192 by omega]; exact case1MRow_192_bind)
    else
      if h : i < 197 then
        if h : i < 195 then
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case1MRow_193_bind)
          else
            (by rw [show i = 194 by omega]; exact case1MRow_194_bind)
        else
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case1MRow_195_bind)
          else
            (by rw [show i = 196 by omega]; exact case1MRow_196_bind)
      else
        if h : i < 199 then
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case1MRow_197_bind)
          else
            (by rw [show i = 198 by omega]; exact case1MRow_198_bind)
        else
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case1MRow_199_bind)
          else
            (by rw [show i = 200 by omega]; exact case1MRow_200_bind)
  else
    if h : i < 209 then
      if h : i < 205 then
        if h : i < 203 then
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case1MRow_201_bind)
          else
            (by rw [show i = 202 by omega]; exact case1MRow_202_bind)
        else
          if h : i < 204 then
            (by rw [show i = 203 by omega]; exact case1MRow_203_bind)
          else
            (by rw [show i = 204 by omega]; exact case1MRow_204_bind)
      else
        if h : i < 207 then
          if h : i < 206 then
            (by rw [show i = 205 by omega]; exact case1MRow_205_bind)
          else
            (by rw [show i = 206 by omega]; exact case1MRow_206_bind)
        else
          if h : i < 208 then
            (by rw [show i = 207 by omega]; exact case1MRow_207_bind)
          else
            (by rw [show i = 208 by omega]; exact case1MRow_208_bind)
    else
      if h : i < 213 then
        if h : i < 211 then
          if h : i < 210 then
            (by rw [show i = 209 by omega]; exact case1MRow_209_bind)
          else
            (by rw [show i = 210 by omega]; exact case1MRow_210_bind)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case1MRow_211_bind)
          else
            (by rw [show i = 212 by omega]; exact case1MRow_212_bind)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case1MRow_213_bind)
          else
            (by rw [show i = 214 by omega]; exact case1MRow_214_bind)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case1MRow_215_bind)
          else
            (by rw [show i = 216 by omega]; exact case1MRow_216_bind)
else
  if h : i < 232 then
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case1MRow_217_bind)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case1MRow_218_bind)
          else
            (by rw [show i = 219 by omega]; exact case1MRow_219_bind)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case1MRow_220_bind)
          else
            (by rw [show i = 221 by omega]; exact case1MRow_221_bind)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case1MRow_222_bind)
          else
            (by rw [show i = 223 by omega]; exact case1MRow_223_bind)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case1MRow_224_bind)
          else
            (by rw [show i = 225 by omega]; exact case1MRow_225_bind)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case1MRow_226_bind)
          else
            (by rw [show i = 227 by omega]; exact case1MRow_227_bind)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case1MRow_228_bind)
          else
            (by rw [show i = 229 by omega]; exact case1MRow_229_bind)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case1MRow_230_bind)
          else
            (by rw [show i = 231 by omega]; exact case1MRow_231_bind)
  else
    if h : i < 240 then
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case1MRow_232_bind)
          else
            (by rw [show i = 233 by omega]; exact case1MRow_233_bind)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case1MRow_234_bind)
          else
            (by rw [show i = 235 by omega]; exact case1MRow_235_bind)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case1MRow_236_bind)
          else
            (by rw [show i = 237 by omega]; exact case1MRow_237_bind)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case1MRow_238_bind)
          else
            (by rw [show i = 239 by omega]; exact case1MRow_239_bind)
    else
      if h : i < 244 then
        if h : i < 242 then
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case1MRow_240_bind)
          else
            (by rw [show i = 241 by omega]; exact case1MRow_241_bind)
        else
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case1MRow_242_bind)
          else
            (by rw [show i = 243 by omega]; exact case1MRow_243_bind)
      else
        if h : i < 246 then
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case1MRow_244_bind)
          else
            (by rw [show i = 245 by omega]; exact case1MRow_245_bind)
        else
          if h : i < 247 then
            (by rw [show i = 246 by omega]; exact case1MRow_246_bind)
          else
            (by rw [show i = 247 by omega]; exact case1MRow_247_bind)

private theorem case1MRow_bind_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    case1MRows_4.getD (i - 248) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 279 then
  if h : i < 263 then
    if h : i < 255 then
      if h : i < 251 then
        if h : i < 249 then
          (by rw [show i = 248 by omega]; exact case1MRow_248_bind)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case1MRow_249_bind)
          else
            (by rw [show i = 250 by omega]; exact case1MRow_250_bind)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case1MRow_251_bind)
          else
            (by rw [show i = 252 by omega]; exact case1MRow_252_bind)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case1MRow_253_bind)
          else
            (by rw [show i = 254 by omega]; exact case1MRow_254_bind)
    else
      if h : i < 259 then
        if h : i < 257 then
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case1MRow_255_bind)
          else
            (by rw [show i = 256 by omega]; exact case1MRow_256_bind)
        else
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case1MRow_257_bind)
          else
            (by rw [show i = 258 by omega]; exact case1MRow_258_bind)
      else
        if h : i < 261 then
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case1MRow_259_bind)
          else
            (by rw [show i = 260 by omega]; exact case1MRow_260_bind)
        else
          if h : i < 262 then
            (by rw [show i = 261 by omega]; exact case1MRow_261_bind)
          else
            (by rw [show i = 262 by omega]; exact case1MRow_262_bind)
  else
    if h : i < 271 then
      if h : i < 267 then
        if h : i < 265 then
          if h : i < 264 then
            (by rw [show i = 263 by omega]; exact case1MRow_263_bind)
          else
            (by rw [show i = 264 by omega]; exact case1MRow_264_bind)
        else
          if h : i < 266 then
            (by rw [show i = 265 by omega]; exact case1MRow_265_bind)
          else
            (by rw [show i = 266 by omega]; exact case1MRow_266_bind)
      else
        if h : i < 269 then
          if h : i < 268 then
            (by rw [show i = 267 by omega]; exact case1MRow_267_bind)
          else
            (by rw [show i = 268 by omega]; exact case1MRow_268_bind)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case1MRow_269_bind)
          else
            (by rw [show i = 270 by omega]; exact case1MRow_270_bind)
    else
      if h : i < 275 then
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case1MRow_271_bind)
          else
            (by rw [show i = 272 by omega]; exact case1MRow_272_bind)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case1MRow_273_bind)
          else
            (by rw [show i = 274 by omega]; exact case1MRow_274_bind)
      else
        if h : i < 277 then
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case1MRow_275_bind)
          else
            (by rw [show i = 276 by omega]; exact case1MRow_276_bind)
        else
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case1MRow_277_bind)
          else
            (by rw [show i = 278 by omega]; exact case1MRow_278_bind)
else
  if h : i < 294 then
    if h : i < 286 then
      if h : i < 282 then
        if h : i < 280 then
          (by rw [show i = 279 by omega]; exact case1MRow_279_bind)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case1MRow_280_bind)
          else
            (by rw [show i = 281 by omega]; exact case1MRow_281_bind)
      else
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case1MRow_282_bind)
          else
            (by rw [show i = 283 by omega]; exact case1MRow_283_bind)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case1MRow_284_bind)
          else
            (by rw [show i = 285 by omega]; exact case1MRow_285_bind)
    else
      if h : i < 290 then
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case1MRow_286_bind)
          else
            (by rw [show i = 287 by omega]; exact case1MRow_287_bind)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case1MRow_288_bind)
          else
            (by rw [show i = 289 by omega]; exact case1MRow_289_bind)
      else
        if h : i < 292 then
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case1MRow_290_bind)
          else
            (by rw [show i = 291 by omega]; exact case1MRow_291_bind)
        else
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case1MRow_292_bind)
          else
            (by rw [show i = 293 by omega]; exact case1MRow_293_bind)
  else
    if h : i < 302 then
      if h : i < 298 then
        if h : i < 296 then
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case1MRow_294_bind)
          else
            (by rw [show i = 295 by omega]; exact case1MRow_295_bind)
        else
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case1MRow_296_bind)
          else
            (by rw [show i = 297 by omega]; exact case1MRow_297_bind)
      else
        if h : i < 300 then
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case1MRow_298_bind)
          else
            (by rw [show i = 299 by omega]; exact case1MRow_299_bind)
        else
          if h : i < 301 then
            (by rw [show i = 300 by omega]; exact case1MRow_300_bind)
          else
            (by rw [show i = 301 by omega]; exact case1MRow_301_bind)
    else
      if h : i < 306 then
        if h : i < 304 then
          if h : i < 303 then
            (by rw [show i = 302 by omega]; exact case1MRow_302_bind)
          else
            (by rw [show i = 303 by omega]; exact case1MRow_303_bind)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case1MRow_304_bind)
          else
            (by rw [show i = 305 by omega]; exact case1MRow_305_bind)
      else
        if h : i < 308 then
          if h : i < 307 then
            (by rw [show i = 306 by omega]; exact case1MRow_306_bind)
          else
            (by rw [show i = 307 by omega]; exact case1MRow_307_bind)
        else
          if h : i < 309 then
            (by rw [show i = 308 by omega]; exact case1MRow_308_bind)
          else
            (by rw [show i = 309 by omega]; exact case1MRow_309_bind)

private theorem case1MRow_bind_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 367) :
    case1MRows_5.getD (i - 310) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 338 then
  if h : i < 324 then
    if h : i < 317 then
      if h : i < 313 then
        if h : i < 311 then
          (by rw [show i = 310 by omega]; exact case1MRow_310_bind)
        else
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case1MRow_311_bind)
          else
            (by rw [show i = 312 by omega]; exact case1MRow_312_bind)
      else
        if h : i < 315 then
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case1MRow_313_bind)
          else
            (by rw [show i = 314 by omega]; exact case1MRow_314_bind)
        else
          if h : i < 316 then
            (by rw [show i = 315 by omega]; exact case1MRow_315_bind)
          else
            (by rw [show i = 316 by omega]; exact case1MRow_316_bind)
    else
      if h : i < 320 then
        if h : i < 318 then
          (by rw [show i = 317 by omega]; exact case1MRow_317_bind)
        else
          if h : i < 319 then
            (by rw [show i = 318 by omega]; exact case1MRow_318_bind)
          else
            (by rw [show i = 319 by omega]; exact case1MRow_319_bind)
      else
        if h : i < 322 then
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case1MRow_320_bind)
          else
            (by rw [show i = 321 by omega]; exact case1MRow_321_bind)
        else
          if h : i < 323 then
            (by rw [show i = 322 by omega]; exact case1MRow_322_bind)
          else
            (by rw [show i = 323 by omega]; exact case1MRow_323_bind)
  else
    if h : i < 331 then
      if h : i < 327 then
        if h : i < 325 then
          (by rw [show i = 324 by omega]; exact case1MRow_324_bind)
        else
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case1MRow_325_bind)
          else
            (by rw [show i = 326 by omega]; exact case1MRow_326_bind)
      else
        if h : i < 329 then
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case1MRow_327_bind)
          else
            (by rw [show i = 328 by omega]; exact case1MRow_328_bind)
        else
          if h : i < 330 then
            (by rw [show i = 329 by omega]; exact case1MRow_329_bind)
          else
            (by rw [show i = 330 by omega]; exact case1MRow_330_bind)
    else
      if h : i < 334 then
        if h : i < 332 then
          (by rw [show i = 331 by omega]; exact case1MRow_331_bind)
        else
          if h : i < 333 then
            (by rw [show i = 332 by omega]; exact case1MRow_332_bind)
          else
            (by rw [show i = 333 by omega]; exact case1MRow_333_bind)
      else
        if h : i < 336 then
          if h : i < 335 then
            (by rw [show i = 334 by omega]; exact case1MRow_334_bind)
          else
            (by rw [show i = 335 by omega]; exact case1MRow_335_bind)
        else
          if h : i < 337 then
            (by rw [show i = 336 by omega]; exact case1MRow_336_bind)
          else
            (by rw [show i = 337 by omega]; exact case1MRow_337_bind)
else
  if h : i < 352 then
    if h : i < 345 then
      if h : i < 341 then
        if h : i < 339 then
          (by rw [show i = 338 by omega]; exact case1MRow_338_bind)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case1MRow_339_bind)
          else
            (by rw [show i = 340 by omega]; exact case1MRow_340_bind)
      else
        if h : i < 343 then
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case1MRow_341_bind)
          else
            (by rw [show i = 342 by omega]; exact case1MRow_342_bind)
        else
          if h : i < 344 then
            (by rw [show i = 343 by omega]; exact case1MRow_343_bind)
          else
            (by rw [show i = 344 by omega]; exact case1MRow_344_bind)
    else
      if h : i < 348 then
        if h : i < 346 then
          (by rw [show i = 345 by omega]; exact case1MRow_345_bind)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case1MRow_346_bind)
          else
            (by rw [show i = 347 by omega]; exact case1MRow_347_bind)
      else
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case1MRow_348_bind)
          else
            (by rw [show i = 349 by omega]; exact case1MRow_349_bind)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case1MRow_350_bind)
          else
            (by rw [show i = 351 by omega]; exact case1MRow_351_bind)
  else
    if h : i < 359 then
      if h : i < 355 then
        if h : i < 353 then
          (by rw [show i = 352 by omega]; exact case1MRow_352_bind)
        else
          if h : i < 354 then
            (by rw [show i = 353 by omega]; exact case1MRow_353_bind)
          else
            (by rw [show i = 354 by omega]; exact case1MRow_354_bind)
      else
        if h : i < 357 then
          if h : i < 356 then
            (by rw [show i = 355 by omega]; exact case1MRow_355_bind)
          else
            (by rw [show i = 356 by omega]; exact case1MRow_356_bind)
        else
          if h : i < 358 then
            (by rw [show i = 357 by omega]; exact case1MRow_357_bind)
          else
            (by rw [show i = 358 by omega]; exact case1MRow_358_bind)
    else
      if h : i < 363 then
        if h : i < 361 then
          if h : i < 360 then
            (by rw [show i = 359 by omega]; exact case1MRow_359_bind)
          else
            (by rw [show i = 360 by omega]; exact case1MRow_360_bind)
        else
          if h : i < 362 then
            (by rw [show i = 361 by omega]; exact case1MRow_361_bind)
          else
            (by rw [show i = 362 by omega]; exact case1MRow_362_bind)
      else
        if h : i < 365 then
          if h : i < 364 then
            (by rw [show i = 363 by omega]; exact case1MRow_363_bind)
          else
            (by rw [show i = 364 by omega]; exact case1MRow_364_bind)
        else
          if h : i < 366 then
            (by rw [show i = 365 by omega]; exact case1MRow_365_bind)
          else
            (by rw [show i = 366 by omega]; exact case1MRow_366_bind)

private theorem getD_append_left' {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hi,
    List.getD_eq_getElem _ _ hi]

private theorem getD_append_right' {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h2 : i - l₁.length < l₂.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_right hi,
      List.getD_eq_getElem _ _ h2]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [List.length_append]; omega),
      List.getElem?_eq_none (by omega)]

private theorem case1MRows_getD_chunk (i : ℕ) (hi : i < 367) :
    (i < 62 ∧ case1MRows.getD i [] = case1MRows_0.getD i []) ∨
    (62 ≤ i ∧ i < 124 ∧ case1MRows.getD i [] = case1MRows_1.getD (i - 62) []) ∨
    (124 ≤ i ∧ i < 186 ∧ case1MRows.getD i [] = case1MRows_2.getD (i - 124) []) ∨
    (186 ≤ i ∧ i < 248 ∧ case1MRows.getD i [] = case1MRows_3.getD (i - 186) []) ∨
    (248 ≤ i ∧ i < 310 ∧ case1MRows.getD i [] = case1MRows_4.getD (i - 248) []) ∨
    (310 ≤ i ∧ i < 367 ∧ case1MRows.getD i [] = case1MRows_5.getD (i - 310) []) := by
  unfold case1MRows
  have l0 := case1MRows_0_len; have l1 := case1MRows_1_len; have l2 := case1MRows_2_len
  have l3 := case1MRows_3_len; have l4 := case1MRows_4_len
  by_cases h0 : i < 62
  · left; refine ⟨h0, ?_⟩
    simp only [List.append_assoc]
    exact getD_append_left' case1MRows_0 _ [] (by rw [l0]; exact h0)
  · by_cases h1 : i < 124
    · right; left; refine ⟨by omega, h1, ?_⟩
      simp only [List.append_assoc]
      rw [getD_append_right' case1MRows_0 _ [] (by rw [l0]; omega), l0,
        getD_append_left' case1MRows_1 _ [] (by rw [l1]; omega)]
    · by_cases h2 : i < 186
      · right; right; left; refine ⟨by omega, h2, ?_⟩
        simp only [List.append_assoc]
        rw [getD_append_right' case1MRows_0 _ [] (by rw [l0]; omega), l0,
          getD_append_right' case1MRows_1 _ [] (by rw [l1]; omega), l1,
          getD_append_left' case1MRows_2 _ [] (by rw [l2]; omega), Nat.sub_sub]
      · by_cases h3 : i < 248
        · right; right; right; left; refine ⟨by omega, h3, ?_⟩
          simp only [List.append_assoc]
          rw [getD_append_right' case1MRows_0 _ [] (by rw [l0]; omega), l0,
            getD_append_right' case1MRows_1 _ [] (by rw [l1]; omega), l1,
            getD_append_right' case1MRows_2 _ [] (by rw [l2]; omega), l2,
            getD_append_left' case1MRows_3 _ [] (by rw [l3]; omega), Nat.sub_sub, Nat.sub_sub]
        · by_cases h4 : i < 310
          · right; right; right; right; left; refine ⟨by omega, h4, ?_⟩
            simp only [List.append_assoc]
            rw [getD_append_right' case1MRows_0 _ [] (by rw [l0]; omega), l0,
              getD_append_right' case1MRows_1 _ [] (by rw [l1]; omega), l1,
              getD_append_right' case1MRows_2 _ [] (by rw [l2]; omega), l2,
              getD_append_right' case1MRows_3 _ [] (by rw [l3]; omega), l3,
              getD_append_left' case1MRows_4 _ [] (by rw [l4]; omega), Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
          · right; right; right; right; right; refine ⟨by omega, hi, ?_⟩
            simp only [List.append_assoc]
            rw [getD_append_right' case1MRows_0 _ [] (by rw [l0]; omega), l0,
              getD_append_right' case1MRows_1 _ [] (by rw [l1]; omega), l1,
              getD_append_right' case1MRows_2 _ [] (by rw [l2]; omega), l2,
              getD_append_right' case1MRows_3 _ [] (by rw [l3]; omega), l3,
              getD_append_right' case1MRows_4 _ [] (by rw [l4]; omega), l4,
              Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]

private theorem case1MRow_getD_bind (i : ℕ) (hi : i < 367) :
    case1MRows.getD i [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  rcases case1MRows_getD_chunk i hi with ⟨h0, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ |
      ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · rw [heq]; simpa using case1MRow_bind_c0 i (by omega) h0
  · rw [heq]; exact case1MRow_bind_c1 i h1 h2
  · rw [heq]; exact case1MRow_bind_c2 i h1 h2
  · rw [heq]; exact case1MRow_bind_c3 i h1 h2
  · rw [heq]; exact case1MRow_bind_c4 i h1 h2
  · rw [heq]; exact case1MRow_bind_c5 i h1 h2

private theorem case1Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 62) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_0.getD (i - 0) []) case1NPacked) = true := by
  exact if h : i < 31 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case1Row_0_ok)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case1Row_1_ok)
          else
            (by rw [show i = 2 by omega]; exact case1Row_2_ok)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case1Row_3_ok)
          else
            (by rw [show i = 4 by omega]; exact case1Row_4_ok)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case1Row_5_ok)
          else
            (by rw [show i = 6 by omega]; exact case1Row_6_ok)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case1Row_7_ok)
          else
            (by rw [show i = 8 by omega]; exact case1Row_8_ok)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case1Row_9_ok)
          else
            (by rw [show i = 10 by omega]; exact case1Row_10_ok)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case1Row_11_ok)
          else
            (by rw [show i = 12 by omega]; exact case1Row_12_ok)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case1Row_13_ok)
          else
            (by rw [show i = 14 by omega]; exact case1Row_14_ok)
  else
    if h : i < 23 then
      if h : i < 19 then
        if h : i < 17 then
          if h : i < 16 then
            (by rw [show i = 15 by omega]; exact case1Row_15_ok)
          else
            (by rw [show i = 16 by omega]; exact case1Row_16_ok)
        else
          if h : i < 18 then
            (by rw [show i = 17 by omega]; exact case1Row_17_ok)
          else
            (by rw [show i = 18 by omega]; exact case1Row_18_ok)
      else
        if h : i < 21 then
          if h : i < 20 then
            (by rw [show i = 19 by omega]; exact case1Row_19_ok)
          else
            (by rw [show i = 20 by omega]; exact case1Row_20_ok)
        else
          if h : i < 22 then
            (by rw [show i = 21 by omega]; exact case1Row_21_ok)
          else
            (by rw [show i = 22 by omega]; exact case1Row_22_ok)
    else
      if h : i < 27 then
        if h : i < 25 then
          if h : i < 24 then
            (by rw [show i = 23 by omega]; exact case1Row_23_ok)
          else
            (by rw [show i = 24 by omega]; exact case1Row_24_ok)
        else
          if h : i < 26 then
            (by rw [show i = 25 by omega]; exact case1Row_25_ok)
          else
            (by rw [show i = 26 by omega]; exact case1Row_26_ok)
      else
        if h : i < 29 then
          if h : i < 28 then
            (by rw [show i = 27 by omega]; exact case1Row_27_ok)
          else
            (by rw [show i = 28 by omega]; exact case1Row_28_ok)
        else
          if h : i < 30 then
            (by rw [show i = 29 by omega]; exact case1Row_29_ok)
          else
            (by rw [show i = 30 by omega]; exact case1Row_30_ok)
else
  if h : i < 46 then
    if h : i < 38 then
      if h : i < 34 then
        if h : i < 32 then
          (by rw [show i = 31 by omega]; exact case1Row_31_ok)
        else
          if h : i < 33 then
            (by rw [show i = 32 by omega]; exact case1Row_32_ok)
          else
            (by rw [show i = 33 by omega]; exact case1Row_33_ok)
      else
        if h : i < 36 then
          if h : i < 35 then
            (by rw [show i = 34 by omega]; exact case1Row_34_ok)
          else
            (by rw [show i = 35 by omega]; exact case1Row_35_ok)
        else
          if h : i < 37 then
            (by rw [show i = 36 by omega]; exact case1Row_36_ok)
          else
            (by rw [show i = 37 by omega]; exact case1Row_37_ok)
    else
      if h : i < 42 then
        if h : i < 40 then
          if h : i < 39 then
            (by rw [show i = 38 by omega]; exact case1Row_38_ok)
          else
            (by rw [show i = 39 by omega]; exact case1Row_39_ok)
        else
          if h : i < 41 then
            (by rw [show i = 40 by omega]; exact case1Row_40_ok)
          else
            (by rw [show i = 41 by omega]; exact case1Row_41_ok)
      else
        if h : i < 44 then
          if h : i < 43 then
            (by rw [show i = 42 by omega]; exact case1Row_42_ok)
          else
            (by rw [show i = 43 by omega]; exact case1Row_43_ok)
        else
          if h : i < 45 then
            (by rw [show i = 44 by omega]; exact case1Row_44_ok)
          else
            (by rw [show i = 45 by omega]; exact case1Row_45_ok)
  else
    if h : i < 54 then
      if h : i < 50 then
        if h : i < 48 then
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case1Row_46_ok)
          else
            (by rw [show i = 47 by omega]; exact case1Row_47_ok)
        else
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case1Row_48_ok)
          else
            (by rw [show i = 49 by omega]; exact case1Row_49_ok)
      else
        if h : i < 52 then
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case1Row_50_ok)
          else
            (by rw [show i = 51 by omega]; exact case1Row_51_ok)
        else
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case1Row_52_ok)
          else
            (by rw [show i = 53 by omega]; exact case1Row_53_ok)
    else
      if h : i < 58 then
        if h : i < 56 then
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case1Row_54_ok)
          else
            (by rw [show i = 55 by omega]; exact case1Row_55_ok)
        else
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case1Row_56_ok)
          else
            (by rw [show i = 57 by omega]; exact case1Row_57_ok)
      else
        if h : i < 60 then
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case1Row_58_ok)
          else
            (by rw [show i = 59 by omega]; exact case1Row_59_ok)
        else
          if h : i < 61 then
            (by rw [show i = 60 by omega]; exact case1Row_60_ok)
          else
            (by rw [show i = 61 by omega]; exact case1Row_61_ok)

private theorem case1Row_ok_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_1.getD (i - 62) []) case1NPacked) = true := by
  exact if h : i < 93 then
  if h : i < 77 then
    if h : i < 69 then
      if h : i < 65 then
        if h : i < 63 then
          (by rw [show i = 62 by omega]; exact case1Row_62_ok)
        else
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case1Row_63_ok)
          else
            (by rw [show i = 64 by omega]; exact case1Row_64_ok)
      else
        if h : i < 67 then
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case1Row_65_ok)
          else
            (by rw [show i = 66 by omega]; exact case1Row_66_ok)
        else
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case1Row_67_ok)
          else
            (by rw [show i = 68 by omega]; exact case1Row_68_ok)
    else
      if h : i < 73 then
        if h : i < 71 then
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case1Row_69_ok)
          else
            (by rw [show i = 70 by omega]; exact case1Row_70_ok)
        else
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case1Row_71_ok)
          else
            (by rw [show i = 72 by omega]; exact case1Row_72_ok)
      else
        if h : i < 75 then
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case1Row_73_ok)
          else
            (by rw [show i = 74 by omega]; exact case1Row_74_ok)
        else
          if h : i < 76 then
            (by rw [show i = 75 by omega]; exact case1Row_75_ok)
          else
            (by rw [show i = 76 by omega]; exact case1Row_76_ok)
  else
    if h : i < 85 then
      if h : i < 81 then
        if h : i < 79 then
          if h : i < 78 then
            (by rw [show i = 77 by omega]; exact case1Row_77_ok)
          else
            (by rw [show i = 78 by omega]; exact case1Row_78_ok)
        else
          if h : i < 80 then
            (by rw [show i = 79 by omega]; exact case1Row_79_ok)
          else
            (by rw [show i = 80 by omega]; exact case1Row_80_ok)
      else
        if h : i < 83 then
          if h : i < 82 then
            (by rw [show i = 81 by omega]; exact case1Row_81_ok)
          else
            (by rw [show i = 82 by omega]; exact case1Row_82_ok)
        else
          if h : i < 84 then
            (by rw [show i = 83 by omega]; exact case1Row_83_ok)
          else
            (by rw [show i = 84 by omega]; exact case1Row_84_ok)
    else
      if h : i < 89 then
        if h : i < 87 then
          if h : i < 86 then
            (by rw [show i = 85 by omega]; exact case1Row_85_ok)
          else
            (by rw [show i = 86 by omega]; exact case1Row_86_ok)
        else
          if h : i < 88 then
            (by rw [show i = 87 by omega]; exact case1Row_87_ok)
          else
            (by rw [show i = 88 by omega]; exact case1Row_88_ok)
      else
        if h : i < 91 then
          if h : i < 90 then
            (by rw [show i = 89 by omega]; exact case1Row_89_ok)
          else
            (by rw [show i = 90 by omega]; exact case1Row_90_ok)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case1Row_91_ok)
          else
            (by rw [show i = 92 by omega]; exact case1Row_92_ok)
else
  if h : i < 108 then
    if h : i < 100 then
      if h : i < 96 then
        if h : i < 94 then
          (by rw [show i = 93 by omega]; exact case1Row_93_ok)
        else
          if h : i < 95 then
            (by rw [show i = 94 by omega]; exact case1Row_94_ok)
          else
            (by rw [show i = 95 by omega]; exact case1Row_95_ok)
      else
        if h : i < 98 then
          if h : i < 97 then
            (by rw [show i = 96 by omega]; exact case1Row_96_ok)
          else
            (by rw [show i = 97 by omega]; exact case1Row_97_ok)
        else
          if h : i < 99 then
            (by rw [show i = 98 by omega]; exact case1Row_98_ok)
          else
            (by rw [show i = 99 by omega]; exact case1Row_99_ok)
    else
      if h : i < 104 then
        if h : i < 102 then
          if h : i < 101 then
            (by rw [show i = 100 by omega]; exact case1Row_100_ok)
          else
            (by rw [show i = 101 by omega]; exact case1Row_101_ok)
        else
          if h : i < 103 then
            (by rw [show i = 102 by omega]; exact case1Row_102_ok)
          else
            (by rw [show i = 103 by omega]; exact case1Row_103_ok)
      else
        if h : i < 106 then
          if h : i < 105 then
            (by rw [show i = 104 by omega]; exact case1Row_104_ok)
          else
            (by rw [show i = 105 by omega]; exact case1Row_105_ok)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case1Row_106_ok)
          else
            (by rw [show i = 107 by omega]; exact case1Row_107_ok)
  else
    if h : i < 116 then
      if h : i < 112 then
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case1Row_108_ok)
          else
            (by rw [show i = 109 by omega]; exact case1Row_109_ok)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case1Row_110_ok)
          else
            (by rw [show i = 111 by omega]; exact case1Row_111_ok)
      else
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case1Row_112_ok)
          else
            (by rw [show i = 113 by omega]; exact case1Row_113_ok)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case1Row_114_ok)
          else
            (by rw [show i = 115 by omega]; exact case1Row_115_ok)
    else
      if h : i < 120 then
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case1Row_116_ok)
          else
            (by rw [show i = 117 by omega]; exact case1Row_117_ok)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case1Row_118_ok)
          else
            (by rw [show i = 119 by omega]; exact case1Row_119_ok)
      else
        if h : i < 122 then
          if h : i < 121 then
            (by rw [show i = 120 by omega]; exact case1Row_120_ok)
          else
            (by rw [show i = 121 by omega]; exact case1Row_121_ok)
        else
          if h : i < 123 then
            (by rw [show i = 122 by omega]; exact case1Row_122_ok)
          else
            (by rw [show i = 123 by omega]; exact case1Row_123_ok)

private theorem case1Row_ok_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_2.getD (i - 124) []) case1NPacked) = true := by
  exact if h : i < 155 then
  if h : i < 139 then
    if h : i < 131 then
      if h : i < 127 then
        if h : i < 125 then
          (by rw [show i = 124 by omega]; exact case1Row_124_ok)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case1Row_125_ok)
          else
            (by rw [show i = 126 by omega]; exact case1Row_126_ok)
      else
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case1Row_127_ok)
          else
            (by rw [show i = 128 by omega]; exact case1Row_128_ok)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case1Row_129_ok)
          else
            (by rw [show i = 130 by omega]; exact case1Row_130_ok)
    else
      if h : i < 135 then
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case1Row_131_ok)
          else
            (by rw [show i = 132 by omega]; exact case1Row_132_ok)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case1Row_133_ok)
          else
            (by rw [show i = 134 by omega]; exact case1Row_134_ok)
      else
        if h : i < 137 then
          if h : i < 136 then
            (by rw [show i = 135 by omega]; exact case1Row_135_ok)
          else
            (by rw [show i = 136 by omega]; exact case1Row_136_ok)
        else
          if h : i < 138 then
            (by rw [show i = 137 by omega]; exact case1Row_137_ok)
          else
            (by rw [show i = 138 by omega]; exact case1Row_138_ok)
  else
    if h : i < 147 then
      if h : i < 143 then
        if h : i < 141 then
          if h : i < 140 then
            (by rw [show i = 139 by omega]; exact case1Row_139_ok)
          else
            (by rw [show i = 140 by omega]; exact case1Row_140_ok)
        else
          if h : i < 142 then
            (by rw [show i = 141 by omega]; exact case1Row_141_ok)
          else
            (by rw [show i = 142 by omega]; exact case1Row_142_ok)
      else
        if h : i < 145 then
          if h : i < 144 then
            (by rw [show i = 143 by omega]; exact case1Row_143_ok)
          else
            (by rw [show i = 144 by omega]; exact case1Row_144_ok)
        else
          if h : i < 146 then
            (by rw [show i = 145 by omega]; exact case1Row_145_ok)
          else
            (by rw [show i = 146 by omega]; exact case1Row_146_ok)
    else
      if h : i < 151 then
        if h : i < 149 then
          if h : i < 148 then
            (by rw [show i = 147 by omega]; exact case1Row_147_ok)
          else
            (by rw [show i = 148 by omega]; exact case1Row_148_ok)
        else
          if h : i < 150 then
            (by rw [show i = 149 by omega]; exact case1Row_149_ok)
          else
            (by rw [show i = 150 by omega]; exact case1Row_150_ok)
      else
        if h : i < 153 then
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case1Row_151_ok)
          else
            (by rw [show i = 152 by omega]; exact case1Row_152_ok)
        else
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case1Row_153_ok)
          else
            (by rw [show i = 154 by omega]; exact case1Row_154_ok)
else
  if h : i < 170 then
    if h : i < 162 then
      if h : i < 158 then
        if h : i < 156 then
          (by rw [show i = 155 by omega]; exact case1Row_155_ok)
        else
          if h : i < 157 then
            (by rw [show i = 156 by omega]; exact case1Row_156_ok)
          else
            (by rw [show i = 157 by omega]; exact case1Row_157_ok)
      else
        if h : i < 160 then
          if h : i < 159 then
            (by rw [show i = 158 by omega]; exact case1Row_158_ok)
          else
            (by rw [show i = 159 by omega]; exact case1Row_159_ok)
        else
          if h : i < 161 then
            (by rw [show i = 160 by omega]; exact case1Row_160_ok)
          else
            (by rw [show i = 161 by omega]; exact case1Row_161_ok)
    else
      if h : i < 166 then
        if h : i < 164 then
          if h : i < 163 then
            (by rw [show i = 162 by omega]; exact case1Row_162_ok)
          else
            (by rw [show i = 163 by omega]; exact case1Row_163_ok)
        else
          if h : i < 165 then
            (by rw [show i = 164 by omega]; exact case1Row_164_ok)
          else
            (by rw [show i = 165 by omega]; exact case1Row_165_ok)
      else
        if h : i < 168 then
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case1Row_166_ok)
          else
            (by rw [show i = 167 by omega]; exact case1Row_167_ok)
        else
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case1Row_168_ok)
          else
            (by rw [show i = 169 by omega]; exact case1Row_169_ok)
  else
    if h : i < 178 then
      if h : i < 174 then
        if h : i < 172 then
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case1Row_170_ok)
          else
            (by rw [show i = 171 by omega]; exact case1Row_171_ok)
        else
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case1Row_172_ok)
          else
            (by rw [show i = 173 by omega]; exact case1Row_173_ok)
      else
        if h : i < 176 then
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case1Row_174_ok)
          else
            (by rw [show i = 175 by omega]; exact case1Row_175_ok)
        else
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case1Row_176_ok)
          else
            (by rw [show i = 177 by omega]; exact case1Row_177_ok)
    else
      if h : i < 182 then
        if h : i < 180 then
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case1Row_178_ok)
          else
            (by rw [show i = 179 by omega]; exact case1Row_179_ok)
        else
          if h : i < 181 then
            (by rw [show i = 180 by omega]; exact case1Row_180_ok)
          else
            (by rw [show i = 181 by omega]; exact case1Row_181_ok)
      else
        if h : i < 184 then
          if h : i < 183 then
            (by rw [show i = 182 by omega]; exact case1Row_182_ok)
          else
            (by rw [show i = 183 by omega]; exact case1Row_183_ok)
        else
          if h : i < 185 then
            (by rw [show i = 184 by omega]; exact case1Row_184_ok)
          else
            (by rw [show i = 185 by omega]; exact case1Row_185_ok)

private theorem case1Row_ok_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_3.getD (i - 186) []) case1NPacked) = true := by
  exact if h : i < 217 then
  if h : i < 201 then
    if h : i < 193 then
      if h : i < 189 then
        if h : i < 187 then
          (by rw [show i = 186 by omega]; exact case1Row_186_ok)
        else
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case1Row_187_ok)
          else
            (by rw [show i = 188 by omega]; exact case1Row_188_ok)
      else
        if h : i < 191 then
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case1Row_189_ok)
          else
            (by rw [show i = 190 by omega]; exact case1Row_190_ok)
        else
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case1Row_191_ok)
          else
            (by rw [show i = 192 by omega]; exact case1Row_192_ok)
    else
      if h : i < 197 then
        if h : i < 195 then
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case1Row_193_ok)
          else
            (by rw [show i = 194 by omega]; exact case1Row_194_ok)
        else
          if h : i < 196 then
            (by rw [show i = 195 by omega]; exact case1Row_195_ok)
          else
            (by rw [show i = 196 by omega]; exact case1Row_196_ok)
      else
        if h : i < 199 then
          if h : i < 198 then
            (by rw [show i = 197 by omega]; exact case1Row_197_ok)
          else
            (by rw [show i = 198 by omega]; exact case1Row_198_ok)
        else
          if h : i < 200 then
            (by rw [show i = 199 by omega]; exact case1Row_199_ok)
          else
            (by rw [show i = 200 by omega]; exact case1Row_200_ok)
  else
    if h : i < 209 then
      if h : i < 205 then
        if h : i < 203 then
          if h : i < 202 then
            (by rw [show i = 201 by omega]; exact case1Row_201_ok)
          else
            (by rw [show i = 202 by omega]; exact case1Row_202_ok)
        else
          if h : i < 204 then
            (by rw [show i = 203 by omega]; exact case1Row_203_ok)
          else
            (by rw [show i = 204 by omega]; exact case1Row_204_ok)
      else
        if h : i < 207 then
          if h : i < 206 then
            (by rw [show i = 205 by omega]; exact case1Row_205_ok)
          else
            (by rw [show i = 206 by omega]; exact case1Row_206_ok)
        else
          if h : i < 208 then
            (by rw [show i = 207 by omega]; exact case1Row_207_ok)
          else
            (by rw [show i = 208 by omega]; exact case1Row_208_ok)
    else
      if h : i < 213 then
        if h : i < 211 then
          if h : i < 210 then
            (by rw [show i = 209 by omega]; exact case1Row_209_ok)
          else
            (by rw [show i = 210 by omega]; exact case1Row_210_ok)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case1Row_211_ok)
          else
            (by rw [show i = 212 by omega]; exact case1Row_212_ok)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case1Row_213_ok)
          else
            (by rw [show i = 214 by omega]; exact case1Row_214_ok)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case1Row_215_ok)
          else
            (by rw [show i = 216 by omega]; exact case1Row_216_ok)
else
  if h : i < 232 then
    if h : i < 224 then
      if h : i < 220 then
        if h : i < 218 then
          (by rw [show i = 217 by omega]; exact case1Row_217_ok)
        else
          if h : i < 219 then
            (by rw [show i = 218 by omega]; exact case1Row_218_ok)
          else
            (by rw [show i = 219 by omega]; exact case1Row_219_ok)
      else
        if h : i < 222 then
          if h : i < 221 then
            (by rw [show i = 220 by omega]; exact case1Row_220_ok)
          else
            (by rw [show i = 221 by omega]; exact case1Row_221_ok)
        else
          if h : i < 223 then
            (by rw [show i = 222 by omega]; exact case1Row_222_ok)
          else
            (by rw [show i = 223 by omega]; exact case1Row_223_ok)
    else
      if h : i < 228 then
        if h : i < 226 then
          if h : i < 225 then
            (by rw [show i = 224 by omega]; exact case1Row_224_ok)
          else
            (by rw [show i = 225 by omega]; exact case1Row_225_ok)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case1Row_226_ok)
          else
            (by rw [show i = 227 by omega]; exact case1Row_227_ok)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case1Row_228_ok)
          else
            (by rw [show i = 229 by omega]; exact case1Row_229_ok)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case1Row_230_ok)
          else
            (by rw [show i = 231 by omega]; exact case1Row_231_ok)
  else
    if h : i < 240 then
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case1Row_232_ok)
          else
            (by rw [show i = 233 by omega]; exact case1Row_233_ok)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case1Row_234_ok)
          else
            (by rw [show i = 235 by omega]; exact case1Row_235_ok)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case1Row_236_ok)
          else
            (by rw [show i = 237 by omega]; exact case1Row_237_ok)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case1Row_238_ok)
          else
            (by rw [show i = 239 by omega]; exact case1Row_239_ok)
    else
      if h : i < 244 then
        if h : i < 242 then
          if h : i < 241 then
            (by rw [show i = 240 by omega]; exact case1Row_240_ok)
          else
            (by rw [show i = 241 by omega]; exact case1Row_241_ok)
        else
          if h : i < 243 then
            (by rw [show i = 242 by omega]; exact case1Row_242_ok)
          else
            (by rw [show i = 243 by omega]; exact case1Row_243_ok)
      else
        if h : i < 246 then
          if h : i < 245 then
            (by rw [show i = 244 by omega]; exact case1Row_244_ok)
          else
            (by rw [show i = 245 by omega]; exact case1Row_245_ok)
        else
          if h : i < 247 then
            (by rw [show i = 246 by omega]; exact case1Row_246_ok)
          else
            (by rw [show i = 247 by omega]; exact case1Row_247_ok)

private theorem case1Row_ok_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_4.getD (i - 248) []) case1NPacked) = true := by
  exact if h : i < 279 then
  if h : i < 263 then
    if h : i < 255 then
      if h : i < 251 then
        if h : i < 249 then
          (by rw [show i = 248 by omega]; exact case1Row_248_ok)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case1Row_249_ok)
          else
            (by rw [show i = 250 by omega]; exact case1Row_250_ok)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case1Row_251_ok)
          else
            (by rw [show i = 252 by omega]; exact case1Row_252_ok)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case1Row_253_ok)
          else
            (by rw [show i = 254 by omega]; exact case1Row_254_ok)
    else
      if h : i < 259 then
        if h : i < 257 then
          if h : i < 256 then
            (by rw [show i = 255 by omega]; exact case1Row_255_ok)
          else
            (by rw [show i = 256 by omega]; exact case1Row_256_ok)
        else
          if h : i < 258 then
            (by rw [show i = 257 by omega]; exact case1Row_257_ok)
          else
            (by rw [show i = 258 by omega]; exact case1Row_258_ok)
      else
        if h : i < 261 then
          if h : i < 260 then
            (by rw [show i = 259 by omega]; exact case1Row_259_ok)
          else
            (by rw [show i = 260 by omega]; exact case1Row_260_ok)
        else
          if h : i < 262 then
            (by rw [show i = 261 by omega]; exact case1Row_261_ok)
          else
            (by rw [show i = 262 by omega]; exact case1Row_262_ok)
  else
    if h : i < 271 then
      if h : i < 267 then
        if h : i < 265 then
          if h : i < 264 then
            (by rw [show i = 263 by omega]; exact case1Row_263_ok)
          else
            (by rw [show i = 264 by omega]; exact case1Row_264_ok)
        else
          if h : i < 266 then
            (by rw [show i = 265 by omega]; exact case1Row_265_ok)
          else
            (by rw [show i = 266 by omega]; exact case1Row_266_ok)
      else
        if h : i < 269 then
          if h : i < 268 then
            (by rw [show i = 267 by omega]; exact case1Row_267_ok)
          else
            (by rw [show i = 268 by omega]; exact case1Row_268_ok)
        else
          if h : i < 270 then
            (by rw [show i = 269 by omega]; exact case1Row_269_ok)
          else
            (by rw [show i = 270 by omega]; exact case1Row_270_ok)
    else
      if h : i < 275 then
        if h : i < 273 then
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case1Row_271_ok)
          else
            (by rw [show i = 272 by omega]; exact case1Row_272_ok)
        else
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case1Row_273_ok)
          else
            (by rw [show i = 274 by omega]; exact case1Row_274_ok)
      else
        if h : i < 277 then
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case1Row_275_ok)
          else
            (by rw [show i = 276 by omega]; exact case1Row_276_ok)
        else
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case1Row_277_ok)
          else
            (by rw [show i = 278 by omega]; exact case1Row_278_ok)
else
  if h : i < 294 then
    if h : i < 286 then
      if h : i < 282 then
        if h : i < 280 then
          (by rw [show i = 279 by omega]; exact case1Row_279_ok)
        else
          if h : i < 281 then
            (by rw [show i = 280 by omega]; exact case1Row_280_ok)
          else
            (by rw [show i = 281 by omega]; exact case1Row_281_ok)
      else
        if h : i < 284 then
          if h : i < 283 then
            (by rw [show i = 282 by omega]; exact case1Row_282_ok)
          else
            (by rw [show i = 283 by omega]; exact case1Row_283_ok)
        else
          if h : i < 285 then
            (by rw [show i = 284 by omega]; exact case1Row_284_ok)
          else
            (by rw [show i = 285 by omega]; exact case1Row_285_ok)
    else
      if h : i < 290 then
        if h : i < 288 then
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case1Row_286_ok)
          else
            (by rw [show i = 287 by omega]; exact case1Row_287_ok)
        else
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case1Row_288_ok)
          else
            (by rw [show i = 289 by omega]; exact case1Row_289_ok)
      else
        if h : i < 292 then
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case1Row_290_ok)
          else
            (by rw [show i = 291 by omega]; exact case1Row_291_ok)
        else
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case1Row_292_ok)
          else
            (by rw [show i = 293 by omega]; exact case1Row_293_ok)
  else
    if h : i < 302 then
      if h : i < 298 then
        if h : i < 296 then
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case1Row_294_ok)
          else
            (by rw [show i = 295 by omega]; exact case1Row_295_ok)
        else
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case1Row_296_ok)
          else
            (by rw [show i = 297 by omega]; exact case1Row_297_ok)
      else
        if h : i < 300 then
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case1Row_298_ok)
          else
            (by rw [show i = 299 by omega]; exact case1Row_299_ok)
        else
          if h : i < 301 then
            (by rw [show i = 300 by omega]; exact case1Row_300_ok)
          else
            (by rw [show i = 301 by omega]; exact case1Row_301_ok)
    else
      if h : i < 306 then
        if h : i < 304 then
          if h : i < 303 then
            (by rw [show i = 302 by omega]; exact case1Row_302_ok)
          else
            (by rw [show i = 303 by omega]; exact case1Row_303_ok)
        else
          if h : i < 305 then
            (by rw [show i = 304 by omega]; exact case1Row_304_ok)
          else
            (by rw [show i = 305 by omega]; exact case1Row_305_ok)
      else
        if h : i < 308 then
          if h : i < 307 then
            (by rw [show i = 306 by omega]; exact case1Row_306_ok)
          else
            (by rw [show i = 307 by omega]; exact case1Row_307_ok)
        else
          if h : i < 309 then
            (by rw [show i = 308 by omega]; exact case1Row_308_ok)
          else
            (by rw [show i = 309 by omega]; exact case1Row_309_ok)

private theorem case1Row_ok_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 367) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_5.getD (i - 310) []) case1NPacked) = true := by
  exact if h : i < 338 then
  if h : i < 324 then
    if h : i < 317 then
      if h : i < 313 then
        if h : i < 311 then
          (by rw [show i = 310 by omega]; exact case1Row_310_ok)
        else
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case1Row_311_ok)
          else
            (by rw [show i = 312 by omega]; exact case1Row_312_ok)
      else
        if h : i < 315 then
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case1Row_313_ok)
          else
            (by rw [show i = 314 by omega]; exact case1Row_314_ok)
        else
          if h : i < 316 then
            (by rw [show i = 315 by omega]; exact case1Row_315_ok)
          else
            (by rw [show i = 316 by omega]; exact case1Row_316_ok)
    else
      if h : i < 320 then
        if h : i < 318 then
          (by rw [show i = 317 by omega]; exact case1Row_317_ok)
        else
          if h : i < 319 then
            (by rw [show i = 318 by omega]; exact case1Row_318_ok)
          else
            (by rw [show i = 319 by omega]; exact case1Row_319_ok)
      else
        if h : i < 322 then
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case1Row_320_ok)
          else
            (by rw [show i = 321 by omega]; exact case1Row_321_ok)
        else
          if h : i < 323 then
            (by rw [show i = 322 by omega]; exact case1Row_322_ok)
          else
            (by rw [show i = 323 by omega]; exact case1Row_323_ok)
  else
    if h : i < 331 then
      if h : i < 327 then
        if h : i < 325 then
          (by rw [show i = 324 by omega]; exact case1Row_324_ok)
        else
          if h : i < 326 then
            (by rw [show i = 325 by omega]; exact case1Row_325_ok)
          else
            (by rw [show i = 326 by omega]; exact case1Row_326_ok)
      else
        if h : i < 329 then
          if h : i < 328 then
            (by rw [show i = 327 by omega]; exact case1Row_327_ok)
          else
            (by rw [show i = 328 by omega]; exact case1Row_328_ok)
        else
          if h : i < 330 then
            (by rw [show i = 329 by omega]; exact case1Row_329_ok)
          else
            (by rw [show i = 330 by omega]; exact case1Row_330_ok)
    else
      if h : i < 334 then
        if h : i < 332 then
          (by rw [show i = 331 by omega]; exact case1Row_331_ok)
        else
          if h : i < 333 then
            (by rw [show i = 332 by omega]; exact case1Row_332_ok)
          else
            (by rw [show i = 333 by omega]; exact case1Row_333_ok)
      else
        if h : i < 336 then
          if h : i < 335 then
            (by rw [show i = 334 by omega]; exact case1Row_334_ok)
          else
            (by rw [show i = 335 by omega]; exact case1Row_335_ok)
        else
          if h : i < 337 then
            (by rw [show i = 336 by omega]; exact case1Row_336_ok)
          else
            (by rw [show i = 337 by omega]; exact case1Row_337_ok)
else
  if h : i < 352 then
    if h : i < 345 then
      if h : i < 341 then
        if h : i < 339 then
          (by rw [show i = 338 by omega]; exact case1Row_338_ok)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case1Row_339_ok)
          else
            (by rw [show i = 340 by omega]; exact case1Row_340_ok)
      else
        if h : i < 343 then
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case1Row_341_ok)
          else
            (by rw [show i = 342 by omega]; exact case1Row_342_ok)
        else
          if h : i < 344 then
            (by rw [show i = 343 by omega]; exact case1Row_343_ok)
          else
            (by rw [show i = 344 by omega]; exact case1Row_344_ok)
    else
      if h : i < 348 then
        if h : i < 346 then
          (by rw [show i = 345 by omega]; exact case1Row_345_ok)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case1Row_346_ok)
          else
            (by rw [show i = 347 by omega]; exact case1Row_347_ok)
      else
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case1Row_348_ok)
          else
            (by rw [show i = 349 by omega]; exact case1Row_349_ok)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case1Row_350_ok)
          else
            (by rw [show i = 351 by omega]; exact case1Row_351_ok)
  else
    if h : i < 359 then
      if h : i < 355 then
        if h : i < 353 then
          (by rw [show i = 352 by omega]; exact case1Row_352_ok)
        else
          if h : i < 354 then
            (by rw [show i = 353 by omega]; exact case1Row_353_ok)
          else
            (by rw [show i = 354 by omega]; exact case1Row_354_ok)
      else
        if h : i < 357 then
          if h : i < 356 then
            (by rw [show i = 355 by omega]; exact case1Row_355_ok)
          else
            (by rw [show i = 356 by omega]; exact case1Row_356_ok)
        else
          if h : i < 358 then
            (by rw [show i = 357 by omega]; exact case1Row_357_ok)
          else
            (by rw [show i = 358 by omega]; exact case1Row_358_ok)
    else
      if h : i < 363 then
        if h : i < 361 then
          if h : i < 360 then
            (by rw [show i = 359 by omega]; exact case1Row_359_ok)
          else
            (by rw [show i = 360 by omega]; exact case1Row_360_ok)
        else
          if h : i < 362 then
            (by rw [show i = 361 by omega]; exact case1Row_361_ok)
          else
            (by rw [show i = 362 by omega]; exact case1Row_362_ok)
      else
        if h : i < 365 then
          if h : i < 364 then
            (by rw [show i = 363 by omega]; exact case1Row_363_ok)
          else
            (by rw [show i = 364 by omega]; exact case1Row_364_ok)
        else
          if h : i < 366 then
            (by rw [show i = 365 by omega]; exact case1Row_365_ok)
          else
            (by rw [show i = 366 by omega]; exact case1Row_366_ok)

private theorem case1_row_checks : ∀ i : ℕ, i < 367 →
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows.getD i []) case1NPacked) = true := by
  intro i hi
  rcases case1MRows_getD_chunk i hi with ⟨h0, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ |
      ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · rw [heq]; simpa using case1Row_ok_c0 i (by omega) h0
  · rw [heq]; exact case1Row_ok_c1 i h1 h2
  · rw [heq]; exact case1Row_ok_c2 i h1 h2
  · rw [heq]; exact case1Row_ok_c3 i h1 h2
  · rw [heq]; exact case1Row_ok_c4 i h1 h2
  · rw [heq]; exact case1Row_ok_c5 i h1 h2

private theorem case1MRows_len : ∀ r ∈ case1MRows, r.length ≤ 367 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 367 := by simpa [case1MRows_length] using hi
  have hr_eq : r = case1MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case1MRow_getD_bind i hi', List.length_map, List.length_take]
  exact Nat.min_le_left _ _

private theorem case1MRows_bound : ∀ r ∈ case1MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 367 := by simpa [case1MRows_length] using hi
  have hr_eq : r = case1MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case1MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case1M_bind (i j : Fin 367) :
    (case1MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case1.n case1.V (case1Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case1Low.getD j.val ⟨0, 0, 0⟩) := by
  rw [case1MRow_getD_bind i.val i.isLt]
  have hj : j.val < (case1Low.take 367).length := by
    rw [List.length_take, case1Low_length]; omega
  simp only [case1]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    List.getElem_take, List.getD_eq_getElem case1Low _ (by rw [case1Low_length]; omega)]

/-- Purely arithmetic kernel specification of all required Case 1 Bernstein rows. -/
private def expectedCase1RowCheck : Bool :=
  [0, 1, 2].all fun iIdx =>
    (List.range 7).all fun r =>
      if iIdx == 0 && r % 2 != 0 then true else
      (List.range 8).all fun a =>
        [false, true].all fun jFlag =>
          let d := if jFlag then 7 - a else 2 * a + 1
          (List.range 5).all fun xm =>
            let x := xm + 1
            (List.range 3).all fun ym =>
              let y := ym + 1
              if Nat.gcd x y != 1 || !(3 * x + 5 * y < 15) then true else
              let m_ord := ((15 : ℤ) - ((3 + r : ℕ) : ℤ) * x - ((5 + d : ℕ) : ℤ) * y).toNat
              (List.range m_ord).all fun s_ord =>
                case1Rows.any fun row =>
                  decide (row.iIdx = iIdx ∧ row.r = r ∧ row.a = a ∧ row.jFlag = jFlag ∧
                    row.x = x ∧ row.y = y ∧ row.c = s_ord ∧
                    row.p = expectedP iIdx jFlag x y ∧ row.q = expectedQ iIdx jFlag x y)

private theorem expectedCase1RowCheck_true : expectedCase1RowCheck = true := by decide +kernel

private theorem case1Rows_cover :
    ∀ i ∈ ({0, 2, 4} : Finset ℚ),
    ∀ r ∈ Finset.range (case1.n - case1.A - case1.B),
    (i = 0 → (r : ℤ) % 2 = case1.E % 2) →
    ∀ a ∈ Finset.range (case1.V + 1),
    ∀ j ∈ ({0, 2} : Finset ℚ),
    let d : ℕ := if j = 0 then 2 * a + (case1.C.emod 2).toNat else case1.V - a
    ∀ x' y' : ℕ, 0 < x' → 0 < y' → Nat.Coprime x' y' →
    case1.A * x' + case1.B * y' < case1.n →
    let m_ord : ℕ := ((case1.n : ℤ) - ((case1.A + r : ℕ) : ℤ) * x' - ((case1.B + d : ℕ) : ℤ) * y').toNat
    ∃ (pq : ℤ × ℕ), 0 < pq.2 ∧
      (pq.1 : ℚ) / (pq.2 : ℚ) =
        ((y' : ℚ) * (if i = 0 then 64 else if i = 2 then -96 else 384)) /
          ((x' : ℚ) * (if j = 0 then -4 else 8)) ∧
      ∀ s_ord < m_ord,
        ∃ row ∈ case1Rows,
          row.iVal = i ∧ row.r = r ∧ row.a = a ∧ row.jVal = j ∧
          row.p = pq.1 ∧ row.q = pq.2 ∧ row.c = s_ord := by
  intro i hi r hr hpi a ha j hj d x' y' hx' hy' hcop hAB m_ord
  have hi_ex : ∃ iIdx ∈ ([0, 1, 2] : List ℕ), (2 * iIdx : ℚ) = i ∧
      expectedHi iIdx = (if i = 0 then 64 else if i = 2 then -96 else 384) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨0, by simp, by norm_num, by simp [expectedHi]⟩
    · exact ⟨1, by simp, by norm_num, by norm_num [expectedHi]⟩
    · exact ⟨2, by simp, by norm_num, by norm_num [expectedHi]⟩
  have hj_ex : ∃ jFlag ∈ ([false, true] : List Bool), (if jFlag then (2 : ℚ) else 0) = j ∧
      expectedLj jFlag = (if j = 0 then -4 else 8) ∧
      (if jFlag then 7 - a else 2 * a + 1) = d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨false, by simp, by simp, by simp [expectedLj], by simp [d, case1]; decide⟩
    · exact ⟨true, by simp, by simp, by norm_num [expectedLj], by norm_num [d, case1]⟩
  obtain ⟨iIdx, hiIdx, hi_eq, hHi_eq⟩ := hi_ex
  obtain ⟨jFlag, hjFlag, hj_eq, hLj_eq, hd_eq⟩ := hj_ex
  have hr7 : r < 7 := by simpa [case1] using Finset.mem_range.mp hr
  have ha8 : a < 8 := by simpa [case1] using Finset.mem_range.mp ha
  have hxm : x' - 1 < 5 := by simp [case1] at hAB; omega
  have hym : y' - 1 < 3 := by simp [case1] at hAB; omega
  have hpar_ok : (iIdx == 0 && r % 2 != 0) = false := by
    by_cases h0 : iIdx = 0
    · subst h0
      have hi0 : i = 0 := by simpa using hi_eq.symm
      have hp := hpi hi0
      have hr_even : r % 2 = 0 := by change (r : ℤ) % 2 = (42 : ℤ) % 2 at hp; omega
      simp [hr_even]
    · simp [h0]
  have h1 := List.all_eq_true.mp expectedCase1RowCheck_true iIdx hiIdx
  have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr hr7)
  simp only [hpar_ok, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 a (List.mem_range.mpr ha8)
  have h4 := List.all_eq_true.mp h3 jFlag hjFlag
  have h5 := List.all_eq_true.mp h4 (x' - 1) (List.mem_range.mpr hxm)
  have h6 := List.all_eq_true.mp h5 (y' - 1) (List.mem_range.mpr hym)
  have hx_eq : x' - 1 + 1 = x' := by omega
  have hy_eq : y' - 1 + 1 = y' := by omega
  have hg : Nat.gcd x' y' = 1 := hcop
  have hAB' : 3 * x' + 5 * y' < 15 := by simpa [case1] using hAB
  simp only [hx_eq, hy_eq, hg, hAB', bne_self_eq_false, decide_true, Bool.not_true,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h6
  have hspec := expectedPQ_spec iIdx jFlag (y := y') hx'
  refine ⟨(expectedP iIdx jFlag x' y', expectedQ iIdx jFlag x' y'), hspec.1, ?_, ?_⟩
  · rw [hspec.2]
    have hHi_q : (expectedHi iIdx : ℚ) = (if i = 0 then 64 else if i = 2 then -96 else 384) := by exact_mod_cast hHi_eq
    have hLj_q : (expectedLj jFlag : ℚ) = (if j = 0 then -4 else 8) := by exact_mod_cast hLj_eq
    rw [hHi_q, hLj_q]
  · intro s_ord hs_ord
    have hs_ord' : s_ord < ((15 : ℤ) - ((3 + r : ℕ) : ℤ) * x' - ((5 + (if jFlag then 7 - a else 2 * a + 1) : ℕ) : ℤ) * y').toNat := by
      rw [hd_eq]; simpa [m_ord, case1] using hs_ord
    have hs_ok := List.all_eq_true.mp h6 s_ord (List.mem_range.mpr hs_ord')
    obtain ⟨row, hrow_mem, hrow_dec⟩ := List.any_eq_true.mp hs_ok
    have hrt := of_decide_eq_true hrow_dec
    refine ⟨row, hrow_mem, ?_, hrt.2.1, hrt.2.2.1, ?_, hrt.2.2.2.2.2.2.2.1, hrt.2.2.2.2.2.2.2.2, hrt.2.2.2.2.2.2.1⟩
    · unfold RowSpec53.iVal; rw [hrt.1]; exact_mod_cast hi_eq
    · unfold RowSpec53.jVal; rw [hrt.2.2.2.1]; exact hj_eq

theorem fiveThreeWitness_case1 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case1 :=
  fiveThreeWitness_of_row_checks case1_valid (R := 367) (N := 369) (p := 1009)
    (by omega) (by omega)
    case1Low case1Low_length case1Low_nodup case1Low_all_lower
    case1Rows case1Rows_length case1Rows_cover
    case1MRows case1N case1MRows_length case1N_length case1MRows_len
    case1MRows_bound case1N_bound (by norm_num)
    case1M_bind case1NPacked case1NPacked_eq_map case1_row_checks

/-- Unconditional exclusion of the first slope cell `4/3 < z < 3/2` for 5+3. -/
theorem fiveThree_case1_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case1.left case1.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case1.left case1.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case1_mem fiveThreeWitness_case1 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case1
#print axioms Conjectures.Erdos.P931.fiveThree_case1_excludes
