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
Bernstein Taylor matrix (`Check0..Check5`, 30-bit limbs)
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
  revert i
  exact (Packed53.rangeSplit 31
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case1NBound_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case1NBound_1_ok)
              (Packed53.rangeOne case1NBound_2_ok)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case1NBound_3_ok)
              (Packed53.rangeOne case1NBound_4_ok))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case1NBound_5_ok)
              (Packed53.rangeOne case1NBound_6_ok))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case1NBound_7_ok)
              (Packed53.rangeOne case1NBound_8_ok))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case1NBound_9_ok)
              (Packed53.rangeOne case1NBound_10_ok)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case1NBound_11_ok)
              (Packed53.rangeOne case1NBound_12_ok))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case1NBound_13_ok)
              (Packed53.rangeOne case1NBound_14_ok)))))
      (Packed53.rangeSplit 23
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case1NBound_15_ok)
              (Packed53.rangeOne case1NBound_16_ok))
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case1NBound_17_ok)
              (Packed53.rangeOne case1NBound_18_ok)))
          (Packed53.rangeSplit 21
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case1NBound_19_ok)
              (Packed53.rangeOne case1NBound_20_ok))
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case1NBound_21_ok)
              (Packed53.rangeOne case1NBound_22_ok))))
        (Packed53.rangeSplit 27
          (Packed53.rangeSplit 25
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case1NBound_23_ok)
              (Packed53.rangeOne case1NBound_24_ok))
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case1NBound_25_ok)
              (Packed53.rangeOne case1NBound_26_ok)))
          (Packed53.rangeSplit 29
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case1NBound_27_ok)
              (Packed53.rangeOne case1NBound_28_ok))
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case1NBound_29_ok)
              (Packed53.rangeOne case1NBound_30_ok))))))
    (Packed53.rangeSplit 46
      (Packed53.rangeSplit 38
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case1NBound_31_ok)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case1NBound_32_ok)
              (Packed53.rangeOne case1NBound_33_ok)))
          (Packed53.rangeSplit 36
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case1NBound_34_ok)
              (Packed53.rangeOne case1NBound_35_ok))
            (Packed53.rangeSplit 37
              (Packed53.rangeOne case1NBound_36_ok)
              (Packed53.rangeOne case1NBound_37_ok))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case1NBound_38_ok)
              (Packed53.rangeOne case1NBound_39_ok))
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case1NBound_40_ok)
              (Packed53.rangeOne case1NBound_41_ok)))
          (Packed53.rangeSplit 44
            (Packed53.rangeSplit 43
              (Packed53.rangeOne case1NBound_42_ok)
              (Packed53.rangeOne case1NBound_43_ok))
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case1NBound_44_ok)
              (Packed53.rangeOne case1NBound_45_ok)))))
      (Packed53.rangeSplit 54
        (Packed53.rangeSplit 50
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case1NBound_46_ok)
              (Packed53.rangeOne case1NBound_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case1NBound_48_ok)
              (Packed53.rangeOne case1NBound_49_ok)))
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case1NBound_50_ok)
              (Packed53.rangeOne case1NBound_51_ok))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case1NBound_52_ok)
              (Packed53.rangeOne case1NBound_53_ok))))
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case1NBound_54_ok)
              (Packed53.rangeOne case1NBound_55_ok))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case1NBound_56_ok)
              (Packed53.rangeOne case1NBound_57_ok)))
          (Packed53.rangeSplit 60
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case1NBound_58_ok)
              (Packed53.rangeOne case1NBound_59_ok))
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case1NBound_60_ok)
              (Packed53.rangeOne case1NBound_61_ok)))))))

private theorem case1NBound_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 93
    (Packed53.rangeSplit 77
      (Packed53.rangeSplit 69
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case1NBound_62_ok)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case1NBound_63_ok)
              (Packed53.rangeOne case1NBound_64_ok)))
          (Packed53.rangeSplit 67
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case1NBound_65_ok)
              (Packed53.rangeOne case1NBound_66_ok))
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case1NBound_67_ok)
              (Packed53.rangeOne case1NBound_68_ok))))
        (Packed53.rangeSplit 73
          (Packed53.rangeSplit 71
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case1NBound_69_ok)
              (Packed53.rangeOne case1NBound_70_ok))
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case1NBound_71_ok)
              (Packed53.rangeOne case1NBound_72_ok)))
          (Packed53.rangeSplit 75
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case1NBound_73_ok)
              (Packed53.rangeOne case1NBound_74_ok))
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case1NBound_75_ok)
              (Packed53.rangeOne case1NBound_76_ok)))))
      (Packed53.rangeSplit 85
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case1NBound_77_ok)
              (Packed53.rangeOne case1NBound_78_ok))
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case1NBound_79_ok)
              (Packed53.rangeOne case1NBound_80_ok)))
          (Packed53.rangeSplit 83
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case1NBound_81_ok)
              (Packed53.rangeOne case1NBound_82_ok))
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case1NBound_83_ok)
              (Packed53.rangeOne case1NBound_84_ok))))
        (Packed53.rangeSplit 89
          (Packed53.rangeSplit 87
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case1NBound_85_ok)
              (Packed53.rangeOne case1NBound_86_ok))
            (Packed53.rangeSplit 88
              (Packed53.rangeOne case1NBound_87_ok)
              (Packed53.rangeOne case1NBound_88_ok)))
          (Packed53.rangeSplit 91
            (Packed53.rangeSplit 90
              (Packed53.rangeOne case1NBound_89_ok)
              (Packed53.rangeOne case1NBound_90_ok))
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case1NBound_91_ok)
              (Packed53.rangeOne case1NBound_92_ok))))))
    (Packed53.rangeSplit 108
      (Packed53.rangeSplit 100
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case1NBound_93_ok)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case1NBound_94_ok)
              (Packed53.rangeOne case1NBound_95_ok)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case1NBound_96_ok)
              (Packed53.rangeOne case1NBound_97_ok))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case1NBound_98_ok)
              (Packed53.rangeOne case1NBound_99_ok))))
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeSplit 101
              (Packed53.rangeOne case1NBound_100_ok)
              (Packed53.rangeOne case1NBound_101_ok))
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case1NBound_102_ok)
              (Packed53.rangeOne case1NBound_103_ok)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case1NBound_104_ok)
              (Packed53.rangeOne case1NBound_105_ok))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case1NBound_106_ok)
              (Packed53.rangeOne case1NBound_107_ok)))))
      (Packed53.rangeSplit 116
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case1NBound_108_ok)
              (Packed53.rangeOne case1NBound_109_ok))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case1NBound_110_ok)
              (Packed53.rangeOne case1NBound_111_ok)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case1NBound_112_ok)
              (Packed53.rangeOne case1NBound_113_ok))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case1NBound_114_ok)
              (Packed53.rangeOne case1NBound_115_ok))))
        (Packed53.rangeSplit 120
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case1NBound_116_ok)
              (Packed53.rangeOne case1NBound_117_ok))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case1NBound_118_ok)
              (Packed53.rangeOne case1NBound_119_ok)))
          (Packed53.rangeSplit 122
            (Packed53.rangeSplit 121
              (Packed53.rangeOne case1NBound_120_ok)
              (Packed53.rangeOne case1NBound_121_ok))
            (Packed53.rangeSplit 123
              (Packed53.rangeOne case1NBound_122_ok)
              (Packed53.rangeOne case1NBound_123_ok)))))))

private theorem case1NBound_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 155
    (Packed53.rangeSplit 139
      (Packed53.rangeSplit 131
        (Packed53.rangeSplit 127
          (Packed53.rangeSplit 125
            (Packed53.rangeOne case1NBound_124_ok)
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case1NBound_125_ok)
              (Packed53.rangeOne case1NBound_126_ok)))
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case1NBound_127_ok)
              (Packed53.rangeOne case1NBound_128_ok))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case1NBound_129_ok)
              (Packed53.rangeOne case1NBound_130_ok))))
        (Packed53.rangeSplit 135
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case1NBound_131_ok)
              (Packed53.rangeOne case1NBound_132_ok))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case1NBound_133_ok)
              (Packed53.rangeOne case1NBound_134_ok)))
          (Packed53.rangeSplit 137
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case1NBound_135_ok)
              (Packed53.rangeOne case1NBound_136_ok))
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case1NBound_137_ok)
              (Packed53.rangeOne case1NBound_138_ok)))))
      (Packed53.rangeSplit 147
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case1NBound_139_ok)
              (Packed53.rangeOne case1NBound_140_ok))
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case1NBound_141_ok)
              (Packed53.rangeOne case1NBound_142_ok)))
          (Packed53.rangeSplit 145
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case1NBound_143_ok)
              (Packed53.rangeOne case1NBound_144_ok))
            (Packed53.rangeSplit 146
              (Packed53.rangeOne case1NBound_145_ok)
              (Packed53.rangeOne case1NBound_146_ok))))
        (Packed53.rangeSplit 151
          (Packed53.rangeSplit 149
            (Packed53.rangeSplit 148
              (Packed53.rangeOne case1NBound_147_ok)
              (Packed53.rangeOne case1NBound_148_ok))
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case1NBound_149_ok)
              (Packed53.rangeOne case1NBound_150_ok)))
          (Packed53.rangeSplit 153
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case1NBound_151_ok)
              (Packed53.rangeOne case1NBound_152_ok))
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case1NBound_153_ok)
              (Packed53.rangeOne case1NBound_154_ok))))))
    (Packed53.rangeSplit 170
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 158
          (Packed53.rangeSplit 156
            (Packed53.rangeOne case1NBound_155_ok)
            (Packed53.rangeSplit 157
              (Packed53.rangeOne case1NBound_156_ok)
              (Packed53.rangeOne case1NBound_157_ok)))
          (Packed53.rangeSplit 160
            (Packed53.rangeSplit 159
              (Packed53.rangeOne case1NBound_158_ok)
              (Packed53.rangeOne case1NBound_159_ok))
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case1NBound_160_ok)
              (Packed53.rangeOne case1NBound_161_ok))))
        (Packed53.rangeSplit 166
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case1NBound_162_ok)
              (Packed53.rangeOne case1NBound_163_ok))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case1NBound_164_ok)
              (Packed53.rangeOne case1NBound_165_ok)))
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case1NBound_166_ok)
              (Packed53.rangeOne case1NBound_167_ok))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case1NBound_168_ok)
              (Packed53.rangeOne case1NBound_169_ok)))))
      (Packed53.rangeSplit 178
        (Packed53.rangeSplit 174
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case1NBound_170_ok)
              (Packed53.rangeOne case1NBound_171_ok))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case1NBound_172_ok)
              (Packed53.rangeOne case1NBound_173_ok)))
          (Packed53.rangeSplit 176
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case1NBound_174_ok)
              (Packed53.rangeOne case1NBound_175_ok))
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case1NBound_176_ok)
              (Packed53.rangeOne case1NBound_177_ok))))
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 180
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case1NBound_178_ok)
              (Packed53.rangeOne case1NBound_179_ok))
            (Packed53.rangeSplit 181
              (Packed53.rangeOne case1NBound_180_ok)
              (Packed53.rangeOne case1NBound_181_ok)))
          (Packed53.rangeSplit 184
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case1NBound_182_ok)
              (Packed53.rangeOne case1NBound_183_ok))
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case1NBound_184_ok)
              (Packed53.rangeOne case1NBound_185_ok)))))))

private theorem case1NBound_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 217
    (Packed53.rangeSplit 201
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 189
          (Packed53.rangeSplit 187
            (Packed53.rangeOne case1NBound_186_ok)
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case1NBound_187_ok)
              (Packed53.rangeOne case1NBound_188_ok)))
          (Packed53.rangeSplit 191
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case1NBound_189_ok)
              (Packed53.rangeOne case1NBound_190_ok))
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case1NBound_191_ok)
              (Packed53.rangeOne case1NBound_192_ok))))
        (Packed53.rangeSplit 197
          (Packed53.rangeSplit 195
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case1NBound_193_ok)
              (Packed53.rangeOne case1NBound_194_ok))
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case1NBound_195_ok)
              (Packed53.rangeOne case1NBound_196_ok)))
          (Packed53.rangeSplit 199
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case1NBound_197_ok)
              (Packed53.rangeOne case1NBound_198_ok))
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case1NBound_199_ok)
              (Packed53.rangeOne case1NBound_200_ok)))))
      (Packed53.rangeSplit 209
        (Packed53.rangeSplit 205
          (Packed53.rangeSplit 203
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case1NBound_201_ok)
              (Packed53.rangeOne case1NBound_202_ok))
            (Packed53.rangeSplit 204
              (Packed53.rangeOne case1NBound_203_ok)
              (Packed53.rangeOne case1NBound_204_ok)))
          (Packed53.rangeSplit 207
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case1NBound_205_ok)
              (Packed53.rangeOne case1NBound_206_ok))
            (Packed53.rangeSplit 208
              (Packed53.rangeOne case1NBound_207_ok)
              (Packed53.rangeOne case1NBound_208_ok))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeSplit 210
              (Packed53.rangeOne case1NBound_209_ok)
              (Packed53.rangeOne case1NBound_210_ok))
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case1NBound_211_ok)
              (Packed53.rangeOne case1NBound_212_ok)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case1NBound_213_ok)
              (Packed53.rangeOne case1NBound_214_ok))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case1NBound_215_ok)
              (Packed53.rangeOne case1NBound_216_ok))))))
    (Packed53.rangeSplit 232
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case1NBound_217_ok)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case1NBound_218_ok)
              (Packed53.rangeOne case1NBound_219_ok)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case1NBound_220_ok)
              (Packed53.rangeOne case1NBound_221_ok))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case1NBound_222_ok)
              (Packed53.rangeOne case1NBound_223_ok))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case1NBound_224_ok)
              (Packed53.rangeOne case1NBound_225_ok))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case1NBound_226_ok)
              (Packed53.rangeOne case1NBound_227_ok)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case1NBound_228_ok)
              (Packed53.rangeOne case1NBound_229_ok))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case1NBound_230_ok)
              (Packed53.rangeOne case1NBound_231_ok)))))
      (Packed53.rangeSplit 240
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case1NBound_232_ok)
              (Packed53.rangeOne case1NBound_233_ok))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case1NBound_234_ok)
              (Packed53.rangeOne case1NBound_235_ok)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case1NBound_236_ok)
              (Packed53.rangeOne case1NBound_237_ok))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case1NBound_238_ok)
              (Packed53.rangeOne case1NBound_239_ok))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case1NBound_240_ok)
              (Packed53.rangeOne case1NBound_241_ok))
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case1NBound_242_ok)
              (Packed53.rangeOne case1NBound_243_ok)))
          (Packed53.rangeSplit 246
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case1NBound_244_ok)
              (Packed53.rangeOne case1NBound_245_ok))
            (Packed53.rangeSplit 247
              (Packed53.rangeOne case1NBound_246_ok)
              (Packed53.rangeOne case1NBound_247_ok)))))))

private theorem case1NBound_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 279
    (Packed53.rangeSplit 263
      (Packed53.rangeSplit 255
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeOne case1NBound_248_ok)
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case1NBound_249_ok)
              (Packed53.rangeOne case1NBound_250_ok)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case1NBound_251_ok)
              (Packed53.rangeOne case1NBound_252_ok))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case1NBound_253_ok)
              (Packed53.rangeOne case1NBound_254_ok))))
        (Packed53.rangeSplit 259
          (Packed53.rangeSplit 257
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case1NBound_255_ok)
              (Packed53.rangeOne case1NBound_256_ok))
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case1NBound_257_ok)
              (Packed53.rangeOne case1NBound_258_ok)))
          (Packed53.rangeSplit 261
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case1NBound_259_ok)
              (Packed53.rangeOne case1NBound_260_ok))
            (Packed53.rangeSplit 262
              (Packed53.rangeOne case1NBound_261_ok)
              (Packed53.rangeOne case1NBound_262_ok)))))
      (Packed53.rangeSplit 271
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeSplit 264
              (Packed53.rangeOne case1NBound_263_ok)
              (Packed53.rangeOne case1NBound_264_ok))
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case1NBound_265_ok)
              (Packed53.rangeOne case1NBound_266_ok)))
          (Packed53.rangeSplit 269
            (Packed53.rangeSplit 268
              (Packed53.rangeOne case1NBound_267_ok)
              (Packed53.rangeOne case1NBound_268_ok))
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case1NBound_269_ok)
              (Packed53.rangeOne case1NBound_270_ok))))
        (Packed53.rangeSplit 275
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case1NBound_271_ok)
              (Packed53.rangeOne case1NBound_272_ok))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case1NBound_273_ok)
              (Packed53.rangeOne case1NBound_274_ok)))
          (Packed53.rangeSplit 277
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case1NBound_275_ok)
              (Packed53.rangeOne case1NBound_276_ok))
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case1NBound_277_ok)
              (Packed53.rangeOne case1NBound_278_ok))))))
    (Packed53.rangeSplit 294
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 282
          (Packed53.rangeSplit 280
            (Packed53.rangeOne case1NBound_279_ok)
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case1NBound_280_ok)
              (Packed53.rangeOne case1NBound_281_ok)))
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case1NBound_282_ok)
              (Packed53.rangeOne case1NBound_283_ok))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case1NBound_284_ok)
              (Packed53.rangeOne case1NBound_285_ok))))
        (Packed53.rangeSplit 290
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case1NBound_286_ok)
              (Packed53.rangeOne case1NBound_287_ok))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case1NBound_288_ok)
              (Packed53.rangeOne case1NBound_289_ok)))
          (Packed53.rangeSplit 292
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case1NBound_290_ok)
              (Packed53.rangeOne case1NBound_291_ok))
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case1NBound_292_ok)
              (Packed53.rangeOne case1NBound_293_ok)))))
      (Packed53.rangeSplit 302
        (Packed53.rangeSplit 298
          (Packed53.rangeSplit 296
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case1NBound_294_ok)
              (Packed53.rangeOne case1NBound_295_ok))
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case1NBound_296_ok)
              (Packed53.rangeOne case1NBound_297_ok)))
          (Packed53.rangeSplit 300
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case1NBound_298_ok)
              (Packed53.rangeOne case1NBound_299_ok))
            (Packed53.rangeSplit 301
              (Packed53.rangeOne case1NBound_300_ok)
              (Packed53.rangeOne case1NBound_301_ok))))
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeSplit 303
              (Packed53.rangeOne case1NBound_302_ok)
              (Packed53.rangeOne case1NBound_303_ok))
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case1NBound_304_ok)
              (Packed53.rangeOne case1NBound_305_ok)))
          (Packed53.rangeSplit 308
            (Packed53.rangeSplit 307
              (Packed53.rangeOne case1NBound_306_ok)
              (Packed53.rangeOne case1NBound_307_ok))
            (Packed53.rangeSplit 309
              (Packed53.rangeOne case1NBound_308_ok)
              (Packed53.rangeOne case1NBound_309_ok)))))))

private theorem case1NBound_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 367) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 338
    (Packed53.rangeSplit 324
      (Packed53.rangeSplit 317
        (Packed53.rangeSplit 313
          (Packed53.rangeSplit 311
            (Packed53.rangeOne case1NBound_310_ok)
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case1NBound_311_ok)
              (Packed53.rangeOne case1NBound_312_ok)))
          (Packed53.rangeSplit 315
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case1NBound_313_ok)
              (Packed53.rangeOne case1NBound_314_ok))
            (Packed53.rangeSplit 316
              (Packed53.rangeOne case1NBound_315_ok)
              (Packed53.rangeOne case1NBound_316_ok))))
        (Packed53.rangeSplit 320
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case1NBound_317_ok)
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case1NBound_318_ok)
              (Packed53.rangeOne case1NBound_319_ok)))
          (Packed53.rangeSplit 322
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case1NBound_320_ok)
              (Packed53.rangeOne case1NBound_321_ok))
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case1NBound_322_ok)
              (Packed53.rangeOne case1NBound_323_ok)))))
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 327
          (Packed53.rangeSplit 325
            (Packed53.rangeOne case1NBound_324_ok)
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case1NBound_325_ok)
              (Packed53.rangeOne case1NBound_326_ok)))
          (Packed53.rangeSplit 329
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case1NBound_327_ok)
              (Packed53.rangeOne case1NBound_328_ok))
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case1NBound_329_ok)
              (Packed53.rangeOne case1NBound_330_ok))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case1NBound_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case1NBound_332_ok)
              (Packed53.rangeOne case1NBound_333_ok)))
          (Packed53.rangeSplit 336
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case1NBound_334_ok)
              (Packed53.rangeOne case1NBound_335_ok))
            (Packed53.rangeSplit 337
              (Packed53.rangeOne case1NBound_336_ok)
              (Packed53.rangeOne case1NBound_337_ok))))))
    (Packed53.rangeSplit 352
      (Packed53.rangeSplit 345
        (Packed53.rangeSplit 341
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case1NBound_338_ok)
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case1NBound_339_ok)
              (Packed53.rangeOne case1NBound_340_ok)))
          (Packed53.rangeSplit 343
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case1NBound_341_ok)
              (Packed53.rangeOne case1NBound_342_ok))
            (Packed53.rangeSplit 344
              (Packed53.rangeOne case1NBound_343_ok)
              (Packed53.rangeOne case1NBound_344_ok))))
        (Packed53.rangeSplit 348
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case1NBound_345_ok)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case1NBound_346_ok)
              (Packed53.rangeOne case1NBound_347_ok)))
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case1NBound_348_ok)
              (Packed53.rangeOne case1NBound_349_ok))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case1NBound_350_ok)
              (Packed53.rangeOne case1NBound_351_ok)))))
      (Packed53.rangeSplit 359
        (Packed53.rangeSplit 355
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case1NBound_352_ok)
            (Packed53.rangeSplit 354
              (Packed53.rangeOne case1NBound_353_ok)
              (Packed53.rangeOne case1NBound_354_ok)))
          (Packed53.rangeSplit 357
            (Packed53.rangeSplit 356
              (Packed53.rangeOne case1NBound_355_ok)
              (Packed53.rangeOne case1NBound_356_ok))
            (Packed53.rangeSplit 358
              (Packed53.rangeOne case1NBound_357_ok)
              (Packed53.rangeOne case1NBound_358_ok))))
        (Packed53.rangeSplit 363
          (Packed53.rangeSplit 361
            (Packed53.rangeSplit 360
              (Packed53.rangeOne case1NBound_359_ok)
              (Packed53.rangeOne case1NBound_360_ok))
            (Packed53.rangeSplit 362
              (Packed53.rangeOne case1NBound_361_ok)
              (Packed53.rangeOne case1NBound_362_ok)))
          (Packed53.rangeSplit 365
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case1NBound_363_ok)
              (Packed53.rangeOne case1NBound_364_ok))
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case1NBound_365_ok)
              (Packed53.rangeOne case1NBound_366_ok)))))))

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
  revert i
  exact (Packed53.rangeSplit 31
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case1MRow_0_bind)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case1MRow_1_bind)
              (Packed53.rangeOne case1MRow_2_bind)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case1MRow_3_bind)
              (Packed53.rangeOne case1MRow_4_bind))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case1MRow_5_bind)
              (Packed53.rangeOne case1MRow_6_bind))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case1MRow_7_bind)
              (Packed53.rangeOne case1MRow_8_bind))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case1MRow_9_bind)
              (Packed53.rangeOne case1MRow_10_bind)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case1MRow_11_bind)
              (Packed53.rangeOne case1MRow_12_bind))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case1MRow_13_bind)
              (Packed53.rangeOne case1MRow_14_bind)))))
      (Packed53.rangeSplit 23
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case1MRow_15_bind)
              (Packed53.rangeOne case1MRow_16_bind))
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case1MRow_17_bind)
              (Packed53.rangeOne case1MRow_18_bind)))
          (Packed53.rangeSplit 21
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case1MRow_19_bind)
              (Packed53.rangeOne case1MRow_20_bind))
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case1MRow_21_bind)
              (Packed53.rangeOne case1MRow_22_bind))))
        (Packed53.rangeSplit 27
          (Packed53.rangeSplit 25
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case1MRow_23_bind)
              (Packed53.rangeOne case1MRow_24_bind))
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case1MRow_25_bind)
              (Packed53.rangeOne case1MRow_26_bind)))
          (Packed53.rangeSplit 29
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case1MRow_27_bind)
              (Packed53.rangeOne case1MRow_28_bind))
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case1MRow_29_bind)
              (Packed53.rangeOne case1MRow_30_bind))))))
    (Packed53.rangeSplit 46
      (Packed53.rangeSplit 38
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case1MRow_31_bind)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case1MRow_32_bind)
              (Packed53.rangeOne case1MRow_33_bind)))
          (Packed53.rangeSplit 36
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case1MRow_34_bind)
              (Packed53.rangeOne case1MRow_35_bind))
            (Packed53.rangeSplit 37
              (Packed53.rangeOne case1MRow_36_bind)
              (Packed53.rangeOne case1MRow_37_bind))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case1MRow_38_bind)
              (Packed53.rangeOne case1MRow_39_bind))
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case1MRow_40_bind)
              (Packed53.rangeOne case1MRow_41_bind)))
          (Packed53.rangeSplit 44
            (Packed53.rangeSplit 43
              (Packed53.rangeOne case1MRow_42_bind)
              (Packed53.rangeOne case1MRow_43_bind))
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case1MRow_44_bind)
              (Packed53.rangeOne case1MRow_45_bind)))))
      (Packed53.rangeSplit 54
        (Packed53.rangeSplit 50
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case1MRow_46_bind)
              (Packed53.rangeOne case1MRow_47_bind))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case1MRow_48_bind)
              (Packed53.rangeOne case1MRow_49_bind)))
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case1MRow_50_bind)
              (Packed53.rangeOne case1MRow_51_bind))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case1MRow_52_bind)
              (Packed53.rangeOne case1MRow_53_bind))))
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case1MRow_54_bind)
              (Packed53.rangeOne case1MRow_55_bind))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case1MRow_56_bind)
              (Packed53.rangeOne case1MRow_57_bind)))
          (Packed53.rangeSplit 60
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case1MRow_58_bind)
              (Packed53.rangeOne case1MRow_59_bind))
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case1MRow_60_bind)
              (Packed53.rangeOne case1MRow_61_bind)))))))

private theorem case1MRow_bind_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    case1MRows_1.getD (i - 62) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 93
    (Packed53.rangeSplit 77
      (Packed53.rangeSplit 69
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case1MRow_62_bind)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case1MRow_63_bind)
              (Packed53.rangeOne case1MRow_64_bind)))
          (Packed53.rangeSplit 67
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case1MRow_65_bind)
              (Packed53.rangeOne case1MRow_66_bind))
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case1MRow_67_bind)
              (Packed53.rangeOne case1MRow_68_bind))))
        (Packed53.rangeSplit 73
          (Packed53.rangeSplit 71
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case1MRow_69_bind)
              (Packed53.rangeOne case1MRow_70_bind))
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case1MRow_71_bind)
              (Packed53.rangeOne case1MRow_72_bind)))
          (Packed53.rangeSplit 75
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case1MRow_73_bind)
              (Packed53.rangeOne case1MRow_74_bind))
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case1MRow_75_bind)
              (Packed53.rangeOne case1MRow_76_bind)))))
      (Packed53.rangeSplit 85
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case1MRow_77_bind)
              (Packed53.rangeOne case1MRow_78_bind))
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case1MRow_79_bind)
              (Packed53.rangeOne case1MRow_80_bind)))
          (Packed53.rangeSplit 83
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case1MRow_81_bind)
              (Packed53.rangeOne case1MRow_82_bind))
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case1MRow_83_bind)
              (Packed53.rangeOne case1MRow_84_bind))))
        (Packed53.rangeSplit 89
          (Packed53.rangeSplit 87
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case1MRow_85_bind)
              (Packed53.rangeOne case1MRow_86_bind))
            (Packed53.rangeSplit 88
              (Packed53.rangeOne case1MRow_87_bind)
              (Packed53.rangeOne case1MRow_88_bind)))
          (Packed53.rangeSplit 91
            (Packed53.rangeSplit 90
              (Packed53.rangeOne case1MRow_89_bind)
              (Packed53.rangeOne case1MRow_90_bind))
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case1MRow_91_bind)
              (Packed53.rangeOne case1MRow_92_bind))))))
    (Packed53.rangeSplit 108
      (Packed53.rangeSplit 100
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case1MRow_93_bind)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case1MRow_94_bind)
              (Packed53.rangeOne case1MRow_95_bind)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case1MRow_96_bind)
              (Packed53.rangeOne case1MRow_97_bind))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case1MRow_98_bind)
              (Packed53.rangeOne case1MRow_99_bind))))
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeSplit 101
              (Packed53.rangeOne case1MRow_100_bind)
              (Packed53.rangeOne case1MRow_101_bind))
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case1MRow_102_bind)
              (Packed53.rangeOne case1MRow_103_bind)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case1MRow_104_bind)
              (Packed53.rangeOne case1MRow_105_bind))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case1MRow_106_bind)
              (Packed53.rangeOne case1MRow_107_bind)))))
      (Packed53.rangeSplit 116
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case1MRow_108_bind)
              (Packed53.rangeOne case1MRow_109_bind))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case1MRow_110_bind)
              (Packed53.rangeOne case1MRow_111_bind)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case1MRow_112_bind)
              (Packed53.rangeOne case1MRow_113_bind))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case1MRow_114_bind)
              (Packed53.rangeOne case1MRow_115_bind))))
        (Packed53.rangeSplit 120
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case1MRow_116_bind)
              (Packed53.rangeOne case1MRow_117_bind))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case1MRow_118_bind)
              (Packed53.rangeOne case1MRow_119_bind)))
          (Packed53.rangeSplit 122
            (Packed53.rangeSplit 121
              (Packed53.rangeOne case1MRow_120_bind)
              (Packed53.rangeOne case1MRow_121_bind))
            (Packed53.rangeSplit 123
              (Packed53.rangeOne case1MRow_122_bind)
              (Packed53.rangeOne case1MRow_123_bind)))))))

private theorem case1MRow_bind_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    case1MRows_2.getD (i - 124) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 155
    (Packed53.rangeSplit 139
      (Packed53.rangeSplit 131
        (Packed53.rangeSplit 127
          (Packed53.rangeSplit 125
            (Packed53.rangeOne case1MRow_124_bind)
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case1MRow_125_bind)
              (Packed53.rangeOne case1MRow_126_bind)))
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case1MRow_127_bind)
              (Packed53.rangeOne case1MRow_128_bind))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case1MRow_129_bind)
              (Packed53.rangeOne case1MRow_130_bind))))
        (Packed53.rangeSplit 135
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case1MRow_131_bind)
              (Packed53.rangeOne case1MRow_132_bind))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case1MRow_133_bind)
              (Packed53.rangeOne case1MRow_134_bind)))
          (Packed53.rangeSplit 137
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case1MRow_135_bind)
              (Packed53.rangeOne case1MRow_136_bind))
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case1MRow_137_bind)
              (Packed53.rangeOne case1MRow_138_bind)))))
      (Packed53.rangeSplit 147
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case1MRow_139_bind)
              (Packed53.rangeOne case1MRow_140_bind))
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case1MRow_141_bind)
              (Packed53.rangeOne case1MRow_142_bind)))
          (Packed53.rangeSplit 145
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case1MRow_143_bind)
              (Packed53.rangeOne case1MRow_144_bind))
            (Packed53.rangeSplit 146
              (Packed53.rangeOne case1MRow_145_bind)
              (Packed53.rangeOne case1MRow_146_bind))))
        (Packed53.rangeSplit 151
          (Packed53.rangeSplit 149
            (Packed53.rangeSplit 148
              (Packed53.rangeOne case1MRow_147_bind)
              (Packed53.rangeOne case1MRow_148_bind))
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case1MRow_149_bind)
              (Packed53.rangeOne case1MRow_150_bind)))
          (Packed53.rangeSplit 153
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case1MRow_151_bind)
              (Packed53.rangeOne case1MRow_152_bind))
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case1MRow_153_bind)
              (Packed53.rangeOne case1MRow_154_bind))))))
    (Packed53.rangeSplit 170
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 158
          (Packed53.rangeSplit 156
            (Packed53.rangeOne case1MRow_155_bind)
            (Packed53.rangeSplit 157
              (Packed53.rangeOne case1MRow_156_bind)
              (Packed53.rangeOne case1MRow_157_bind)))
          (Packed53.rangeSplit 160
            (Packed53.rangeSplit 159
              (Packed53.rangeOne case1MRow_158_bind)
              (Packed53.rangeOne case1MRow_159_bind))
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case1MRow_160_bind)
              (Packed53.rangeOne case1MRow_161_bind))))
        (Packed53.rangeSplit 166
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case1MRow_162_bind)
              (Packed53.rangeOne case1MRow_163_bind))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case1MRow_164_bind)
              (Packed53.rangeOne case1MRow_165_bind)))
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case1MRow_166_bind)
              (Packed53.rangeOne case1MRow_167_bind))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case1MRow_168_bind)
              (Packed53.rangeOne case1MRow_169_bind)))))
      (Packed53.rangeSplit 178
        (Packed53.rangeSplit 174
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case1MRow_170_bind)
              (Packed53.rangeOne case1MRow_171_bind))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case1MRow_172_bind)
              (Packed53.rangeOne case1MRow_173_bind)))
          (Packed53.rangeSplit 176
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case1MRow_174_bind)
              (Packed53.rangeOne case1MRow_175_bind))
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case1MRow_176_bind)
              (Packed53.rangeOne case1MRow_177_bind))))
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 180
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case1MRow_178_bind)
              (Packed53.rangeOne case1MRow_179_bind))
            (Packed53.rangeSplit 181
              (Packed53.rangeOne case1MRow_180_bind)
              (Packed53.rangeOne case1MRow_181_bind)))
          (Packed53.rangeSplit 184
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case1MRow_182_bind)
              (Packed53.rangeOne case1MRow_183_bind))
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case1MRow_184_bind)
              (Packed53.rangeOne case1MRow_185_bind)))))))

private theorem case1MRow_bind_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    case1MRows_3.getD (i - 186) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 217
    (Packed53.rangeSplit 201
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 189
          (Packed53.rangeSplit 187
            (Packed53.rangeOne case1MRow_186_bind)
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case1MRow_187_bind)
              (Packed53.rangeOne case1MRow_188_bind)))
          (Packed53.rangeSplit 191
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case1MRow_189_bind)
              (Packed53.rangeOne case1MRow_190_bind))
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case1MRow_191_bind)
              (Packed53.rangeOne case1MRow_192_bind))))
        (Packed53.rangeSplit 197
          (Packed53.rangeSplit 195
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case1MRow_193_bind)
              (Packed53.rangeOne case1MRow_194_bind))
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case1MRow_195_bind)
              (Packed53.rangeOne case1MRow_196_bind)))
          (Packed53.rangeSplit 199
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case1MRow_197_bind)
              (Packed53.rangeOne case1MRow_198_bind))
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case1MRow_199_bind)
              (Packed53.rangeOne case1MRow_200_bind)))))
      (Packed53.rangeSplit 209
        (Packed53.rangeSplit 205
          (Packed53.rangeSplit 203
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case1MRow_201_bind)
              (Packed53.rangeOne case1MRow_202_bind))
            (Packed53.rangeSplit 204
              (Packed53.rangeOne case1MRow_203_bind)
              (Packed53.rangeOne case1MRow_204_bind)))
          (Packed53.rangeSplit 207
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case1MRow_205_bind)
              (Packed53.rangeOne case1MRow_206_bind))
            (Packed53.rangeSplit 208
              (Packed53.rangeOne case1MRow_207_bind)
              (Packed53.rangeOne case1MRow_208_bind))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeSplit 210
              (Packed53.rangeOne case1MRow_209_bind)
              (Packed53.rangeOne case1MRow_210_bind))
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case1MRow_211_bind)
              (Packed53.rangeOne case1MRow_212_bind)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case1MRow_213_bind)
              (Packed53.rangeOne case1MRow_214_bind))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case1MRow_215_bind)
              (Packed53.rangeOne case1MRow_216_bind))))))
    (Packed53.rangeSplit 232
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case1MRow_217_bind)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case1MRow_218_bind)
              (Packed53.rangeOne case1MRow_219_bind)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case1MRow_220_bind)
              (Packed53.rangeOne case1MRow_221_bind))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case1MRow_222_bind)
              (Packed53.rangeOne case1MRow_223_bind))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case1MRow_224_bind)
              (Packed53.rangeOne case1MRow_225_bind))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case1MRow_226_bind)
              (Packed53.rangeOne case1MRow_227_bind)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case1MRow_228_bind)
              (Packed53.rangeOne case1MRow_229_bind))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case1MRow_230_bind)
              (Packed53.rangeOne case1MRow_231_bind)))))
      (Packed53.rangeSplit 240
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case1MRow_232_bind)
              (Packed53.rangeOne case1MRow_233_bind))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case1MRow_234_bind)
              (Packed53.rangeOne case1MRow_235_bind)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case1MRow_236_bind)
              (Packed53.rangeOne case1MRow_237_bind))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case1MRow_238_bind)
              (Packed53.rangeOne case1MRow_239_bind))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case1MRow_240_bind)
              (Packed53.rangeOne case1MRow_241_bind))
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case1MRow_242_bind)
              (Packed53.rangeOne case1MRow_243_bind)))
          (Packed53.rangeSplit 246
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case1MRow_244_bind)
              (Packed53.rangeOne case1MRow_245_bind))
            (Packed53.rangeSplit 247
              (Packed53.rangeOne case1MRow_246_bind)
              (Packed53.rangeOne case1MRow_247_bind)))))))

private theorem case1MRow_bind_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    case1MRows_4.getD (i - 248) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 279
    (Packed53.rangeSplit 263
      (Packed53.rangeSplit 255
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeOne case1MRow_248_bind)
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case1MRow_249_bind)
              (Packed53.rangeOne case1MRow_250_bind)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case1MRow_251_bind)
              (Packed53.rangeOne case1MRow_252_bind))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case1MRow_253_bind)
              (Packed53.rangeOne case1MRow_254_bind))))
        (Packed53.rangeSplit 259
          (Packed53.rangeSplit 257
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case1MRow_255_bind)
              (Packed53.rangeOne case1MRow_256_bind))
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case1MRow_257_bind)
              (Packed53.rangeOne case1MRow_258_bind)))
          (Packed53.rangeSplit 261
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case1MRow_259_bind)
              (Packed53.rangeOne case1MRow_260_bind))
            (Packed53.rangeSplit 262
              (Packed53.rangeOne case1MRow_261_bind)
              (Packed53.rangeOne case1MRow_262_bind)))))
      (Packed53.rangeSplit 271
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeSplit 264
              (Packed53.rangeOne case1MRow_263_bind)
              (Packed53.rangeOne case1MRow_264_bind))
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case1MRow_265_bind)
              (Packed53.rangeOne case1MRow_266_bind)))
          (Packed53.rangeSplit 269
            (Packed53.rangeSplit 268
              (Packed53.rangeOne case1MRow_267_bind)
              (Packed53.rangeOne case1MRow_268_bind))
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case1MRow_269_bind)
              (Packed53.rangeOne case1MRow_270_bind))))
        (Packed53.rangeSplit 275
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case1MRow_271_bind)
              (Packed53.rangeOne case1MRow_272_bind))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case1MRow_273_bind)
              (Packed53.rangeOne case1MRow_274_bind)))
          (Packed53.rangeSplit 277
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case1MRow_275_bind)
              (Packed53.rangeOne case1MRow_276_bind))
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case1MRow_277_bind)
              (Packed53.rangeOne case1MRow_278_bind))))))
    (Packed53.rangeSplit 294
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 282
          (Packed53.rangeSplit 280
            (Packed53.rangeOne case1MRow_279_bind)
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case1MRow_280_bind)
              (Packed53.rangeOne case1MRow_281_bind)))
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case1MRow_282_bind)
              (Packed53.rangeOne case1MRow_283_bind))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case1MRow_284_bind)
              (Packed53.rangeOne case1MRow_285_bind))))
        (Packed53.rangeSplit 290
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case1MRow_286_bind)
              (Packed53.rangeOne case1MRow_287_bind))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case1MRow_288_bind)
              (Packed53.rangeOne case1MRow_289_bind)))
          (Packed53.rangeSplit 292
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case1MRow_290_bind)
              (Packed53.rangeOne case1MRow_291_bind))
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case1MRow_292_bind)
              (Packed53.rangeOne case1MRow_293_bind)))))
      (Packed53.rangeSplit 302
        (Packed53.rangeSplit 298
          (Packed53.rangeSplit 296
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case1MRow_294_bind)
              (Packed53.rangeOne case1MRow_295_bind))
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case1MRow_296_bind)
              (Packed53.rangeOne case1MRow_297_bind)))
          (Packed53.rangeSplit 300
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case1MRow_298_bind)
              (Packed53.rangeOne case1MRow_299_bind))
            (Packed53.rangeSplit 301
              (Packed53.rangeOne case1MRow_300_bind)
              (Packed53.rangeOne case1MRow_301_bind))))
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeSplit 303
              (Packed53.rangeOne case1MRow_302_bind)
              (Packed53.rangeOne case1MRow_303_bind))
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case1MRow_304_bind)
              (Packed53.rangeOne case1MRow_305_bind)))
          (Packed53.rangeSplit 308
            (Packed53.rangeSplit 307
              (Packed53.rangeOne case1MRow_306_bind)
              (Packed53.rangeOne case1MRow_307_bind))
            (Packed53.rangeSplit 309
              (Packed53.rangeOne case1MRow_308_bind)
              (Packed53.rangeOne case1MRow_309_bind)))))))

private theorem case1MRow_bind_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 367) :
    case1MRows_5.getD (i - 310) [] =
      (case1Low.take 367).map (entryMod53 1009 15 7 (case1Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 338
    (Packed53.rangeSplit 324
      (Packed53.rangeSplit 317
        (Packed53.rangeSplit 313
          (Packed53.rangeSplit 311
            (Packed53.rangeOne case1MRow_310_bind)
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case1MRow_311_bind)
              (Packed53.rangeOne case1MRow_312_bind)))
          (Packed53.rangeSplit 315
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case1MRow_313_bind)
              (Packed53.rangeOne case1MRow_314_bind))
            (Packed53.rangeSplit 316
              (Packed53.rangeOne case1MRow_315_bind)
              (Packed53.rangeOne case1MRow_316_bind))))
        (Packed53.rangeSplit 320
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case1MRow_317_bind)
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case1MRow_318_bind)
              (Packed53.rangeOne case1MRow_319_bind)))
          (Packed53.rangeSplit 322
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case1MRow_320_bind)
              (Packed53.rangeOne case1MRow_321_bind))
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case1MRow_322_bind)
              (Packed53.rangeOne case1MRow_323_bind)))))
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 327
          (Packed53.rangeSplit 325
            (Packed53.rangeOne case1MRow_324_bind)
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case1MRow_325_bind)
              (Packed53.rangeOne case1MRow_326_bind)))
          (Packed53.rangeSplit 329
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case1MRow_327_bind)
              (Packed53.rangeOne case1MRow_328_bind))
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case1MRow_329_bind)
              (Packed53.rangeOne case1MRow_330_bind))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case1MRow_331_bind)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case1MRow_332_bind)
              (Packed53.rangeOne case1MRow_333_bind)))
          (Packed53.rangeSplit 336
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case1MRow_334_bind)
              (Packed53.rangeOne case1MRow_335_bind))
            (Packed53.rangeSplit 337
              (Packed53.rangeOne case1MRow_336_bind)
              (Packed53.rangeOne case1MRow_337_bind))))))
    (Packed53.rangeSplit 352
      (Packed53.rangeSplit 345
        (Packed53.rangeSplit 341
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case1MRow_338_bind)
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case1MRow_339_bind)
              (Packed53.rangeOne case1MRow_340_bind)))
          (Packed53.rangeSplit 343
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case1MRow_341_bind)
              (Packed53.rangeOne case1MRow_342_bind))
            (Packed53.rangeSplit 344
              (Packed53.rangeOne case1MRow_343_bind)
              (Packed53.rangeOne case1MRow_344_bind))))
        (Packed53.rangeSplit 348
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case1MRow_345_bind)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case1MRow_346_bind)
              (Packed53.rangeOne case1MRow_347_bind)))
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case1MRow_348_bind)
              (Packed53.rangeOne case1MRow_349_bind))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case1MRow_350_bind)
              (Packed53.rangeOne case1MRow_351_bind)))))
      (Packed53.rangeSplit 359
        (Packed53.rangeSplit 355
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case1MRow_352_bind)
            (Packed53.rangeSplit 354
              (Packed53.rangeOne case1MRow_353_bind)
              (Packed53.rangeOne case1MRow_354_bind)))
          (Packed53.rangeSplit 357
            (Packed53.rangeSplit 356
              (Packed53.rangeOne case1MRow_355_bind)
              (Packed53.rangeOne case1MRow_356_bind))
            (Packed53.rangeSplit 358
              (Packed53.rangeOne case1MRow_357_bind)
              (Packed53.rangeOne case1MRow_358_bind))))
        (Packed53.rangeSplit 363
          (Packed53.rangeSplit 361
            (Packed53.rangeSplit 360
              (Packed53.rangeOne case1MRow_359_bind)
              (Packed53.rangeOne case1MRow_360_bind))
            (Packed53.rangeSplit 362
              (Packed53.rangeOne case1MRow_361_bind)
              (Packed53.rangeOne case1MRow_362_bind)))
          (Packed53.rangeSplit 365
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case1MRow_363_bind)
              (Packed53.rangeOne case1MRow_364_bind))
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case1MRow_365_bind)
              (Packed53.rangeOne case1MRow_366_bind)))))))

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
  revert i
  exact (Packed53.rangeSplit 31
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case1Row_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case1Row_1_ok)
              (Packed53.rangeOne case1Row_2_ok)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case1Row_3_ok)
              (Packed53.rangeOne case1Row_4_ok))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case1Row_5_ok)
              (Packed53.rangeOne case1Row_6_ok))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case1Row_7_ok)
              (Packed53.rangeOne case1Row_8_ok))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case1Row_9_ok)
              (Packed53.rangeOne case1Row_10_ok)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case1Row_11_ok)
              (Packed53.rangeOne case1Row_12_ok))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case1Row_13_ok)
              (Packed53.rangeOne case1Row_14_ok)))))
      (Packed53.rangeSplit 23
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case1Row_15_ok)
              (Packed53.rangeOne case1Row_16_ok))
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case1Row_17_ok)
              (Packed53.rangeOne case1Row_18_ok)))
          (Packed53.rangeSplit 21
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case1Row_19_ok)
              (Packed53.rangeOne case1Row_20_ok))
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case1Row_21_ok)
              (Packed53.rangeOne case1Row_22_ok))))
        (Packed53.rangeSplit 27
          (Packed53.rangeSplit 25
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case1Row_23_ok)
              (Packed53.rangeOne case1Row_24_ok))
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case1Row_25_ok)
              (Packed53.rangeOne case1Row_26_ok)))
          (Packed53.rangeSplit 29
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case1Row_27_ok)
              (Packed53.rangeOne case1Row_28_ok))
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case1Row_29_ok)
              (Packed53.rangeOne case1Row_30_ok))))))
    (Packed53.rangeSplit 46
      (Packed53.rangeSplit 38
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case1Row_31_ok)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case1Row_32_ok)
              (Packed53.rangeOne case1Row_33_ok)))
          (Packed53.rangeSplit 36
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case1Row_34_ok)
              (Packed53.rangeOne case1Row_35_ok))
            (Packed53.rangeSplit 37
              (Packed53.rangeOne case1Row_36_ok)
              (Packed53.rangeOne case1Row_37_ok))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case1Row_38_ok)
              (Packed53.rangeOne case1Row_39_ok))
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case1Row_40_ok)
              (Packed53.rangeOne case1Row_41_ok)))
          (Packed53.rangeSplit 44
            (Packed53.rangeSplit 43
              (Packed53.rangeOne case1Row_42_ok)
              (Packed53.rangeOne case1Row_43_ok))
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case1Row_44_ok)
              (Packed53.rangeOne case1Row_45_ok)))))
      (Packed53.rangeSplit 54
        (Packed53.rangeSplit 50
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case1Row_46_ok)
              (Packed53.rangeOne case1Row_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case1Row_48_ok)
              (Packed53.rangeOne case1Row_49_ok)))
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case1Row_50_ok)
              (Packed53.rangeOne case1Row_51_ok))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case1Row_52_ok)
              (Packed53.rangeOne case1Row_53_ok))))
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case1Row_54_ok)
              (Packed53.rangeOne case1Row_55_ok))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case1Row_56_ok)
              (Packed53.rangeOne case1Row_57_ok)))
          (Packed53.rangeSplit 60
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case1Row_58_ok)
              (Packed53.rangeOne case1Row_59_ok))
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case1Row_60_ok)
              (Packed53.rangeOne case1Row_61_ok)))))))

private theorem case1Row_ok_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_1.getD (i - 62) []) case1NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 93
    (Packed53.rangeSplit 77
      (Packed53.rangeSplit 69
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case1Row_62_ok)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case1Row_63_ok)
              (Packed53.rangeOne case1Row_64_ok)))
          (Packed53.rangeSplit 67
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case1Row_65_ok)
              (Packed53.rangeOne case1Row_66_ok))
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case1Row_67_ok)
              (Packed53.rangeOne case1Row_68_ok))))
        (Packed53.rangeSplit 73
          (Packed53.rangeSplit 71
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case1Row_69_ok)
              (Packed53.rangeOne case1Row_70_ok))
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case1Row_71_ok)
              (Packed53.rangeOne case1Row_72_ok)))
          (Packed53.rangeSplit 75
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case1Row_73_ok)
              (Packed53.rangeOne case1Row_74_ok))
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case1Row_75_ok)
              (Packed53.rangeOne case1Row_76_ok)))))
      (Packed53.rangeSplit 85
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case1Row_77_ok)
              (Packed53.rangeOne case1Row_78_ok))
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case1Row_79_ok)
              (Packed53.rangeOne case1Row_80_ok)))
          (Packed53.rangeSplit 83
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case1Row_81_ok)
              (Packed53.rangeOne case1Row_82_ok))
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case1Row_83_ok)
              (Packed53.rangeOne case1Row_84_ok))))
        (Packed53.rangeSplit 89
          (Packed53.rangeSplit 87
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case1Row_85_ok)
              (Packed53.rangeOne case1Row_86_ok))
            (Packed53.rangeSplit 88
              (Packed53.rangeOne case1Row_87_ok)
              (Packed53.rangeOne case1Row_88_ok)))
          (Packed53.rangeSplit 91
            (Packed53.rangeSplit 90
              (Packed53.rangeOne case1Row_89_ok)
              (Packed53.rangeOne case1Row_90_ok))
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case1Row_91_ok)
              (Packed53.rangeOne case1Row_92_ok))))))
    (Packed53.rangeSplit 108
      (Packed53.rangeSplit 100
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case1Row_93_ok)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case1Row_94_ok)
              (Packed53.rangeOne case1Row_95_ok)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case1Row_96_ok)
              (Packed53.rangeOne case1Row_97_ok))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case1Row_98_ok)
              (Packed53.rangeOne case1Row_99_ok))))
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeSplit 101
              (Packed53.rangeOne case1Row_100_ok)
              (Packed53.rangeOne case1Row_101_ok))
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case1Row_102_ok)
              (Packed53.rangeOne case1Row_103_ok)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case1Row_104_ok)
              (Packed53.rangeOne case1Row_105_ok))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case1Row_106_ok)
              (Packed53.rangeOne case1Row_107_ok)))))
      (Packed53.rangeSplit 116
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case1Row_108_ok)
              (Packed53.rangeOne case1Row_109_ok))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case1Row_110_ok)
              (Packed53.rangeOne case1Row_111_ok)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case1Row_112_ok)
              (Packed53.rangeOne case1Row_113_ok))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case1Row_114_ok)
              (Packed53.rangeOne case1Row_115_ok))))
        (Packed53.rangeSplit 120
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case1Row_116_ok)
              (Packed53.rangeOne case1Row_117_ok))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case1Row_118_ok)
              (Packed53.rangeOne case1Row_119_ok)))
          (Packed53.rangeSplit 122
            (Packed53.rangeSplit 121
              (Packed53.rangeOne case1Row_120_ok)
              (Packed53.rangeOne case1Row_121_ok))
            (Packed53.rangeSplit 123
              (Packed53.rangeOne case1Row_122_ok)
              (Packed53.rangeOne case1Row_123_ok)))))))

private theorem case1Row_ok_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_2.getD (i - 124) []) case1NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 155
    (Packed53.rangeSplit 139
      (Packed53.rangeSplit 131
        (Packed53.rangeSplit 127
          (Packed53.rangeSplit 125
            (Packed53.rangeOne case1Row_124_ok)
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case1Row_125_ok)
              (Packed53.rangeOne case1Row_126_ok)))
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case1Row_127_ok)
              (Packed53.rangeOne case1Row_128_ok))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case1Row_129_ok)
              (Packed53.rangeOne case1Row_130_ok))))
        (Packed53.rangeSplit 135
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case1Row_131_ok)
              (Packed53.rangeOne case1Row_132_ok))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case1Row_133_ok)
              (Packed53.rangeOne case1Row_134_ok)))
          (Packed53.rangeSplit 137
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case1Row_135_ok)
              (Packed53.rangeOne case1Row_136_ok))
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case1Row_137_ok)
              (Packed53.rangeOne case1Row_138_ok)))))
      (Packed53.rangeSplit 147
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case1Row_139_ok)
              (Packed53.rangeOne case1Row_140_ok))
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case1Row_141_ok)
              (Packed53.rangeOne case1Row_142_ok)))
          (Packed53.rangeSplit 145
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case1Row_143_ok)
              (Packed53.rangeOne case1Row_144_ok))
            (Packed53.rangeSplit 146
              (Packed53.rangeOne case1Row_145_ok)
              (Packed53.rangeOne case1Row_146_ok))))
        (Packed53.rangeSplit 151
          (Packed53.rangeSplit 149
            (Packed53.rangeSplit 148
              (Packed53.rangeOne case1Row_147_ok)
              (Packed53.rangeOne case1Row_148_ok))
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case1Row_149_ok)
              (Packed53.rangeOne case1Row_150_ok)))
          (Packed53.rangeSplit 153
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case1Row_151_ok)
              (Packed53.rangeOne case1Row_152_ok))
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case1Row_153_ok)
              (Packed53.rangeOne case1Row_154_ok))))))
    (Packed53.rangeSplit 170
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 158
          (Packed53.rangeSplit 156
            (Packed53.rangeOne case1Row_155_ok)
            (Packed53.rangeSplit 157
              (Packed53.rangeOne case1Row_156_ok)
              (Packed53.rangeOne case1Row_157_ok)))
          (Packed53.rangeSplit 160
            (Packed53.rangeSplit 159
              (Packed53.rangeOne case1Row_158_ok)
              (Packed53.rangeOne case1Row_159_ok))
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case1Row_160_ok)
              (Packed53.rangeOne case1Row_161_ok))))
        (Packed53.rangeSplit 166
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case1Row_162_ok)
              (Packed53.rangeOne case1Row_163_ok))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case1Row_164_ok)
              (Packed53.rangeOne case1Row_165_ok)))
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case1Row_166_ok)
              (Packed53.rangeOne case1Row_167_ok))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case1Row_168_ok)
              (Packed53.rangeOne case1Row_169_ok)))))
      (Packed53.rangeSplit 178
        (Packed53.rangeSplit 174
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case1Row_170_ok)
              (Packed53.rangeOne case1Row_171_ok))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case1Row_172_ok)
              (Packed53.rangeOne case1Row_173_ok)))
          (Packed53.rangeSplit 176
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case1Row_174_ok)
              (Packed53.rangeOne case1Row_175_ok))
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case1Row_176_ok)
              (Packed53.rangeOne case1Row_177_ok))))
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 180
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case1Row_178_ok)
              (Packed53.rangeOne case1Row_179_ok))
            (Packed53.rangeSplit 181
              (Packed53.rangeOne case1Row_180_ok)
              (Packed53.rangeOne case1Row_181_ok)))
          (Packed53.rangeSplit 184
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case1Row_182_ok)
              (Packed53.rangeOne case1Row_183_ok))
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case1Row_184_ok)
              (Packed53.rangeOne case1Row_185_ok)))))))

private theorem case1Row_ok_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_3.getD (i - 186) []) case1NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 217
    (Packed53.rangeSplit 201
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 189
          (Packed53.rangeSplit 187
            (Packed53.rangeOne case1Row_186_ok)
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case1Row_187_ok)
              (Packed53.rangeOne case1Row_188_ok)))
          (Packed53.rangeSplit 191
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case1Row_189_ok)
              (Packed53.rangeOne case1Row_190_ok))
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case1Row_191_ok)
              (Packed53.rangeOne case1Row_192_ok))))
        (Packed53.rangeSplit 197
          (Packed53.rangeSplit 195
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case1Row_193_ok)
              (Packed53.rangeOne case1Row_194_ok))
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case1Row_195_ok)
              (Packed53.rangeOne case1Row_196_ok)))
          (Packed53.rangeSplit 199
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case1Row_197_ok)
              (Packed53.rangeOne case1Row_198_ok))
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case1Row_199_ok)
              (Packed53.rangeOne case1Row_200_ok)))))
      (Packed53.rangeSplit 209
        (Packed53.rangeSplit 205
          (Packed53.rangeSplit 203
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case1Row_201_ok)
              (Packed53.rangeOne case1Row_202_ok))
            (Packed53.rangeSplit 204
              (Packed53.rangeOne case1Row_203_ok)
              (Packed53.rangeOne case1Row_204_ok)))
          (Packed53.rangeSplit 207
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case1Row_205_ok)
              (Packed53.rangeOne case1Row_206_ok))
            (Packed53.rangeSplit 208
              (Packed53.rangeOne case1Row_207_ok)
              (Packed53.rangeOne case1Row_208_ok))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeSplit 210
              (Packed53.rangeOne case1Row_209_ok)
              (Packed53.rangeOne case1Row_210_ok))
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case1Row_211_ok)
              (Packed53.rangeOne case1Row_212_ok)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case1Row_213_ok)
              (Packed53.rangeOne case1Row_214_ok))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case1Row_215_ok)
              (Packed53.rangeOne case1Row_216_ok))))))
    (Packed53.rangeSplit 232
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case1Row_217_ok)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case1Row_218_ok)
              (Packed53.rangeOne case1Row_219_ok)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case1Row_220_ok)
              (Packed53.rangeOne case1Row_221_ok))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case1Row_222_ok)
              (Packed53.rangeOne case1Row_223_ok))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case1Row_224_ok)
              (Packed53.rangeOne case1Row_225_ok))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case1Row_226_ok)
              (Packed53.rangeOne case1Row_227_ok)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case1Row_228_ok)
              (Packed53.rangeOne case1Row_229_ok))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case1Row_230_ok)
              (Packed53.rangeOne case1Row_231_ok)))))
      (Packed53.rangeSplit 240
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case1Row_232_ok)
              (Packed53.rangeOne case1Row_233_ok))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case1Row_234_ok)
              (Packed53.rangeOne case1Row_235_ok)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case1Row_236_ok)
              (Packed53.rangeOne case1Row_237_ok))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case1Row_238_ok)
              (Packed53.rangeOne case1Row_239_ok))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case1Row_240_ok)
              (Packed53.rangeOne case1Row_241_ok))
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case1Row_242_ok)
              (Packed53.rangeOne case1Row_243_ok)))
          (Packed53.rangeSplit 246
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case1Row_244_ok)
              (Packed53.rangeOne case1Row_245_ok))
            (Packed53.rangeSplit 247
              (Packed53.rangeOne case1Row_246_ok)
              (Packed53.rangeOne case1Row_247_ok)))))))

private theorem case1Row_ok_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_4.getD (i - 248) []) case1NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 279
    (Packed53.rangeSplit 263
      (Packed53.rangeSplit 255
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeOne case1Row_248_ok)
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case1Row_249_ok)
              (Packed53.rangeOne case1Row_250_ok)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case1Row_251_ok)
              (Packed53.rangeOne case1Row_252_ok))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case1Row_253_ok)
              (Packed53.rangeOne case1Row_254_ok))))
        (Packed53.rangeSplit 259
          (Packed53.rangeSplit 257
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case1Row_255_ok)
              (Packed53.rangeOne case1Row_256_ok))
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case1Row_257_ok)
              (Packed53.rangeOne case1Row_258_ok)))
          (Packed53.rangeSplit 261
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case1Row_259_ok)
              (Packed53.rangeOne case1Row_260_ok))
            (Packed53.rangeSplit 262
              (Packed53.rangeOne case1Row_261_ok)
              (Packed53.rangeOne case1Row_262_ok)))))
      (Packed53.rangeSplit 271
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeSplit 264
              (Packed53.rangeOne case1Row_263_ok)
              (Packed53.rangeOne case1Row_264_ok))
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case1Row_265_ok)
              (Packed53.rangeOne case1Row_266_ok)))
          (Packed53.rangeSplit 269
            (Packed53.rangeSplit 268
              (Packed53.rangeOne case1Row_267_ok)
              (Packed53.rangeOne case1Row_268_ok))
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case1Row_269_ok)
              (Packed53.rangeOne case1Row_270_ok))))
        (Packed53.rangeSplit 275
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case1Row_271_ok)
              (Packed53.rangeOne case1Row_272_ok))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case1Row_273_ok)
              (Packed53.rangeOne case1Row_274_ok)))
          (Packed53.rangeSplit 277
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case1Row_275_ok)
              (Packed53.rangeOne case1Row_276_ok))
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case1Row_277_ok)
              (Packed53.rangeOne case1Row_278_ok))))))
    (Packed53.rangeSplit 294
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 282
          (Packed53.rangeSplit 280
            (Packed53.rangeOne case1Row_279_ok)
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case1Row_280_ok)
              (Packed53.rangeOne case1Row_281_ok)))
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case1Row_282_ok)
              (Packed53.rangeOne case1Row_283_ok))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case1Row_284_ok)
              (Packed53.rangeOne case1Row_285_ok))))
        (Packed53.rangeSplit 290
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case1Row_286_ok)
              (Packed53.rangeOne case1Row_287_ok))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case1Row_288_ok)
              (Packed53.rangeOne case1Row_289_ok)))
          (Packed53.rangeSplit 292
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case1Row_290_ok)
              (Packed53.rangeOne case1Row_291_ok))
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case1Row_292_ok)
              (Packed53.rangeOne case1Row_293_ok)))))
      (Packed53.rangeSplit 302
        (Packed53.rangeSplit 298
          (Packed53.rangeSplit 296
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case1Row_294_ok)
              (Packed53.rangeOne case1Row_295_ok))
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case1Row_296_ok)
              (Packed53.rangeOne case1Row_297_ok)))
          (Packed53.rangeSplit 300
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case1Row_298_ok)
              (Packed53.rangeOne case1Row_299_ok))
            (Packed53.rangeSplit 301
              (Packed53.rangeOne case1Row_300_ok)
              (Packed53.rangeOne case1Row_301_ok))))
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeSplit 303
              (Packed53.rangeOne case1Row_302_ok)
              (Packed53.rangeOne case1Row_303_ok))
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case1Row_304_ok)
              (Packed53.rangeOne case1Row_305_ok)))
          (Packed53.rangeSplit 308
            (Packed53.rangeSplit 307
              (Packed53.rangeOne case1Row_306_ok)
              (Packed53.rangeOne case1Row_307_ok))
            (Packed53.rangeSplit 309
              (Packed53.rangeOne case1Row_308_ok)
              (Packed53.rangeOne case1Row_309_ok)))))))

private theorem case1Row_ok_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 367) :
    checkLimbs 1009 367 i 0 (spComb 0 (case1MRows_5.getD (i - 310) []) case1NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 338
    (Packed53.rangeSplit 324
      (Packed53.rangeSplit 317
        (Packed53.rangeSplit 313
          (Packed53.rangeSplit 311
            (Packed53.rangeOne case1Row_310_ok)
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case1Row_311_ok)
              (Packed53.rangeOne case1Row_312_ok)))
          (Packed53.rangeSplit 315
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case1Row_313_ok)
              (Packed53.rangeOne case1Row_314_ok))
            (Packed53.rangeSplit 316
              (Packed53.rangeOne case1Row_315_ok)
              (Packed53.rangeOne case1Row_316_ok))))
        (Packed53.rangeSplit 320
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case1Row_317_ok)
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case1Row_318_ok)
              (Packed53.rangeOne case1Row_319_ok)))
          (Packed53.rangeSplit 322
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case1Row_320_ok)
              (Packed53.rangeOne case1Row_321_ok))
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case1Row_322_ok)
              (Packed53.rangeOne case1Row_323_ok)))))
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 327
          (Packed53.rangeSplit 325
            (Packed53.rangeOne case1Row_324_ok)
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case1Row_325_ok)
              (Packed53.rangeOne case1Row_326_ok)))
          (Packed53.rangeSplit 329
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case1Row_327_ok)
              (Packed53.rangeOne case1Row_328_ok))
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case1Row_329_ok)
              (Packed53.rangeOne case1Row_330_ok))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case1Row_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case1Row_332_ok)
              (Packed53.rangeOne case1Row_333_ok)))
          (Packed53.rangeSplit 336
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case1Row_334_ok)
              (Packed53.rangeOne case1Row_335_ok))
            (Packed53.rangeSplit 337
              (Packed53.rangeOne case1Row_336_ok)
              (Packed53.rangeOne case1Row_337_ok))))))
    (Packed53.rangeSplit 352
      (Packed53.rangeSplit 345
        (Packed53.rangeSplit 341
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case1Row_338_ok)
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case1Row_339_ok)
              (Packed53.rangeOne case1Row_340_ok)))
          (Packed53.rangeSplit 343
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case1Row_341_ok)
              (Packed53.rangeOne case1Row_342_ok))
            (Packed53.rangeSplit 344
              (Packed53.rangeOne case1Row_343_ok)
              (Packed53.rangeOne case1Row_344_ok))))
        (Packed53.rangeSplit 348
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case1Row_345_ok)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case1Row_346_ok)
              (Packed53.rangeOne case1Row_347_ok)))
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case1Row_348_ok)
              (Packed53.rangeOne case1Row_349_ok))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case1Row_350_ok)
              (Packed53.rangeOne case1Row_351_ok)))))
      (Packed53.rangeSplit 359
        (Packed53.rangeSplit 355
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case1Row_352_ok)
            (Packed53.rangeSplit 354
              (Packed53.rangeOne case1Row_353_ok)
              (Packed53.rangeOne case1Row_354_ok)))
          (Packed53.rangeSplit 357
            (Packed53.rangeSplit 356
              (Packed53.rangeOne case1Row_355_ok)
              (Packed53.rangeOne case1Row_356_ok))
            (Packed53.rangeSplit 358
              (Packed53.rangeOne case1Row_357_ok)
              (Packed53.rangeOne case1Row_358_ok))))
        (Packed53.rangeSplit 363
          (Packed53.rangeSplit 361
            (Packed53.rangeSplit 360
              (Packed53.rangeOne case1Row_359_ok)
              (Packed53.rangeOne case1Row_360_ok))
            (Packed53.rangeSplit 362
              (Packed53.rangeOne case1Row_361_ok)
              (Packed53.rangeOne case1Row_362_ok)))
          (Packed53.rangeSplit 365
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case1Row_363_ok)
              (Packed53.rangeOne case1Row_364_ok))
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case1Row_365_ok)
              (Packed53.rangeOne case1Row_366_ok)))))))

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
