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
  revert i
  exact (Packed53.rangeSplit 29
    (Packed53.rangeSplit 14
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case11NBound_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case11NBound_1_ok)
              (Packed53.rangeOne case11NBound_2_ok)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case11NBound_3_ok)
              (Packed53.rangeOne case11NBound_4_ok))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case11NBound_5_ok)
              (Packed53.rangeOne case11NBound_6_ok))))
        (Packed53.rangeSplit 10
          (Packed53.rangeSplit 8
            (Packed53.rangeOne case11NBound_7_ok)
            (Packed53.rangeSplit 9
              (Packed53.rangeOne case11NBound_8_ok)
              (Packed53.rangeOne case11NBound_9_ok)))
          (Packed53.rangeSplit 12
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case11NBound_10_ok)
              (Packed53.rangeOne case11NBound_11_ok))
            (Packed53.rangeSplit 13
              (Packed53.rangeOne case11NBound_12_ok)
              (Packed53.rangeOne case11NBound_13_ok)))))
      (Packed53.rangeSplit 21
        (Packed53.rangeSplit 17
          (Packed53.rangeSplit 15
            (Packed53.rangeOne case11NBound_14_ok)
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case11NBound_15_ok)
              (Packed53.rangeOne case11NBound_16_ok)))
          (Packed53.rangeSplit 19
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case11NBound_17_ok)
              (Packed53.rangeOne case11NBound_18_ok))
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case11NBound_19_ok)
              (Packed53.rangeOne case11NBound_20_ok))))
        (Packed53.rangeSplit 25
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case11NBound_21_ok)
              (Packed53.rangeOne case11NBound_22_ok))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case11NBound_23_ok)
              (Packed53.rangeOne case11NBound_24_ok)))
          (Packed53.rangeSplit 27
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case11NBound_25_ok)
              (Packed53.rangeOne case11NBound_26_ok))
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case11NBound_27_ok)
              (Packed53.rangeOne case11NBound_28_ok))))))
    (Packed53.rangeSplit 43
      (Packed53.rangeSplit 36
        (Packed53.rangeSplit 32
          (Packed53.rangeSplit 30
            (Packed53.rangeOne case11NBound_29_ok)
            (Packed53.rangeSplit 31
              (Packed53.rangeOne case11NBound_30_ok)
              (Packed53.rangeOne case11NBound_31_ok)))
          (Packed53.rangeSplit 34
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case11NBound_32_ok)
              (Packed53.rangeOne case11NBound_33_ok))
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case11NBound_34_ok)
              (Packed53.rangeOne case11NBound_35_ok))))
        (Packed53.rangeSplit 39
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case11NBound_36_ok)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case11NBound_37_ok)
              (Packed53.rangeOne case11NBound_38_ok)))
          (Packed53.rangeSplit 41
            (Packed53.rangeSplit 40
              (Packed53.rangeOne case11NBound_39_ok)
              (Packed53.rangeOne case11NBound_40_ok))
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case11NBound_41_ok)
              (Packed53.rangeOne case11NBound_42_ok)))))
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case11NBound_43_ok)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case11NBound_44_ok)
              (Packed53.rangeOne case11NBound_45_ok)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case11NBound_46_ok)
              (Packed53.rangeOne case11NBound_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case11NBound_48_ok)
              (Packed53.rangeOne case11NBound_49_ok))))
        (Packed53.rangeSplit 54
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case11NBound_50_ok)
              (Packed53.rangeOne case11NBound_51_ok))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case11NBound_52_ok)
              (Packed53.rangeOne case11NBound_53_ok)))
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case11NBound_54_ok)
              (Packed53.rangeOne case11NBound_55_ok))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case11NBound_56_ok)
              (Packed53.rangeOne case11NBound_57_ok)))))))

private theorem case11MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 58) :
    case11MRows_0.getD (i - 0) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 29
    (Packed53.rangeSplit 14
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case11MRow_0_bind)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case11MRow_1_bind)
              (Packed53.rangeOne case11MRow_2_bind)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case11MRow_3_bind)
              (Packed53.rangeOne case11MRow_4_bind))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case11MRow_5_bind)
              (Packed53.rangeOne case11MRow_6_bind))))
        (Packed53.rangeSplit 10
          (Packed53.rangeSplit 8
            (Packed53.rangeOne case11MRow_7_bind)
            (Packed53.rangeSplit 9
              (Packed53.rangeOne case11MRow_8_bind)
              (Packed53.rangeOne case11MRow_9_bind)))
          (Packed53.rangeSplit 12
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case11MRow_10_bind)
              (Packed53.rangeOne case11MRow_11_bind))
            (Packed53.rangeSplit 13
              (Packed53.rangeOne case11MRow_12_bind)
              (Packed53.rangeOne case11MRow_13_bind)))))
      (Packed53.rangeSplit 21
        (Packed53.rangeSplit 17
          (Packed53.rangeSplit 15
            (Packed53.rangeOne case11MRow_14_bind)
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case11MRow_15_bind)
              (Packed53.rangeOne case11MRow_16_bind)))
          (Packed53.rangeSplit 19
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case11MRow_17_bind)
              (Packed53.rangeOne case11MRow_18_bind))
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case11MRow_19_bind)
              (Packed53.rangeOne case11MRow_20_bind))))
        (Packed53.rangeSplit 25
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case11MRow_21_bind)
              (Packed53.rangeOne case11MRow_22_bind))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case11MRow_23_bind)
              (Packed53.rangeOne case11MRow_24_bind)))
          (Packed53.rangeSplit 27
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case11MRow_25_bind)
              (Packed53.rangeOne case11MRow_26_bind))
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case11MRow_27_bind)
              (Packed53.rangeOne case11MRow_28_bind))))))
    (Packed53.rangeSplit 43
      (Packed53.rangeSplit 36
        (Packed53.rangeSplit 32
          (Packed53.rangeSplit 30
            (Packed53.rangeOne case11MRow_29_bind)
            (Packed53.rangeSplit 31
              (Packed53.rangeOne case11MRow_30_bind)
              (Packed53.rangeOne case11MRow_31_bind)))
          (Packed53.rangeSplit 34
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case11MRow_32_bind)
              (Packed53.rangeOne case11MRow_33_bind))
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case11MRow_34_bind)
              (Packed53.rangeOne case11MRow_35_bind))))
        (Packed53.rangeSplit 39
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case11MRow_36_bind)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case11MRow_37_bind)
              (Packed53.rangeOne case11MRow_38_bind)))
          (Packed53.rangeSplit 41
            (Packed53.rangeSplit 40
              (Packed53.rangeOne case11MRow_39_bind)
              (Packed53.rangeOne case11MRow_40_bind))
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case11MRow_41_bind)
              (Packed53.rangeOne case11MRow_42_bind)))))
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case11MRow_43_bind)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case11MRow_44_bind)
              (Packed53.rangeOne case11MRow_45_bind)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case11MRow_46_bind)
              (Packed53.rangeOne case11MRow_47_bind))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case11MRow_48_bind)
              (Packed53.rangeOne case11MRow_49_bind))))
        (Packed53.rangeSplit 54
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case11MRow_50_bind)
              (Packed53.rangeOne case11MRow_51_bind))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case11MRow_52_bind)
              (Packed53.rangeOne case11MRow_53_bind)))
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case11MRow_54_bind)
              (Packed53.rangeOne case11MRow_55_bind))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case11MRow_56_bind)
              (Packed53.rangeOne case11MRow_57_bind)))))))

private theorem case11Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 58) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_0.getD (i - 0) []) case11NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 29
    (Packed53.rangeSplit 14
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case11Row_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case11Row_1_ok)
              (Packed53.rangeOne case11Row_2_ok)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case11Row_3_ok)
              (Packed53.rangeOne case11Row_4_ok))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case11Row_5_ok)
              (Packed53.rangeOne case11Row_6_ok))))
        (Packed53.rangeSplit 10
          (Packed53.rangeSplit 8
            (Packed53.rangeOne case11Row_7_ok)
            (Packed53.rangeSplit 9
              (Packed53.rangeOne case11Row_8_ok)
              (Packed53.rangeOne case11Row_9_ok)))
          (Packed53.rangeSplit 12
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case11Row_10_ok)
              (Packed53.rangeOne case11Row_11_ok))
            (Packed53.rangeSplit 13
              (Packed53.rangeOne case11Row_12_ok)
              (Packed53.rangeOne case11Row_13_ok)))))
      (Packed53.rangeSplit 21
        (Packed53.rangeSplit 17
          (Packed53.rangeSplit 15
            (Packed53.rangeOne case11Row_14_ok)
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case11Row_15_ok)
              (Packed53.rangeOne case11Row_16_ok)))
          (Packed53.rangeSplit 19
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case11Row_17_ok)
              (Packed53.rangeOne case11Row_18_ok))
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case11Row_19_ok)
              (Packed53.rangeOne case11Row_20_ok))))
        (Packed53.rangeSplit 25
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case11Row_21_ok)
              (Packed53.rangeOne case11Row_22_ok))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case11Row_23_ok)
              (Packed53.rangeOne case11Row_24_ok)))
          (Packed53.rangeSplit 27
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case11Row_25_ok)
              (Packed53.rangeOne case11Row_26_ok))
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case11Row_27_ok)
              (Packed53.rangeOne case11Row_28_ok))))))
    (Packed53.rangeSplit 43
      (Packed53.rangeSplit 36
        (Packed53.rangeSplit 32
          (Packed53.rangeSplit 30
            (Packed53.rangeOne case11Row_29_ok)
            (Packed53.rangeSplit 31
              (Packed53.rangeOne case11Row_30_ok)
              (Packed53.rangeOne case11Row_31_ok)))
          (Packed53.rangeSplit 34
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case11Row_32_ok)
              (Packed53.rangeOne case11Row_33_ok))
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case11Row_34_ok)
              (Packed53.rangeOne case11Row_35_ok))))
        (Packed53.rangeSplit 39
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case11Row_36_ok)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case11Row_37_ok)
              (Packed53.rangeOne case11Row_38_ok)))
          (Packed53.rangeSplit 41
            (Packed53.rangeSplit 40
              (Packed53.rangeOne case11Row_39_ok)
              (Packed53.rangeOne case11Row_40_ok))
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case11Row_41_ok)
              (Packed53.rangeOne case11Row_42_ok)))))
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case11Row_43_ok)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case11Row_44_ok)
              (Packed53.rangeOne case11Row_45_ok)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case11Row_46_ok)
              (Packed53.rangeOne case11Row_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case11Row_48_ok)
              (Packed53.rangeOne case11Row_49_ok))))
        (Packed53.rangeSplit 54
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case11Row_50_ok)
              (Packed53.rangeOne case11Row_51_ok))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case11Row_52_ok)
              (Packed53.rangeOne case11Row_53_ok)))
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case11Row_54_ok)
              (Packed53.rangeOne case11Row_55_ok))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case11Row_56_ok)
              (Packed53.rangeOne case11Row_57_ok)))))))

private theorem case11NBound_c1 (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 116) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 87
    (Packed53.rangeSplit 72
      (Packed53.rangeSplit 65
        (Packed53.rangeSplit 61
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case11NBound_58_ok)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case11NBound_59_ok)
              (Packed53.rangeOne case11NBound_60_ok)))
          (Packed53.rangeSplit 63
            (Packed53.rangeSplit 62
              (Packed53.rangeOne case11NBound_61_ok)
              (Packed53.rangeOne case11NBound_62_ok))
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case11NBound_63_ok)
              (Packed53.rangeOne case11NBound_64_ok))))
        (Packed53.rangeSplit 68
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case11NBound_65_ok)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case11NBound_66_ok)
              (Packed53.rangeOne case11NBound_67_ok)))
          (Packed53.rangeSplit 70
            (Packed53.rangeSplit 69
              (Packed53.rangeOne case11NBound_68_ok)
              (Packed53.rangeOne case11NBound_69_ok))
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case11NBound_70_ok)
              (Packed53.rangeOne case11NBound_71_ok)))))
      (Packed53.rangeSplit 79
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case11NBound_72_ok)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case11NBound_73_ok)
              (Packed53.rangeOne case11NBound_74_ok)))
          (Packed53.rangeSplit 77
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case11NBound_75_ok)
              (Packed53.rangeOne case11NBound_76_ok))
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case11NBound_77_ok)
              (Packed53.rangeOne case11NBound_78_ok))))
        (Packed53.rangeSplit 83
          (Packed53.rangeSplit 81
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case11NBound_79_ok)
              (Packed53.rangeOne case11NBound_80_ok))
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case11NBound_81_ok)
              (Packed53.rangeOne case11NBound_82_ok)))
          (Packed53.rangeSplit 85
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case11NBound_83_ok)
              (Packed53.rangeOne case11NBound_84_ok))
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case11NBound_85_ok)
              (Packed53.rangeOne case11NBound_86_ok))))))
    (Packed53.rangeSplit 101
      (Packed53.rangeSplit 94
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case11NBound_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case11NBound_88_ok)
              (Packed53.rangeOne case11NBound_89_ok)))
          (Packed53.rangeSplit 92
            (Packed53.rangeSplit 91
              (Packed53.rangeOne case11NBound_90_ok)
              (Packed53.rangeOne case11NBound_91_ok))
            (Packed53.rangeSplit 93
              (Packed53.rangeOne case11NBound_92_ok)
              (Packed53.rangeOne case11NBound_93_ok))))
        (Packed53.rangeSplit 97
          (Packed53.rangeSplit 95
            (Packed53.rangeOne case11NBound_94_ok)
            (Packed53.rangeSplit 96
              (Packed53.rangeOne case11NBound_95_ok)
              (Packed53.rangeOne case11NBound_96_ok)))
          (Packed53.rangeSplit 99
            (Packed53.rangeSplit 98
              (Packed53.rangeOne case11NBound_97_ok)
              (Packed53.rangeOne case11NBound_98_ok))
            (Packed53.rangeSplit 100
              (Packed53.rangeOne case11NBound_99_ok)
              (Packed53.rangeOne case11NBound_100_ok)))))
      (Packed53.rangeSplit 108
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeOne case11NBound_101_ok)
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case11NBound_102_ok)
              (Packed53.rangeOne case11NBound_103_ok)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case11NBound_104_ok)
              (Packed53.rangeOne case11NBound_105_ok))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case11NBound_106_ok)
              (Packed53.rangeOne case11NBound_107_ok))))
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case11NBound_108_ok)
              (Packed53.rangeOne case11NBound_109_ok))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case11NBound_110_ok)
              (Packed53.rangeOne case11NBound_111_ok)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case11NBound_112_ok)
              (Packed53.rangeOne case11NBound_113_ok))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case11NBound_114_ok)
              (Packed53.rangeOne case11NBound_115_ok)))))))

private theorem case11MRow_bind_c1 (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 116) :
    case11MRows_1.getD (i - 58) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 87
    (Packed53.rangeSplit 72
      (Packed53.rangeSplit 65
        (Packed53.rangeSplit 61
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case11MRow_58_bind)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case11MRow_59_bind)
              (Packed53.rangeOne case11MRow_60_bind)))
          (Packed53.rangeSplit 63
            (Packed53.rangeSplit 62
              (Packed53.rangeOne case11MRow_61_bind)
              (Packed53.rangeOne case11MRow_62_bind))
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case11MRow_63_bind)
              (Packed53.rangeOne case11MRow_64_bind))))
        (Packed53.rangeSplit 68
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case11MRow_65_bind)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case11MRow_66_bind)
              (Packed53.rangeOne case11MRow_67_bind)))
          (Packed53.rangeSplit 70
            (Packed53.rangeSplit 69
              (Packed53.rangeOne case11MRow_68_bind)
              (Packed53.rangeOne case11MRow_69_bind))
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case11MRow_70_bind)
              (Packed53.rangeOne case11MRow_71_bind)))))
      (Packed53.rangeSplit 79
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case11MRow_72_bind)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case11MRow_73_bind)
              (Packed53.rangeOne case11MRow_74_bind)))
          (Packed53.rangeSplit 77
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case11MRow_75_bind)
              (Packed53.rangeOne case11MRow_76_bind))
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case11MRow_77_bind)
              (Packed53.rangeOne case11MRow_78_bind))))
        (Packed53.rangeSplit 83
          (Packed53.rangeSplit 81
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case11MRow_79_bind)
              (Packed53.rangeOne case11MRow_80_bind))
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case11MRow_81_bind)
              (Packed53.rangeOne case11MRow_82_bind)))
          (Packed53.rangeSplit 85
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case11MRow_83_bind)
              (Packed53.rangeOne case11MRow_84_bind))
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case11MRow_85_bind)
              (Packed53.rangeOne case11MRow_86_bind))))))
    (Packed53.rangeSplit 101
      (Packed53.rangeSplit 94
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case11MRow_87_bind)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case11MRow_88_bind)
              (Packed53.rangeOne case11MRow_89_bind)))
          (Packed53.rangeSplit 92
            (Packed53.rangeSplit 91
              (Packed53.rangeOne case11MRow_90_bind)
              (Packed53.rangeOne case11MRow_91_bind))
            (Packed53.rangeSplit 93
              (Packed53.rangeOne case11MRow_92_bind)
              (Packed53.rangeOne case11MRow_93_bind))))
        (Packed53.rangeSplit 97
          (Packed53.rangeSplit 95
            (Packed53.rangeOne case11MRow_94_bind)
            (Packed53.rangeSplit 96
              (Packed53.rangeOne case11MRow_95_bind)
              (Packed53.rangeOne case11MRow_96_bind)))
          (Packed53.rangeSplit 99
            (Packed53.rangeSplit 98
              (Packed53.rangeOne case11MRow_97_bind)
              (Packed53.rangeOne case11MRow_98_bind))
            (Packed53.rangeSplit 100
              (Packed53.rangeOne case11MRow_99_bind)
              (Packed53.rangeOne case11MRow_100_bind)))))
      (Packed53.rangeSplit 108
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeOne case11MRow_101_bind)
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case11MRow_102_bind)
              (Packed53.rangeOne case11MRow_103_bind)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case11MRow_104_bind)
              (Packed53.rangeOne case11MRow_105_bind))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case11MRow_106_bind)
              (Packed53.rangeOne case11MRow_107_bind))))
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case11MRow_108_bind)
              (Packed53.rangeOne case11MRow_109_bind))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case11MRow_110_bind)
              (Packed53.rangeOne case11MRow_111_bind)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case11MRow_112_bind)
              (Packed53.rangeOne case11MRow_113_bind))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case11MRow_114_bind)
              (Packed53.rangeOne case11MRow_115_bind)))))))

private theorem case11Row_ok_c1 (i : ℕ) (h1 : 58 ≤ i) (h2 : i < 116) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_1.getD (i - 58) []) case11NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 87
    (Packed53.rangeSplit 72
      (Packed53.rangeSplit 65
        (Packed53.rangeSplit 61
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case11Row_58_ok)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case11Row_59_ok)
              (Packed53.rangeOne case11Row_60_ok)))
          (Packed53.rangeSplit 63
            (Packed53.rangeSplit 62
              (Packed53.rangeOne case11Row_61_ok)
              (Packed53.rangeOne case11Row_62_ok))
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case11Row_63_ok)
              (Packed53.rangeOne case11Row_64_ok))))
        (Packed53.rangeSplit 68
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case11Row_65_ok)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case11Row_66_ok)
              (Packed53.rangeOne case11Row_67_ok)))
          (Packed53.rangeSplit 70
            (Packed53.rangeSplit 69
              (Packed53.rangeOne case11Row_68_ok)
              (Packed53.rangeOne case11Row_69_ok))
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case11Row_70_ok)
              (Packed53.rangeOne case11Row_71_ok)))))
      (Packed53.rangeSplit 79
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case11Row_72_ok)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case11Row_73_ok)
              (Packed53.rangeOne case11Row_74_ok)))
          (Packed53.rangeSplit 77
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case11Row_75_ok)
              (Packed53.rangeOne case11Row_76_ok))
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case11Row_77_ok)
              (Packed53.rangeOne case11Row_78_ok))))
        (Packed53.rangeSplit 83
          (Packed53.rangeSplit 81
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case11Row_79_ok)
              (Packed53.rangeOne case11Row_80_ok))
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case11Row_81_ok)
              (Packed53.rangeOne case11Row_82_ok)))
          (Packed53.rangeSplit 85
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case11Row_83_ok)
              (Packed53.rangeOne case11Row_84_ok))
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case11Row_85_ok)
              (Packed53.rangeOne case11Row_86_ok))))))
    (Packed53.rangeSplit 101
      (Packed53.rangeSplit 94
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case11Row_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case11Row_88_ok)
              (Packed53.rangeOne case11Row_89_ok)))
          (Packed53.rangeSplit 92
            (Packed53.rangeSplit 91
              (Packed53.rangeOne case11Row_90_ok)
              (Packed53.rangeOne case11Row_91_ok))
            (Packed53.rangeSplit 93
              (Packed53.rangeOne case11Row_92_ok)
              (Packed53.rangeOne case11Row_93_ok))))
        (Packed53.rangeSplit 97
          (Packed53.rangeSplit 95
            (Packed53.rangeOne case11Row_94_ok)
            (Packed53.rangeSplit 96
              (Packed53.rangeOne case11Row_95_ok)
              (Packed53.rangeOne case11Row_96_ok)))
          (Packed53.rangeSplit 99
            (Packed53.rangeSplit 98
              (Packed53.rangeOne case11Row_97_ok)
              (Packed53.rangeOne case11Row_98_ok))
            (Packed53.rangeSplit 100
              (Packed53.rangeOne case11Row_99_ok)
              (Packed53.rangeOne case11Row_100_ok)))))
      (Packed53.rangeSplit 108
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeOne case11Row_101_ok)
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case11Row_102_ok)
              (Packed53.rangeOne case11Row_103_ok)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case11Row_104_ok)
              (Packed53.rangeOne case11Row_105_ok))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case11Row_106_ok)
              (Packed53.rangeOne case11Row_107_ok))))
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case11Row_108_ok)
              (Packed53.rangeOne case11Row_109_ok))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case11Row_110_ok)
              (Packed53.rangeOne case11Row_111_ok)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case11Row_112_ok)
              (Packed53.rangeOne case11Row_113_ok))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case11Row_114_ok)
              (Packed53.rangeOne case11Row_115_ok)))))))

private theorem case11NBound_c2 (i : ℕ) (h1 : 116 ≤ i) (h2 : i < 174) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 145
    (Packed53.rangeSplit 130
      (Packed53.rangeSplit 123
        (Packed53.rangeSplit 119
          (Packed53.rangeSplit 117
            (Packed53.rangeOne case11NBound_116_ok)
            (Packed53.rangeSplit 118
              (Packed53.rangeOne case11NBound_117_ok)
              (Packed53.rangeOne case11NBound_118_ok)))
          (Packed53.rangeSplit 121
            (Packed53.rangeSplit 120
              (Packed53.rangeOne case11NBound_119_ok)
              (Packed53.rangeOne case11NBound_120_ok))
            (Packed53.rangeSplit 122
              (Packed53.rangeOne case11NBound_121_ok)
              (Packed53.rangeOne case11NBound_122_ok))))
        (Packed53.rangeSplit 126
          (Packed53.rangeSplit 124
            (Packed53.rangeOne case11NBound_123_ok)
            (Packed53.rangeSplit 125
              (Packed53.rangeOne case11NBound_124_ok)
              (Packed53.rangeOne case11NBound_125_ok)))
          (Packed53.rangeSplit 128
            (Packed53.rangeSplit 127
              (Packed53.rangeOne case11NBound_126_ok)
              (Packed53.rangeOne case11NBound_127_ok))
            (Packed53.rangeSplit 129
              (Packed53.rangeOne case11NBound_128_ok)
              (Packed53.rangeOne case11NBound_129_ok)))))
      (Packed53.rangeSplit 137
        (Packed53.rangeSplit 133
          (Packed53.rangeSplit 131
            (Packed53.rangeOne case11NBound_130_ok)
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case11NBound_131_ok)
              (Packed53.rangeOne case11NBound_132_ok)))
          (Packed53.rangeSplit 135
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case11NBound_133_ok)
              (Packed53.rangeOne case11NBound_134_ok))
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case11NBound_135_ok)
              (Packed53.rangeOne case11NBound_136_ok))))
        (Packed53.rangeSplit 141
          (Packed53.rangeSplit 139
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case11NBound_137_ok)
              (Packed53.rangeOne case11NBound_138_ok))
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case11NBound_139_ok)
              (Packed53.rangeOne case11NBound_140_ok)))
          (Packed53.rangeSplit 143
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case11NBound_141_ok)
              (Packed53.rangeOne case11NBound_142_ok))
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case11NBound_143_ok)
              (Packed53.rangeOne case11NBound_144_ok))))))
    (Packed53.rangeSplit 159
      (Packed53.rangeSplit 152
        (Packed53.rangeSplit 148
          (Packed53.rangeSplit 146
            (Packed53.rangeOne case11NBound_145_ok)
            (Packed53.rangeSplit 147
              (Packed53.rangeOne case11NBound_146_ok)
              (Packed53.rangeOne case11NBound_147_ok)))
          (Packed53.rangeSplit 150
            (Packed53.rangeSplit 149
              (Packed53.rangeOne case11NBound_148_ok)
              (Packed53.rangeOne case11NBound_149_ok))
            (Packed53.rangeSplit 151
              (Packed53.rangeOne case11NBound_150_ok)
              (Packed53.rangeOne case11NBound_151_ok))))
        (Packed53.rangeSplit 155
          (Packed53.rangeSplit 153
            (Packed53.rangeOne case11NBound_152_ok)
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case11NBound_153_ok)
              (Packed53.rangeOne case11NBound_154_ok)))
          (Packed53.rangeSplit 157
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case11NBound_155_ok)
              (Packed53.rangeOne case11NBound_156_ok))
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case11NBound_157_ok)
              (Packed53.rangeOne case11NBound_158_ok)))))
      (Packed53.rangeSplit 166
        (Packed53.rangeSplit 162
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case11NBound_159_ok)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case11NBound_160_ok)
              (Packed53.rangeOne case11NBound_161_ok)))
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case11NBound_162_ok)
              (Packed53.rangeOne case11NBound_163_ok))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case11NBound_164_ok)
              (Packed53.rangeOne case11NBound_165_ok))))
        (Packed53.rangeSplit 170
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case11NBound_166_ok)
              (Packed53.rangeOne case11NBound_167_ok))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case11NBound_168_ok)
              (Packed53.rangeOne case11NBound_169_ok)))
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case11NBound_170_ok)
              (Packed53.rangeOne case11NBound_171_ok))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case11NBound_172_ok)
              (Packed53.rangeOne case11NBound_173_ok)))))))

private theorem case11MRow_bind_c2 (i : ℕ) (h1 : 116 ≤ i) (h2 : i < 174) :
    case11MRows_2.getD (i - 116) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 145
    (Packed53.rangeSplit 130
      (Packed53.rangeSplit 123
        (Packed53.rangeSplit 119
          (Packed53.rangeSplit 117
            (Packed53.rangeOne case11MRow_116_bind)
            (Packed53.rangeSplit 118
              (Packed53.rangeOne case11MRow_117_bind)
              (Packed53.rangeOne case11MRow_118_bind)))
          (Packed53.rangeSplit 121
            (Packed53.rangeSplit 120
              (Packed53.rangeOne case11MRow_119_bind)
              (Packed53.rangeOne case11MRow_120_bind))
            (Packed53.rangeSplit 122
              (Packed53.rangeOne case11MRow_121_bind)
              (Packed53.rangeOne case11MRow_122_bind))))
        (Packed53.rangeSplit 126
          (Packed53.rangeSplit 124
            (Packed53.rangeOne case11MRow_123_bind)
            (Packed53.rangeSplit 125
              (Packed53.rangeOne case11MRow_124_bind)
              (Packed53.rangeOne case11MRow_125_bind)))
          (Packed53.rangeSplit 128
            (Packed53.rangeSplit 127
              (Packed53.rangeOne case11MRow_126_bind)
              (Packed53.rangeOne case11MRow_127_bind))
            (Packed53.rangeSplit 129
              (Packed53.rangeOne case11MRow_128_bind)
              (Packed53.rangeOne case11MRow_129_bind)))))
      (Packed53.rangeSplit 137
        (Packed53.rangeSplit 133
          (Packed53.rangeSplit 131
            (Packed53.rangeOne case11MRow_130_bind)
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case11MRow_131_bind)
              (Packed53.rangeOne case11MRow_132_bind)))
          (Packed53.rangeSplit 135
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case11MRow_133_bind)
              (Packed53.rangeOne case11MRow_134_bind))
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case11MRow_135_bind)
              (Packed53.rangeOne case11MRow_136_bind))))
        (Packed53.rangeSplit 141
          (Packed53.rangeSplit 139
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case11MRow_137_bind)
              (Packed53.rangeOne case11MRow_138_bind))
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case11MRow_139_bind)
              (Packed53.rangeOne case11MRow_140_bind)))
          (Packed53.rangeSplit 143
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case11MRow_141_bind)
              (Packed53.rangeOne case11MRow_142_bind))
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case11MRow_143_bind)
              (Packed53.rangeOne case11MRow_144_bind))))))
    (Packed53.rangeSplit 159
      (Packed53.rangeSplit 152
        (Packed53.rangeSplit 148
          (Packed53.rangeSplit 146
            (Packed53.rangeOne case11MRow_145_bind)
            (Packed53.rangeSplit 147
              (Packed53.rangeOne case11MRow_146_bind)
              (Packed53.rangeOne case11MRow_147_bind)))
          (Packed53.rangeSplit 150
            (Packed53.rangeSplit 149
              (Packed53.rangeOne case11MRow_148_bind)
              (Packed53.rangeOne case11MRow_149_bind))
            (Packed53.rangeSplit 151
              (Packed53.rangeOne case11MRow_150_bind)
              (Packed53.rangeOne case11MRow_151_bind))))
        (Packed53.rangeSplit 155
          (Packed53.rangeSplit 153
            (Packed53.rangeOne case11MRow_152_bind)
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case11MRow_153_bind)
              (Packed53.rangeOne case11MRow_154_bind)))
          (Packed53.rangeSplit 157
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case11MRow_155_bind)
              (Packed53.rangeOne case11MRow_156_bind))
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case11MRow_157_bind)
              (Packed53.rangeOne case11MRow_158_bind)))))
      (Packed53.rangeSplit 166
        (Packed53.rangeSplit 162
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case11MRow_159_bind)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case11MRow_160_bind)
              (Packed53.rangeOne case11MRow_161_bind)))
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case11MRow_162_bind)
              (Packed53.rangeOne case11MRow_163_bind))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case11MRow_164_bind)
              (Packed53.rangeOne case11MRow_165_bind))))
        (Packed53.rangeSplit 170
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case11MRow_166_bind)
              (Packed53.rangeOne case11MRow_167_bind))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case11MRow_168_bind)
              (Packed53.rangeOne case11MRow_169_bind)))
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case11MRow_170_bind)
              (Packed53.rangeOne case11MRow_171_bind))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case11MRow_172_bind)
              (Packed53.rangeOne case11MRow_173_bind)))))))

private theorem case11Row_ok_c2 (i : ℕ) (h1 : 116 ≤ i) (h2 : i < 174) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_2.getD (i - 116) []) case11NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 145
    (Packed53.rangeSplit 130
      (Packed53.rangeSplit 123
        (Packed53.rangeSplit 119
          (Packed53.rangeSplit 117
            (Packed53.rangeOne case11Row_116_ok)
            (Packed53.rangeSplit 118
              (Packed53.rangeOne case11Row_117_ok)
              (Packed53.rangeOne case11Row_118_ok)))
          (Packed53.rangeSplit 121
            (Packed53.rangeSplit 120
              (Packed53.rangeOne case11Row_119_ok)
              (Packed53.rangeOne case11Row_120_ok))
            (Packed53.rangeSplit 122
              (Packed53.rangeOne case11Row_121_ok)
              (Packed53.rangeOne case11Row_122_ok))))
        (Packed53.rangeSplit 126
          (Packed53.rangeSplit 124
            (Packed53.rangeOne case11Row_123_ok)
            (Packed53.rangeSplit 125
              (Packed53.rangeOne case11Row_124_ok)
              (Packed53.rangeOne case11Row_125_ok)))
          (Packed53.rangeSplit 128
            (Packed53.rangeSplit 127
              (Packed53.rangeOne case11Row_126_ok)
              (Packed53.rangeOne case11Row_127_ok))
            (Packed53.rangeSplit 129
              (Packed53.rangeOne case11Row_128_ok)
              (Packed53.rangeOne case11Row_129_ok)))))
      (Packed53.rangeSplit 137
        (Packed53.rangeSplit 133
          (Packed53.rangeSplit 131
            (Packed53.rangeOne case11Row_130_ok)
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case11Row_131_ok)
              (Packed53.rangeOne case11Row_132_ok)))
          (Packed53.rangeSplit 135
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case11Row_133_ok)
              (Packed53.rangeOne case11Row_134_ok))
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case11Row_135_ok)
              (Packed53.rangeOne case11Row_136_ok))))
        (Packed53.rangeSplit 141
          (Packed53.rangeSplit 139
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case11Row_137_ok)
              (Packed53.rangeOne case11Row_138_ok))
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case11Row_139_ok)
              (Packed53.rangeOne case11Row_140_ok)))
          (Packed53.rangeSplit 143
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case11Row_141_ok)
              (Packed53.rangeOne case11Row_142_ok))
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case11Row_143_ok)
              (Packed53.rangeOne case11Row_144_ok))))))
    (Packed53.rangeSplit 159
      (Packed53.rangeSplit 152
        (Packed53.rangeSplit 148
          (Packed53.rangeSplit 146
            (Packed53.rangeOne case11Row_145_ok)
            (Packed53.rangeSplit 147
              (Packed53.rangeOne case11Row_146_ok)
              (Packed53.rangeOne case11Row_147_ok)))
          (Packed53.rangeSplit 150
            (Packed53.rangeSplit 149
              (Packed53.rangeOne case11Row_148_ok)
              (Packed53.rangeOne case11Row_149_ok))
            (Packed53.rangeSplit 151
              (Packed53.rangeOne case11Row_150_ok)
              (Packed53.rangeOne case11Row_151_ok))))
        (Packed53.rangeSplit 155
          (Packed53.rangeSplit 153
            (Packed53.rangeOne case11Row_152_ok)
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case11Row_153_ok)
              (Packed53.rangeOne case11Row_154_ok)))
          (Packed53.rangeSplit 157
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case11Row_155_ok)
              (Packed53.rangeOne case11Row_156_ok))
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case11Row_157_ok)
              (Packed53.rangeOne case11Row_158_ok)))))
      (Packed53.rangeSplit 166
        (Packed53.rangeSplit 162
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case11Row_159_ok)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case11Row_160_ok)
              (Packed53.rangeOne case11Row_161_ok)))
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case11Row_162_ok)
              (Packed53.rangeOne case11Row_163_ok))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case11Row_164_ok)
              (Packed53.rangeOne case11Row_165_ok))))
        (Packed53.rangeSplit 170
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case11Row_166_ok)
              (Packed53.rangeOne case11Row_167_ok))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case11Row_168_ok)
              (Packed53.rangeOne case11Row_169_ok)))
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case11Row_170_ok)
              (Packed53.rangeOne case11Row_171_ok))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case11Row_172_ok)
              (Packed53.rangeOne case11Row_173_ok)))))))

private theorem case11NBound_c3 (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 232) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 203
    (Packed53.rangeSplit 188
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 177
          (Packed53.rangeSplit 175
            (Packed53.rangeOne case11NBound_174_ok)
            (Packed53.rangeSplit 176
              (Packed53.rangeOne case11NBound_175_ok)
              (Packed53.rangeOne case11NBound_176_ok)))
          (Packed53.rangeSplit 179
            (Packed53.rangeSplit 178
              (Packed53.rangeOne case11NBound_177_ok)
              (Packed53.rangeOne case11NBound_178_ok))
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case11NBound_179_ok)
              (Packed53.rangeOne case11NBound_180_ok))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case11NBound_181_ok)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case11NBound_182_ok)
              (Packed53.rangeOne case11NBound_183_ok)))
          (Packed53.rangeSplit 186
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case11NBound_184_ok)
              (Packed53.rangeOne case11NBound_185_ok))
            (Packed53.rangeSplit 187
              (Packed53.rangeOne case11NBound_186_ok)
              (Packed53.rangeOne case11NBound_187_ok)))))
      (Packed53.rangeSplit 195
        (Packed53.rangeSplit 191
          (Packed53.rangeSplit 189
            (Packed53.rangeOne case11NBound_188_ok)
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case11NBound_189_ok)
              (Packed53.rangeOne case11NBound_190_ok)))
          (Packed53.rangeSplit 193
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case11NBound_191_ok)
              (Packed53.rangeOne case11NBound_192_ok))
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case11NBound_193_ok)
              (Packed53.rangeOne case11NBound_194_ok))))
        (Packed53.rangeSplit 199
          (Packed53.rangeSplit 197
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case11NBound_195_ok)
              (Packed53.rangeOne case11NBound_196_ok))
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case11NBound_197_ok)
              (Packed53.rangeOne case11NBound_198_ok)))
          (Packed53.rangeSplit 201
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case11NBound_199_ok)
              (Packed53.rangeOne case11NBound_200_ok))
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case11NBound_201_ok)
              (Packed53.rangeOne case11NBound_202_ok))))))
    (Packed53.rangeSplit 217
      (Packed53.rangeSplit 210
        (Packed53.rangeSplit 206
          (Packed53.rangeSplit 204
            (Packed53.rangeOne case11NBound_203_ok)
            (Packed53.rangeSplit 205
              (Packed53.rangeOne case11NBound_204_ok)
              (Packed53.rangeOne case11NBound_205_ok)))
          (Packed53.rangeSplit 208
            (Packed53.rangeSplit 207
              (Packed53.rangeOne case11NBound_206_ok)
              (Packed53.rangeOne case11NBound_207_ok))
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case11NBound_208_ok)
              (Packed53.rangeOne case11NBound_209_ok))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case11NBound_210_ok)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case11NBound_211_ok)
              (Packed53.rangeOne case11NBound_212_ok)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case11NBound_213_ok)
              (Packed53.rangeOne case11NBound_214_ok))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case11NBound_215_ok)
              (Packed53.rangeOne case11NBound_216_ok)))))
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case11NBound_217_ok)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case11NBound_218_ok)
              (Packed53.rangeOne case11NBound_219_ok)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case11NBound_220_ok)
              (Packed53.rangeOne case11NBound_221_ok))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case11NBound_222_ok)
              (Packed53.rangeOne case11NBound_223_ok))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case11NBound_224_ok)
              (Packed53.rangeOne case11NBound_225_ok))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case11NBound_226_ok)
              (Packed53.rangeOne case11NBound_227_ok)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case11NBound_228_ok)
              (Packed53.rangeOne case11NBound_229_ok))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case11NBound_230_ok)
              (Packed53.rangeOne case11NBound_231_ok)))))))

private theorem case11MRow_bind_c3 (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 232) :
    case11MRows_3.getD (i - 174) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 203
    (Packed53.rangeSplit 188
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 177
          (Packed53.rangeSplit 175
            (Packed53.rangeOne case11MRow_174_bind)
            (Packed53.rangeSplit 176
              (Packed53.rangeOne case11MRow_175_bind)
              (Packed53.rangeOne case11MRow_176_bind)))
          (Packed53.rangeSplit 179
            (Packed53.rangeSplit 178
              (Packed53.rangeOne case11MRow_177_bind)
              (Packed53.rangeOne case11MRow_178_bind))
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case11MRow_179_bind)
              (Packed53.rangeOne case11MRow_180_bind))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case11MRow_181_bind)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case11MRow_182_bind)
              (Packed53.rangeOne case11MRow_183_bind)))
          (Packed53.rangeSplit 186
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case11MRow_184_bind)
              (Packed53.rangeOne case11MRow_185_bind))
            (Packed53.rangeSplit 187
              (Packed53.rangeOne case11MRow_186_bind)
              (Packed53.rangeOne case11MRow_187_bind)))))
      (Packed53.rangeSplit 195
        (Packed53.rangeSplit 191
          (Packed53.rangeSplit 189
            (Packed53.rangeOne case11MRow_188_bind)
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case11MRow_189_bind)
              (Packed53.rangeOne case11MRow_190_bind)))
          (Packed53.rangeSplit 193
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case11MRow_191_bind)
              (Packed53.rangeOne case11MRow_192_bind))
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case11MRow_193_bind)
              (Packed53.rangeOne case11MRow_194_bind))))
        (Packed53.rangeSplit 199
          (Packed53.rangeSplit 197
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case11MRow_195_bind)
              (Packed53.rangeOne case11MRow_196_bind))
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case11MRow_197_bind)
              (Packed53.rangeOne case11MRow_198_bind)))
          (Packed53.rangeSplit 201
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case11MRow_199_bind)
              (Packed53.rangeOne case11MRow_200_bind))
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case11MRow_201_bind)
              (Packed53.rangeOne case11MRow_202_bind))))))
    (Packed53.rangeSplit 217
      (Packed53.rangeSplit 210
        (Packed53.rangeSplit 206
          (Packed53.rangeSplit 204
            (Packed53.rangeOne case11MRow_203_bind)
            (Packed53.rangeSplit 205
              (Packed53.rangeOne case11MRow_204_bind)
              (Packed53.rangeOne case11MRow_205_bind)))
          (Packed53.rangeSplit 208
            (Packed53.rangeSplit 207
              (Packed53.rangeOne case11MRow_206_bind)
              (Packed53.rangeOne case11MRow_207_bind))
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case11MRow_208_bind)
              (Packed53.rangeOne case11MRow_209_bind))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case11MRow_210_bind)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case11MRow_211_bind)
              (Packed53.rangeOne case11MRow_212_bind)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case11MRow_213_bind)
              (Packed53.rangeOne case11MRow_214_bind))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case11MRow_215_bind)
              (Packed53.rangeOne case11MRow_216_bind)))))
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case11MRow_217_bind)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case11MRow_218_bind)
              (Packed53.rangeOne case11MRow_219_bind)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case11MRow_220_bind)
              (Packed53.rangeOne case11MRow_221_bind))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case11MRow_222_bind)
              (Packed53.rangeOne case11MRow_223_bind))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case11MRow_224_bind)
              (Packed53.rangeOne case11MRow_225_bind))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case11MRow_226_bind)
              (Packed53.rangeOne case11MRow_227_bind)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case11MRow_228_bind)
              (Packed53.rangeOne case11MRow_229_bind))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case11MRow_230_bind)
              (Packed53.rangeOne case11MRow_231_bind)))))))

private theorem case11Row_ok_c3 (i : ℕ) (h1 : 174 ≤ i) (h2 : i < 232) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_3.getD (i - 174) []) case11NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 203
    (Packed53.rangeSplit 188
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 177
          (Packed53.rangeSplit 175
            (Packed53.rangeOne case11Row_174_ok)
            (Packed53.rangeSplit 176
              (Packed53.rangeOne case11Row_175_ok)
              (Packed53.rangeOne case11Row_176_ok)))
          (Packed53.rangeSplit 179
            (Packed53.rangeSplit 178
              (Packed53.rangeOne case11Row_177_ok)
              (Packed53.rangeOne case11Row_178_ok))
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case11Row_179_ok)
              (Packed53.rangeOne case11Row_180_ok))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case11Row_181_ok)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case11Row_182_ok)
              (Packed53.rangeOne case11Row_183_ok)))
          (Packed53.rangeSplit 186
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case11Row_184_ok)
              (Packed53.rangeOne case11Row_185_ok))
            (Packed53.rangeSplit 187
              (Packed53.rangeOne case11Row_186_ok)
              (Packed53.rangeOne case11Row_187_ok)))))
      (Packed53.rangeSplit 195
        (Packed53.rangeSplit 191
          (Packed53.rangeSplit 189
            (Packed53.rangeOne case11Row_188_ok)
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case11Row_189_ok)
              (Packed53.rangeOne case11Row_190_ok)))
          (Packed53.rangeSplit 193
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case11Row_191_ok)
              (Packed53.rangeOne case11Row_192_ok))
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case11Row_193_ok)
              (Packed53.rangeOne case11Row_194_ok))))
        (Packed53.rangeSplit 199
          (Packed53.rangeSplit 197
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case11Row_195_ok)
              (Packed53.rangeOne case11Row_196_ok))
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case11Row_197_ok)
              (Packed53.rangeOne case11Row_198_ok)))
          (Packed53.rangeSplit 201
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case11Row_199_ok)
              (Packed53.rangeOne case11Row_200_ok))
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case11Row_201_ok)
              (Packed53.rangeOne case11Row_202_ok))))))
    (Packed53.rangeSplit 217
      (Packed53.rangeSplit 210
        (Packed53.rangeSplit 206
          (Packed53.rangeSplit 204
            (Packed53.rangeOne case11Row_203_ok)
            (Packed53.rangeSplit 205
              (Packed53.rangeOne case11Row_204_ok)
              (Packed53.rangeOne case11Row_205_ok)))
          (Packed53.rangeSplit 208
            (Packed53.rangeSplit 207
              (Packed53.rangeOne case11Row_206_ok)
              (Packed53.rangeOne case11Row_207_ok))
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case11Row_208_ok)
              (Packed53.rangeOne case11Row_209_ok))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case11Row_210_ok)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case11Row_211_ok)
              (Packed53.rangeOne case11Row_212_ok)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case11Row_213_ok)
              (Packed53.rangeOne case11Row_214_ok))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case11Row_215_ok)
              (Packed53.rangeOne case11Row_216_ok)))))
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case11Row_217_ok)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case11Row_218_ok)
              (Packed53.rangeOne case11Row_219_ok)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case11Row_220_ok)
              (Packed53.rangeOne case11Row_221_ok))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case11Row_222_ok)
              (Packed53.rangeOne case11Row_223_ok))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case11Row_224_ok)
              (Packed53.rangeOne case11Row_225_ok))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case11Row_226_ok)
              (Packed53.rangeOne case11Row_227_ok)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case11Row_228_ok)
              (Packed53.rangeOne case11Row_229_ok))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case11Row_230_ok)
              (Packed53.rangeOne case11Row_231_ok)))))))

private theorem case11NBound_c4 (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 290) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 261
    (Packed53.rangeSplit 246
      (Packed53.rangeSplit 239
        (Packed53.rangeSplit 235
          (Packed53.rangeSplit 233
            (Packed53.rangeOne case11NBound_232_ok)
            (Packed53.rangeSplit 234
              (Packed53.rangeOne case11NBound_233_ok)
              (Packed53.rangeOne case11NBound_234_ok)))
          (Packed53.rangeSplit 237
            (Packed53.rangeSplit 236
              (Packed53.rangeOne case11NBound_235_ok)
              (Packed53.rangeOne case11NBound_236_ok))
            (Packed53.rangeSplit 238
              (Packed53.rangeOne case11NBound_237_ok)
              (Packed53.rangeOne case11NBound_238_ok))))
        (Packed53.rangeSplit 242
          (Packed53.rangeSplit 240
            (Packed53.rangeOne case11NBound_239_ok)
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case11NBound_240_ok)
              (Packed53.rangeOne case11NBound_241_ok)))
          (Packed53.rangeSplit 244
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case11NBound_242_ok)
              (Packed53.rangeOne case11NBound_243_ok))
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case11NBound_244_ok)
              (Packed53.rangeOne case11NBound_245_ok)))))
      (Packed53.rangeSplit 253
        (Packed53.rangeSplit 249
          (Packed53.rangeSplit 247
            (Packed53.rangeOne case11NBound_246_ok)
            (Packed53.rangeSplit 248
              (Packed53.rangeOne case11NBound_247_ok)
              (Packed53.rangeOne case11NBound_248_ok)))
          (Packed53.rangeSplit 251
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case11NBound_249_ok)
              (Packed53.rangeOne case11NBound_250_ok))
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case11NBound_251_ok)
              (Packed53.rangeOne case11NBound_252_ok))))
        (Packed53.rangeSplit 257
          (Packed53.rangeSplit 255
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case11NBound_253_ok)
              (Packed53.rangeOne case11NBound_254_ok))
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case11NBound_255_ok)
              (Packed53.rangeOne case11NBound_256_ok)))
          (Packed53.rangeSplit 259
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case11NBound_257_ok)
              (Packed53.rangeOne case11NBound_258_ok))
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case11NBound_259_ok)
              (Packed53.rangeOne case11NBound_260_ok))))))
    (Packed53.rangeSplit 275
      (Packed53.rangeSplit 268
        (Packed53.rangeSplit 264
          (Packed53.rangeSplit 262
            (Packed53.rangeOne case11NBound_261_ok)
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case11NBound_262_ok)
              (Packed53.rangeOne case11NBound_263_ok)))
          (Packed53.rangeSplit 266
            (Packed53.rangeSplit 265
              (Packed53.rangeOne case11NBound_264_ok)
              (Packed53.rangeOne case11NBound_265_ok))
            (Packed53.rangeSplit 267
              (Packed53.rangeOne case11NBound_266_ok)
              (Packed53.rangeOne case11NBound_267_ok))))
        (Packed53.rangeSplit 271
          (Packed53.rangeSplit 269
            (Packed53.rangeOne case11NBound_268_ok)
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case11NBound_269_ok)
              (Packed53.rangeOne case11NBound_270_ok)))
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case11NBound_271_ok)
              (Packed53.rangeOne case11NBound_272_ok))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case11NBound_273_ok)
              (Packed53.rangeOne case11NBound_274_ok)))))
      (Packed53.rangeSplit 282
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case11NBound_275_ok)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case11NBound_276_ok)
              (Packed53.rangeOne case11NBound_277_ok)))
          (Packed53.rangeSplit 280
            (Packed53.rangeSplit 279
              (Packed53.rangeOne case11NBound_278_ok)
              (Packed53.rangeOne case11NBound_279_ok))
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case11NBound_280_ok)
              (Packed53.rangeOne case11NBound_281_ok))))
        (Packed53.rangeSplit 286
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case11NBound_282_ok)
              (Packed53.rangeOne case11NBound_283_ok))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case11NBound_284_ok)
              (Packed53.rangeOne case11NBound_285_ok)))
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case11NBound_286_ok)
              (Packed53.rangeOne case11NBound_287_ok))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case11NBound_288_ok)
              (Packed53.rangeOne case11NBound_289_ok)))))))

private theorem case11MRow_bind_c4 (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 290) :
    case11MRows_4.getD (i - 232) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 261
    (Packed53.rangeSplit 246
      (Packed53.rangeSplit 239
        (Packed53.rangeSplit 235
          (Packed53.rangeSplit 233
            (Packed53.rangeOne case11MRow_232_bind)
            (Packed53.rangeSplit 234
              (Packed53.rangeOne case11MRow_233_bind)
              (Packed53.rangeOne case11MRow_234_bind)))
          (Packed53.rangeSplit 237
            (Packed53.rangeSplit 236
              (Packed53.rangeOne case11MRow_235_bind)
              (Packed53.rangeOne case11MRow_236_bind))
            (Packed53.rangeSplit 238
              (Packed53.rangeOne case11MRow_237_bind)
              (Packed53.rangeOne case11MRow_238_bind))))
        (Packed53.rangeSplit 242
          (Packed53.rangeSplit 240
            (Packed53.rangeOne case11MRow_239_bind)
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case11MRow_240_bind)
              (Packed53.rangeOne case11MRow_241_bind)))
          (Packed53.rangeSplit 244
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case11MRow_242_bind)
              (Packed53.rangeOne case11MRow_243_bind))
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case11MRow_244_bind)
              (Packed53.rangeOne case11MRow_245_bind)))))
      (Packed53.rangeSplit 253
        (Packed53.rangeSplit 249
          (Packed53.rangeSplit 247
            (Packed53.rangeOne case11MRow_246_bind)
            (Packed53.rangeSplit 248
              (Packed53.rangeOne case11MRow_247_bind)
              (Packed53.rangeOne case11MRow_248_bind)))
          (Packed53.rangeSplit 251
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case11MRow_249_bind)
              (Packed53.rangeOne case11MRow_250_bind))
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case11MRow_251_bind)
              (Packed53.rangeOne case11MRow_252_bind))))
        (Packed53.rangeSplit 257
          (Packed53.rangeSplit 255
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case11MRow_253_bind)
              (Packed53.rangeOne case11MRow_254_bind))
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case11MRow_255_bind)
              (Packed53.rangeOne case11MRow_256_bind)))
          (Packed53.rangeSplit 259
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case11MRow_257_bind)
              (Packed53.rangeOne case11MRow_258_bind))
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case11MRow_259_bind)
              (Packed53.rangeOne case11MRow_260_bind))))))
    (Packed53.rangeSplit 275
      (Packed53.rangeSplit 268
        (Packed53.rangeSplit 264
          (Packed53.rangeSplit 262
            (Packed53.rangeOne case11MRow_261_bind)
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case11MRow_262_bind)
              (Packed53.rangeOne case11MRow_263_bind)))
          (Packed53.rangeSplit 266
            (Packed53.rangeSplit 265
              (Packed53.rangeOne case11MRow_264_bind)
              (Packed53.rangeOne case11MRow_265_bind))
            (Packed53.rangeSplit 267
              (Packed53.rangeOne case11MRow_266_bind)
              (Packed53.rangeOne case11MRow_267_bind))))
        (Packed53.rangeSplit 271
          (Packed53.rangeSplit 269
            (Packed53.rangeOne case11MRow_268_bind)
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case11MRow_269_bind)
              (Packed53.rangeOne case11MRow_270_bind)))
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case11MRow_271_bind)
              (Packed53.rangeOne case11MRow_272_bind))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case11MRow_273_bind)
              (Packed53.rangeOne case11MRow_274_bind)))))
      (Packed53.rangeSplit 282
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case11MRow_275_bind)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case11MRow_276_bind)
              (Packed53.rangeOne case11MRow_277_bind)))
          (Packed53.rangeSplit 280
            (Packed53.rangeSplit 279
              (Packed53.rangeOne case11MRow_278_bind)
              (Packed53.rangeOne case11MRow_279_bind))
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case11MRow_280_bind)
              (Packed53.rangeOne case11MRow_281_bind))))
        (Packed53.rangeSplit 286
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case11MRow_282_bind)
              (Packed53.rangeOne case11MRow_283_bind))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case11MRow_284_bind)
              (Packed53.rangeOne case11MRow_285_bind)))
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case11MRow_286_bind)
              (Packed53.rangeOne case11MRow_287_bind))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case11MRow_288_bind)
              (Packed53.rangeOne case11MRow_289_bind)))))))

private theorem case11Row_ok_c4 (i : ℕ) (h1 : 232 ≤ i) (h2 : i < 290) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_4.getD (i - 232) []) case11NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 261
    (Packed53.rangeSplit 246
      (Packed53.rangeSplit 239
        (Packed53.rangeSplit 235
          (Packed53.rangeSplit 233
            (Packed53.rangeOne case11Row_232_ok)
            (Packed53.rangeSplit 234
              (Packed53.rangeOne case11Row_233_ok)
              (Packed53.rangeOne case11Row_234_ok)))
          (Packed53.rangeSplit 237
            (Packed53.rangeSplit 236
              (Packed53.rangeOne case11Row_235_ok)
              (Packed53.rangeOne case11Row_236_ok))
            (Packed53.rangeSplit 238
              (Packed53.rangeOne case11Row_237_ok)
              (Packed53.rangeOne case11Row_238_ok))))
        (Packed53.rangeSplit 242
          (Packed53.rangeSplit 240
            (Packed53.rangeOne case11Row_239_ok)
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case11Row_240_ok)
              (Packed53.rangeOne case11Row_241_ok)))
          (Packed53.rangeSplit 244
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case11Row_242_ok)
              (Packed53.rangeOne case11Row_243_ok))
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case11Row_244_ok)
              (Packed53.rangeOne case11Row_245_ok)))))
      (Packed53.rangeSplit 253
        (Packed53.rangeSplit 249
          (Packed53.rangeSplit 247
            (Packed53.rangeOne case11Row_246_ok)
            (Packed53.rangeSplit 248
              (Packed53.rangeOne case11Row_247_ok)
              (Packed53.rangeOne case11Row_248_ok)))
          (Packed53.rangeSplit 251
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case11Row_249_ok)
              (Packed53.rangeOne case11Row_250_ok))
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case11Row_251_ok)
              (Packed53.rangeOne case11Row_252_ok))))
        (Packed53.rangeSplit 257
          (Packed53.rangeSplit 255
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case11Row_253_ok)
              (Packed53.rangeOne case11Row_254_ok))
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case11Row_255_ok)
              (Packed53.rangeOne case11Row_256_ok)))
          (Packed53.rangeSplit 259
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case11Row_257_ok)
              (Packed53.rangeOne case11Row_258_ok))
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case11Row_259_ok)
              (Packed53.rangeOne case11Row_260_ok))))))
    (Packed53.rangeSplit 275
      (Packed53.rangeSplit 268
        (Packed53.rangeSplit 264
          (Packed53.rangeSplit 262
            (Packed53.rangeOne case11Row_261_ok)
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case11Row_262_ok)
              (Packed53.rangeOne case11Row_263_ok)))
          (Packed53.rangeSplit 266
            (Packed53.rangeSplit 265
              (Packed53.rangeOne case11Row_264_ok)
              (Packed53.rangeOne case11Row_265_ok))
            (Packed53.rangeSplit 267
              (Packed53.rangeOne case11Row_266_ok)
              (Packed53.rangeOne case11Row_267_ok))))
        (Packed53.rangeSplit 271
          (Packed53.rangeSplit 269
            (Packed53.rangeOne case11Row_268_ok)
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case11Row_269_ok)
              (Packed53.rangeOne case11Row_270_ok)))
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case11Row_271_ok)
              (Packed53.rangeOne case11Row_272_ok))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case11Row_273_ok)
              (Packed53.rangeOne case11Row_274_ok)))))
      (Packed53.rangeSplit 282
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case11Row_275_ok)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case11Row_276_ok)
              (Packed53.rangeOne case11Row_277_ok)))
          (Packed53.rangeSplit 280
            (Packed53.rangeSplit 279
              (Packed53.rangeOne case11Row_278_ok)
              (Packed53.rangeOne case11Row_279_ok))
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case11Row_280_ok)
              (Packed53.rangeOne case11Row_281_ok))))
        (Packed53.rangeSplit 286
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case11Row_282_ok)
              (Packed53.rangeOne case11Row_283_ok))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case11Row_284_ok)
              (Packed53.rangeOne case11Row_285_ok)))
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case11Row_286_ok)
              (Packed53.rangeOne case11Row_287_ok))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case11Row_288_ok)
              (Packed53.rangeOne case11Row_289_ok)))))))

private theorem case11NBound_c5 (i : ℕ) (h1 : 290 ≤ i) (h2 : i < 343) :
    checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 316
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 296
        (Packed53.rangeSplit 293
          (Packed53.rangeSplit 291
            (Packed53.rangeOne case11NBound_290_ok)
            (Packed53.rangeSplit 292
              (Packed53.rangeOne case11NBound_291_ok)
              (Packed53.rangeOne case11NBound_292_ok)))
          (Packed53.rangeSplit 294
            (Packed53.rangeOne case11NBound_293_ok)
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case11NBound_294_ok)
              (Packed53.rangeOne case11NBound_295_ok))))
        (Packed53.rangeSplit 299
          (Packed53.rangeSplit 297
            (Packed53.rangeOne case11NBound_296_ok)
            (Packed53.rangeSplit 298
              (Packed53.rangeOne case11NBound_297_ok)
              (Packed53.rangeOne case11NBound_298_ok)))
          (Packed53.rangeSplit 301
            (Packed53.rangeSplit 300
              (Packed53.rangeOne case11NBound_299_ok)
              (Packed53.rangeOne case11NBound_300_ok))
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case11NBound_301_ok)
              (Packed53.rangeOne case11NBound_302_ok)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case11NBound_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case11NBound_304_ok)
              (Packed53.rangeOne case11NBound_305_ok)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case11NBound_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case11NBound_307_ok)
              (Packed53.rangeOne case11NBound_308_ok))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case11NBound_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case11NBound_310_ok)
              (Packed53.rangeOne case11NBound_311_ok)))
          (Packed53.rangeSplit 314
            (Packed53.rangeSplit 313
              (Packed53.rangeOne case11NBound_312_ok)
              (Packed53.rangeOne case11NBound_313_ok))
            (Packed53.rangeSplit 315
              (Packed53.rangeOne case11NBound_314_ok)
              (Packed53.rangeOne case11NBound_315_ok))))))
    (Packed53.rangeSplit 329
      (Packed53.rangeSplit 322
        (Packed53.rangeSplit 319
          (Packed53.rangeSplit 317
            (Packed53.rangeOne case11NBound_316_ok)
            (Packed53.rangeSplit 318
              (Packed53.rangeOne case11NBound_317_ok)
              (Packed53.rangeOne case11NBound_318_ok)))
          (Packed53.rangeSplit 320
            (Packed53.rangeOne case11NBound_319_ok)
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case11NBound_320_ok)
              (Packed53.rangeOne case11NBound_321_ok))))
        (Packed53.rangeSplit 325
          (Packed53.rangeSplit 323
            (Packed53.rangeOne case11NBound_322_ok)
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case11NBound_323_ok)
              (Packed53.rangeOne case11NBound_324_ok)))
          (Packed53.rangeSplit 327
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case11NBound_325_ok)
              (Packed53.rangeOne case11NBound_326_ok))
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case11NBound_327_ok)
              (Packed53.rangeOne case11NBound_328_ok)))))
      (Packed53.rangeSplit 336
        (Packed53.rangeSplit 332
          (Packed53.rangeSplit 330
            (Packed53.rangeOne case11NBound_329_ok)
            (Packed53.rangeSplit 331
              (Packed53.rangeOne case11NBound_330_ok)
              (Packed53.rangeOne case11NBound_331_ok)))
          (Packed53.rangeSplit 334
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case11NBound_332_ok)
              (Packed53.rangeOne case11NBound_333_ok))
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case11NBound_334_ok)
              (Packed53.rangeOne case11NBound_335_ok))))
        (Packed53.rangeSplit 339
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case11NBound_336_ok)
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case11NBound_337_ok)
              (Packed53.rangeOne case11NBound_338_ok)))
          (Packed53.rangeSplit 341
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case11NBound_339_ok)
              (Packed53.rangeOne case11NBound_340_ok))
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case11NBound_341_ok)
              (Packed53.rangeOne case11NBound_342_ok)))))))

private theorem case11MRow_bind_c5 (i : ℕ) (h1 : 290 ≤ i) (h2 : i < 343) :
    case11MRows_5.getD (i - 290) [] =
      case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 316
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 296
        (Packed53.rangeSplit 293
          (Packed53.rangeSplit 291
            (Packed53.rangeOne case11MRow_290_bind)
            (Packed53.rangeSplit 292
              (Packed53.rangeOne case11MRow_291_bind)
              (Packed53.rangeOne case11MRow_292_bind)))
          (Packed53.rangeSplit 294
            (Packed53.rangeOne case11MRow_293_bind)
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case11MRow_294_bind)
              (Packed53.rangeOne case11MRow_295_bind))))
        (Packed53.rangeSplit 299
          (Packed53.rangeSplit 297
            (Packed53.rangeOne case11MRow_296_bind)
            (Packed53.rangeSplit 298
              (Packed53.rangeOne case11MRow_297_bind)
              (Packed53.rangeOne case11MRow_298_bind)))
          (Packed53.rangeSplit 301
            (Packed53.rangeSplit 300
              (Packed53.rangeOne case11MRow_299_bind)
              (Packed53.rangeOne case11MRow_300_bind))
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case11MRow_301_bind)
              (Packed53.rangeOne case11MRow_302_bind)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case11MRow_303_bind)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case11MRow_304_bind)
              (Packed53.rangeOne case11MRow_305_bind)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case11MRow_306_bind)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case11MRow_307_bind)
              (Packed53.rangeOne case11MRow_308_bind))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case11MRow_309_bind)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case11MRow_310_bind)
              (Packed53.rangeOne case11MRow_311_bind)))
          (Packed53.rangeSplit 314
            (Packed53.rangeSplit 313
              (Packed53.rangeOne case11MRow_312_bind)
              (Packed53.rangeOne case11MRow_313_bind))
            (Packed53.rangeSplit 315
              (Packed53.rangeOne case11MRow_314_bind)
              (Packed53.rangeOne case11MRow_315_bind))))))
    (Packed53.rangeSplit 329
      (Packed53.rangeSplit 322
        (Packed53.rangeSplit 319
          (Packed53.rangeSplit 317
            (Packed53.rangeOne case11MRow_316_bind)
            (Packed53.rangeSplit 318
              (Packed53.rangeOne case11MRow_317_bind)
              (Packed53.rangeOne case11MRow_318_bind)))
          (Packed53.rangeSplit 320
            (Packed53.rangeOne case11MRow_319_bind)
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case11MRow_320_bind)
              (Packed53.rangeOne case11MRow_321_bind))))
        (Packed53.rangeSplit 325
          (Packed53.rangeSplit 323
            (Packed53.rangeOne case11MRow_322_bind)
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case11MRow_323_bind)
              (Packed53.rangeOne case11MRow_324_bind)))
          (Packed53.rangeSplit 327
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case11MRow_325_bind)
              (Packed53.rangeOne case11MRow_326_bind))
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case11MRow_327_bind)
              (Packed53.rangeOne case11MRow_328_bind)))))
      (Packed53.rangeSplit 336
        (Packed53.rangeSplit 332
          (Packed53.rangeSplit 330
            (Packed53.rangeOne case11MRow_329_bind)
            (Packed53.rangeSplit 331
              (Packed53.rangeOne case11MRow_330_bind)
              (Packed53.rangeOne case11MRow_331_bind)))
          (Packed53.rangeSplit 334
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case11MRow_332_bind)
              (Packed53.rangeOne case11MRow_333_bind))
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case11MRow_334_bind)
              (Packed53.rangeOne case11MRow_335_bind))))
        (Packed53.rangeSplit 339
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case11MRow_336_bind)
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case11MRow_337_bind)
              (Packed53.rangeOne case11MRow_338_bind)))
          (Packed53.rangeSplit 341
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case11MRow_339_bind)
              (Packed53.rangeOne case11MRow_340_bind))
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case11MRow_341_bind)
              (Packed53.rangeOne case11MRow_342_bind)))))))

private theorem case11Row_ok_c5 (i : ℕ) (h1 : 290 ≤ i) (h2 : i < 343) :
    checkLimbsB 30 1073741824 1009 343 i 0 (spComb 0 (case11MRows_5.getD (i - 290) []) case11NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 316
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 296
        (Packed53.rangeSplit 293
          (Packed53.rangeSplit 291
            (Packed53.rangeOne case11Row_290_ok)
            (Packed53.rangeSplit 292
              (Packed53.rangeOne case11Row_291_ok)
              (Packed53.rangeOne case11Row_292_ok)))
          (Packed53.rangeSplit 294
            (Packed53.rangeOne case11Row_293_ok)
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case11Row_294_ok)
              (Packed53.rangeOne case11Row_295_ok))))
        (Packed53.rangeSplit 299
          (Packed53.rangeSplit 297
            (Packed53.rangeOne case11Row_296_ok)
            (Packed53.rangeSplit 298
              (Packed53.rangeOne case11Row_297_ok)
              (Packed53.rangeOne case11Row_298_ok)))
          (Packed53.rangeSplit 301
            (Packed53.rangeSplit 300
              (Packed53.rangeOne case11Row_299_ok)
              (Packed53.rangeOne case11Row_300_ok))
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case11Row_301_ok)
              (Packed53.rangeOne case11Row_302_ok)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case11Row_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case11Row_304_ok)
              (Packed53.rangeOne case11Row_305_ok)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case11Row_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case11Row_307_ok)
              (Packed53.rangeOne case11Row_308_ok))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case11Row_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case11Row_310_ok)
              (Packed53.rangeOne case11Row_311_ok)))
          (Packed53.rangeSplit 314
            (Packed53.rangeSplit 313
              (Packed53.rangeOne case11Row_312_ok)
              (Packed53.rangeOne case11Row_313_ok))
            (Packed53.rangeSplit 315
              (Packed53.rangeOne case11Row_314_ok)
              (Packed53.rangeOne case11Row_315_ok))))))
    (Packed53.rangeSplit 329
      (Packed53.rangeSplit 322
        (Packed53.rangeSplit 319
          (Packed53.rangeSplit 317
            (Packed53.rangeOne case11Row_316_ok)
            (Packed53.rangeSplit 318
              (Packed53.rangeOne case11Row_317_ok)
              (Packed53.rangeOne case11Row_318_ok)))
          (Packed53.rangeSplit 320
            (Packed53.rangeOne case11Row_319_ok)
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case11Row_320_ok)
              (Packed53.rangeOne case11Row_321_ok))))
        (Packed53.rangeSplit 325
          (Packed53.rangeSplit 323
            (Packed53.rangeOne case11Row_322_ok)
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case11Row_323_ok)
              (Packed53.rangeOne case11Row_324_ok)))
          (Packed53.rangeSplit 327
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case11Row_325_ok)
              (Packed53.rangeOne case11Row_326_ok))
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case11Row_327_ok)
              (Packed53.rangeOne case11Row_328_ok)))))
      (Packed53.rangeSplit 336
        (Packed53.rangeSplit 332
          (Packed53.rangeSplit 330
            (Packed53.rangeOne case11Row_329_ok)
            (Packed53.rangeSplit 331
              (Packed53.rangeOne case11Row_330_ok)
              (Packed53.rangeOne case11Row_331_ok)))
          (Packed53.rangeSplit 334
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case11Row_332_ok)
              (Packed53.rangeOne case11Row_333_ok))
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case11Row_334_ok)
              (Packed53.rangeOne case11Row_335_ok))))
        (Packed53.rangeSplit 339
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case11Row_336_ok)
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case11Row_337_ok)
              (Packed53.rangeOne case11Row_338_ok)))
          (Packed53.rangeSplit 341
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case11Row_339_ok)
              (Packed53.rangeOne case11Row_340_ok))
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case11Row_341_ok)
              (Packed53.rangeOne case11Row_342_ok)))))))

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
