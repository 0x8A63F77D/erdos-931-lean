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
  revert i
  exact (Packed53.rangeSplit 31
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case12NBound_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case12NBound_1_ok)
              (Packed53.rangeOne case12NBound_2_ok)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case12NBound_3_ok)
              (Packed53.rangeOne case12NBound_4_ok))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case12NBound_5_ok)
              (Packed53.rangeOne case12NBound_6_ok))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case12NBound_7_ok)
              (Packed53.rangeOne case12NBound_8_ok))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case12NBound_9_ok)
              (Packed53.rangeOne case12NBound_10_ok)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case12NBound_11_ok)
              (Packed53.rangeOne case12NBound_12_ok))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case12NBound_13_ok)
              (Packed53.rangeOne case12NBound_14_ok)))))
      (Packed53.rangeSplit 23
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case12NBound_15_ok)
              (Packed53.rangeOne case12NBound_16_ok))
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case12NBound_17_ok)
              (Packed53.rangeOne case12NBound_18_ok)))
          (Packed53.rangeSplit 21
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case12NBound_19_ok)
              (Packed53.rangeOne case12NBound_20_ok))
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case12NBound_21_ok)
              (Packed53.rangeOne case12NBound_22_ok))))
        (Packed53.rangeSplit 27
          (Packed53.rangeSplit 25
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case12NBound_23_ok)
              (Packed53.rangeOne case12NBound_24_ok))
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case12NBound_25_ok)
              (Packed53.rangeOne case12NBound_26_ok)))
          (Packed53.rangeSplit 29
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case12NBound_27_ok)
              (Packed53.rangeOne case12NBound_28_ok))
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case12NBound_29_ok)
              (Packed53.rangeOne case12NBound_30_ok))))))
    (Packed53.rangeSplit 46
      (Packed53.rangeSplit 38
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case12NBound_31_ok)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case12NBound_32_ok)
              (Packed53.rangeOne case12NBound_33_ok)))
          (Packed53.rangeSplit 36
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case12NBound_34_ok)
              (Packed53.rangeOne case12NBound_35_ok))
            (Packed53.rangeSplit 37
              (Packed53.rangeOne case12NBound_36_ok)
              (Packed53.rangeOne case12NBound_37_ok))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case12NBound_38_ok)
              (Packed53.rangeOne case12NBound_39_ok))
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case12NBound_40_ok)
              (Packed53.rangeOne case12NBound_41_ok)))
          (Packed53.rangeSplit 44
            (Packed53.rangeSplit 43
              (Packed53.rangeOne case12NBound_42_ok)
              (Packed53.rangeOne case12NBound_43_ok))
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case12NBound_44_ok)
              (Packed53.rangeOne case12NBound_45_ok)))))
      (Packed53.rangeSplit 54
        (Packed53.rangeSplit 50
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case12NBound_46_ok)
              (Packed53.rangeOne case12NBound_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case12NBound_48_ok)
              (Packed53.rangeOne case12NBound_49_ok)))
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case12NBound_50_ok)
              (Packed53.rangeOne case12NBound_51_ok))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case12NBound_52_ok)
              (Packed53.rangeOne case12NBound_53_ok))))
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case12NBound_54_ok)
              (Packed53.rangeOne case12NBound_55_ok))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case12NBound_56_ok)
              (Packed53.rangeOne case12NBound_57_ok)))
          (Packed53.rangeSplit 60
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case12NBound_58_ok)
              (Packed53.rangeOne case12NBound_59_ok))
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case12NBound_60_ok)
              (Packed53.rangeOne case12NBound_61_ok)))))))

private theorem case12MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 62) :
    case12MRows_0.getD (i - 0) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 31
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case12MRow_0_bind)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case12MRow_1_bind)
              (Packed53.rangeOne case12MRow_2_bind)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case12MRow_3_bind)
              (Packed53.rangeOne case12MRow_4_bind))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case12MRow_5_bind)
              (Packed53.rangeOne case12MRow_6_bind))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case12MRow_7_bind)
              (Packed53.rangeOne case12MRow_8_bind))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case12MRow_9_bind)
              (Packed53.rangeOne case12MRow_10_bind)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case12MRow_11_bind)
              (Packed53.rangeOne case12MRow_12_bind))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case12MRow_13_bind)
              (Packed53.rangeOne case12MRow_14_bind)))))
      (Packed53.rangeSplit 23
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case12MRow_15_bind)
              (Packed53.rangeOne case12MRow_16_bind))
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case12MRow_17_bind)
              (Packed53.rangeOne case12MRow_18_bind)))
          (Packed53.rangeSplit 21
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case12MRow_19_bind)
              (Packed53.rangeOne case12MRow_20_bind))
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case12MRow_21_bind)
              (Packed53.rangeOne case12MRow_22_bind))))
        (Packed53.rangeSplit 27
          (Packed53.rangeSplit 25
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case12MRow_23_bind)
              (Packed53.rangeOne case12MRow_24_bind))
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case12MRow_25_bind)
              (Packed53.rangeOne case12MRow_26_bind)))
          (Packed53.rangeSplit 29
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case12MRow_27_bind)
              (Packed53.rangeOne case12MRow_28_bind))
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case12MRow_29_bind)
              (Packed53.rangeOne case12MRow_30_bind))))))
    (Packed53.rangeSplit 46
      (Packed53.rangeSplit 38
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case12MRow_31_bind)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case12MRow_32_bind)
              (Packed53.rangeOne case12MRow_33_bind)))
          (Packed53.rangeSplit 36
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case12MRow_34_bind)
              (Packed53.rangeOne case12MRow_35_bind))
            (Packed53.rangeSplit 37
              (Packed53.rangeOne case12MRow_36_bind)
              (Packed53.rangeOne case12MRow_37_bind))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case12MRow_38_bind)
              (Packed53.rangeOne case12MRow_39_bind))
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case12MRow_40_bind)
              (Packed53.rangeOne case12MRow_41_bind)))
          (Packed53.rangeSplit 44
            (Packed53.rangeSplit 43
              (Packed53.rangeOne case12MRow_42_bind)
              (Packed53.rangeOne case12MRow_43_bind))
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case12MRow_44_bind)
              (Packed53.rangeOne case12MRow_45_bind)))))
      (Packed53.rangeSplit 54
        (Packed53.rangeSplit 50
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case12MRow_46_bind)
              (Packed53.rangeOne case12MRow_47_bind))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case12MRow_48_bind)
              (Packed53.rangeOne case12MRow_49_bind)))
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case12MRow_50_bind)
              (Packed53.rangeOne case12MRow_51_bind))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case12MRow_52_bind)
              (Packed53.rangeOne case12MRow_53_bind))))
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case12MRow_54_bind)
              (Packed53.rangeOne case12MRow_55_bind))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case12MRow_56_bind)
              (Packed53.rangeOne case12MRow_57_bind)))
          (Packed53.rangeSplit 60
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case12MRow_58_bind)
              (Packed53.rangeOne case12MRow_59_bind))
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case12MRow_60_bind)
              (Packed53.rangeOne case12MRow_61_bind)))))))

private theorem case12Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 62) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_0.getD (i - 0) []) case12NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 31
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case12Row_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case12Row_1_ok)
              (Packed53.rangeOne case12Row_2_ok)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case12Row_3_ok)
              (Packed53.rangeOne case12Row_4_ok))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case12Row_5_ok)
              (Packed53.rangeOne case12Row_6_ok))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case12Row_7_ok)
              (Packed53.rangeOne case12Row_8_ok))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case12Row_9_ok)
              (Packed53.rangeOne case12Row_10_ok)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case12Row_11_ok)
              (Packed53.rangeOne case12Row_12_ok))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case12Row_13_ok)
              (Packed53.rangeOne case12Row_14_ok)))))
      (Packed53.rangeSplit 23
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeSplit 16
              (Packed53.rangeOne case12Row_15_ok)
              (Packed53.rangeOne case12Row_16_ok))
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case12Row_17_ok)
              (Packed53.rangeOne case12Row_18_ok)))
          (Packed53.rangeSplit 21
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case12Row_19_ok)
              (Packed53.rangeOne case12Row_20_ok))
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case12Row_21_ok)
              (Packed53.rangeOne case12Row_22_ok))))
        (Packed53.rangeSplit 27
          (Packed53.rangeSplit 25
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case12Row_23_ok)
              (Packed53.rangeOne case12Row_24_ok))
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case12Row_25_ok)
              (Packed53.rangeOne case12Row_26_ok)))
          (Packed53.rangeSplit 29
            (Packed53.rangeSplit 28
              (Packed53.rangeOne case12Row_27_ok)
              (Packed53.rangeOne case12Row_28_ok))
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case12Row_29_ok)
              (Packed53.rangeOne case12Row_30_ok))))))
    (Packed53.rangeSplit 46
      (Packed53.rangeSplit 38
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case12Row_31_ok)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case12Row_32_ok)
              (Packed53.rangeOne case12Row_33_ok)))
          (Packed53.rangeSplit 36
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case12Row_34_ok)
              (Packed53.rangeOne case12Row_35_ok))
            (Packed53.rangeSplit 37
              (Packed53.rangeOne case12Row_36_ok)
              (Packed53.rangeOne case12Row_37_ok))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case12Row_38_ok)
              (Packed53.rangeOne case12Row_39_ok))
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case12Row_40_ok)
              (Packed53.rangeOne case12Row_41_ok)))
          (Packed53.rangeSplit 44
            (Packed53.rangeSplit 43
              (Packed53.rangeOne case12Row_42_ok)
              (Packed53.rangeOne case12Row_43_ok))
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case12Row_44_ok)
              (Packed53.rangeOne case12Row_45_ok)))))
      (Packed53.rangeSplit 54
        (Packed53.rangeSplit 50
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case12Row_46_ok)
              (Packed53.rangeOne case12Row_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case12Row_48_ok)
              (Packed53.rangeOne case12Row_49_ok)))
          (Packed53.rangeSplit 52
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case12Row_50_ok)
              (Packed53.rangeOne case12Row_51_ok))
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case12Row_52_ok)
              (Packed53.rangeOne case12Row_53_ok))))
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 56
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case12Row_54_ok)
              (Packed53.rangeOne case12Row_55_ok))
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case12Row_56_ok)
              (Packed53.rangeOne case12Row_57_ok)))
          (Packed53.rangeSplit 60
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case12Row_58_ok)
              (Packed53.rangeOne case12Row_59_ok))
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case12Row_60_ok)
              (Packed53.rangeOne case12Row_61_ok)))))))

private theorem case12NBound_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 93
    (Packed53.rangeSplit 77
      (Packed53.rangeSplit 69
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case12NBound_62_ok)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case12NBound_63_ok)
              (Packed53.rangeOne case12NBound_64_ok)))
          (Packed53.rangeSplit 67
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case12NBound_65_ok)
              (Packed53.rangeOne case12NBound_66_ok))
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case12NBound_67_ok)
              (Packed53.rangeOne case12NBound_68_ok))))
        (Packed53.rangeSplit 73
          (Packed53.rangeSplit 71
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case12NBound_69_ok)
              (Packed53.rangeOne case12NBound_70_ok))
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case12NBound_71_ok)
              (Packed53.rangeOne case12NBound_72_ok)))
          (Packed53.rangeSplit 75
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case12NBound_73_ok)
              (Packed53.rangeOne case12NBound_74_ok))
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case12NBound_75_ok)
              (Packed53.rangeOne case12NBound_76_ok)))))
      (Packed53.rangeSplit 85
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case12NBound_77_ok)
              (Packed53.rangeOne case12NBound_78_ok))
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case12NBound_79_ok)
              (Packed53.rangeOne case12NBound_80_ok)))
          (Packed53.rangeSplit 83
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case12NBound_81_ok)
              (Packed53.rangeOne case12NBound_82_ok))
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case12NBound_83_ok)
              (Packed53.rangeOne case12NBound_84_ok))))
        (Packed53.rangeSplit 89
          (Packed53.rangeSplit 87
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case12NBound_85_ok)
              (Packed53.rangeOne case12NBound_86_ok))
            (Packed53.rangeSplit 88
              (Packed53.rangeOne case12NBound_87_ok)
              (Packed53.rangeOne case12NBound_88_ok)))
          (Packed53.rangeSplit 91
            (Packed53.rangeSplit 90
              (Packed53.rangeOne case12NBound_89_ok)
              (Packed53.rangeOne case12NBound_90_ok))
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case12NBound_91_ok)
              (Packed53.rangeOne case12NBound_92_ok))))))
    (Packed53.rangeSplit 108
      (Packed53.rangeSplit 100
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case12NBound_93_ok)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case12NBound_94_ok)
              (Packed53.rangeOne case12NBound_95_ok)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case12NBound_96_ok)
              (Packed53.rangeOne case12NBound_97_ok))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case12NBound_98_ok)
              (Packed53.rangeOne case12NBound_99_ok))))
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeSplit 101
              (Packed53.rangeOne case12NBound_100_ok)
              (Packed53.rangeOne case12NBound_101_ok))
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case12NBound_102_ok)
              (Packed53.rangeOne case12NBound_103_ok)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case12NBound_104_ok)
              (Packed53.rangeOne case12NBound_105_ok))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case12NBound_106_ok)
              (Packed53.rangeOne case12NBound_107_ok)))))
      (Packed53.rangeSplit 116
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case12NBound_108_ok)
              (Packed53.rangeOne case12NBound_109_ok))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case12NBound_110_ok)
              (Packed53.rangeOne case12NBound_111_ok)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case12NBound_112_ok)
              (Packed53.rangeOne case12NBound_113_ok))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case12NBound_114_ok)
              (Packed53.rangeOne case12NBound_115_ok))))
        (Packed53.rangeSplit 120
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case12NBound_116_ok)
              (Packed53.rangeOne case12NBound_117_ok))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case12NBound_118_ok)
              (Packed53.rangeOne case12NBound_119_ok)))
          (Packed53.rangeSplit 122
            (Packed53.rangeSplit 121
              (Packed53.rangeOne case12NBound_120_ok)
              (Packed53.rangeOne case12NBound_121_ok))
            (Packed53.rangeSplit 123
              (Packed53.rangeOne case12NBound_122_ok)
              (Packed53.rangeOne case12NBound_123_ok)))))))

private theorem case12MRow_bind_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    case12MRows_1.getD (i - 62) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 93
    (Packed53.rangeSplit 77
      (Packed53.rangeSplit 69
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case12MRow_62_bind)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case12MRow_63_bind)
              (Packed53.rangeOne case12MRow_64_bind)))
          (Packed53.rangeSplit 67
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case12MRow_65_bind)
              (Packed53.rangeOne case12MRow_66_bind))
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case12MRow_67_bind)
              (Packed53.rangeOne case12MRow_68_bind))))
        (Packed53.rangeSplit 73
          (Packed53.rangeSplit 71
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case12MRow_69_bind)
              (Packed53.rangeOne case12MRow_70_bind))
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case12MRow_71_bind)
              (Packed53.rangeOne case12MRow_72_bind)))
          (Packed53.rangeSplit 75
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case12MRow_73_bind)
              (Packed53.rangeOne case12MRow_74_bind))
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case12MRow_75_bind)
              (Packed53.rangeOne case12MRow_76_bind)))))
      (Packed53.rangeSplit 85
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case12MRow_77_bind)
              (Packed53.rangeOne case12MRow_78_bind))
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case12MRow_79_bind)
              (Packed53.rangeOne case12MRow_80_bind)))
          (Packed53.rangeSplit 83
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case12MRow_81_bind)
              (Packed53.rangeOne case12MRow_82_bind))
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case12MRow_83_bind)
              (Packed53.rangeOne case12MRow_84_bind))))
        (Packed53.rangeSplit 89
          (Packed53.rangeSplit 87
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case12MRow_85_bind)
              (Packed53.rangeOne case12MRow_86_bind))
            (Packed53.rangeSplit 88
              (Packed53.rangeOne case12MRow_87_bind)
              (Packed53.rangeOne case12MRow_88_bind)))
          (Packed53.rangeSplit 91
            (Packed53.rangeSplit 90
              (Packed53.rangeOne case12MRow_89_bind)
              (Packed53.rangeOne case12MRow_90_bind))
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case12MRow_91_bind)
              (Packed53.rangeOne case12MRow_92_bind))))))
    (Packed53.rangeSplit 108
      (Packed53.rangeSplit 100
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case12MRow_93_bind)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case12MRow_94_bind)
              (Packed53.rangeOne case12MRow_95_bind)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case12MRow_96_bind)
              (Packed53.rangeOne case12MRow_97_bind))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case12MRow_98_bind)
              (Packed53.rangeOne case12MRow_99_bind))))
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeSplit 101
              (Packed53.rangeOne case12MRow_100_bind)
              (Packed53.rangeOne case12MRow_101_bind))
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case12MRow_102_bind)
              (Packed53.rangeOne case12MRow_103_bind)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case12MRow_104_bind)
              (Packed53.rangeOne case12MRow_105_bind))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case12MRow_106_bind)
              (Packed53.rangeOne case12MRow_107_bind)))))
      (Packed53.rangeSplit 116
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case12MRow_108_bind)
              (Packed53.rangeOne case12MRow_109_bind))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case12MRow_110_bind)
              (Packed53.rangeOne case12MRow_111_bind)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case12MRow_112_bind)
              (Packed53.rangeOne case12MRow_113_bind))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case12MRow_114_bind)
              (Packed53.rangeOne case12MRow_115_bind))))
        (Packed53.rangeSplit 120
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case12MRow_116_bind)
              (Packed53.rangeOne case12MRow_117_bind))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case12MRow_118_bind)
              (Packed53.rangeOne case12MRow_119_bind)))
          (Packed53.rangeSplit 122
            (Packed53.rangeSplit 121
              (Packed53.rangeOne case12MRow_120_bind)
              (Packed53.rangeOne case12MRow_121_bind))
            (Packed53.rangeSplit 123
              (Packed53.rangeOne case12MRow_122_bind)
              (Packed53.rangeOne case12MRow_123_bind)))))))

private theorem case12Row_ok_c1 (i : ℕ) (h1 : 62 ≤ i) (h2 : i < 124) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_1.getD (i - 62) []) case12NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 93
    (Packed53.rangeSplit 77
      (Packed53.rangeSplit 69
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case12Row_62_ok)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case12Row_63_ok)
              (Packed53.rangeOne case12Row_64_ok)))
          (Packed53.rangeSplit 67
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case12Row_65_ok)
              (Packed53.rangeOne case12Row_66_ok))
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case12Row_67_ok)
              (Packed53.rangeOne case12Row_68_ok))))
        (Packed53.rangeSplit 73
          (Packed53.rangeSplit 71
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case12Row_69_ok)
              (Packed53.rangeOne case12Row_70_ok))
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case12Row_71_ok)
              (Packed53.rangeOne case12Row_72_ok)))
          (Packed53.rangeSplit 75
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case12Row_73_ok)
              (Packed53.rangeOne case12Row_74_ok))
            (Packed53.rangeSplit 76
              (Packed53.rangeOne case12Row_75_ok)
              (Packed53.rangeOne case12Row_76_ok)))))
      (Packed53.rangeSplit 85
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeSplit 78
              (Packed53.rangeOne case12Row_77_ok)
              (Packed53.rangeOne case12Row_78_ok))
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case12Row_79_ok)
              (Packed53.rangeOne case12Row_80_ok)))
          (Packed53.rangeSplit 83
            (Packed53.rangeSplit 82
              (Packed53.rangeOne case12Row_81_ok)
              (Packed53.rangeOne case12Row_82_ok))
            (Packed53.rangeSplit 84
              (Packed53.rangeOne case12Row_83_ok)
              (Packed53.rangeOne case12Row_84_ok))))
        (Packed53.rangeSplit 89
          (Packed53.rangeSplit 87
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case12Row_85_ok)
              (Packed53.rangeOne case12Row_86_ok))
            (Packed53.rangeSplit 88
              (Packed53.rangeOne case12Row_87_ok)
              (Packed53.rangeOne case12Row_88_ok)))
          (Packed53.rangeSplit 91
            (Packed53.rangeSplit 90
              (Packed53.rangeOne case12Row_89_ok)
              (Packed53.rangeOne case12Row_90_ok))
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case12Row_91_ok)
              (Packed53.rangeOne case12Row_92_ok))))))
    (Packed53.rangeSplit 108
      (Packed53.rangeSplit 100
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case12Row_93_ok)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case12Row_94_ok)
              (Packed53.rangeOne case12Row_95_ok)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case12Row_96_ok)
              (Packed53.rangeOne case12Row_97_ok))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case12Row_98_ok)
              (Packed53.rangeOne case12Row_99_ok))))
        (Packed53.rangeSplit 104
          (Packed53.rangeSplit 102
            (Packed53.rangeSplit 101
              (Packed53.rangeOne case12Row_100_ok)
              (Packed53.rangeOne case12Row_101_ok))
            (Packed53.rangeSplit 103
              (Packed53.rangeOne case12Row_102_ok)
              (Packed53.rangeOne case12Row_103_ok)))
          (Packed53.rangeSplit 106
            (Packed53.rangeSplit 105
              (Packed53.rangeOne case12Row_104_ok)
              (Packed53.rangeOne case12Row_105_ok))
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case12Row_106_ok)
              (Packed53.rangeOne case12Row_107_ok)))))
      (Packed53.rangeSplit 116
        (Packed53.rangeSplit 112
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case12Row_108_ok)
              (Packed53.rangeOne case12Row_109_ok))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case12Row_110_ok)
              (Packed53.rangeOne case12Row_111_ok)))
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case12Row_112_ok)
              (Packed53.rangeOne case12Row_113_ok))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case12Row_114_ok)
              (Packed53.rangeOne case12Row_115_ok))))
        (Packed53.rangeSplit 120
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case12Row_116_ok)
              (Packed53.rangeOne case12Row_117_ok))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case12Row_118_ok)
              (Packed53.rangeOne case12Row_119_ok)))
          (Packed53.rangeSplit 122
            (Packed53.rangeSplit 121
              (Packed53.rangeOne case12Row_120_ok)
              (Packed53.rangeOne case12Row_121_ok))
            (Packed53.rangeSplit 123
              (Packed53.rangeOne case12Row_122_ok)
              (Packed53.rangeOne case12Row_123_ok)))))))

private theorem case12NBound_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 155
    (Packed53.rangeSplit 139
      (Packed53.rangeSplit 131
        (Packed53.rangeSplit 127
          (Packed53.rangeSplit 125
            (Packed53.rangeOne case12NBound_124_ok)
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case12NBound_125_ok)
              (Packed53.rangeOne case12NBound_126_ok)))
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case12NBound_127_ok)
              (Packed53.rangeOne case12NBound_128_ok))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case12NBound_129_ok)
              (Packed53.rangeOne case12NBound_130_ok))))
        (Packed53.rangeSplit 135
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case12NBound_131_ok)
              (Packed53.rangeOne case12NBound_132_ok))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case12NBound_133_ok)
              (Packed53.rangeOne case12NBound_134_ok)))
          (Packed53.rangeSplit 137
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case12NBound_135_ok)
              (Packed53.rangeOne case12NBound_136_ok))
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case12NBound_137_ok)
              (Packed53.rangeOne case12NBound_138_ok)))))
      (Packed53.rangeSplit 147
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case12NBound_139_ok)
              (Packed53.rangeOne case12NBound_140_ok))
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case12NBound_141_ok)
              (Packed53.rangeOne case12NBound_142_ok)))
          (Packed53.rangeSplit 145
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case12NBound_143_ok)
              (Packed53.rangeOne case12NBound_144_ok))
            (Packed53.rangeSplit 146
              (Packed53.rangeOne case12NBound_145_ok)
              (Packed53.rangeOne case12NBound_146_ok))))
        (Packed53.rangeSplit 151
          (Packed53.rangeSplit 149
            (Packed53.rangeSplit 148
              (Packed53.rangeOne case12NBound_147_ok)
              (Packed53.rangeOne case12NBound_148_ok))
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case12NBound_149_ok)
              (Packed53.rangeOne case12NBound_150_ok)))
          (Packed53.rangeSplit 153
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case12NBound_151_ok)
              (Packed53.rangeOne case12NBound_152_ok))
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case12NBound_153_ok)
              (Packed53.rangeOne case12NBound_154_ok))))))
    (Packed53.rangeSplit 170
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 158
          (Packed53.rangeSplit 156
            (Packed53.rangeOne case12NBound_155_ok)
            (Packed53.rangeSplit 157
              (Packed53.rangeOne case12NBound_156_ok)
              (Packed53.rangeOne case12NBound_157_ok)))
          (Packed53.rangeSplit 160
            (Packed53.rangeSplit 159
              (Packed53.rangeOne case12NBound_158_ok)
              (Packed53.rangeOne case12NBound_159_ok))
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case12NBound_160_ok)
              (Packed53.rangeOne case12NBound_161_ok))))
        (Packed53.rangeSplit 166
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case12NBound_162_ok)
              (Packed53.rangeOne case12NBound_163_ok))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case12NBound_164_ok)
              (Packed53.rangeOne case12NBound_165_ok)))
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case12NBound_166_ok)
              (Packed53.rangeOne case12NBound_167_ok))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case12NBound_168_ok)
              (Packed53.rangeOne case12NBound_169_ok)))))
      (Packed53.rangeSplit 178
        (Packed53.rangeSplit 174
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case12NBound_170_ok)
              (Packed53.rangeOne case12NBound_171_ok))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case12NBound_172_ok)
              (Packed53.rangeOne case12NBound_173_ok)))
          (Packed53.rangeSplit 176
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case12NBound_174_ok)
              (Packed53.rangeOne case12NBound_175_ok))
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case12NBound_176_ok)
              (Packed53.rangeOne case12NBound_177_ok))))
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 180
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case12NBound_178_ok)
              (Packed53.rangeOne case12NBound_179_ok))
            (Packed53.rangeSplit 181
              (Packed53.rangeOne case12NBound_180_ok)
              (Packed53.rangeOne case12NBound_181_ok)))
          (Packed53.rangeSplit 184
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case12NBound_182_ok)
              (Packed53.rangeOne case12NBound_183_ok))
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case12NBound_184_ok)
              (Packed53.rangeOne case12NBound_185_ok)))))))

private theorem case12MRow_bind_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    case12MRows_2.getD (i - 124) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 155
    (Packed53.rangeSplit 139
      (Packed53.rangeSplit 131
        (Packed53.rangeSplit 127
          (Packed53.rangeSplit 125
            (Packed53.rangeOne case12MRow_124_bind)
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case12MRow_125_bind)
              (Packed53.rangeOne case12MRow_126_bind)))
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case12MRow_127_bind)
              (Packed53.rangeOne case12MRow_128_bind))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case12MRow_129_bind)
              (Packed53.rangeOne case12MRow_130_bind))))
        (Packed53.rangeSplit 135
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case12MRow_131_bind)
              (Packed53.rangeOne case12MRow_132_bind))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case12MRow_133_bind)
              (Packed53.rangeOne case12MRow_134_bind)))
          (Packed53.rangeSplit 137
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case12MRow_135_bind)
              (Packed53.rangeOne case12MRow_136_bind))
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case12MRow_137_bind)
              (Packed53.rangeOne case12MRow_138_bind)))))
      (Packed53.rangeSplit 147
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case12MRow_139_bind)
              (Packed53.rangeOne case12MRow_140_bind))
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case12MRow_141_bind)
              (Packed53.rangeOne case12MRow_142_bind)))
          (Packed53.rangeSplit 145
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case12MRow_143_bind)
              (Packed53.rangeOne case12MRow_144_bind))
            (Packed53.rangeSplit 146
              (Packed53.rangeOne case12MRow_145_bind)
              (Packed53.rangeOne case12MRow_146_bind))))
        (Packed53.rangeSplit 151
          (Packed53.rangeSplit 149
            (Packed53.rangeSplit 148
              (Packed53.rangeOne case12MRow_147_bind)
              (Packed53.rangeOne case12MRow_148_bind))
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case12MRow_149_bind)
              (Packed53.rangeOne case12MRow_150_bind)))
          (Packed53.rangeSplit 153
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case12MRow_151_bind)
              (Packed53.rangeOne case12MRow_152_bind))
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case12MRow_153_bind)
              (Packed53.rangeOne case12MRow_154_bind))))))
    (Packed53.rangeSplit 170
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 158
          (Packed53.rangeSplit 156
            (Packed53.rangeOne case12MRow_155_bind)
            (Packed53.rangeSplit 157
              (Packed53.rangeOne case12MRow_156_bind)
              (Packed53.rangeOne case12MRow_157_bind)))
          (Packed53.rangeSplit 160
            (Packed53.rangeSplit 159
              (Packed53.rangeOne case12MRow_158_bind)
              (Packed53.rangeOne case12MRow_159_bind))
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case12MRow_160_bind)
              (Packed53.rangeOne case12MRow_161_bind))))
        (Packed53.rangeSplit 166
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case12MRow_162_bind)
              (Packed53.rangeOne case12MRow_163_bind))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case12MRow_164_bind)
              (Packed53.rangeOne case12MRow_165_bind)))
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case12MRow_166_bind)
              (Packed53.rangeOne case12MRow_167_bind))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case12MRow_168_bind)
              (Packed53.rangeOne case12MRow_169_bind)))))
      (Packed53.rangeSplit 178
        (Packed53.rangeSplit 174
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case12MRow_170_bind)
              (Packed53.rangeOne case12MRow_171_bind))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case12MRow_172_bind)
              (Packed53.rangeOne case12MRow_173_bind)))
          (Packed53.rangeSplit 176
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case12MRow_174_bind)
              (Packed53.rangeOne case12MRow_175_bind))
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case12MRow_176_bind)
              (Packed53.rangeOne case12MRow_177_bind))))
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 180
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case12MRow_178_bind)
              (Packed53.rangeOne case12MRow_179_bind))
            (Packed53.rangeSplit 181
              (Packed53.rangeOne case12MRow_180_bind)
              (Packed53.rangeOne case12MRow_181_bind)))
          (Packed53.rangeSplit 184
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case12MRow_182_bind)
              (Packed53.rangeOne case12MRow_183_bind))
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case12MRow_184_bind)
              (Packed53.rangeOne case12MRow_185_bind)))))))

private theorem case12Row_ok_c2 (i : ℕ) (h1 : 124 ≤ i) (h2 : i < 186) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_2.getD (i - 124) []) case12NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 155
    (Packed53.rangeSplit 139
      (Packed53.rangeSplit 131
        (Packed53.rangeSplit 127
          (Packed53.rangeSplit 125
            (Packed53.rangeOne case12Row_124_ok)
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case12Row_125_ok)
              (Packed53.rangeOne case12Row_126_ok)))
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case12Row_127_ok)
              (Packed53.rangeOne case12Row_128_ok))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case12Row_129_ok)
              (Packed53.rangeOne case12Row_130_ok))))
        (Packed53.rangeSplit 135
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case12Row_131_ok)
              (Packed53.rangeOne case12Row_132_ok))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case12Row_133_ok)
              (Packed53.rangeOne case12Row_134_ok)))
          (Packed53.rangeSplit 137
            (Packed53.rangeSplit 136
              (Packed53.rangeOne case12Row_135_ok)
              (Packed53.rangeOne case12Row_136_ok))
            (Packed53.rangeSplit 138
              (Packed53.rangeOne case12Row_137_ok)
              (Packed53.rangeOne case12Row_138_ok)))))
      (Packed53.rangeSplit 147
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeSplit 140
              (Packed53.rangeOne case12Row_139_ok)
              (Packed53.rangeOne case12Row_140_ok))
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case12Row_141_ok)
              (Packed53.rangeOne case12Row_142_ok)))
          (Packed53.rangeSplit 145
            (Packed53.rangeSplit 144
              (Packed53.rangeOne case12Row_143_ok)
              (Packed53.rangeOne case12Row_144_ok))
            (Packed53.rangeSplit 146
              (Packed53.rangeOne case12Row_145_ok)
              (Packed53.rangeOne case12Row_146_ok))))
        (Packed53.rangeSplit 151
          (Packed53.rangeSplit 149
            (Packed53.rangeSplit 148
              (Packed53.rangeOne case12Row_147_ok)
              (Packed53.rangeOne case12Row_148_ok))
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case12Row_149_ok)
              (Packed53.rangeOne case12Row_150_ok)))
          (Packed53.rangeSplit 153
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case12Row_151_ok)
              (Packed53.rangeOne case12Row_152_ok))
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case12Row_153_ok)
              (Packed53.rangeOne case12Row_154_ok))))))
    (Packed53.rangeSplit 170
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 158
          (Packed53.rangeSplit 156
            (Packed53.rangeOne case12Row_155_ok)
            (Packed53.rangeSplit 157
              (Packed53.rangeOne case12Row_156_ok)
              (Packed53.rangeOne case12Row_157_ok)))
          (Packed53.rangeSplit 160
            (Packed53.rangeSplit 159
              (Packed53.rangeOne case12Row_158_ok)
              (Packed53.rangeOne case12Row_159_ok))
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case12Row_160_ok)
              (Packed53.rangeOne case12Row_161_ok))))
        (Packed53.rangeSplit 166
          (Packed53.rangeSplit 164
            (Packed53.rangeSplit 163
              (Packed53.rangeOne case12Row_162_ok)
              (Packed53.rangeOne case12Row_163_ok))
            (Packed53.rangeSplit 165
              (Packed53.rangeOne case12Row_164_ok)
              (Packed53.rangeOne case12Row_165_ok)))
          (Packed53.rangeSplit 168
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case12Row_166_ok)
              (Packed53.rangeOne case12Row_167_ok))
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case12Row_168_ok)
              (Packed53.rangeOne case12Row_169_ok)))))
      (Packed53.rangeSplit 178
        (Packed53.rangeSplit 174
          (Packed53.rangeSplit 172
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case12Row_170_ok)
              (Packed53.rangeOne case12Row_171_ok))
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case12Row_172_ok)
              (Packed53.rangeOne case12Row_173_ok)))
          (Packed53.rangeSplit 176
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case12Row_174_ok)
              (Packed53.rangeOne case12Row_175_ok))
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case12Row_176_ok)
              (Packed53.rangeOne case12Row_177_ok))))
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 180
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case12Row_178_ok)
              (Packed53.rangeOne case12Row_179_ok))
            (Packed53.rangeSplit 181
              (Packed53.rangeOne case12Row_180_ok)
              (Packed53.rangeOne case12Row_181_ok)))
          (Packed53.rangeSplit 184
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case12Row_182_ok)
              (Packed53.rangeOne case12Row_183_ok))
            (Packed53.rangeSplit 185
              (Packed53.rangeOne case12Row_184_ok)
              (Packed53.rangeOne case12Row_185_ok)))))))

private theorem case12NBound_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 217
    (Packed53.rangeSplit 201
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 189
          (Packed53.rangeSplit 187
            (Packed53.rangeOne case12NBound_186_ok)
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case12NBound_187_ok)
              (Packed53.rangeOne case12NBound_188_ok)))
          (Packed53.rangeSplit 191
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case12NBound_189_ok)
              (Packed53.rangeOne case12NBound_190_ok))
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case12NBound_191_ok)
              (Packed53.rangeOne case12NBound_192_ok))))
        (Packed53.rangeSplit 197
          (Packed53.rangeSplit 195
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case12NBound_193_ok)
              (Packed53.rangeOne case12NBound_194_ok))
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case12NBound_195_ok)
              (Packed53.rangeOne case12NBound_196_ok)))
          (Packed53.rangeSplit 199
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case12NBound_197_ok)
              (Packed53.rangeOne case12NBound_198_ok))
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case12NBound_199_ok)
              (Packed53.rangeOne case12NBound_200_ok)))))
      (Packed53.rangeSplit 209
        (Packed53.rangeSplit 205
          (Packed53.rangeSplit 203
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case12NBound_201_ok)
              (Packed53.rangeOne case12NBound_202_ok))
            (Packed53.rangeSplit 204
              (Packed53.rangeOne case12NBound_203_ok)
              (Packed53.rangeOne case12NBound_204_ok)))
          (Packed53.rangeSplit 207
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case12NBound_205_ok)
              (Packed53.rangeOne case12NBound_206_ok))
            (Packed53.rangeSplit 208
              (Packed53.rangeOne case12NBound_207_ok)
              (Packed53.rangeOne case12NBound_208_ok))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeSplit 210
              (Packed53.rangeOne case12NBound_209_ok)
              (Packed53.rangeOne case12NBound_210_ok))
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case12NBound_211_ok)
              (Packed53.rangeOne case12NBound_212_ok)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case12NBound_213_ok)
              (Packed53.rangeOne case12NBound_214_ok))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case12NBound_215_ok)
              (Packed53.rangeOne case12NBound_216_ok))))))
    (Packed53.rangeSplit 232
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case12NBound_217_ok)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case12NBound_218_ok)
              (Packed53.rangeOne case12NBound_219_ok)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case12NBound_220_ok)
              (Packed53.rangeOne case12NBound_221_ok))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case12NBound_222_ok)
              (Packed53.rangeOne case12NBound_223_ok))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case12NBound_224_ok)
              (Packed53.rangeOne case12NBound_225_ok))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case12NBound_226_ok)
              (Packed53.rangeOne case12NBound_227_ok)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case12NBound_228_ok)
              (Packed53.rangeOne case12NBound_229_ok))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case12NBound_230_ok)
              (Packed53.rangeOne case12NBound_231_ok)))))
      (Packed53.rangeSplit 240
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case12NBound_232_ok)
              (Packed53.rangeOne case12NBound_233_ok))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case12NBound_234_ok)
              (Packed53.rangeOne case12NBound_235_ok)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case12NBound_236_ok)
              (Packed53.rangeOne case12NBound_237_ok))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case12NBound_238_ok)
              (Packed53.rangeOne case12NBound_239_ok))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case12NBound_240_ok)
              (Packed53.rangeOne case12NBound_241_ok))
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case12NBound_242_ok)
              (Packed53.rangeOne case12NBound_243_ok)))
          (Packed53.rangeSplit 246
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case12NBound_244_ok)
              (Packed53.rangeOne case12NBound_245_ok))
            (Packed53.rangeSplit 247
              (Packed53.rangeOne case12NBound_246_ok)
              (Packed53.rangeOne case12NBound_247_ok)))))))

private theorem case12MRow_bind_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    case12MRows_3.getD (i - 186) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 217
    (Packed53.rangeSplit 201
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 189
          (Packed53.rangeSplit 187
            (Packed53.rangeOne case12MRow_186_bind)
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case12MRow_187_bind)
              (Packed53.rangeOne case12MRow_188_bind)))
          (Packed53.rangeSplit 191
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case12MRow_189_bind)
              (Packed53.rangeOne case12MRow_190_bind))
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case12MRow_191_bind)
              (Packed53.rangeOne case12MRow_192_bind))))
        (Packed53.rangeSplit 197
          (Packed53.rangeSplit 195
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case12MRow_193_bind)
              (Packed53.rangeOne case12MRow_194_bind))
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case12MRow_195_bind)
              (Packed53.rangeOne case12MRow_196_bind)))
          (Packed53.rangeSplit 199
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case12MRow_197_bind)
              (Packed53.rangeOne case12MRow_198_bind))
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case12MRow_199_bind)
              (Packed53.rangeOne case12MRow_200_bind)))))
      (Packed53.rangeSplit 209
        (Packed53.rangeSplit 205
          (Packed53.rangeSplit 203
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case12MRow_201_bind)
              (Packed53.rangeOne case12MRow_202_bind))
            (Packed53.rangeSplit 204
              (Packed53.rangeOne case12MRow_203_bind)
              (Packed53.rangeOne case12MRow_204_bind)))
          (Packed53.rangeSplit 207
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case12MRow_205_bind)
              (Packed53.rangeOne case12MRow_206_bind))
            (Packed53.rangeSplit 208
              (Packed53.rangeOne case12MRow_207_bind)
              (Packed53.rangeOne case12MRow_208_bind))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeSplit 210
              (Packed53.rangeOne case12MRow_209_bind)
              (Packed53.rangeOne case12MRow_210_bind))
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case12MRow_211_bind)
              (Packed53.rangeOne case12MRow_212_bind)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case12MRow_213_bind)
              (Packed53.rangeOne case12MRow_214_bind))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case12MRow_215_bind)
              (Packed53.rangeOne case12MRow_216_bind))))))
    (Packed53.rangeSplit 232
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case12MRow_217_bind)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case12MRow_218_bind)
              (Packed53.rangeOne case12MRow_219_bind)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case12MRow_220_bind)
              (Packed53.rangeOne case12MRow_221_bind))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case12MRow_222_bind)
              (Packed53.rangeOne case12MRow_223_bind))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case12MRow_224_bind)
              (Packed53.rangeOne case12MRow_225_bind))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case12MRow_226_bind)
              (Packed53.rangeOne case12MRow_227_bind)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case12MRow_228_bind)
              (Packed53.rangeOne case12MRow_229_bind))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case12MRow_230_bind)
              (Packed53.rangeOne case12MRow_231_bind)))))
      (Packed53.rangeSplit 240
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case12MRow_232_bind)
              (Packed53.rangeOne case12MRow_233_bind))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case12MRow_234_bind)
              (Packed53.rangeOne case12MRow_235_bind)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case12MRow_236_bind)
              (Packed53.rangeOne case12MRow_237_bind))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case12MRow_238_bind)
              (Packed53.rangeOne case12MRow_239_bind))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case12MRow_240_bind)
              (Packed53.rangeOne case12MRow_241_bind))
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case12MRow_242_bind)
              (Packed53.rangeOne case12MRow_243_bind)))
          (Packed53.rangeSplit 246
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case12MRow_244_bind)
              (Packed53.rangeOne case12MRow_245_bind))
            (Packed53.rangeSplit 247
              (Packed53.rangeOne case12MRow_246_bind)
              (Packed53.rangeOne case12MRow_247_bind)))))))

private theorem case12Row_ok_c3 (i : ℕ) (h1 : 186 ≤ i) (h2 : i < 248) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_3.getD (i - 186) []) case12NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 217
    (Packed53.rangeSplit 201
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 189
          (Packed53.rangeSplit 187
            (Packed53.rangeOne case12Row_186_ok)
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case12Row_187_ok)
              (Packed53.rangeOne case12Row_188_ok)))
          (Packed53.rangeSplit 191
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case12Row_189_ok)
              (Packed53.rangeOne case12Row_190_ok))
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case12Row_191_ok)
              (Packed53.rangeOne case12Row_192_ok))))
        (Packed53.rangeSplit 197
          (Packed53.rangeSplit 195
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case12Row_193_ok)
              (Packed53.rangeOne case12Row_194_ok))
            (Packed53.rangeSplit 196
              (Packed53.rangeOne case12Row_195_ok)
              (Packed53.rangeOne case12Row_196_ok)))
          (Packed53.rangeSplit 199
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case12Row_197_ok)
              (Packed53.rangeOne case12Row_198_ok))
            (Packed53.rangeSplit 200
              (Packed53.rangeOne case12Row_199_ok)
              (Packed53.rangeOne case12Row_200_ok)))))
      (Packed53.rangeSplit 209
        (Packed53.rangeSplit 205
          (Packed53.rangeSplit 203
            (Packed53.rangeSplit 202
              (Packed53.rangeOne case12Row_201_ok)
              (Packed53.rangeOne case12Row_202_ok))
            (Packed53.rangeSplit 204
              (Packed53.rangeOne case12Row_203_ok)
              (Packed53.rangeOne case12Row_204_ok)))
          (Packed53.rangeSplit 207
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case12Row_205_ok)
              (Packed53.rangeOne case12Row_206_ok))
            (Packed53.rangeSplit 208
              (Packed53.rangeOne case12Row_207_ok)
              (Packed53.rangeOne case12Row_208_ok))))
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeSplit 210
              (Packed53.rangeOne case12Row_209_ok)
              (Packed53.rangeOne case12Row_210_ok))
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case12Row_211_ok)
              (Packed53.rangeOne case12Row_212_ok)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case12Row_213_ok)
              (Packed53.rangeOne case12Row_214_ok))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case12Row_215_ok)
              (Packed53.rangeOne case12Row_216_ok))))))
    (Packed53.rangeSplit 232
      (Packed53.rangeSplit 224
        (Packed53.rangeSplit 220
          (Packed53.rangeSplit 218
            (Packed53.rangeOne case12Row_217_ok)
            (Packed53.rangeSplit 219
              (Packed53.rangeOne case12Row_218_ok)
              (Packed53.rangeOne case12Row_219_ok)))
          (Packed53.rangeSplit 222
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case12Row_220_ok)
              (Packed53.rangeOne case12Row_221_ok))
            (Packed53.rangeSplit 223
              (Packed53.rangeOne case12Row_222_ok)
              (Packed53.rangeOne case12Row_223_ok))))
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeSplit 225
              (Packed53.rangeOne case12Row_224_ok)
              (Packed53.rangeOne case12Row_225_ok))
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case12Row_226_ok)
              (Packed53.rangeOne case12Row_227_ok)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case12Row_228_ok)
              (Packed53.rangeOne case12Row_229_ok))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case12Row_230_ok)
              (Packed53.rangeOne case12Row_231_ok)))))
      (Packed53.rangeSplit 240
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case12Row_232_ok)
              (Packed53.rangeOne case12Row_233_ok))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case12Row_234_ok)
              (Packed53.rangeOne case12Row_235_ok)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case12Row_236_ok)
              (Packed53.rangeOne case12Row_237_ok))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case12Row_238_ok)
              (Packed53.rangeOne case12Row_239_ok))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeSplit 241
              (Packed53.rangeOne case12Row_240_ok)
              (Packed53.rangeOne case12Row_241_ok))
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case12Row_242_ok)
              (Packed53.rangeOne case12Row_243_ok)))
          (Packed53.rangeSplit 246
            (Packed53.rangeSplit 245
              (Packed53.rangeOne case12Row_244_ok)
              (Packed53.rangeOne case12Row_245_ok))
            (Packed53.rangeSplit 247
              (Packed53.rangeOne case12Row_246_ok)
              (Packed53.rangeOne case12Row_247_ok)))))))

private theorem case12NBound_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 279
    (Packed53.rangeSplit 263
      (Packed53.rangeSplit 255
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeOne case12NBound_248_ok)
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case12NBound_249_ok)
              (Packed53.rangeOne case12NBound_250_ok)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case12NBound_251_ok)
              (Packed53.rangeOne case12NBound_252_ok))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case12NBound_253_ok)
              (Packed53.rangeOne case12NBound_254_ok))))
        (Packed53.rangeSplit 259
          (Packed53.rangeSplit 257
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case12NBound_255_ok)
              (Packed53.rangeOne case12NBound_256_ok))
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case12NBound_257_ok)
              (Packed53.rangeOne case12NBound_258_ok)))
          (Packed53.rangeSplit 261
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case12NBound_259_ok)
              (Packed53.rangeOne case12NBound_260_ok))
            (Packed53.rangeSplit 262
              (Packed53.rangeOne case12NBound_261_ok)
              (Packed53.rangeOne case12NBound_262_ok)))))
      (Packed53.rangeSplit 271
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeSplit 264
              (Packed53.rangeOne case12NBound_263_ok)
              (Packed53.rangeOne case12NBound_264_ok))
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case12NBound_265_ok)
              (Packed53.rangeOne case12NBound_266_ok)))
          (Packed53.rangeSplit 269
            (Packed53.rangeSplit 268
              (Packed53.rangeOne case12NBound_267_ok)
              (Packed53.rangeOne case12NBound_268_ok))
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case12NBound_269_ok)
              (Packed53.rangeOne case12NBound_270_ok))))
        (Packed53.rangeSplit 275
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case12NBound_271_ok)
              (Packed53.rangeOne case12NBound_272_ok))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case12NBound_273_ok)
              (Packed53.rangeOne case12NBound_274_ok)))
          (Packed53.rangeSplit 277
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case12NBound_275_ok)
              (Packed53.rangeOne case12NBound_276_ok))
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case12NBound_277_ok)
              (Packed53.rangeOne case12NBound_278_ok))))))
    (Packed53.rangeSplit 294
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 282
          (Packed53.rangeSplit 280
            (Packed53.rangeOne case12NBound_279_ok)
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case12NBound_280_ok)
              (Packed53.rangeOne case12NBound_281_ok)))
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case12NBound_282_ok)
              (Packed53.rangeOne case12NBound_283_ok))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case12NBound_284_ok)
              (Packed53.rangeOne case12NBound_285_ok))))
        (Packed53.rangeSplit 290
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case12NBound_286_ok)
              (Packed53.rangeOne case12NBound_287_ok))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case12NBound_288_ok)
              (Packed53.rangeOne case12NBound_289_ok)))
          (Packed53.rangeSplit 292
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case12NBound_290_ok)
              (Packed53.rangeOne case12NBound_291_ok))
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case12NBound_292_ok)
              (Packed53.rangeOne case12NBound_293_ok)))))
      (Packed53.rangeSplit 302
        (Packed53.rangeSplit 298
          (Packed53.rangeSplit 296
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case12NBound_294_ok)
              (Packed53.rangeOne case12NBound_295_ok))
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case12NBound_296_ok)
              (Packed53.rangeOne case12NBound_297_ok)))
          (Packed53.rangeSplit 300
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case12NBound_298_ok)
              (Packed53.rangeOne case12NBound_299_ok))
            (Packed53.rangeSplit 301
              (Packed53.rangeOne case12NBound_300_ok)
              (Packed53.rangeOne case12NBound_301_ok))))
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeSplit 303
              (Packed53.rangeOne case12NBound_302_ok)
              (Packed53.rangeOne case12NBound_303_ok))
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case12NBound_304_ok)
              (Packed53.rangeOne case12NBound_305_ok)))
          (Packed53.rangeSplit 308
            (Packed53.rangeSplit 307
              (Packed53.rangeOne case12NBound_306_ok)
              (Packed53.rangeOne case12NBound_307_ok))
            (Packed53.rangeSplit 309
              (Packed53.rangeOne case12NBound_308_ok)
              (Packed53.rangeOne case12NBound_309_ok)))))))

private theorem case12MRow_bind_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    case12MRows_4.getD (i - 248) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 279
    (Packed53.rangeSplit 263
      (Packed53.rangeSplit 255
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeOne case12MRow_248_bind)
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case12MRow_249_bind)
              (Packed53.rangeOne case12MRow_250_bind)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case12MRow_251_bind)
              (Packed53.rangeOne case12MRow_252_bind))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case12MRow_253_bind)
              (Packed53.rangeOne case12MRow_254_bind))))
        (Packed53.rangeSplit 259
          (Packed53.rangeSplit 257
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case12MRow_255_bind)
              (Packed53.rangeOne case12MRow_256_bind))
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case12MRow_257_bind)
              (Packed53.rangeOne case12MRow_258_bind)))
          (Packed53.rangeSplit 261
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case12MRow_259_bind)
              (Packed53.rangeOne case12MRow_260_bind))
            (Packed53.rangeSplit 262
              (Packed53.rangeOne case12MRow_261_bind)
              (Packed53.rangeOne case12MRow_262_bind)))))
      (Packed53.rangeSplit 271
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeSplit 264
              (Packed53.rangeOne case12MRow_263_bind)
              (Packed53.rangeOne case12MRow_264_bind))
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case12MRow_265_bind)
              (Packed53.rangeOne case12MRow_266_bind)))
          (Packed53.rangeSplit 269
            (Packed53.rangeSplit 268
              (Packed53.rangeOne case12MRow_267_bind)
              (Packed53.rangeOne case12MRow_268_bind))
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case12MRow_269_bind)
              (Packed53.rangeOne case12MRow_270_bind))))
        (Packed53.rangeSplit 275
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case12MRow_271_bind)
              (Packed53.rangeOne case12MRow_272_bind))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case12MRow_273_bind)
              (Packed53.rangeOne case12MRow_274_bind)))
          (Packed53.rangeSplit 277
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case12MRow_275_bind)
              (Packed53.rangeOne case12MRow_276_bind))
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case12MRow_277_bind)
              (Packed53.rangeOne case12MRow_278_bind))))))
    (Packed53.rangeSplit 294
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 282
          (Packed53.rangeSplit 280
            (Packed53.rangeOne case12MRow_279_bind)
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case12MRow_280_bind)
              (Packed53.rangeOne case12MRow_281_bind)))
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case12MRow_282_bind)
              (Packed53.rangeOne case12MRow_283_bind))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case12MRow_284_bind)
              (Packed53.rangeOne case12MRow_285_bind))))
        (Packed53.rangeSplit 290
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case12MRow_286_bind)
              (Packed53.rangeOne case12MRow_287_bind))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case12MRow_288_bind)
              (Packed53.rangeOne case12MRow_289_bind)))
          (Packed53.rangeSplit 292
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case12MRow_290_bind)
              (Packed53.rangeOne case12MRow_291_bind))
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case12MRow_292_bind)
              (Packed53.rangeOne case12MRow_293_bind)))))
      (Packed53.rangeSplit 302
        (Packed53.rangeSplit 298
          (Packed53.rangeSplit 296
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case12MRow_294_bind)
              (Packed53.rangeOne case12MRow_295_bind))
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case12MRow_296_bind)
              (Packed53.rangeOne case12MRow_297_bind)))
          (Packed53.rangeSplit 300
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case12MRow_298_bind)
              (Packed53.rangeOne case12MRow_299_bind))
            (Packed53.rangeSplit 301
              (Packed53.rangeOne case12MRow_300_bind)
              (Packed53.rangeOne case12MRow_301_bind))))
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeSplit 303
              (Packed53.rangeOne case12MRow_302_bind)
              (Packed53.rangeOne case12MRow_303_bind))
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case12MRow_304_bind)
              (Packed53.rangeOne case12MRow_305_bind)))
          (Packed53.rangeSplit 308
            (Packed53.rangeSplit 307
              (Packed53.rangeOne case12MRow_306_bind)
              (Packed53.rangeOne case12MRow_307_bind))
            (Packed53.rangeSplit 309
              (Packed53.rangeOne case12MRow_308_bind)
              (Packed53.rangeOne case12MRow_309_bind)))))))

private theorem case12Row_ok_c4 (i : ℕ) (h1 : 248 ≤ i) (h2 : i < 310) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_4.getD (i - 248) []) case12NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 279
    (Packed53.rangeSplit 263
      (Packed53.rangeSplit 255
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeOne case12Row_248_ok)
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case12Row_249_ok)
              (Packed53.rangeOne case12Row_250_ok)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case12Row_251_ok)
              (Packed53.rangeOne case12Row_252_ok))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case12Row_253_ok)
              (Packed53.rangeOne case12Row_254_ok))))
        (Packed53.rangeSplit 259
          (Packed53.rangeSplit 257
            (Packed53.rangeSplit 256
              (Packed53.rangeOne case12Row_255_ok)
              (Packed53.rangeOne case12Row_256_ok))
            (Packed53.rangeSplit 258
              (Packed53.rangeOne case12Row_257_ok)
              (Packed53.rangeOne case12Row_258_ok)))
          (Packed53.rangeSplit 261
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case12Row_259_ok)
              (Packed53.rangeOne case12Row_260_ok))
            (Packed53.rangeSplit 262
              (Packed53.rangeOne case12Row_261_ok)
              (Packed53.rangeOne case12Row_262_ok)))))
      (Packed53.rangeSplit 271
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeSplit 264
              (Packed53.rangeOne case12Row_263_ok)
              (Packed53.rangeOne case12Row_264_ok))
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case12Row_265_ok)
              (Packed53.rangeOne case12Row_266_ok)))
          (Packed53.rangeSplit 269
            (Packed53.rangeSplit 268
              (Packed53.rangeOne case12Row_267_ok)
              (Packed53.rangeOne case12Row_268_ok))
            (Packed53.rangeSplit 270
              (Packed53.rangeOne case12Row_269_ok)
              (Packed53.rangeOne case12Row_270_ok))))
        (Packed53.rangeSplit 275
          (Packed53.rangeSplit 273
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case12Row_271_ok)
              (Packed53.rangeOne case12Row_272_ok))
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case12Row_273_ok)
              (Packed53.rangeOne case12Row_274_ok)))
          (Packed53.rangeSplit 277
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case12Row_275_ok)
              (Packed53.rangeOne case12Row_276_ok))
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case12Row_277_ok)
              (Packed53.rangeOne case12Row_278_ok))))))
    (Packed53.rangeSplit 294
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 282
          (Packed53.rangeSplit 280
            (Packed53.rangeOne case12Row_279_ok)
            (Packed53.rangeSplit 281
              (Packed53.rangeOne case12Row_280_ok)
              (Packed53.rangeOne case12Row_281_ok)))
          (Packed53.rangeSplit 284
            (Packed53.rangeSplit 283
              (Packed53.rangeOne case12Row_282_ok)
              (Packed53.rangeOne case12Row_283_ok))
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case12Row_284_ok)
              (Packed53.rangeOne case12Row_285_ok))))
        (Packed53.rangeSplit 290
          (Packed53.rangeSplit 288
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case12Row_286_ok)
              (Packed53.rangeOne case12Row_287_ok))
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case12Row_288_ok)
              (Packed53.rangeOne case12Row_289_ok)))
          (Packed53.rangeSplit 292
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case12Row_290_ok)
              (Packed53.rangeOne case12Row_291_ok))
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case12Row_292_ok)
              (Packed53.rangeOne case12Row_293_ok)))))
      (Packed53.rangeSplit 302
        (Packed53.rangeSplit 298
          (Packed53.rangeSplit 296
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case12Row_294_ok)
              (Packed53.rangeOne case12Row_295_ok))
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case12Row_296_ok)
              (Packed53.rangeOne case12Row_297_ok)))
          (Packed53.rangeSplit 300
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case12Row_298_ok)
              (Packed53.rangeOne case12Row_299_ok))
            (Packed53.rangeSplit 301
              (Packed53.rangeOne case12Row_300_ok)
              (Packed53.rangeOne case12Row_301_ok))))
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeSplit 303
              (Packed53.rangeOne case12Row_302_ok)
              (Packed53.rangeOne case12Row_303_ok))
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case12Row_304_ok)
              (Packed53.rangeOne case12Row_305_ok)))
          (Packed53.rangeSplit 308
            (Packed53.rangeSplit 307
              (Packed53.rangeOne case12Row_306_ok)
              (Packed53.rangeOne case12Row_307_ok))
            (Packed53.rangeSplit 309
              (Packed53.rangeOne case12Row_308_ok)
              (Packed53.rangeOne case12Row_309_ok)))))))

private theorem case12NBound_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 372) :
    checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 341
    (Packed53.rangeSplit 325
      (Packed53.rangeSplit 317
        (Packed53.rangeSplit 313
          (Packed53.rangeSplit 311
            (Packed53.rangeOne case12NBound_310_ok)
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case12NBound_311_ok)
              (Packed53.rangeOne case12NBound_312_ok)))
          (Packed53.rangeSplit 315
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case12NBound_313_ok)
              (Packed53.rangeOne case12NBound_314_ok))
            (Packed53.rangeSplit 316
              (Packed53.rangeOne case12NBound_315_ok)
              (Packed53.rangeOne case12NBound_316_ok))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeSplit 318
              (Packed53.rangeOne case12NBound_317_ok)
              (Packed53.rangeOne case12NBound_318_ok))
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case12NBound_319_ok)
              (Packed53.rangeOne case12NBound_320_ok)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case12NBound_321_ok)
              (Packed53.rangeOne case12NBound_322_ok))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case12NBound_323_ok)
              (Packed53.rangeOne case12NBound_324_ok)))))
      (Packed53.rangeSplit 333
        (Packed53.rangeSplit 329
          (Packed53.rangeSplit 327
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case12NBound_325_ok)
              (Packed53.rangeOne case12NBound_326_ok))
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case12NBound_327_ok)
              (Packed53.rangeOne case12NBound_328_ok)))
          (Packed53.rangeSplit 331
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case12NBound_329_ok)
              (Packed53.rangeOne case12NBound_330_ok))
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case12NBound_331_ok)
              (Packed53.rangeOne case12NBound_332_ok))))
        (Packed53.rangeSplit 337
          (Packed53.rangeSplit 335
            (Packed53.rangeSplit 334
              (Packed53.rangeOne case12NBound_333_ok)
              (Packed53.rangeOne case12NBound_334_ok))
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case12NBound_335_ok)
              (Packed53.rangeOne case12NBound_336_ok)))
          (Packed53.rangeSplit 339
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case12NBound_337_ok)
              (Packed53.rangeOne case12NBound_338_ok))
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case12NBound_339_ok)
              (Packed53.rangeOne case12NBound_340_ok))))))
    (Packed53.rangeSplit 356
      (Packed53.rangeSplit 348
        (Packed53.rangeSplit 344
          (Packed53.rangeSplit 342
            (Packed53.rangeOne case12NBound_341_ok)
            (Packed53.rangeSplit 343
              (Packed53.rangeOne case12NBound_342_ok)
              (Packed53.rangeOne case12NBound_343_ok)))
          (Packed53.rangeSplit 346
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case12NBound_344_ok)
              (Packed53.rangeOne case12NBound_345_ok))
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case12NBound_346_ok)
              (Packed53.rangeOne case12NBound_347_ok))))
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case12NBound_348_ok)
              (Packed53.rangeOne case12NBound_349_ok))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case12NBound_350_ok)
              (Packed53.rangeOne case12NBound_351_ok)))
          (Packed53.rangeSplit 354
            (Packed53.rangeSplit 353
              (Packed53.rangeOne case12NBound_352_ok)
              (Packed53.rangeOne case12NBound_353_ok))
            (Packed53.rangeSplit 355
              (Packed53.rangeOne case12NBound_354_ok)
              (Packed53.rangeOne case12NBound_355_ok)))))
      (Packed53.rangeSplit 364
        (Packed53.rangeSplit 360
          (Packed53.rangeSplit 358
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case12NBound_356_ok)
              (Packed53.rangeOne case12NBound_357_ok))
            (Packed53.rangeSplit 359
              (Packed53.rangeOne case12NBound_358_ok)
              (Packed53.rangeOne case12NBound_359_ok)))
          (Packed53.rangeSplit 362
            (Packed53.rangeSplit 361
              (Packed53.rangeOne case12NBound_360_ok)
              (Packed53.rangeOne case12NBound_361_ok))
            (Packed53.rangeSplit 363
              (Packed53.rangeOne case12NBound_362_ok)
              (Packed53.rangeOne case12NBound_363_ok))))
        (Packed53.rangeSplit 368
          (Packed53.rangeSplit 366
            (Packed53.rangeSplit 365
              (Packed53.rangeOne case12NBound_364_ok)
              (Packed53.rangeOne case12NBound_365_ok))
            (Packed53.rangeSplit 367
              (Packed53.rangeOne case12NBound_366_ok)
              (Packed53.rangeOne case12NBound_367_ok)))
          (Packed53.rangeSplit 370
            (Packed53.rangeSplit 369
              (Packed53.rangeOne case12NBound_368_ok)
              (Packed53.rangeOne case12NBound_369_ok))
            (Packed53.rangeSplit 371
              (Packed53.rangeOne case12NBound_370_ok)
              (Packed53.rangeOne case12NBound_371_ok)))))))

private theorem case12MRow_bind_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 372) :
    case12MRows_5.getD (i - 310) [] =
      case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 341
    (Packed53.rangeSplit 325
      (Packed53.rangeSplit 317
        (Packed53.rangeSplit 313
          (Packed53.rangeSplit 311
            (Packed53.rangeOne case12MRow_310_bind)
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case12MRow_311_bind)
              (Packed53.rangeOne case12MRow_312_bind)))
          (Packed53.rangeSplit 315
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case12MRow_313_bind)
              (Packed53.rangeOne case12MRow_314_bind))
            (Packed53.rangeSplit 316
              (Packed53.rangeOne case12MRow_315_bind)
              (Packed53.rangeOne case12MRow_316_bind))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeSplit 318
              (Packed53.rangeOne case12MRow_317_bind)
              (Packed53.rangeOne case12MRow_318_bind))
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case12MRow_319_bind)
              (Packed53.rangeOne case12MRow_320_bind)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case12MRow_321_bind)
              (Packed53.rangeOne case12MRow_322_bind))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case12MRow_323_bind)
              (Packed53.rangeOne case12MRow_324_bind)))))
      (Packed53.rangeSplit 333
        (Packed53.rangeSplit 329
          (Packed53.rangeSplit 327
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case12MRow_325_bind)
              (Packed53.rangeOne case12MRow_326_bind))
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case12MRow_327_bind)
              (Packed53.rangeOne case12MRow_328_bind)))
          (Packed53.rangeSplit 331
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case12MRow_329_bind)
              (Packed53.rangeOne case12MRow_330_bind))
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case12MRow_331_bind)
              (Packed53.rangeOne case12MRow_332_bind))))
        (Packed53.rangeSplit 337
          (Packed53.rangeSplit 335
            (Packed53.rangeSplit 334
              (Packed53.rangeOne case12MRow_333_bind)
              (Packed53.rangeOne case12MRow_334_bind))
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case12MRow_335_bind)
              (Packed53.rangeOne case12MRow_336_bind)))
          (Packed53.rangeSplit 339
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case12MRow_337_bind)
              (Packed53.rangeOne case12MRow_338_bind))
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case12MRow_339_bind)
              (Packed53.rangeOne case12MRow_340_bind))))))
    (Packed53.rangeSplit 356
      (Packed53.rangeSplit 348
        (Packed53.rangeSplit 344
          (Packed53.rangeSplit 342
            (Packed53.rangeOne case12MRow_341_bind)
            (Packed53.rangeSplit 343
              (Packed53.rangeOne case12MRow_342_bind)
              (Packed53.rangeOne case12MRow_343_bind)))
          (Packed53.rangeSplit 346
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case12MRow_344_bind)
              (Packed53.rangeOne case12MRow_345_bind))
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case12MRow_346_bind)
              (Packed53.rangeOne case12MRow_347_bind))))
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case12MRow_348_bind)
              (Packed53.rangeOne case12MRow_349_bind))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case12MRow_350_bind)
              (Packed53.rangeOne case12MRow_351_bind)))
          (Packed53.rangeSplit 354
            (Packed53.rangeSplit 353
              (Packed53.rangeOne case12MRow_352_bind)
              (Packed53.rangeOne case12MRow_353_bind))
            (Packed53.rangeSplit 355
              (Packed53.rangeOne case12MRow_354_bind)
              (Packed53.rangeOne case12MRow_355_bind)))))
      (Packed53.rangeSplit 364
        (Packed53.rangeSplit 360
          (Packed53.rangeSplit 358
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case12MRow_356_bind)
              (Packed53.rangeOne case12MRow_357_bind))
            (Packed53.rangeSplit 359
              (Packed53.rangeOne case12MRow_358_bind)
              (Packed53.rangeOne case12MRow_359_bind)))
          (Packed53.rangeSplit 362
            (Packed53.rangeSplit 361
              (Packed53.rangeOne case12MRow_360_bind)
              (Packed53.rangeOne case12MRow_361_bind))
            (Packed53.rangeSplit 363
              (Packed53.rangeOne case12MRow_362_bind)
              (Packed53.rangeOne case12MRow_363_bind))))
        (Packed53.rangeSplit 368
          (Packed53.rangeSplit 366
            (Packed53.rangeSplit 365
              (Packed53.rangeOne case12MRow_364_bind)
              (Packed53.rangeOne case12MRow_365_bind))
            (Packed53.rangeSplit 367
              (Packed53.rangeOne case12MRow_366_bind)
              (Packed53.rangeOne case12MRow_367_bind)))
          (Packed53.rangeSplit 370
            (Packed53.rangeSplit 369
              (Packed53.rangeOne case12MRow_368_bind)
              (Packed53.rangeOne case12MRow_369_bind))
            (Packed53.rangeSplit 371
              (Packed53.rangeOne case12MRow_370_bind)
              (Packed53.rangeOne case12MRow_371_bind)))))))

private theorem case12Row_ok_c5 (i : ℕ) (h1 : 310 ≤ i) (h2 : i < 372) :
    checkLimbsB 30 1073741824 1009 372 i 0 (spComb 0 (case12MRows_5.getD (i - 310) []) case12NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 341
    (Packed53.rangeSplit 325
      (Packed53.rangeSplit 317
        (Packed53.rangeSplit 313
          (Packed53.rangeSplit 311
            (Packed53.rangeOne case12Row_310_ok)
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case12Row_311_ok)
              (Packed53.rangeOne case12Row_312_ok)))
          (Packed53.rangeSplit 315
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case12Row_313_ok)
              (Packed53.rangeOne case12Row_314_ok))
            (Packed53.rangeSplit 316
              (Packed53.rangeOne case12Row_315_ok)
              (Packed53.rangeOne case12Row_316_ok))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeSplit 318
              (Packed53.rangeOne case12Row_317_ok)
              (Packed53.rangeOne case12Row_318_ok))
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case12Row_319_ok)
              (Packed53.rangeOne case12Row_320_ok)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case12Row_321_ok)
              (Packed53.rangeOne case12Row_322_ok))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case12Row_323_ok)
              (Packed53.rangeOne case12Row_324_ok)))))
      (Packed53.rangeSplit 333
        (Packed53.rangeSplit 329
          (Packed53.rangeSplit 327
            (Packed53.rangeSplit 326
              (Packed53.rangeOne case12Row_325_ok)
              (Packed53.rangeOne case12Row_326_ok))
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case12Row_327_ok)
              (Packed53.rangeOne case12Row_328_ok)))
          (Packed53.rangeSplit 331
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case12Row_329_ok)
              (Packed53.rangeOne case12Row_330_ok))
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case12Row_331_ok)
              (Packed53.rangeOne case12Row_332_ok))))
        (Packed53.rangeSplit 337
          (Packed53.rangeSplit 335
            (Packed53.rangeSplit 334
              (Packed53.rangeOne case12Row_333_ok)
              (Packed53.rangeOne case12Row_334_ok))
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case12Row_335_ok)
              (Packed53.rangeOne case12Row_336_ok)))
          (Packed53.rangeSplit 339
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case12Row_337_ok)
              (Packed53.rangeOne case12Row_338_ok))
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case12Row_339_ok)
              (Packed53.rangeOne case12Row_340_ok))))))
    (Packed53.rangeSplit 356
      (Packed53.rangeSplit 348
        (Packed53.rangeSplit 344
          (Packed53.rangeSplit 342
            (Packed53.rangeOne case12Row_341_ok)
            (Packed53.rangeSplit 343
              (Packed53.rangeOne case12Row_342_ok)
              (Packed53.rangeOne case12Row_343_ok)))
          (Packed53.rangeSplit 346
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case12Row_344_ok)
              (Packed53.rangeOne case12Row_345_ok))
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case12Row_346_ok)
              (Packed53.rangeOne case12Row_347_ok))))
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case12Row_348_ok)
              (Packed53.rangeOne case12Row_349_ok))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case12Row_350_ok)
              (Packed53.rangeOne case12Row_351_ok)))
          (Packed53.rangeSplit 354
            (Packed53.rangeSplit 353
              (Packed53.rangeOne case12Row_352_ok)
              (Packed53.rangeOne case12Row_353_ok))
            (Packed53.rangeSplit 355
              (Packed53.rangeOne case12Row_354_ok)
              (Packed53.rangeOne case12Row_355_ok)))))
      (Packed53.rangeSplit 364
        (Packed53.rangeSplit 360
          (Packed53.rangeSplit 358
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case12Row_356_ok)
              (Packed53.rangeOne case12Row_357_ok))
            (Packed53.rangeSplit 359
              (Packed53.rangeOne case12Row_358_ok)
              (Packed53.rangeOne case12Row_359_ok)))
          (Packed53.rangeSplit 362
            (Packed53.rangeSplit 361
              (Packed53.rangeOne case12Row_360_ok)
              (Packed53.rangeOne case12Row_361_ok))
            (Packed53.rangeSplit 363
              (Packed53.rangeOne case12Row_362_ok)
              (Packed53.rangeOne case12Row_363_ok))))
        (Packed53.rangeSplit 368
          (Packed53.rangeSplit 366
            (Packed53.rangeSplit 365
              (Packed53.rangeOne case12Row_364_ok)
              (Packed53.rangeOne case12Row_365_ok))
            (Packed53.rangeSplit 367
              (Packed53.rangeOne case12Row_366_ok)
              (Packed53.rangeOne case12Row_367_ok)))
          (Packed53.rangeSplit 370
            (Packed53.rangeSplit 369
              (Packed53.rangeOne case12Row_368_ok)
              (Packed53.rangeOne case12Row_369_ok))
            (Packed53.rangeSplit 371
              (Packed53.rangeOne case12Row_370_ok)
              (Packed53.rangeOne case12Row_371_ok)))))))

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
