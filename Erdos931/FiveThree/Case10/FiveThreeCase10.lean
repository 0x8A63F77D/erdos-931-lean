module
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check0
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check1
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check2
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check3
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check4
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check5
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check6
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check7
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check8
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check9
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check10
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check11
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check12
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check13
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check14
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check15
public import Erdos931.FiveThree.Case10.FiveThreeCase10Check16

@[expose] public section

/-!
# Verified Case 10 (`(2, 9/4)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 17 adaptive kernel-checked mod-1009 inverse chunks
(1017×1017, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case10MRows_0 : List (List ℕ) := [
  case10MRow_0, case10MRow_1, case10MRow_2, case10MRow_3, case10MRow_4, case10MRow_5, case10MRow_6, case10MRow_7,
  case10MRow_8, case10MRow_9, case10MRow_10, case10MRow_11, case10MRow_12, case10MRow_13, case10MRow_14, case10MRow_15,
  case10MRow_16, case10MRow_17, case10MRow_18, case10MRow_19, case10MRow_20, case10MRow_21, case10MRow_22, case10MRow_23,
  case10MRow_24, case10MRow_25, case10MRow_26, case10MRow_27, case10MRow_28, case10MRow_29, case10MRow_30, case10MRow_31,
  case10MRow_32, case10MRow_33, case10MRow_34, case10MRow_35, case10MRow_36, case10MRow_37, case10MRow_38, case10MRow_39,
  case10MRow_40, case10MRow_41, case10MRow_42, case10MRow_43, case10MRow_44, case10MRow_45, case10MRow_46, case10MRow_47,
  case10MRow_48, case10MRow_49, case10MRow_50, case10MRow_51, case10MRow_52, case10MRow_53, case10MRow_54, case10MRow_55,
  case10MRow_56, case10MRow_57, case10MRow_58, case10MRow_59
]
private theorem case10MRows_0_len : case10MRows_0.length = 60 := by simp only [case10MRows_0, List.length_cons, List.length_nil]

private def case10MRows_1 : List (List ℕ) := [
  case10MRow_60, case10MRow_61, case10MRow_62, case10MRow_63, case10MRow_64, case10MRow_65, case10MRow_66, case10MRow_67,
  case10MRow_68, case10MRow_69, case10MRow_70, case10MRow_71, case10MRow_72, case10MRow_73, case10MRow_74, case10MRow_75,
  case10MRow_76, case10MRow_77, case10MRow_78, case10MRow_79, case10MRow_80, case10MRow_81, case10MRow_82, case10MRow_83,
  case10MRow_84, case10MRow_85, case10MRow_86, case10MRow_87, case10MRow_88, case10MRow_89, case10MRow_90, case10MRow_91,
  case10MRow_92, case10MRow_93, case10MRow_94, case10MRow_95, case10MRow_96, case10MRow_97, case10MRow_98, case10MRow_99,
  case10MRow_100, case10MRow_101, case10MRow_102, case10MRow_103, case10MRow_104, case10MRow_105, case10MRow_106, case10MRow_107,
  case10MRow_108, case10MRow_109, case10MRow_110, case10MRow_111, case10MRow_112, case10MRow_113, case10MRow_114, case10MRow_115,
  case10MRow_116, case10MRow_117, case10MRow_118, case10MRow_119
]
private theorem case10MRows_1_len : case10MRows_1.length = 60 := by simp only [case10MRows_1, List.length_cons, List.length_nil]

private def case10MRows_2 : List (List ℕ) := [
  case10MRow_120, case10MRow_121, case10MRow_122, case10MRow_123, case10MRow_124, case10MRow_125, case10MRow_126, case10MRow_127,
  case10MRow_128, case10MRow_129, case10MRow_130, case10MRow_131, case10MRow_132, case10MRow_133, case10MRow_134, case10MRow_135,
  case10MRow_136, case10MRow_137, case10MRow_138, case10MRow_139, case10MRow_140, case10MRow_141, case10MRow_142, case10MRow_143,
  case10MRow_144, case10MRow_145, case10MRow_146, case10MRow_147, case10MRow_148, case10MRow_149, case10MRow_150, case10MRow_151,
  case10MRow_152, case10MRow_153, case10MRow_154, case10MRow_155, case10MRow_156, case10MRow_157, case10MRow_158, case10MRow_159,
  case10MRow_160, case10MRow_161, case10MRow_162, case10MRow_163, case10MRow_164, case10MRow_165, case10MRow_166, case10MRow_167,
  case10MRow_168, case10MRow_169, case10MRow_170, case10MRow_171, case10MRow_172, case10MRow_173, case10MRow_174, case10MRow_175,
  case10MRow_176, case10MRow_177, case10MRow_178, case10MRow_179
]
private theorem case10MRows_2_len : case10MRows_2.length = 60 := by simp only [case10MRows_2, List.length_cons, List.length_nil]

private def case10MRows_3 : List (List ℕ) := [
  case10MRow_180, case10MRow_181, case10MRow_182, case10MRow_183, case10MRow_184, case10MRow_185, case10MRow_186, case10MRow_187,
  case10MRow_188, case10MRow_189, case10MRow_190, case10MRow_191, case10MRow_192, case10MRow_193, case10MRow_194, case10MRow_195,
  case10MRow_196, case10MRow_197, case10MRow_198, case10MRow_199, case10MRow_200, case10MRow_201, case10MRow_202, case10MRow_203,
  case10MRow_204, case10MRow_205, case10MRow_206, case10MRow_207, case10MRow_208, case10MRow_209, case10MRow_210, case10MRow_211,
  case10MRow_212, case10MRow_213, case10MRow_214, case10MRow_215, case10MRow_216, case10MRow_217, case10MRow_218, case10MRow_219,
  case10MRow_220, case10MRow_221, case10MRow_222, case10MRow_223, case10MRow_224, case10MRow_225, case10MRow_226, case10MRow_227,
  case10MRow_228, case10MRow_229, case10MRow_230, case10MRow_231, case10MRow_232, case10MRow_233, case10MRow_234, case10MRow_235,
  case10MRow_236, case10MRow_237, case10MRow_238, case10MRow_239
]
private theorem case10MRows_3_len : case10MRows_3.length = 60 := by simp only [case10MRows_3, List.length_cons, List.length_nil]

private def case10MRows_4 : List (List ℕ) := [
  case10MRow_240, case10MRow_241, case10MRow_242, case10MRow_243, case10MRow_244, case10MRow_245, case10MRow_246, case10MRow_247,
  case10MRow_248, case10MRow_249, case10MRow_250, case10MRow_251, case10MRow_252, case10MRow_253, case10MRow_254, case10MRow_255,
  case10MRow_256, case10MRow_257, case10MRow_258, case10MRow_259, case10MRow_260, case10MRow_261, case10MRow_262, case10MRow_263,
  case10MRow_264, case10MRow_265, case10MRow_266, case10MRow_267, case10MRow_268, case10MRow_269, case10MRow_270, case10MRow_271,
  case10MRow_272, case10MRow_273, case10MRow_274, case10MRow_275, case10MRow_276, case10MRow_277, case10MRow_278, case10MRow_279,
  case10MRow_280, case10MRow_281, case10MRow_282, case10MRow_283, case10MRow_284, case10MRow_285, case10MRow_286, case10MRow_287,
  case10MRow_288, case10MRow_289, case10MRow_290, case10MRow_291, case10MRow_292, case10MRow_293, case10MRow_294, case10MRow_295,
  case10MRow_296, case10MRow_297, case10MRow_298, case10MRow_299
]
private theorem case10MRows_4_len : case10MRows_4.length = 60 := by simp only [case10MRows_4, List.length_cons, List.length_nil]

private def case10MRows_5 : List (List ℕ) := [
  case10MRow_300, case10MRow_301, case10MRow_302, case10MRow_303, case10MRow_304, case10MRow_305, case10MRow_306, case10MRow_307,
  case10MRow_308, case10MRow_309, case10MRow_310, case10MRow_311, case10MRow_312, case10MRow_313, case10MRow_314, case10MRow_315,
  case10MRow_316, case10MRow_317, case10MRow_318, case10MRow_319, case10MRow_320, case10MRow_321, case10MRow_322, case10MRow_323,
  case10MRow_324, case10MRow_325, case10MRow_326, case10MRow_327, case10MRow_328, case10MRow_329, case10MRow_330, case10MRow_331,
  case10MRow_332, case10MRow_333, case10MRow_334, case10MRow_335, case10MRow_336, case10MRow_337, case10MRow_338, case10MRow_339,
  case10MRow_340, case10MRow_341, case10MRow_342, case10MRow_343, case10MRow_344, case10MRow_345, case10MRow_346, case10MRow_347,
  case10MRow_348, case10MRow_349, case10MRow_350, case10MRow_351, case10MRow_352, case10MRow_353, case10MRow_354, case10MRow_355,
  case10MRow_356, case10MRow_357, case10MRow_358, case10MRow_359
]
private theorem case10MRows_5_len : case10MRows_5.length = 60 := by simp only [case10MRows_5, List.length_cons, List.length_nil]

private def case10MRows_6 : List (List ℕ) := [
  case10MRow_360, case10MRow_361, case10MRow_362, case10MRow_363, case10MRow_364, case10MRow_365, case10MRow_366, case10MRow_367,
  case10MRow_368, case10MRow_369, case10MRow_370, case10MRow_371, case10MRow_372, case10MRow_373, case10MRow_374, case10MRow_375,
  case10MRow_376, case10MRow_377, case10MRow_378, case10MRow_379, case10MRow_380, case10MRow_381, case10MRow_382, case10MRow_383,
  case10MRow_384, case10MRow_385, case10MRow_386, case10MRow_387, case10MRow_388, case10MRow_389, case10MRow_390, case10MRow_391,
  case10MRow_392, case10MRow_393, case10MRow_394, case10MRow_395, case10MRow_396, case10MRow_397, case10MRow_398, case10MRow_399,
  case10MRow_400, case10MRow_401, case10MRow_402, case10MRow_403, case10MRow_404, case10MRow_405, case10MRow_406, case10MRow_407,
  case10MRow_408, case10MRow_409, case10MRow_410, case10MRow_411, case10MRow_412, case10MRow_413, case10MRow_414, case10MRow_415,
  case10MRow_416, case10MRow_417, case10MRow_418, case10MRow_419
]
private theorem case10MRows_6_len : case10MRows_6.length = 60 := by simp only [case10MRows_6, List.length_cons, List.length_nil]

private def case10MRows_7 : List (List ℕ) := [
  case10MRow_420, case10MRow_421, case10MRow_422, case10MRow_423, case10MRow_424, case10MRow_425, case10MRow_426, case10MRow_427,
  case10MRow_428, case10MRow_429, case10MRow_430, case10MRow_431, case10MRow_432, case10MRow_433, case10MRow_434, case10MRow_435,
  case10MRow_436, case10MRow_437, case10MRow_438, case10MRow_439, case10MRow_440, case10MRow_441, case10MRow_442, case10MRow_443,
  case10MRow_444, case10MRow_445, case10MRow_446, case10MRow_447, case10MRow_448, case10MRow_449, case10MRow_450, case10MRow_451,
  case10MRow_452, case10MRow_453, case10MRow_454, case10MRow_455, case10MRow_456, case10MRow_457, case10MRow_458, case10MRow_459,
  case10MRow_460, case10MRow_461, case10MRow_462, case10MRow_463, case10MRow_464, case10MRow_465, case10MRow_466, case10MRow_467,
  case10MRow_468, case10MRow_469, case10MRow_470, case10MRow_471, case10MRow_472, case10MRow_473, case10MRow_474, case10MRow_475,
  case10MRow_476, case10MRow_477, case10MRow_478, case10MRow_479
]
private theorem case10MRows_7_len : case10MRows_7.length = 60 := by simp only [case10MRows_7, List.length_cons, List.length_nil]

private def case10MRows_8 : List (List ℕ) := [
  case10MRow_480, case10MRow_481, case10MRow_482, case10MRow_483, case10MRow_484, case10MRow_485, case10MRow_486, case10MRow_487,
  case10MRow_488, case10MRow_489, case10MRow_490, case10MRow_491, case10MRow_492, case10MRow_493, case10MRow_494, case10MRow_495,
  case10MRow_496, case10MRow_497, case10MRow_498, case10MRow_499, case10MRow_500, case10MRow_501, case10MRow_502, case10MRow_503,
  case10MRow_504, case10MRow_505, case10MRow_506, case10MRow_507, case10MRow_508, case10MRow_509, case10MRow_510, case10MRow_511,
  case10MRow_512, case10MRow_513, case10MRow_514, case10MRow_515, case10MRow_516, case10MRow_517, case10MRow_518, case10MRow_519,
  case10MRow_520, case10MRow_521, case10MRow_522, case10MRow_523, case10MRow_524, case10MRow_525, case10MRow_526, case10MRow_527,
  case10MRow_528, case10MRow_529, case10MRow_530, case10MRow_531, case10MRow_532, case10MRow_533, case10MRow_534, case10MRow_535,
  case10MRow_536, case10MRow_537, case10MRow_538, case10MRow_539
]
private theorem case10MRows_8_len : case10MRows_8.length = 60 := by simp only [case10MRows_8, List.length_cons, List.length_nil]

private def case10MRows_9 : List (List ℕ) := [
  case10MRow_540, case10MRow_541, case10MRow_542, case10MRow_543, case10MRow_544, case10MRow_545, case10MRow_546, case10MRow_547,
  case10MRow_548, case10MRow_549, case10MRow_550, case10MRow_551, case10MRow_552, case10MRow_553, case10MRow_554, case10MRow_555,
  case10MRow_556, case10MRow_557, case10MRow_558, case10MRow_559, case10MRow_560, case10MRow_561, case10MRow_562, case10MRow_563,
  case10MRow_564, case10MRow_565, case10MRow_566, case10MRow_567, case10MRow_568, case10MRow_569, case10MRow_570, case10MRow_571,
  case10MRow_572, case10MRow_573, case10MRow_574, case10MRow_575, case10MRow_576, case10MRow_577, case10MRow_578, case10MRow_579,
  case10MRow_580, case10MRow_581, case10MRow_582, case10MRow_583, case10MRow_584, case10MRow_585, case10MRow_586, case10MRow_587,
  case10MRow_588, case10MRow_589, case10MRow_590, case10MRow_591, case10MRow_592, case10MRow_593, case10MRow_594, case10MRow_595,
  case10MRow_596, case10MRow_597, case10MRow_598, case10MRow_599
]
private theorem case10MRows_9_len : case10MRows_9.length = 60 := by simp only [case10MRows_9, List.length_cons, List.length_nil]

private def case10MRows_10 : List (List ℕ) := [
  case10MRow_600, case10MRow_601, case10MRow_602, case10MRow_603, case10MRow_604, case10MRow_605, case10MRow_606, case10MRow_607,
  case10MRow_608, case10MRow_609, case10MRow_610, case10MRow_611, case10MRow_612, case10MRow_613, case10MRow_614, case10MRow_615,
  case10MRow_616, case10MRow_617, case10MRow_618, case10MRow_619, case10MRow_620, case10MRow_621, case10MRow_622, case10MRow_623,
  case10MRow_624, case10MRow_625, case10MRow_626, case10MRow_627, case10MRow_628, case10MRow_629, case10MRow_630, case10MRow_631,
  case10MRow_632, case10MRow_633, case10MRow_634, case10MRow_635, case10MRow_636, case10MRow_637, case10MRow_638, case10MRow_639,
  case10MRow_640, case10MRow_641, case10MRow_642, case10MRow_643, case10MRow_644, case10MRow_645, case10MRow_646, case10MRow_647,
  case10MRow_648, case10MRow_649, case10MRow_650, case10MRow_651, case10MRow_652, case10MRow_653, case10MRow_654, case10MRow_655,
  case10MRow_656, case10MRow_657, case10MRow_658, case10MRow_659
]
private theorem case10MRows_10_len : case10MRows_10.length = 60 := by simp only [case10MRows_10, List.length_cons, List.length_nil]

private def case10MRows_11 : List (List ℕ) := [
  case10MRow_660, case10MRow_661, case10MRow_662, case10MRow_663, case10MRow_664, case10MRow_665, case10MRow_666, case10MRow_667,
  case10MRow_668, case10MRow_669, case10MRow_670, case10MRow_671, case10MRow_672, case10MRow_673, case10MRow_674, case10MRow_675,
  case10MRow_676, case10MRow_677, case10MRow_678, case10MRow_679, case10MRow_680, case10MRow_681, case10MRow_682, case10MRow_683,
  case10MRow_684, case10MRow_685, case10MRow_686, case10MRow_687, case10MRow_688, case10MRow_689, case10MRow_690, case10MRow_691,
  case10MRow_692, case10MRow_693, case10MRow_694, case10MRow_695, case10MRow_696, case10MRow_697, case10MRow_698, case10MRow_699,
  case10MRow_700, case10MRow_701, case10MRow_702, case10MRow_703, case10MRow_704, case10MRow_705, case10MRow_706, case10MRow_707,
  case10MRow_708, case10MRow_709, case10MRow_710, case10MRow_711, case10MRow_712, case10MRow_713, case10MRow_714, case10MRow_715,
  case10MRow_716, case10MRow_717, case10MRow_718, case10MRow_719
]
private theorem case10MRows_11_len : case10MRows_11.length = 60 := by simp only [case10MRows_11, List.length_cons, List.length_nil]

private def case10MRows_12 : List (List ℕ) := [
  case10MRow_720, case10MRow_721, case10MRow_722, case10MRow_723, case10MRow_724, case10MRow_725, case10MRow_726, case10MRow_727,
  case10MRow_728, case10MRow_729, case10MRow_730, case10MRow_731, case10MRow_732, case10MRow_733, case10MRow_734, case10MRow_735,
  case10MRow_736, case10MRow_737, case10MRow_738, case10MRow_739, case10MRow_740, case10MRow_741, case10MRow_742, case10MRow_743,
  case10MRow_744, case10MRow_745, case10MRow_746, case10MRow_747, case10MRow_748, case10MRow_749, case10MRow_750, case10MRow_751,
  case10MRow_752, case10MRow_753, case10MRow_754, case10MRow_755, case10MRow_756, case10MRow_757, case10MRow_758, case10MRow_759,
  case10MRow_760, case10MRow_761, case10MRow_762, case10MRow_763, case10MRow_764, case10MRow_765, case10MRow_766, case10MRow_767,
  case10MRow_768, case10MRow_769, case10MRow_770, case10MRow_771, case10MRow_772, case10MRow_773, case10MRow_774, case10MRow_775,
  case10MRow_776, case10MRow_777, case10MRow_778, case10MRow_779
]
private theorem case10MRows_12_len : case10MRows_12.length = 60 := by simp only [case10MRows_12, List.length_cons, List.length_nil]

private def case10MRows_13 : List (List ℕ) := [
  case10MRow_780, case10MRow_781, case10MRow_782, case10MRow_783, case10MRow_784, case10MRow_785, case10MRow_786, case10MRow_787,
  case10MRow_788, case10MRow_789, case10MRow_790, case10MRow_791, case10MRow_792, case10MRow_793, case10MRow_794, case10MRow_795,
  case10MRow_796, case10MRow_797, case10MRow_798, case10MRow_799, case10MRow_800, case10MRow_801, case10MRow_802, case10MRow_803,
  case10MRow_804, case10MRow_805, case10MRow_806, case10MRow_807, case10MRow_808, case10MRow_809, case10MRow_810, case10MRow_811,
  case10MRow_812, case10MRow_813, case10MRow_814, case10MRow_815, case10MRow_816, case10MRow_817, case10MRow_818, case10MRow_819,
  case10MRow_820, case10MRow_821, case10MRow_822, case10MRow_823, case10MRow_824, case10MRow_825, case10MRow_826, case10MRow_827,
  case10MRow_828, case10MRow_829, case10MRow_830, case10MRow_831, case10MRow_832, case10MRow_833, case10MRow_834, case10MRow_835,
  case10MRow_836, case10MRow_837, case10MRow_838, case10MRow_839
]
private theorem case10MRows_13_len : case10MRows_13.length = 60 := by simp only [case10MRows_13, List.length_cons, List.length_nil]

private def case10MRows_14 : List (List ℕ) := [
  case10MRow_840, case10MRow_841, case10MRow_842, case10MRow_843, case10MRow_844, case10MRow_845, case10MRow_846, case10MRow_847,
  case10MRow_848, case10MRow_849, case10MRow_850, case10MRow_851, case10MRow_852, case10MRow_853, case10MRow_854, case10MRow_855,
  case10MRow_856, case10MRow_857, case10MRow_858, case10MRow_859, case10MRow_860, case10MRow_861, case10MRow_862, case10MRow_863,
  case10MRow_864, case10MRow_865, case10MRow_866, case10MRow_867, case10MRow_868, case10MRow_869, case10MRow_870, case10MRow_871,
  case10MRow_872, case10MRow_873, case10MRow_874, case10MRow_875, case10MRow_876, case10MRow_877, case10MRow_878, case10MRow_879,
  case10MRow_880, case10MRow_881, case10MRow_882, case10MRow_883, case10MRow_884, case10MRow_885, case10MRow_886, case10MRow_887,
  case10MRow_888, case10MRow_889, case10MRow_890, case10MRow_891, case10MRow_892, case10MRow_893, case10MRow_894, case10MRow_895,
  case10MRow_896, case10MRow_897, case10MRow_898, case10MRow_899
]
private theorem case10MRows_14_len : case10MRows_14.length = 60 := by simp only [case10MRows_14, List.length_cons, List.length_nil]

private def case10MRows_15 : List (List ℕ) := [
  case10MRow_900, case10MRow_901, case10MRow_902, case10MRow_903, case10MRow_904, case10MRow_905, case10MRow_906, case10MRow_907,
  case10MRow_908, case10MRow_909, case10MRow_910, case10MRow_911, case10MRow_912, case10MRow_913, case10MRow_914, case10MRow_915,
  case10MRow_916, case10MRow_917, case10MRow_918, case10MRow_919, case10MRow_920, case10MRow_921, case10MRow_922, case10MRow_923,
  case10MRow_924, case10MRow_925, case10MRow_926, case10MRow_927, case10MRow_928, case10MRow_929, case10MRow_930, case10MRow_931,
  case10MRow_932, case10MRow_933, case10MRow_934, case10MRow_935, case10MRow_936, case10MRow_937, case10MRow_938, case10MRow_939,
  case10MRow_940, case10MRow_941, case10MRow_942, case10MRow_943, case10MRow_944, case10MRow_945, case10MRow_946, case10MRow_947,
  case10MRow_948, case10MRow_949, case10MRow_950, case10MRow_951, case10MRow_952, case10MRow_953, case10MRow_954, case10MRow_955,
  case10MRow_956, case10MRow_957, case10MRow_958, case10MRow_959
]
private theorem case10MRows_15_len : case10MRows_15.length = 60 := by simp only [case10MRows_15, List.length_cons, List.length_nil]

private def case10MRows_16 : List (List ℕ) := [
  case10MRow_960, case10MRow_961, case10MRow_962, case10MRow_963, case10MRow_964, case10MRow_965, case10MRow_966, case10MRow_967,
  case10MRow_968, case10MRow_969, case10MRow_970, case10MRow_971, case10MRow_972, case10MRow_973, case10MRow_974, case10MRow_975,
  case10MRow_976, case10MRow_977, case10MRow_978, case10MRow_979, case10MRow_980, case10MRow_981, case10MRow_982, case10MRow_983,
  case10MRow_984, case10MRow_985, case10MRow_986, case10MRow_987, case10MRow_988, case10MRow_989, case10MRow_990, case10MRow_991,
  case10MRow_992, case10MRow_993, case10MRow_994, case10MRow_995, case10MRow_996, case10MRow_997, case10MRow_998, case10MRow_999,
  case10MRow_1000, case10MRow_1001, case10MRow_1002, case10MRow_1003, case10MRow_1004, case10MRow_1005, case10MRow_1006, case10MRow_1007,
  case10MRow_1008, case10MRow_1009, case10MRow_1010, case10MRow_1011, case10MRow_1012, case10MRow_1013, case10MRow_1014, case10MRow_1015,
  case10MRow_1016
]
private theorem case10MRows_16_len : case10MRows_16.length = 57 := by simp only [case10MRows_16, List.length_cons, List.length_nil]

private def case10MTree_0_2 : List (List ℕ) := case10MRows_0 ++ case10MRows_1
private theorem case10MTree_0_2_len : case10MTree_0_2.length = 120 := by simp only [case10MTree_0_2, List.length_append, case10MRows_0_len, case10MRows_1_len]
private def case10MTree_2_4 : List (List ℕ) := case10MRows_2 ++ case10MRows_3
private theorem case10MTree_2_4_len : case10MTree_2_4.length = 120 := by simp only [case10MTree_2_4, List.length_append, case10MRows_2_len, case10MRows_3_len]
private def case10MTree_0_4 : List (List ℕ) := case10MTree_0_2 ++ case10MTree_2_4
private theorem case10MTree_0_4_len : case10MTree_0_4.length = 240 := by simp only [case10MTree_0_4, List.length_append, case10MTree_0_2_len, case10MTree_2_4_len]
private def case10MTree_4_6 : List (List ℕ) := case10MRows_4 ++ case10MRows_5
private theorem case10MTree_4_6_len : case10MTree_4_6.length = 120 := by simp only [case10MTree_4_6, List.length_append, case10MRows_4_len, case10MRows_5_len]
private def case10MTree_6_8 : List (List ℕ) := case10MRows_6 ++ case10MRows_7
private theorem case10MTree_6_8_len : case10MTree_6_8.length = 120 := by simp only [case10MTree_6_8, List.length_append, case10MRows_6_len, case10MRows_7_len]
private def case10MTree_4_8 : List (List ℕ) := case10MTree_4_6 ++ case10MTree_6_8
private theorem case10MTree_4_8_len : case10MTree_4_8.length = 240 := by simp only [case10MTree_4_8, List.length_append, case10MTree_4_6_len, case10MTree_6_8_len]
private def case10MTree_0_8 : List (List ℕ) := case10MTree_0_4 ++ case10MTree_4_8
private theorem case10MTree_0_8_len : case10MTree_0_8.length = 480 := by simp only [case10MTree_0_8, List.length_append, case10MTree_0_4_len, case10MTree_4_8_len]
private def case10MTree_8_10 : List (List ℕ) := case10MRows_8 ++ case10MRows_9
private theorem case10MTree_8_10_len : case10MTree_8_10.length = 120 := by simp only [case10MTree_8_10, List.length_append, case10MRows_8_len, case10MRows_9_len]
private def case10MTree_10_12 : List (List ℕ) := case10MRows_10 ++ case10MRows_11
private theorem case10MTree_10_12_len : case10MTree_10_12.length = 120 := by simp only [case10MTree_10_12, List.length_append, case10MRows_10_len, case10MRows_11_len]
private def case10MTree_8_12 : List (List ℕ) := case10MTree_8_10 ++ case10MTree_10_12
private theorem case10MTree_8_12_len : case10MTree_8_12.length = 240 := by simp only [case10MTree_8_12, List.length_append, case10MTree_8_10_len, case10MTree_10_12_len]
private def case10MTree_12_14 : List (List ℕ) := case10MRows_12 ++ case10MRows_13
private theorem case10MTree_12_14_len : case10MTree_12_14.length = 120 := by simp only [case10MTree_12_14, List.length_append, case10MRows_12_len, case10MRows_13_len]
private def case10MTree_15_17 : List (List ℕ) := case10MRows_15 ++ case10MRows_16
private theorem case10MTree_15_17_len : case10MTree_15_17.length = 117 := by simp only [case10MTree_15_17, List.length_append, case10MRows_15_len, case10MRows_16_len]
private def case10MTree_14_17 : List (List ℕ) := case10MRows_14 ++ case10MTree_15_17
private theorem case10MTree_14_17_len : case10MTree_14_17.length = 177 := by simp only [case10MTree_14_17, List.length_append, case10MRows_14_len, case10MTree_15_17_len]
private def case10MTree_12_17 : List (List ℕ) := case10MTree_12_14 ++ case10MTree_14_17
private theorem case10MTree_12_17_len : case10MTree_12_17.length = 297 := by simp only [case10MTree_12_17, List.length_append, case10MTree_12_14_len, case10MTree_14_17_len]
private def case10MTree_8_17 : List (List ℕ) := case10MTree_8_12 ++ case10MTree_12_17
private theorem case10MTree_8_17_len : case10MTree_8_17.length = 537 := by simp only [case10MTree_8_17, List.length_append, case10MTree_8_12_len, case10MTree_12_17_len]
private def case10MTree_0_17 : List (List ℕ) := case10MTree_0_8 ++ case10MTree_8_17
private theorem case10MTree_0_17_len : case10MTree_0_17.length = 1017 := by simp only [case10MTree_0_17, List.length_append, case10MTree_0_8_len, case10MTree_8_17_len]

private abbrev case10MRows : List (List ℕ) := case10MTree_0_17
private theorem case10MRows_length : case10MRows.length = 1017 := case10MTree_0_17_len

private theorem case10NBound_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 60) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 30 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case10NBound_0_ok)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case10NBound_1_ok)
          else
            (by rw [show i = 2 by omega]; exact case10NBound_2_ok)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case10NBound_3_ok)
          else
            (by rw [show i = 4 by omega]; exact case10NBound_4_ok)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case10NBound_5_ok)
          else
            (by rw [show i = 6 by omega]; exact case10NBound_6_ok)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case10NBound_7_ok)
          else
            (by rw [show i = 8 by omega]; exact case10NBound_8_ok)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case10NBound_9_ok)
          else
            (by rw [show i = 10 by omega]; exact case10NBound_10_ok)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case10NBound_11_ok)
          else
            (by rw [show i = 12 by omega]; exact case10NBound_12_ok)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case10NBound_13_ok)
          else
            (by rw [show i = 14 by omega]; exact case10NBound_14_ok)
  else
    if h : i < 22 then
      if h : i < 18 then
        if h : i < 16 then
          (by rw [show i = 15 by omega]; exact case10NBound_15_ok)
        else
          if h : i < 17 then
            (by rw [show i = 16 by omega]; exact case10NBound_16_ok)
          else
            (by rw [show i = 17 by omega]; exact case10NBound_17_ok)
      else
        if h : i < 20 then
          if h : i < 19 then
            (by rw [show i = 18 by omega]; exact case10NBound_18_ok)
          else
            (by rw [show i = 19 by omega]; exact case10NBound_19_ok)
        else
          if h : i < 21 then
            (by rw [show i = 20 by omega]; exact case10NBound_20_ok)
          else
            (by rw [show i = 21 by omega]; exact case10NBound_21_ok)
    else
      if h : i < 26 then
        if h : i < 24 then
          if h : i < 23 then
            (by rw [show i = 22 by omega]; exact case10NBound_22_ok)
          else
            (by rw [show i = 23 by omega]; exact case10NBound_23_ok)
        else
          if h : i < 25 then
            (by rw [show i = 24 by omega]; exact case10NBound_24_ok)
          else
            (by rw [show i = 25 by omega]; exact case10NBound_25_ok)
      else
        if h : i < 28 then
          if h : i < 27 then
            (by rw [show i = 26 by omega]; exact case10NBound_26_ok)
          else
            (by rw [show i = 27 by omega]; exact case10NBound_27_ok)
        else
          if h : i < 29 then
            (by rw [show i = 28 by omega]; exact case10NBound_28_ok)
          else
            (by rw [show i = 29 by omega]; exact case10NBound_29_ok)
else
  if h : i < 45 then
    if h : i < 37 then
      if h : i < 33 then
        if h : i < 31 then
          (by rw [show i = 30 by omega]; exact case10NBound_30_ok)
        else
          if h : i < 32 then
            (by rw [show i = 31 by omega]; exact case10NBound_31_ok)
          else
            (by rw [show i = 32 by omega]; exact case10NBound_32_ok)
      else
        if h : i < 35 then
          if h : i < 34 then
            (by rw [show i = 33 by omega]; exact case10NBound_33_ok)
          else
            (by rw [show i = 34 by omega]; exact case10NBound_34_ok)
        else
          if h : i < 36 then
            (by rw [show i = 35 by omega]; exact case10NBound_35_ok)
          else
            (by rw [show i = 36 by omega]; exact case10NBound_36_ok)
    else
      if h : i < 41 then
        if h : i < 39 then
          if h : i < 38 then
            (by rw [show i = 37 by omega]; exact case10NBound_37_ok)
          else
            (by rw [show i = 38 by omega]; exact case10NBound_38_ok)
        else
          if h : i < 40 then
            (by rw [show i = 39 by omega]; exact case10NBound_39_ok)
          else
            (by rw [show i = 40 by omega]; exact case10NBound_40_ok)
      else
        if h : i < 43 then
          if h : i < 42 then
            (by rw [show i = 41 by omega]; exact case10NBound_41_ok)
          else
            (by rw [show i = 42 by omega]; exact case10NBound_42_ok)
        else
          if h : i < 44 then
            (by rw [show i = 43 by omega]; exact case10NBound_43_ok)
          else
            (by rw [show i = 44 by omega]; exact case10NBound_44_ok)
  else
    if h : i < 52 then
      if h : i < 48 then
        if h : i < 46 then
          (by rw [show i = 45 by omega]; exact case10NBound_45_ok)
        else
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case10NBound_46_ok)
          else
            (by rw [show i = 47 by omega]; exact case10NBound_47_ok)
      else
        if h : i < 50 then
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case10NBound_48_ok)
          else
            (by rw [show i = 49 by omega]; exact case10NBound_49_ok)
        else
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case10NBound_50_ok)
          else
            (by rw [show i = 51 by omega]; exact case10NBound_51_ok)
    else
      if h : i < 56 then
        if h : i < 54 then
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case10NBound_52_ok)
          else
            (by rw [show i = 53 by omega]; exact case10NBound_53_ok)
        else
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case10NBound_54_ok)
          else
            (by rw [show i = 55 by omega]; exact case10NBound_55_ok)
      else
        if h : i < 58 then
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case10NBound_56_ok)
          else
            (by rw [show i = 57 by omega]; exact case10NBound_57_ok)
        else
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case10NBound_58_ok)
          else
            (by rw [show i = 59 by omega]; exact case10NBound_59_ok)

private theorem case10MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 60) :
    case10MRows_0.getD (i - 0) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 30 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case10MRow_0_bind)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case10MRow_1_bind)
          else
            (by rw [show i = 2 by omega]; exact case10MRow_2_bind)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case10MRow_3_bind)
          else
            (by rw [show i = 4 by omega]; exact case10MRow_4_bind)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case10MRow_5_bind)
          else
            (by rw [show i = 6 by omega]; exact case10MRow_6_bind)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case10MRow_7_bind)
          else
            (by rw [show i = 8 by omega]; exact case10MRow_8_bind)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case10MRow_9_bind)
          else
            (by rw [show i = 10 by omega]; exact case10MRow_10_bind)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case10MRow_11_bind)
          else
            (by rw [show i = 12 by omega]; exact case10MRow_12_bind)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case10MRow_13_bind)
          else
            (by rw [show i = 14 by omega]; exact case10MRow_14_bind)
  else
    if h : i < 22 then
      if h : i < 18 then
        if h : i < 16 then
          (by rw [show i = 15 by omega]; exact case10MRow_15_bind)
        else
          if h : i < 17 then
            (by rw [show i = 16 by omega]; exact case10MRow_16_bind)
          else
            (by rw [show i = 17 by omega]; exact case10MRow_17_bind)
      else
        if h : i < 20 then
          if h : i < 19 then
            (by rw [show i = 18 by omega]; exact case10MRow_18_bind)
          else
            (by rw [show i = 19 by omega]; exact case10MRow_19_bind)
        else
          if h : i < 21 then
            (by rw [show i = 20 by omega]; exact case10MRow_20_bind)
          else
            (by rw [show i = 21 by omega]; exact case10MRow_21_bind)
    else
      if h : i < 26 then
        if h : i < 24 then
          if h : i < 23 then
            (by rw [show i = 22 by omega]; exact case10MRow_22_bind)
          else
            (by rw [show i = 23 by omega]; exact case10MRow_23_bind)
        else
          if h : i < 25 then
            (by rw [show i = 24 by omega]; exact case10MRow_24_bind)
          else
            (by rw [show i = 25 by omega]; exact case10MRow_25_bind)
      else
        if h : i < 28 then
          if h : i < 27 then
            (by rw [show i = 26 by omega]; exact case10MRow_26_bind)
          else
            (by rw [show i = 27 by omega]; exact case10MRow_27_bind)
        else
          if h : i < 29 then
            (by rw [show i = 28 by omega]; exact case10MRow_28_bind)
          else
            (by rw [show i = 29 by omega]; exact case10MRow_29_bind)
else
  if h : i < 45 then
    if h : i < 37 then
      if h : i < 33 then
        if h : i < 31 then
          (by rw [show i = 30 by omega]; exact case10MRow_30_bind)
        else
          if h : i < 32 then
            (by rw [show i = 31 by omega]; exact case10MRow_31_bind)
          else
            (by rw [show i = 32 by omega]; exact case10MRow_32_bind)
      else
        if h : i < 35 then
          if h : i < 34 then
            (by rw [show i = 33 by omega]; exact case10MRow_33_bind)
          else
            (by rw [show i = 34 by omega]; exact case10MRow_34_bind)
        else
          if h : i < 36 then
            (by rw [show i = 35 by omega]; exact case10MRow_35_bind)
          else
            (by rw [show i = 36 by omega]; exact case10MRow_36_bind)
    else
      if h : i < 41 then
        if h : i < 39 then
          if h : i < 38 then
            (by rw [show i = 37 by omega]; exact case10MRow_37_bind)
          else
            (by rw [show i = 38 by omega]; exact case10MRow_38_bind)
        else
          if h : i < 40 then
            (by rw [show i = 39 by omega]; exact case10MRow_39_bind)
          else
            (by rw [show i = 40 by omega]; exact case10MRow_40_bind)
      else
        if h : i < 43 then
          if h : i < 42 then
            (by rw [show i = 41 by omega]; exact case10MRow_41_bind)
          else
            (by rw [show i = 42 by omega]; exact case10MRow_42_bind)
        else
          if h : i < 44 then
            (by rw [show i = 43 by omega]; exact case10MRow_43_bind)
          else
            (by rw [show i = 44 by omega]; exact case10MRow_44_bind)
  else
    if h : i < 52 then
      if h : i < 48 then
        if h : i < 46 then
          (by rw [show i = 45 by omega]; exact case10MRow_45_bind)
        else
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case10MRow_46_bind)
          else
            (by rw [show i = 47 by omega]; exact case10MRow_47_bind)
      else
        if h : i < 50 then
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case10MRow_48_bind)
          else
            (by rw [show i = 49 by omega]; exact case10MRow_49_bind)
        else
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case10MRow_50_bind)
          else
            (by rw [show i = 51 by omega]; exact case10MRow_51_bind)
    else
      if h : i < 56 then
        if h : i < 54 then
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case10MRow_52_bind)
          else
            (by rw [show i = 53 by omega]; exact case10MRow_53_bind)
        else
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case10MRow_54_bind)
          else
            (by rw [show i = 55 by omega]; exact case10MRow_55_bind)
      else
        if h : i < 58 then
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case10MRow_56_bind)
          else
            (by rw [show i = 57 by omega]; exact case10MRow_57_bind)
        else
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case10MRow_58_bind)
          else
            (by rw [show i = 59 by omega]; exact case10MRow_59_bind)

private theorem case10Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 60) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_0.getD (i - 0) []) case10NPacked) = true := by
  exact if h : i < 30 then
  if h : i < 15 then
    if h : i < 7 then
      if h : i < 3 then
        if h : i < 1 then
          (by rw [show i = 0 by omega]; exact case10Row_0_ok)
        else
          if h : i < 2 then
            (by rw [show i = 1 by omega]; exact case10Row_1_ok)
          else
            (by rw [show i = 2 by omega]; exact case10Row_2_ok)
      else
        if h : i < 5 then
          if h : i < 4 then
            (by rw [show i = 3 by omega]; exact case10Row_3_ok)
          else
            (by rw [show i = 4 by omega]; exact case10Row_4_ok)
        else
          if h : i < 6 then
            (by rw [show i = 5 by omega]; exact case10Row_5_ok)
          else
            (by rw [show i = 6 by omega]; exact case10Row_6_ok)
    else
      if h : i < 11 then
        if h : i < 9 then
          if h : i < 8 then
            (by rw [show i = 7 by omega]; exact case10Row_7_ok)
          else
            (by rw [show i = 8 by omega]; exact case10Row_8_ok)
        else
          if h : i < 10 then
            (by rw [show i = 9 by omega]; exact case10Row_9_ok)
          else
            (by rw [show i = 10 by omega]; exact case10Row_10_ok)
      else
        if h : i < 13 then
          if h : i < 12 then
            (by rw [show i = 11 by omega]; exact case10Row_11_ok)
          else
            (by rw [show i = 12 by omega]; exact case10Row_12_ok)
        else
          if h : i < 14 then
            (by rw [show i = 13 by omega]; exact case10Row_13_ok)
          else
            (by rw [show i = 14 by omega]; exact case10Row_14_ok)
  else
    if h : i < 22 then
      if h : i < 18 then
        if h : i < 16 then
          (by rw [show i = 15 by omega]; exact case10Row_15_ok)
        else
          if h : i < 17 then
            (by rw [show i = 16 by omega]; exact case10Row_16_ok)
          else
            (by rw [show i = 17 by omega]; exact case10Row_17_ok)
      else
        if h : i < 20 then
          if h : i < 19 then
            (by rw [show i = 18 by omega]; exact case10Row_18_ok)
          else
            (by rw [show i = 19 by omega]; exact case10Row_19_ok)
        else
          if h : i < 21 then
            (by rw [show i = 20 by omega]; exact case10Row_20_ok)
          else
            (by rw [show i = 21 by omega]; exact case10Row_21_ok)
    else
      if h : i < 26 then
        if h : i < 24 then
          if h : i < 23 then
            (by rw [show i = 22 by omega]; exact case10Row_22_ok)
          else
            (by rw [show i = 23 by omega]; exact case10Row_23_ok)
        else
          if h : i < 25 then
            (by rw [show i = 24 by omega]; exact case10Row_24_ok)
          else
            (by rw [show i = 25 by omega]; exact case10Row_25_ok)
      else
        if h : i < 28 then
          if h : i < 27 then
            (by rw [show i = 26 by omega]; exact case10Row_26_ok)
          else
            (by rw [show i = 27 by omega]; exact case10Row_27_ok)
        else
          if h : i < 29 then
            (by rw [show i = 28 by omega]; exact case10Row_28_ok)
          else
            (by rw [show i = 29 by omega]; exact case10Row_29_ok)
else
  if h : i < 45 then
    if h : i < 37 then
      if h : i < 33 then
        if h : i < 31 then
          (by rw [show i = 30 by omega]; exact case10Row_30_ok)
        else
          if h : i < 32 then
            (by rw [show i = 31 by omega]; exact case10Row_31_ok)
          else
            (by rw [show i = 32 by omega]; exact case10Row_32_ok)
      else
        if h : i < 35 then
          if h : i < 34 then
            (by rw [show i = 33 by omega]; exact case10Row_33_ok)
          else
            (by rw [show i = 34 by omega]; exact case10Row_34_ok)
        else
          if h : i < 36 then
            (by rw [show i = 35 by omega]; exact case10Row_35_ok)
          else
            (by rw [show i = 36 by omega]; exact case10Row_36_ok)
    else
      if h : i < 41 then
        if h : i < 39 then
          if h : i < 38 then
            (by rw [show i = 37 by omega]; exact case10Row_37_ok)
          else
            (by rw [show i = 38 by omega]; exact case10Row_38_ok)
        else
          if h : i < 40 then
            (by rw [show i = 39 by omega]; exact case10Row_39_ok)
          else
            (by rw [show i = 40 by omega]; exact case10Row_40_ok)
      else
        if h : i < 43 then
          if h : i < 42 then
            (by rw [show i = 41 by omega]; exact case10Row_41_ok)
          else
            (by rw [show i = 42 by omega]; exact case10Row_42_ok)
        else
          if h : i < 44 then
            (by rw [show i = 43 by omega]; exact case10Row_43_ok)
          else
            (by rw [show i = 44 by omega]; exact case10Row_44_ok)
  else
    if h : i < 52 then
      if h : i < 48 then
        if h : i < 46 then
          (by rw [show i = 45 by omega]; exact case10Row_45_ok)
        else
          if h : i < 47 then
            (by rw [show i = 46 by omega]; exact case10Row_46_ok)
          else
            (by rw [show i = 47 by omega]; exact case10Row_47_ok)
      else
        if h : i < 50 then
          if h : i < 49 then
            (by rw [show i = 48 by omega]; exact case10Row_48_ok)
          else
            (by rw [show i = 49 by omega]; exact case10Row_49_ok)
        else
          if h : i < 51 then
            (by rw [show i = 50 by omega]; exact case10Row_50_ok)
          else
            (by rw [show i = 51 by omega]; exact case10Row_51_ok)
    else
      if h : i < 56 then
        if h : i < 54 then
          if h : i < 53 then
            (by rw [show i = 52 by omega]; exact case10Row_52_ok)
          else
            (by rw [show i = 53 by omega]; exact case10Row_53_ok)
        else
          if h : i < 55 then
            (by rw [show i = 54 by omega]; exact case10Row_54_ok)
          else
            (by rw [show i = 55 by omega]; exact case10Row_55_ok)
      else
        if h : i < 58 then
          if h : i < 57 then
            (by rw [show i = 56 by omega]; exact case10Row_56_ok)
          else
            (by rw [show i = 57 by omega]; exact case10Row_57_ok)
        else
          if h : i < 59 then
            (by rw [show i = 58 by omega]; exact case10Row_58_ok)
          else
            (by rw [show i = 59 by omega]; exact case10Row_59_ok)

private theorem case10NBound_c1 (i : ℕ) (h1 : 60 ≤ i) (h2 : i < 120) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 90 then
  if h : i < 75 then
    if h : i < 67 then
      if h : i < 63 then
        if h : i < 61 then
          (by rw [show i = 60 by omega]; exact case10NBound_60_ok)
        else
          if h : i < 62 then
            (by rw [show i = 61 by omega]; exact case10NBound_61_ok)
          else
            (by rw [show i = 62 by omega]; exact case10NBound_62_ok)
      else
        if h : i < 65 then
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case10NBound_63_ok)
          else
            (by rw [show i = 64 by omega]; exact case10NBound_64_ok)
        else
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case10NBound_65_ok)
          else
            (by rw [show i = 66 by omega]; exact case10NBound_66_ok)
    else
      if h : i < 71 then
        if h : i < 69 then
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case10NBound_67_ok)
          else
            (by rw [show i = 68 by omega]; exact case10NBound_68_ok)
        else
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case10NBound_69_ok)
          else
            (by rw [show i = 70 by omega]; exact case10NBound_70_ok)
      else
        if h : i < 73 then
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case10NBound_71_ok)
          else
            (by rw [show i = 72 by omega]; exact case10NBound_72_ok)
        else
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case10NBound_73_ok)
          else
            (by rw [show i = 74 by omega]; exact case10NBound_74_ok)
  else
    if h : i < 82 then
      if h : i < 78 then
        if h : i < 76 then
          (by rw [show i = 75 by omega]; exact case10NBound_75_ok)
        else
          if h : i < 77 then
            (by rw [show i = 76 by omega]; exact case10NBound_76_ok)
          else
            (by rw [show i = 77 by omega]; exact case10NBound_77_ok)
      else
        if h : i < 80 then
          if h : i < 79 then
            (by rw [show i = 78 by omega]; exact case10NBound_78_ok)
          else
            (by rw [show i = 79 by omega]; exact case10NBound_79_ok)
        else
          if h : i < 81 then
            (by rw [show i = 80 by omega]; exact case10NBound_80_ok)
          else
            (by rw [show i = 81 by omega]; exact case10NBound_81_ok)
    else
      if h : i < 86 then
        if h : i < 84 then
          if h : i < 83 then
            (by rw [show i = 82 by omega]; exact case10NBound_82_ok)
          else
            (by rw [show i = 83 by omega]; exact case10NBound_83_ok)
        else
          if h : i < 85 then
            (by rw [show i = 84 by omega]; exact case10NBound_84_ok)
          else
            (by rw [show i = 85 by omega]; exact case10NBound_85_ok)
      else
        if h : i < 88 then
          if h : i < 87 then
            (by rw [show i = 86 by omega]; exact case10NBound_86_ok)
          else
            (by rw [show i = 87 by omega]; exact case10NBound_87_ok)
        else
          if h : i < 89 then
            (by rw [show i = 88 by omega]; exact case10NBound_88_ok)
          else
            (by rw [show i = 89 by omega]; exact case10NBound_89_ok)
else
  if h : i < 105 then
    if h : i < 97 then
      if h : i < 93 then
        if h : i < 91 then
          (by rw [show i = 90 by omega]; exact case10NBound_90_ok)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case10NBound_91_ok)
          else
            (by rw [show i = 92 by omega]; exact case10NBound_92_ok)
      else
        if h : i < 95 then
          if h : i < 94 then
            (by rw [show i = 93 by omega]; exact case10NBound_93_ok)
          else
            (by rw [show i = 94 by omega]; exact case10NBound_94_ok)
        else
          if h : i < 96 then
            (by rw [show i = 95 by omega]; exact case10NBound_95_ok)
          else
            (by rw [show i = 96 by omega]; exact case10NBound_96_ok)
    else
      if h : i < 101 then
        if h : i < 99 then
          if h : i < 98 then
            (by rw [show i = 97 by omega]; exact case10NBound_97_ok)
          else
            (by rw [show i = 98 by omega]; exact case10NBound_98_ok)
        else
          if h : i < 100 then
            (by rw [show i = 99 by omega]; exact case10NBound_99_ok)
          else
            (by rw [show i = 100 by omega]; exact case10NBound_100_ok)
      else
        if h : i < 103 then
          if h : i < 102 then
            (by rw [show i = 101 by omega]; exact case10NBound_101_ok)
          else
            (by rw [show i = 102 by omega]; exact case10NBound_102_ok)
        else
          if h : i < 104 then
            (by rw [show i = 103 by omega]; exact case10NBound_103_ok)
          else
            (by rw [show i = 104 by omega]; exact case10NBound_104_ok)
  else
    if h : i < 112 then
      if h : i < 108 then
        if h : i < 106 then
          (by rw [show i = 105 by omega]; exact case10NBound_105_ok)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case10NBound_106_ok)
          else
            (by rw [show i = 107 by omega]; exact case10NBound_107_ok)
      else
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case10NBound_108_ok)
          else
            (by rw [show i = 109 by omega]; exact case10NBound_109_ok)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case10NBound_110_ok)
          else
            (by rw [show i = 111 by omega]; exact case10NBound_111_ok)
    else
      if h : i < 116 then
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case10NBound_112_ok)
          else
            (by rw [show i = 113 by omega]; exact case10NBound_113_ok)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case10NBound_114_ok)
          else
            (by rw [show i = 115 by omega]; exact case10NBound_115_ok)
      else
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case10NBound_116_ok)
          else
            (by rw [show i = 117 by omega]; exact case10NBound_117_ok)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case10NBound_118_ok)
          else
            (by rw [show i = 119 by omega]; exact case10NBound_119_ok)

private theorem case10MRow_bind_c1 (i : ℕ) (h1 : 60 ≤ i) (h2 : i < 120) :
    case10MRows_1.getD (i - 60) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 90 then
  if h : i < 75 then
    if h : i < 67 then
      if h : i < 63 then
        if h : i < 61 then
          (by rw [show i = 60 by omega]; exact case10MRow_60_bind)
        else
          if h : i < 62 then
            (by rw [show i = 61 by omega]; exact case10MRow_61_bind)
          else
            (by rw [show i = 62 by omega]; exact case10MRow_62_bind)
      else
        if h : i < 65 then
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case10MRow_63_bind)
          else
            (by rw [show i = 64 by omega]; exact case10MRow_64_bind)
        else
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case10MRow_65_bind)
          else
            (by rw [show i = 66 by omega]; exact case10MRow_66_bind)
    else
      if h : i < 71 then
        if h : i < 69 then
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case10MRow_67_bind)
          else
            (by rw [show i = 68 by omega]; exact case10MRow_68_bind)
        else
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case10MRow_69_bind)
          else
            (by rw [show i = 70 by omega]; exact case10MRow_70_bind)
      else
        if h : i < 73 then
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case10MRow_71_bind)
          else
            (by rw [show i = 72 by omega]; exact case10MRow_72_bind)
        else
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case10MRow_73_bind)
          else
            (by rw [show i = 74 by omega]; exact case10MRow_74_bind)
  else
    if h : i < 82 then
      if h : i < 78 then
        if h : i < 76 then
          (by rw [show i = 75 by omega]; exact case10MRow_75_bind)
        else
          if h : i < 77 then
            (by rw [show i = 76 by omega]; exact case10MRow_76_bind)
          else
            (by rw [show i = 77 by omega]; exact case10MRow_77_bind)
      else
        if h : i < 80 then
          if h : i < 79 then
            (by rw [show i = 78 by omega]; exact case10MRow_78_bind)
          else
            (by rw [show i = 79 by omega]; exact case10MRow_79_bind)
        else
          if h : i < 81 then
            (by rw [show i = 80 by omega]; exact case10MRow_80_bind)
          else
            (by rw [show i = 81 by omega]; exact case10MRow_81_bind)
    else
      if h : i < 86 then
        if h : i < 84 then
          if h : i < 83 then
            (by rw [show i = 82 by omega]; exact case10MRow_82_bind)
          else
            (by rw [show i = 83 by omega]; exact case10MRow_83_bind)
        else
          if h : i < 85 then
            (by rw [show i = 84 by omega]; exact case10MRow_84_bind)
          else
            (by rw [show i = 85 by omega]; exact case10MRow_85_bind)
      else
        if h : i < 88 then
          if h : i < 87 then
            (by rw [show i = 86 by omega]; exact case10MRow_86_bind)
          else
            (by rw [show i = 87 by omega]; exact case10MRow_87_bind)
        else
          if h : i < 89 then
            (by rw [show i = 88 by omega]; exact case10MRow_88_bind)
          else
            (by rw [show i = 89 by omega]; exact case10MRow_89_bind)
else
  if h : i < 105 then
    if h : i < 97 then
      if h : i < 93 then
        if h : i < 91 then
          (by rw [show i = 90 by omega]; exact case10MRow_90_bind)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case10MRow_91_bind)
          else
            (by rw [show i = 92 by omega]; exact case10MRow_92_bind)
      else
        if h : i < 95 then
          if h : i < 94 then
            (by rw [show i = 93 by omega]; exact case10MRow_93_bind)
          else
            (by rw [show i = 94 by omega]; exact case10MRow_94_bind)
        else
          if h : i < 96 then
            (by rw [show i = 95 by omega]; exact case10MRow_95_bind)
          else
            (by rw [show i = 96 by omega]; exact case10MRow_96_bind)
    else
      if h : i < 101 then
        if h : i < 99 then
          if h : i < 98 then
            (by rw [show i = 97 by omega]; exact case10MRow_97_bind)
          else
            (by rw [show i = 98 by omega]; exact case10MRow_98_bind)
        else
          if h : i < 100 then
            (by rw [show i = 99 by omega]; exact case10MRow_99_bind)
          else
            (by rw [show i = 100 by omega]; exact case10MRow_100_bind)
      else
        if h : i < 103 then
          if h : i < 102 then
            (by rw [show i = 101 by omega]; exact case10MRow_101_bind)
          else
            (by rw [show i = 102 by omega]; exact case10MRow_102_bind)
        else
          if h : i < 104 then
            (by rw [show i = 103 by omega]; exact case10MRow_103_bind)
          else
            (by rw [show i = 104 by omega]; exact case10MRow_104_bind)
  else
    if h : i < 112 then
      if h : i < 108 then
        if h : i < 106 then
          (by rw [show i = 105 by omega]; exact case10MRow_105_bind)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case10MRow_106_bind)
          else
            (by rw [show i = 107 by omega]; exact case10MRow_107_bind)
      else
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case10MRow_108_bind)
          else
            (by rw [show i = 109 by omega]; exact case10MRow_109_bind)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case10MRow_110_bind)
          else
            (by rw [show i = 111 by omega]; exact case10MRow_111_bind)
    else
      if h : i < 116 then
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case10MRow_112_bind)
          else
            (by rw [show i = 113 by omega]; exact case10MRow_113_bind)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case10MRow_114_bind)
          else
            (by rw [show i = 115 by omega]; exact case10MRow_115_bind)
      else
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case10MRow_116_bind)
          else
            (by rw [show i = 117 by omega]; exact case10MRow_117_bind)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case10MRow_118_bind)
          else
            (by rw [show i = 119 by omega]; exact case10MRow_119_bind)

private theorem case10Row_ok_c1 (i : ℕ) (h1 : 60 ≤ i) (h2 : i < 120) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_1.getD (i - 60) []) case10NPacked) = true := by
  exact if h : i < 90 then
  if h : i < 75 then
    if h : i < 67 then
      if h : i < 63 then
        if h : i < 61 then
          (by rw [show i = 60 by omega]; exact case10Row_60_ok)
        else
          if h : i < 62 then
            (by rw [show i = 61 by omega]; exact case10Row_61_ok)
          else
            (by rw [show i = 62 by omega]; exact case10Row_62_ok)
      else
        if h : i < 65 then
          if h : i < 64 then
            (by rw [show i = 63 by omega]; exact case10Row_63_ok)
          else
            (by rw [show i = 64 by omega]; exact case10Row_64_ok)
        else
          if h : i < 66 then
            (by rw [show i = 65 by omega]; exact case10Row_65_ok)
          else
            (by rw [show i = 66 by omega]; exact case10Row_66_ok)
    else
      if h : i < 71 then
        if h : i < 69 then
          if h : i < 68 then
            (by rw [show i = 67 by omega]; exact case10Row_67_ok)
          else
            (by rw [show i = 68 by omega]; exact case10Row_68_ok)
        else
          if h : i < 70 then
            (by rw [show i = 69 by omega]; exact case10Row_69_ok)
          else
            (by rw [show i = 70 by omega]; exact case10Row_70_ok)
      else
        if h : i < 73 then
          if h : i < 72 then
            (by rw [show i = 71 by omega]; exact case10Row_71_ok)
          else
            (by rw [show i = 72 by omega]; exact case10Row_72_ok)
        else
          if h : i < 74 then
            (by rw [show i = 73 by omega]; exact case10Row_73_ok)
          else
            (by rw [show i = 74 by omega]; exact case10Row_74_ok)
  else
    if h : i < 82 then
      if h : i < 78 then
        if h : i < 76 then
          (by rw [show i = 75 by omega]; exact case10Row_75_ok)
        else
          if h : i < 77 then
            (by rw [show i = 76 by omega]; exact case10Row_76_ok)
          else
            (by rw [show i = 77 by omega]; exact case10Row_77_ok)
      else
        if h : i < 80 then
          if h : i < 79 then
            (by rw [show i = 78 by omega]; exact case10Row_78_ok)
          else
            (by rw [show i = 79 by omega]; exact case10Row_79_ok)
        else
          if h : i < 81 then
            (by rw [show i = 80 by omega]; exact case10Row_80_ok)
          else
            (by rw [show i = 81 by omega]; exact case10Row_81_ok)
    else
      if h : i < 86 then
        if h : i < 84 then
          if h : i < 83 then
            (by rw [show i = 82 by omega]; exact case10Row_82_ok)
          else
            (by rw [show i = 83 by omega]; exact case10Row_83_ok)
        else
          if h : i < 85 then
            (by rw [show i = 84 by omega]; exact case10Row_84_ok)
          else
            (by rw [show i = 85 by omega]; exact case10Row_85_ok)
      else
        if h : i < 88 then
          if h : i < 87 then
            (by rw [show i = 86 by omega]; exact case10Row_86_ok)
          else
            (by rw [show i = 87 by omega]; exact case10Row_87_ok)
        else
          if h : i < 89 then
            (by rw [show i = 88 by omega]; exact case10Row_88_ok)
          else
            (by rw [show i = 89 by omega]; exact case10Row_89_ok)
else
  if h : i < 105 then
    if h : i < 97 then
      if h : i < 93 then
        if h : i < 91 then
          (by rw [show i = 90 by omega]; exact case10Row_90_ok)
        else
          if h : i < 92 then
            (by rw [show i = 91 by omega]; exact case10Row_91_ok)
          else
            (by rw [show i = 92 by omega]; exact case10Row_92_ok)
      else
        if h : i < 95 then
          if h : i < 94 then
            (by rw [show i = 93 by omega]; exact case10Row_93_ok)
          else
            (by rw [show i = 94 by omega]; exact case10Row_94_ok)
        else
          if h : i < 96 then
            (by rw [show i = 95 by omega]; exact case10Row_95_ok)
          else
            (by rw [show i = 96 by omega]; exact case10Row_96_ok)
    else
      if h : i < 101 then
        if h : i < 99 then
          if h : i < 98 then
            (by rw [show i = 97 by omega]; exact case10Row_97_ok)
          else
            (by rw [show i = 98 by omega]; exact case10Row_98_ok)
        else
          if h : i < 100 then
            (by rw [show i = 99 by omega]; exact case10Row_99_ok)
          else
            (by rw [show i = 100 by omega]; exact case10Row_100_ok)
      else
        if h : i < 103 then
          if h : i < 102 then
            (by rw [show i = 101 by omega]; exact case10Row_101_ok)
          else
            (by rw [show i = 102 by omega]; exact case10Row_102_ok)
        else
          if h : i < 104 then
            (by rw [show i = 103 by omega]; exact case10Row_103_ok)
          else
            (by rw [show i = 104 by omega]; exact case10Row_104_ok)
  else
    if h : i < 112 then
      if h : i < 108 then
        if h : i < 106 then
          (by rw [show i = 105 by omega]; exact case10Row_105_ok)
        else
          if h : i < 107 then
            (by rw [show i = 106 by omega]; exact case10Row_106_ok)
          else
            (by rw [show i = 107 by omega]; exact case10Row_107_ok)
      else
        if h : i < 110 then
          if h : i < 109 then
            (by rw [show i = 108 by omega]; exact case10Row_108_ok)
          else
            (by rw [show i = 109 by omega]; exact case10Row_109_ok)
        else
          if h : i < 111 then
            (by rw [show i = 110 by omega]; exact case10Row_110_ok)
          else
            (by rw [show i = 111 by omega]; exact case10Row_111_ok)
    else
      if h : i < 116 then
        if h : i < 114 then
          if h : i < 113 then
            (by rw [show i = 112 by omega]; exact case10Row_112_ok)
          else
            (by rw [show i = 113 by omega]; exact case10Row_113_ok)
        else
          if h : i < 115 then
            (by rw [show i = 114 by omega]; exact case10Row_114_ok)
          else
            (by rw [show i = 115 by omega]; exact case10Row_115_ok)
      else
        if h : i < 118 then
          if h : i < 117 then
            (by rw [show i = 116 by omega]; exact case10Row_116_ok)
          else
            (by rw [show i = 117 by omega]; exact case10Row_117_ok)
        else
          if h : i < 119 then
            (by rw [show i = 118 by omega]; exact case10Row_118_ok)
          else
            (by rw [show i = 119 by omega]; exact case10Row_119_ok)

private theorem case10NBound_c2 (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 180) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 150 then
  if h : i < 135 then
    if h : i < 127 then
      if h : i < 123 then
        if h : i < 121 then
          (by rw [show i = 120 by omega]; exact case10NBound_120_ok)
        else
          if h : i < 122 then
            (by rw [show i = 121 by omega]; exact case10NBound_121_ok)
          else
            (by rw [show i = 122 by omega]; exact case10NBound_122_ok)
      else
        if h : i < 125 then
          if h : i < 124 then
            (by rw [show i = 123 by omega]; exact case10NBound_123_ok)
          else
            (by rw [show i = 124 by omega]; exact case10NBound_124_ok)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case10NBound_125_ok)
          else
            (by rw [show i = 126 by omega]; exact case10NBound_126_ok)
    else
      if h : i < 131 then
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case10NBound_127_ok)
          else
            (by rw [show i = 128 by omega]; exact case10NBound_128_ok)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case10NBound_129_ok)
          else
            (by rw [show i = 130 by omega]; exact case10NBound_130_ok)
      else
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case10NBound_131_ok)
          else
            (by rw [show i = 132 by omega]; exact case10NBound_132_ok)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case10NBound_133_ok)
          else
            (by rw [show i = 134 by omega]; exact case10NBound_134_ok)
  else
    if h : i < 142 then
      if h : i < 138 then
        if h : i < 136 then
          (by rw [show i = 135 by omega]; exact case10NBound_135_ok)
        else
          if h : i < 137 then
            (by rw [show i = 136 by omega]; exact case10NBound_136_ok)
          else
            (by rw [show i = 137 by omega]; exact case10NBound_137_ok)
      else
        if h : i < 140 then
          if h : i < 139 then
            (by rw [show i = 138 by omega]; exact case10NBound_138_ok)
          else
            (by rw [show i = 139 by omega]; exact case10NBound_139_ok)
        else
          if h : i < 141 then
            (by rw [show i = 140 by omega]; exact case10NBound_140_ok)
          else
            (by rw [show i = 141 by omega]; exact case10NBound_141_ok)
    else
      if h : i < 146 then
        if h : i < 144 then
          if h : i < 143 then
            (by rw [show i = 142 by omega]; exact case10NBound_142_ok)
          else
            (by rw [show i = 143 by omega]; exact case10NBound_143_ok)
        else
          if h : i < 145 then
            (by rw [show i = 144 by omega]; exact case10NBound_144_ok)
          else
            (by rw [show i = 145 by omega]; exact case10NBound_145_ok)
      else
        if h : i < 148 then
          if h : i < 147 then
            (by rw [show i = 146 by omega]; exact case10NBound_146_ok)
          else
            (by rw [show i = 147 by omega]; exact case10NBound_147_ok)
        else
          if h : i < 149 then
            (by rw [show i = 148 by omega]; exact case10NBound_148_ok)
          else
            (by rw [show i = 149 by omega]; exact case10NBound_149_ok)
else
  if h : i < 165 then
    if h : i < 157 then
      if h : i < 153 then
        if h : i < 151 then
          (by rw [show i = 150 by omega]; exact case10NBound_150_ok)
        else
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case10NBound_151_ok)
          else
            (by rw [show i = 152 by omega]; exact case10NBound_152_ok)
      else
        if h : i < 155 then
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case10NBound_153_ok)
          else
            (by rw [show i = 154 by omega]; exact case10NBound_154_ok)
        else
          if h : i < 156 then
            (by rw [show i = 155 by omega]; exact case10NBound_155_ok)
          else
            (by rw [show i = 156 by omega]; exact case10NBound_156_ok)
    else
      if h : i < 161 then
        if h : i < 159 then
          if h : i < 158 then
            (by rw [show i = 157 by omega]; exact case10NBound_157_ok)
          else
            (by rw [show i = 158 by omega]; exact case10NBound_158_ok)
        else
          if h : i < 160 then
            (by rw [show i = 159 by omega]; exact case10NBound_159_ok)
          else
            (by rw [show i = 160 by omega]; exact case10NBound_160_ok)
      else
        if h : i < 163 then
          if h : i < 162 then
            (by rw [show i = 161 by omega]; exact case10NBound_161_ok)
          else
            (by rw [show i = 162 by omega]; exact case10NBound_162_ok)
        else
          if h : i < 164 then
            (by rw [show i = 163 by omega]; exact case10NBound_163_ok)
          else
            (by rw [show i = 164 by omega]; exact case10NBound_164_ok)
  else
    if h : i < 172 then
      if h : i < 168 then
        if h : i < 166 then
          (by rw [show i = 165 by omega]; exact case10NBound_165_ok)
        else
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case10NBound_166_ok)
          else
            (by rw [show i = 167 by omega]; exact case10NBound_167_ok)
      else
        if h : i < 170 then
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case10NBound_168_ok)
          else
            (by rw [show i = 169 by omega]; exact case10NBound_169_ok)
        else
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case10NBound_170_ok)
          else
            (by rw [show i = 171 by omega]; exact case10NBound_171_ok)
    else
      if h : i < 176 then
        if h : i < 174 then
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case10NBound_172_ok)
          else
            (by rw [show i = 173 by omega]; exact case10NBound_173_ok)
        else
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case10NBound_174_ok)
          else
            (by rw [show i = 175 by omega]; exact case10NBound_175_ok)
      else
        if h : i < 178 then
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case10NBound_176_ok)
          else
            (by rw [show i = 177 by omega]; exact case10NBound_177_ok)
        else
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case10NBound_178_ok)
          else
            (by rw [show i = 179 by omega]; exact case10NBound_179_ok)

private theorem case10MRow_bind_c2 (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 180) :
    case10MRows_2.getD (i - 120) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 150 then
  if h : i < 135 then
    if h : i < 127 then
      if h : i < 123 then
        if h : i < 121 then
          (by rw [show i = 120 by omega]; exact case10MRow_120_bind)
        else
          if h : i < 122 then
            (by rw [show i = 121 by omega]; exact case10MRow_121_bind)
          else
            (by rw [show i = 122 by omega]; exact case10MRow_122_bind)
      else
        if h : i < 125 then
          if h : i < 124 then
            (by rw [show i = 123 by omega]; exact case10MRow_123_bind)
          else
            (by rw [show i = 124 by omega]; exact case10MRow_124_bind)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case10MRow_125_bind)
          else
            (by rw [show i = 126 by omega]; exact case10MRow_126_bind)
    else
      if h : i < 131 then
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case10MRow_127_bind)
          else
            (by rw [show i = 128 by omega]; exact case10MRow_128_bind)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case10MRow_129_bind)
          else
            (by rw [show i = 130 by omega]; exact case10MRow_130_bind)
      else
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case10MRow_131_bind)
          else
            (by rw [show i = 132 by omega]; exact case10MRow_132_bind)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case10MRow_133_bind)
          else
            (by rw [show i = 134 by omega]; exact case10MRow_134_bind)
  else
    if h : i < 142 then
      if h : i < 138 then
        if h : i < 136 then
          (by rw [show i = 135 by omega]; exact case10MRow_135_bind)
        else
          if h : i < 137 then
            (by rw [show i = 136 by omega]; exact case10MRow_136_bind)
          else
            (by rw [show i = 137 by omega]; exact case10MRow_137_bind)
      else
        if h : i < 140 then
          if h : i < 139 then
            (by rw [show i = 138 by omega]; exact case10MRow_138_bind)
          else
            (by rw [show i = 139 by omega]; exact case10MRow_139_bind)
        else
          if h : i < 141 then
            (by rw [show i = 140 by omega]; exact case10MRow_140_bind)
          else
            (by rw [show i = 141 by omega]; exact case10MRow_141_bind)
    else
      if h : i < 146 then
        if h : i < 144 then
          if h : i < 143 then
            (by rw [show i = 142 by omega]; exact case10MRow_142_bind)
          else
            (by rw [show i = 143 by omega]; exact case10MRow_143_bind)
        else
          if h : i < 145 then
            (by rw [show i = 144 by omega]; exact case10MRow_144_bind)
          else
            (by rw [show i = 145 by omega]; exact case10MRow_145_bind)
      else
        if h : i < 148 then
          if h : i < 147 then
            (by rw [show i = 146 by omega]; exact case10MRow_146_bind)
          else
            (by rw [show i = 147 by omega]; exact case10MRow_147_bind)
        else
          if h : i < 149 then
            (by rw [show i = 148 by omega]; exact case10MRow_148_bind)
          else
            (by rw [show i = 149 by omega]; exact case10MRow_149_bind)
else
  if h : i < 165 then
    if h : i < 157 then
      if h : i < 153 then
        if h : i < 151 then
          (by rw [show i = 150 by omega]; exact case10MRow_150_bind)
        else
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case10MRow_151_bind)
          else
            (by rw [show i = 152 by omega]; exact case10MRow_152_bind)
      else
        if h : i < 155 then
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case10MRow_153_bind)
          else
            (by rw [show i = 154 by omega]; exact case10MRow_154_bind)
        else
          if h : i < 156 then
            (by rw [show i = 155 by omega]; exact case10MRow_155_bind)
          else
            (by rw [show i = 156 by omega]; exact case10MRow_156_bind)
    else
      if h : i < 161 then
        if h : i < 159 then
          if h : i < 158 then
            (by rw [show i = 157 by omega]; exact case10MRow_157_bind)
          else
            (by rw [show i = 158 by omega]; exact case10MRow_158_bind)
        else
          if h : i < 160 then
            (by rw [show i = 159 by omega]; exact case10MRow_159_bind)
          else
            (by rw [show i = 160 by omega]; exact case10MRow_160_bind)
      else
        if h : i < 163 then
          if h : i < 162 then
            (by rw [show i = 161 by omega]; exact case10MRow_161_bind)
          else
            (by rw [show i = 162 by omega]; exact case10MRow_162_bind)
        else
          if h : i < 164 then
            (by rw [show i = 163 by omega]; exact case10MRow_163_bind)
          else
            (by rw [show i = 164 by omega]; exact case10MRow_164_bind)
  else
    if h : i < 172 then
      if h : i < 168 then
        if h : i < 166 then
          (by rw [show i = 165 by omega]; exact case10MRow_165_bind)
        else
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case10MRow_166_bind)
          else
            (by rw [show i = 167 by omega]; exact case10MRow_167_bind)
      else
        if h : i < 170 then
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case10MRow_168_bind)
          else
            (by rw [show i = 169 by omega]; exact case10MRow_169_bind)
        else
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case10MRow_170_bind)
          else
            (by rw [show i = 171 by omega]; exact case10MRow_171_bind)
    else
      if h : i < 176 then
        if h : i < 174 then
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case10MRow_172_bind)
          else
            (by rw [show i = 173 by omega]; exact case10MRow_173_bind)
        else
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case10MRow_174_bind)
          else
            (by rw [show i = 175 by omega]; exact case10MRow_175_bind)
      else
        if h : i < 178 then
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case10MRow_176_bind)
          else
            (by rw [show i = 177 by omega]; exact case10MRow_177_bind)
        else
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case10MRow_178_bind)
          else
            (by rw [show i = 179 by omega]; exact case10MRow_179_bind)

private theorem case10Row_ok_c2 (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 180) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_2.getD (i - 120) []) case10NPacked) = true := by
  exact if h : i < 150 then
  if h : i < 135 then
    if h : i < 127 then
      if h : i < 123 then
        if h : i < 121 then
          (by rw [show i = 120 by omega]; exact case10Row_120_ok)
        else
          if h : i < 122 then
            (by rw [show i = 121 by omega]; exact case10Row_121_ok)
          else
            (by rw [show i = 122 by omega]; exact case10Row_122_ok)
      else
        if h : i < 125 then
          if h : i < 124 then
            (by rw [show i = 123 by omega]; exact case10Row_123_ok)
          else
            (by rw [show i = 124 by omega]; exact case10Row_124_ok)
        else
          if h : i < 126 then
            (by rw [show i = 125 by omega]; exact case10Row_125_ok)
          else
            (by rw [show i = 126 by omega]; exact case10Row_126_ok)
    else
      if h : i < 131 then
        if h : i < 129 then
          if h : i < 128 then
            (by rw [show i = 127 by omega]; exact case10Row_127_ok)
          else
            (by rw [show i = 128 by omega]; exact case10Row_128_ok)
        else
          if h : i < 130 then
            (by rw [show i = 129 by omega]; exact case10Row_129_ok)
          else
            (by rw [show i = 130 by omega]; exact case10Row_130_ok)
      else
        if h : i < 133 then
          if h : i < 132 then
            (by rw [show i = 131 by omega]; exact case10Row_131_ok)
          else
            (by rw [show i = 132 by omega]; exact case10Row_132_ok)
        else
          if h : i < 134 then
            (by rw [show i = 133 by omega]; exact case10Row_133_ok)
          else
            (by rw [show i = 134 by omega]; exact case10Row_134_ok)
  else
    if h : i < 142 then
      if h : i < 138 then
        if h : i < 136 then
          (by rw [show i = 135 by omega]; exact case10Row_135_ok)
        else
          if h : i < 137 then
            (by rw [show i = 136 by omega]; exact case10Row_136_ok)
          else
            (by rw [show i = 137 by omega]; exact case10Row_137_ok)
      else
        if h : i < 140 then
          if h : i < 139 then
            (by rw [show i = 138 by omega]; exact case10Row_138_ok)
          else
            (by rw [show i = 139 by omega]; exact case10Row_139_ok)
        else
          if h : i < 141 then
            (by rw [show i = 140 by omega]; exact case10Row_140_ok)
          else
            (by rw [show i = 141 by omega]; exact case10Row_141_ok)
    else
      if h : i < 146 then
        if h : i < 144 then
          if h : i < 143 then
            (by rw [show i = 142 by omega]; exact case10Row_142_ok)
          else
            (by rw [show i = 143 by omega]; exact case10Row_143_ok)
        else
          if h : i < 145 then
            (by rw [show i = 144 by omega]; exact case10Row_144_ok)
          else
            (by rw [show i = 145 by omega]; exact case10Row_145_ok)
      else
        if h : i < 148 then
          if h : i < 147 then
            (by rw [show i = 146 by omega]; exact case10Row_146_ok)
          else
            (by rw [show i = 147 by omega]; exact case10Row_147_ok)
        else
          if h : i < 149 then
            (by rw [show i = 148 by omega]; exact case10Row_148_ok)
          else
            (by rw [show i = 149 by omega]; exact case10Row_149_ok)
else
  if h : i < 165 then
    if h : i < 157 then
      if h : i < 153 then
        if h : i < 151 then
          (by rw [show i = 150 by omega]; exact case10Row_150_ok)
        else
          if h : i < 152 then
            (by rw [show i = 151 by omega]; exact case10Row_151_ok)
          else
            (by rw [show i = 152 by omega]; exact case10Row_152_ok)
      else
        if h : i < 155 then
          if h : i < 154 then
            (by rw [show i = 153 by omega]; exact case10Row_153_ok)
          else
            (by rw [show i = 154 by omega]; exact case10Row_154_ok)
        else
          if h : i < 156 then
            (by rw [show i = 155 by omega]; exact case10Row_155_ok)
          else
            (by rw [show i = 156 by omega]; exact case10Row_156_ok)
    else
      if h : i < 161 then
        if h : i < 159 then
          if h : i < 158 then
            (by rw [show i = 157 by omega]; exact case10Row_157_ok)
          else
            (by rw [show i = 158 by omega]; exact case10Row_158_ok)
        else
          if h : i < 160 then
            (by rw [show i = 159 by omega]; exact case10Row_159_ok)
          else
            (by rw [show i = 160 by omega]; exact case10Row_160_ok)
      else
        if h : i < 163 then
          if h : i < 162 then
            (by rw [show i = 161 by omega]; exact case10Row_161_ok)
          else
            (by rw [show i = 162 by omega]; exact case10Row_162_ok)
        else
          if h : i < 164 then
            (by rw [show i = 163 by omega]; exact case10Row_163_ok)
          else
            (by rw [show i = 164 by omega]; exact case10Row_164_ok)
  else
    if h : i < 172 then
      if h : i < 168 then
        if h : i < 166 then
          (by rw [show i = 165 by omega]; exact case10Row_165_ok)
        else
          if h : i < 167 then
            (by rw [show i = 166 by omega]; exact case10Row_166_ok)
          else
            (by rw [show i = 167 by omega]; exact case10Row_167_ok)
      else
        if h : i < 170 then
          if h : i < 169 then
            (by rw [show i = 168 by omega]; exact case10Row_168_ok)
          else
            (by rw [show i = 169 by omega]; exact case10Row_169_ok)
        else
          if h : i < 171 then
            (by rw [show i = 170 by omega]; exact case10Row_170_ok)
          else
            (by rw [show i = 171 by omega]; exact case10Row_171_ok)
    else
      if h : i < 176 then
        if h : i < 174 then
          if h : i < 173 then
            (by rw [show i = 172 by omega]; exact case10Row_172_ok)
          else
            (by rw [show i = 173 by omega]; exact case10Row_173_ok)
        else
          if h : i < 175 then
            (by rw [show i = 174 by omega]; exact case10Row_174_ok)
          else
            (by rw [show i = 175 by omega]; exact case10Row_175_ok)
      else
        if h : i < 178 then
          if h : i < 177 then
            (by rw [show i = 176 by omega]; exact case10Row_176_ok)
          else
            (by rw [show i = 177 by omega]; exact case10Row_177_ok)
        else
          if h : i < 179 then
            (by rw [show i = 178 by omega]; exact case10Row_178_ok)
          else
            (by rw [show i = 179 by omega]; exact case10Row_179_ok)

private theorem case10NBound_c3 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 240) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 210 then
  if h : i < 195 then
    if h : i < 187 then
      if h : i < 183 then
        if h : i < 181 then
          (by rw [show i = 180 by omega]; exact case10NBound_180_ok)
        else
          if h : i < 182 then
            (by rw [show i = 181 by omega]; exact case10NBound_181_ok)
          else
            (by rw [show i = 182 by omega]; exact case10NBound_182_ok)
      else
        if h : i < 185 then
          if h : i < 184 then
            (by rw [show i = 183 by omega]; exact case10NBound_183_ok)
          else
            (by rw [show i = 184 by omega]; exact case10NBound_184_ok)
        else
          if h : i < 186 then
            (by rw [show i = 185 by omega]; exact case10NBound_185_ok)
          else
            (by rw [show i = 186 by omega]; exact case10NBound_186_ok)
    else
      if h : i < 191 then
        if h : i < 189 then
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case10NBound_187_ok)
          else
            (by rw [show i = 188 by omega]; exact case10NBound_188_ok)
        else
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case10NBound_189_ok)
          else
            (by rw [show i = 190 by omega]; exact case10NBound_190_ok)
      else
        if h : i < 193 then
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case10NBound_191_ok)
          else
            (by rw [show i = 192 by omega]; exact case10NBound_192_ok)
        else
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case10NBound_193_ok)
          else
            (by rw [show i = 194 by omega]; exact case10NBound_194_ok)
  else
    if h : i < 202 then
      if h : i < 198 then
        if h : i < 196 then
          (by rw [show i = 195 by omega]; exact case10NBound_195_ok)
        else
          if h : i < 197 then
            (by rw [show i = 196 by omega]; exact case10NBound_196_ok)
          else
            (by rw [show i = 197 by omega]; exact case10NBound_197_ok)
      else
        if h : i < 200 then
          if h : i < 199 then
            (by rw [show i = 198 by omega]; exact case10NBound_198_ok)
          else
            (by rw [show i = 199 by omega]; exact case10NBound_199_ok)
        else
          if h : i < 201 then
            (by rw [show i = 200 by omega]; exact case10NBound_200_ok)
          else
            (by rw [show i = 201 by omega]; exact case10NBound_201_ok)
    else
      if h : i < 206 then
        if h : i < 204 then
          if h : i < 203 then
            (by rw [show i = 202 by omega]; exact case10NBound_202_ok)
          else
            (by rw [show i = 203 by omega]; exact case10NBound_203_ok)
        else
          if h : i < 205 then
            (by rw [show i = 204 by omega]; exact case10NBound_204_ok)
          else
            (by rw [show i = 205 by omega]; exact case10NBound_205_ok)
      else
        if h : i < 208 then
          if h : i < 207 then
            (by rw [show i = 206 by omega]; exact case10NBound_206_ok)
          else
            (by rw [show i = 207 by omega]; exact case10NBound_207_ok)
        else
          if h : i < 209 then
            (by rw [show i = 208 by omega]; exact case10NBound_208_ok)
          else
            (by rw [show i = 209 by omega]; exact case10NBound_209_ok)
else
  if h : i < 225 then
    if h : i < 217 then
      if h : i < 213 then
        if h : i < 211 then
          (by rw [show i = 210 by omega]; exact case10NBound_210_ok)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case10NBound_211_ok)
          else
            (by rw [show i = 212 by omega]; exact case10NBound_212_ok)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case10NBound_213_ok)
          else
            (by rw [show i = 214 by omega]; exact case10NBound_214_ok)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case10NBound_215_ok)
          else
            (by rw [show i = 216 by omega]; exact case10NBound_216_ok)
    else
      if h : i < 221 then
        if h : i < 219 then
          if h : i < 218 then
            (by rw [show i = 217 by omega]; exact case10NBound_217_ok)
          else
            (by rw [show i = 218 by omega]; exact case10NBound_218_ok)
        else
          if h : i < 220 then
            (by rw [show i = 219 by omega]; exact case10NBound_219_ok)
          else
            (by rw [show i = 220 by omega]; exact case10NBound_220_ok)
      else
        if h : i < 223 then
          if h : i < 222 then
            (by rw [show i = 221 by omega]; exact case10NBound_221_ok)
          else
            (by rw [show i = 222 by omega]; exact case10NBound_222_ok)
        else
          if h : i < 224 then
            (by rw [show i = 223 by omega]; exact case10NBound_223_ok)
          else
            (by rw [show i = 224 by omega]; exact case10NBound_224_ok)
  else
    if h : i < 232 then
      if h : i < 228 then
        if h : i < 226 then
          (by rw [show i = 225 by omega]; exact case10NBound_225_ok)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case10NBound_226_ok)
          else
            (by rw [show i = 227 by omega]; exact case10NBound_227_ok)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case10NBound_228_ok)
          else
            (by rw [show i = 229 by omega]; exact case10NBound_229_ok)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case10NBound_230_ok)
          else
            (by rw [show i = 231 by omega]; exact case10NBound_231_ok)
    else
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case10NBound_232_ok)
          else
            (by rw [show i = 233 by omega]; exact case10NBound_233_ok)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case10NBound_234_ok)
          else
            (by rw [show i = 235 by omega]; exact case10NBound_235_ok)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case10NBound_236_ok)
          else
            (by rw [show i = 237 by omega]; exact case10NBound_237_ok)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case10NBound_238_ok)
          else
            (by rw [show i = 239 by omega]; exact case10NBound_239_ok)

private theorem case10MRow_bind_c3 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 240) :
    case10MRows_3.getD (i - 180) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 210 then
  if h : i < 195 then
    if h : i < 187 then
      if h : i < 183 then
        if h : i < 181 then
          (by rw [show i = 180 by omega]; exact case10MRow_180_bind)
        else
          if h : i < 182 then
            (by rw [show i = 181 by omega]; exact case10MRow_181_bind)
          else
            (by rw [show i = 182 by omega]; exact case10MRow_182_bind)
      else
        if h : i < 185 then
          if h : i < 184 then
            (by rw [show i = 183 by omega]; exact case10MRow_183_bind)
          else
            (by rw [show i = 184 by omega]; exact case10MRow_184_bind)
        else
          if h : i < 186 then
            (by rw [show i = 185 by omega]; exact case10MRow_185_bind)
          else
            (by rw [show i = 186 by omega]; exact case10MRow_186_bind)
    else
      if h : i < 191 then
        if h : i < 189 then
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case10MRow_187_bind)
          else
            (by rw [show i = 188 by omega]; exact case10MRow_188_bind)
        else
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case10MRow_189_bind)
          else
            (by rw [show i = 190 by omega]; exact case10MRow_190_bind)
      else
        if h : i < 193 then
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case10MRow_191_bind)
          else
            (by rw [show i = 192 by omega]; exact case10MRow_192_bind)
        else
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case10MRow_193_bind)
          else
            (by rw [show i = 194 by omega]; exact case10MRow_194_bind)
  else
    if h : i < 202 then
      if h : i < 198 then
        if h : i < 196 then
          (by rw [show i = 195 by omega]; exact case10MRow_195_bind)
        else
          if h : i < 197 then
            (by rw [show i = 196 by omega]; exact case10MRow_196_bind)
          else
            (by rw [show i = 197 by omega]; exact case10MRow_197_bind)
      else
        if h : i < 200 then
          if h : i < 199 then
            (by rw [show i = 198 by omega]; exact case10MRow_198_bind)
          else
            (by rw [show i = 199 by omega]; exact case10MRow_199_bind)
        else
          if h : i < 201 then
            (by rw [show i = 200 by omega]; exact case10MRow_200_bind)
          else
            (by rw [show i = 201 by omega]; exact case10MRow_201_bind)
    else
      if h : i < 206 then
        if h : i < 204 then
          if h : i < 203 then
            (by rw [show i = 202 by omega]; exact case10MRow_202_bind)
          else
            (by rw [show i = 203 by omega]; exact case10MRow_203_bind)
        else
          if h : i < 205 then
            (by rw [show i = 204 by omega]; exact case10MRow_204_bind)
          else
            (by rw [show i = 205 by omega]; exact case10MRow_205_bind)
      else
        if h : i < 208 then
          if h : i < 207 then
            (by rw [show i = 206 by omega]; exact case10MRow_206_bind)
          else
            (by rw [show i = 207 by omega]; exact case10MRow_207_bind)
        else
          if h : i < 209 then
            (by rw [show i = 208 by omega]; exact case10MRow_208_bind)
          else
            (by rw [show i = 209 by omega]; exact case10MRow_209_bind)
else
  if h : i < 225 then
    if h : i < 217 then
      if h : i < 213 then
        if h : i < 211 then
          (by rw [show i = 210 by omega]; exact case10MRow_210_bind)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case10MRow_211_bind)
          else
            (by rw [show i = 212 by omega]; exact case10MRow_212_bind)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case10MRow_213_bind)
          else
            (by rw [show i = 214 by omega]; exact case10MRow_214_bind)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case10MRow_215_bind)
          else
            (by rw [show i = 216 by omega]; exact case10MRow_216_bind)
    else
      if h : i < 221 then
        if h : i < 219 then
          if h : i < 218 then
            (by rw [show i = 217 by omega]; exact case10MRow_217_bind)
          else
            (by rw [show i = 218 by omega]; exact case10MRow_218_bind)
        else
          if h : i < 220 then
            (by rw [show i = 219 by omega]; exact case10MRow_219_bind)
          else
            (by rw [show i = 220 by omega]; exact case10MRow_220_bind)
      else
        if h : i < 223 then
          if h : i < 222 then
            (by rw [show i = 221 by omega]; exact case10MRow_221_bind)
          else
            (by rw [show i = 222 by omega]; exact case10MRow_222_bind)
        else
          if h : i < 224 then
            (by rw [show i = 223 by omega]; exact case10MRow_223_bind)
          else
            (by rw [show i = 224 by omega]; exact case10MRow_224_bind)
  else
    if h : i < 232 then
      if h : i < 228 then
        if h : i < 226 then
          (by rw [show i = 225 by omega]; exact case10MRow_225_bind)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case10MRow_226_bind)
          else
            (by rw [show i = 227 by omega]; exact case10MRow_227_bind)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case10MRow_228_bind)
          else
            (by rw [show i = 229 by omega]; exact case10MRow_229_bind)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case10MRow_230_bind)
          else
            (by rw [show i = 231 by omega]; exact case10MRow_231_bind)
    else
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case10MRow_232_bind)
          else
            (by rw [show i = 233 by omega]; exact case10MRow_233_bind)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case10MRow_234_bind)
          else
            (by rw [show i = 235 by omega]; exact case10MRow_235_bind)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case10MRow_236_bind)
          else
            (by rw [show i = 237 by omega]; exact case10MRow_237_bind)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case10MRow_238_bind)
          else
            (by rw [show i = 239 by omega]; exact case10MRow_239_bind)

private theorem case10Row_ok_c3 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 240) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_3.getD (i - 180) []) case10NPacked) = true := by
  exact if h : i < 210 then
  if h : i < 195 then
    if h : i < 187 then
      if h : i < 183 then
        if h : i < 181 then
          (by rw [show i = 180 by omega]; exact case10Row_180_ok)
        else
          if h : i < 182 then
            (by rw [show i = 181 by omega]; exact case10Row_181_ok)
          else
            (by rw [show i = 182 by omega]; exact case10Row_182_ok)
      else
        if h : i < 185 then
          if h : i < 184 then
            (by rw [show i = 183 by omega]; exact case10Row_183_ok)
          else
            (by rw [show i = 184 by omega]; exact case10Row_184_ok)
        else
          if h : i < 186 then
            (by rw [show i = 185 by omega]; exact case10Row_185_ok)
          else
            (by rw [show i = 186 by omega]; exact case10Row_186_ok)
    else
      if h : i < 191 then
        if h : i < 189 then
          if h : i < 188 then
            (by rw [show i = 187 by omega]; exact case10Row_187_ok)
          else
            (by rw [show i = 188 by omega]; exact case10Row_188_ok)
        else
          if h : i < 190 then
            (by rw [show i = 189 by omega]; exact case10Row_189_ok)
          else
            (by rw [show i = 190 by omega]; exact case10Row_190_ok)
      else
        if h : i < 193 then
          if h : i < 192 then
            (by rw [show i = 191 by omega]; exact case10Row_191_ok)
          else
            (by rw [show i = 192 by omega]; exact case10Row_192_ok)
        else
          if h : i < 194 then
            (by rw [show i = 193 by omega]; exact case10Row_193_ok)
          else
            (by rw [show i = 194 by omega]; exact case10Row_194_ok)
  else
    if h : i < 202 then
      if h : i < 198 then
        if h : i < 196 then
          (by rw [show i = 195 by omega]; exact case10Row_195_ok)
        else
          if h : i < 197 then
            (by rw [show i = 196 by omega]; exact case10Row_196_ok)
          else
            (by rw [show i = 197 by omega]; exact case10Row_197_ok)
      else
        if h : i < 200 then
          if h : i < 199 then
            (by rw [show i = 198 by omega]; exact case10Row_198_ok)
          else
            (by rw [show i = 199 by omega]; exact case10Row_199_ok)
        else
          if h : i < 201 then
            (by rw [show i = 200 by omega]; exact case10Row_200_ok)
          else
            (by rw [show i = 201 by omega]; exact case10Row_201_ok)
    else
      if h : i < 206 then
        if h : i < 204 then
          if h : i < 203 then
            (by rw [show i = 202 by omega]; exact case10Row_202_ok)
          else
            (by rw [show i = 203 by omega]; exact case10Row_203_ok)
        else
          if h : i < 205 then
            (by rw [show i = 204 by omega]; exact case10Row_204_ok)
          else
            (by rw [show i = 205 by omega]; exact case10Row_205_ok)
      else
        if h : i < 208 then
          if h : i < 207 then
            (by rw [show i = 206 by omega]; exact case10Row_206_ok)
          else
            (by rw [show i = 207 by omega]; exact case10Row_207_ok)
        else
          if h : i < 209 then
            (by rw [show i = 208 by omega]; exact case10Row_208_ok)
          else
            (by rw [show i = 209 by omega]; exact case10Row_209_ok)
else
  if h : i < 225 then
    if h : i < 217 then
      if h : i < 213 then
        if h : i < 211 then
          (by rw [show i = 210 by omega]; exact case10Row_210_ok)
        else
          if h : i < 212 then
            (by rw [show i = 211 by omega]; exact case10Row_211_ok)
          else
            (by rw [show i = 212 by omega]; exact case10Row_212_ok)
      else
        if h : i < 215 then
          if h : i < 214 then
            (by rw [show i = 213 by omega]; exact case10Row_213_ok)
          else
            (by rw [show i = 214 by omega]; exact case10Row_214_ok)
        else
          if h : i < 216 then
            (by rw [show i = 215 by omega]; exact case10Row_215_ok)
          else
            (by rw [show i = 216 by omega]; exact case10Row_216_ok)
    else
      if h : i < 221 then
        if h : i < 219 then
          if h : i < 218 then
            (by rw [show i = 217 by omega]; exact case10Row_217_ok)
          else
            (by rw [show i = 218 by omega]; exact case10Row_218_ok)
        else
          if h : i < 220 then
            (by rw [show i = 219 by omega]; exact case10Row_219_ok)
          else
            (by rw [show i = 220 by omega]; exact case10Row_220_ok)
      else
        if h : i < 223 then
          if h : i < 222 then
            (by rw [show i = 221 by omega]; exact case10Row_221_ok)
          else
            (by rw [show i = 222 by omega]; exact case10Row_222_ok)
        else
          if h : i < 224 then
            (by rw [show i = 223 by omega]; exact case10Row_223_ok)
          else
            (by rw [show i = 224 by omega]; exact case10Row_224_ok)
  else
    if h : i < 232 then
      if h : i < 228 then
        if h : i < 226 then
          (by rw [show i = 225 by omega]; exact case10Row_225_ok)
        else
          if h : i < 227 then
            (by rw [show i = 226 by omega]; exact case10Row_226_ok)
          else
            (by rw [show i = 227 by omega]; exact case10Row_227_ok)
      else
        if h : i < 230 then
          if h : i < 229 then
            (by rw [show i = 228 by omega]; exact case10Row_228_ok)
          else
            (by rw [show i = 229 by omega]; exact case10Row_229_ok)
        else
          if h : i < 231 then
            (by rw [show i = 230 by omega]; exact case10Row_230_ok)
          else
            (by rw [show i = 231 by omega]; exact case10Row_231_ok)
    else
      if h : i < 236 then
        if h : i < 234 then
          if h : i < 233 then
            (by rw [show i = 232 by omega]; exact case10Row_232_ok)
          else
            (by rw [show i = 233 by omega]; exact case10Row_233_ok)
        else
          if h : i < 235 then
            (by rw [show i = 234 by omega]; exact case10Row_234_ok)
          else
            (by rw [show i = 235 by omega]; exact case10Row_235_ok)
      else
        if h : i < 238 then
          if h : i < 237 then
            (by rw [show i = 236 by omega]; exact case10Row_236_ok)
          else
            (by rw [show i = 237 by omega]; exact case10Row_237_ok)
        else
          if h : i < 239 then
            (by rw [show i = 238 by omega]; exact case10Row_238_ok)
          else
            (by rw [show i = 239 by omega]; exact case10Row_239_ok)

private theorem case10NBound_c4 (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 300) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 270 then
  if h : i < 255 then
    if h : i < 247 then
      if h : i < 243 then
        if h : i < 241 then
          (by rw [show i = 240 by omega]; exact case10NBound_240_ok)
        else
          if h : i < 242 then
            (by rw [show i = 241 by omega]; exact case10NBound_241_ok)
          else
            (by rw [show i = 242 by omega]; exact case10NBound_242_ok)
      else
        if h : i < 245 then
          if h : i < 244 then
            (by rw [show i = 243 by omega]; exact case10NBound_243_ok)
          else
            (by rw [show i = 244 by omega]; exact case10NBound_244_ok)
        else
          if h : i < 246 then
            (by rw [show i = 245 by omega]; exact case10NBound_245_ok)
          else
            (by rw [show i = 246 by omega]; exact case10NBound_246_ok)
    else
      if h : i < 251 then
        if h : i < 249 then
          if h : i < 248 then
            (by rw [show i = 247 by omega]; exact case10NBound_247_ok)
          else
            (by rw [show i = 248 by omega]; exact case10NBound_248_ok)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case10NBound_249_ok)
          else
            (by rw [show i = 250 by omega]; exact case10NBound_250_ok)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case10NBound_251_ok)
          else
            (by rw [show i = 252 by omega]; exact case10NBound_252_ok)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case10NBound_253_ok)
          else
            (by rw [show i = 254 by omega]; exact case10NBound_254_ok)
  else
    if h : i < 262 then
      if h : i < 258 then
        if h : i < 256 then
          (by rw [show i = 255 by omega]; exact case10NBound_255_ok)
        else
          if h : i < 257 then
            (by rw [show i = 256 by omega]; exact case10NBound_256_ok)
          else
            (by rw [show i = 257 by omega]; exact case10NBound_257_ok)
      else
        if h : i < 260 then
          if h : i < 259 then
            (by rw [show i = 258 by omega]; exact case10NBound_258_ok)
          else
            (by rw [show i = 259 by omega]; exact case10NBound_259_ok)
        else
          if h : i < 261 then
            (by rw [show i = 260 by omega]; exact case10NBound_260_ok)
          else
            (by rw [show i = 261 by omega]; exact case10NBound_261_ok)
    else
      if h : i < 266 then
        if h : i < 264 then
          if h : i < 263 then
            (by rw [show i = 262 by omega]; exact case10NBound_262_ok)
          else
            (by rw [show i = 263 by omega]; exact case10NBound_263_ok)
        else
          if h : i < 265 then
            (by rw [show i = 264 by omega]; exact case10NBound_264_ok)
          else
            (by rw [show i = 265 by omega]; exact case10NBound_265_ok)
      else
        if h : i < 268 then
          if h : i < 267 then
            (by rw [show i = 266 by omega]; exact case10NBound_266_ok)
          else
            (by rw [show i = 267 by omega]; exact case10NBound_267_ok)
        else
          if h : i < 269 then
            (by rw [show i = 268 by omega]; exact case10NBound_268_ok)
          else
            (by rw [show i = 269 by omega]; exact case10NBound_269_ok)
else
  if h : i < 285 then
    if h : i < 277 then
      if h : i < 273 then
        if h : i < 271 then
          (by rw [show i = 270 by omega]; exact case10NBound_270_ok)
        else
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case10NBound_271_ok)
          else
            (by rw [show i = 272 by omega]; exact case10NBound_272_ok)
      else
        if h : i < 275 then
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case10NBound_273_ok)
          else
            (by rw [show i = 274 by omega]; exact case10NBound_274_ok)
        else
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case10NBound_275_ok)
          else
            (by rw [show i = 276 by omega]; exact case10NBound_276_ok)
    else
      if h : i < 281 then
        if h : i < 279 then
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case10NBound_277_ok)
          else
            (by rw [show i = 278 by omega]; exact case10NBound_278_ok)
        else
          if h : i < 280 then
            (by rw [show i = 279 by omega]; exact case10NBound_279_ok)
          else
            (by rw [show i = 280 by omega]; exact case10NBound_280_ok)
      else
        if h : i < 283 then
          if h : i < 282 then
            (by rw [show i = 281 by omega]; exact case10NBound_281_ok)
          else
            (by rw [show i = 282 by omega]; exact case10NBound_282_ok)
        else
          if h : i < 284 then
            (by rw [show i = 283 by omega]; exact case10NBound_283_ok)
          else
            (by rw [show i = 284 by omega]; exact case10NBound_284_ok)
  else
    if h : i < 292 then
      if h : i < 288 then
        if h : i < 286 then
          (by rw [show i = 285 by omega]; exact case10NBound_285_ok)
        else
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case10NBound_286_ok)
          else
            (by rw [show i = 287 by omega]; exact case10NBound_287_ok)
      else
        if h : i < 290 then
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case10NBound_288_ok)
          else
            (by rw [show i = 289 by omega]; exact case10NBound_289_ok)
        else
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case10NBound_290_ok)
          else
            (by rw [show i = 291 by omega]; exact case10NBound_291_ok)
    else
      if h : i < 296 then
        if h : i < 294 then
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case10NBound_292_ok)
          else
            (by rw [show i = 293 by omega]; exact case10NBound_293_ok)
        else
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case10NBound_294_ok)
          else
            (by rw [show i = 295 by omega]; exact case10NBound_295_ok)
      else
        if h : i < 298 then
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case10NBound_296_ok)
          else
            (by rw [show i = 297 by omega]; exact case10NBound_297_ok)
        else
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case10NBound_298_ok)
          else
            (by rw [show i = 299 by omega]; exact case10NBound_299_ok)

private theorem case10MRow_bind_c4 (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 300) :
    case10MRows_4.getD (i - 240) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 270 then
  if h : i < 255 then
    if h : i < 247 then
      if h : i < 243 then
        if h : i < 241 then
          (by rw [show i = 240 by omega]; exact case10MRow_240_bind)
        else
          if h : i < 242 then
            (by rw [show i = 241 by omega]; exact case10MRow_241_bind)
          else
            (by rw [show i = 242 by omega]; exact case10MRow_242_bind)
      else
        if h : i < 245 then
          if h : i < 244 then
            (by rw [show i = 243 by omega]; exact case10MRow_243_bind)
          else
            (by rw [show i = 244 by omega]; exact case10MRow_244_bind)
        else
          if h : i < 246 then
            (by rw [show i = 245 by omega]; exact case10MRow_245_bind)
          else
            (by rw [show i = 246 by omega]; exact case10MRow_246_bind)
    else
      if h : i < 251 then
        if h : i < 249 then
          if h : i < 248 then
            (by rw [show i = 247 by omega]; exact case10MRow_247_bind)
          else
            (by rw [show i = 248 by omega]; exact case10MRow_248_bind)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case10MRow_249_bind)
          else
            (by rw [show i = 250 by omega]; exact case10MRow_250_bind)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case10MRow_251_bind)
          else
            (by rw [show i = 252 by omega]; exact case10MRow_252_bind)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case10MRow_253_bind)
          else
            (by rw [show i = 254 by omega]; exact case10MRow_254_bind)
  else
    if h : i < 262 then
      if h : i < 258 then
        if h : i < 256 then
          (by rw [show i = 255 by omega]; exact case10MRow_255_bind)
        else
          if h : i < 257 then
            (by rw [show i = 256 by omega]; exact case10MRow_256_bind)
          else
            (by rw [show i = 257 by omega]; exact case10MRow_257_bind)
      else
        if h : i < 260 then
          if h : i < 259 then
            (by rw [show i = 258 by omega]; exact case10MRow_258_bind)
          else
            (by rw [show i = 259 by omega]; exact case10MRow_259_bind)
        else
          if h : i < 261 then
            (by rw [show i = 260 by omega]; exact case10MRow_260_bind)
          else
            (by rw [show i = 261 by omega]; exact case10MRow_261_bind)
    else
      if h : i < 266 then
        if h : i < 264 then
          if h : i < 263 then
            (by rw [show i = 262 by omega]; exact case10MRow_262_bind)
          else
            (by rw [show i = 263 by omega]; exact case10MRow_263_bind)
        else
          if h : i < 265 then
            (by rw [show i = 264 by omega]; exact case10MRow_264_bind)
          else
            (by rw [show i = 265 by omega]; exact case10MRow_265_bind)
      else
        if h : i < 268 then
          if h : i < 267 then
            (by rw [show i = 266 by omega]; exact case10MRow_266_bind)
          else
            (by rw [show i = 267 by omega]; exact case10MRow_267_bind)
        else
          if h : i < 269 then
            (by rw [show i = 268 by omega]; exact case10MRow_268_bind)
          else
            (by rw [show i = 269 by omega]; exact case10MRow_269_bind)
else
  if h : i < 285 then
    if h : i < 277 then
      if h : i < 273 then
        if h : i < 271 then
          (by rw [show i = 270 by omega]; exact case10MRow_270_bind)
        else
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case10MRow_271_bind)
          else
            (by rw [show i = 272 by omega]; exact case10MRow_272_bind)
      else
        if h : i < 275 then
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case10MRow_273_bind)
          else
            (by rw [show i = 274 by omega]; exact case10MRow_274_bind)
        else
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case10MRow_275_bind)
          else
            (by rw [show i = 276 by omega]; exact case10MRow_276_bind)
    else
      if h : i < 281 then
        if h : i < 279 then
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case10MRow_277_bind)
          else
            (by rw [show i = 278 by omega]; exact case10MRow_278_bind)
        else
          if h : i < 280 then
            (by rw [show i = 279 by omega]; exact case10MRow_279_bind)
          else
            (by rw [show i = 280 by omega]; exact case10MRow_280_bind)
      else
        if h : i < 283 then
          if h : i < 282 then
            (by rw [show i = 281 by omega]; exact case10MRow_281_bind)
          else
            (by rw [show i = 282 by omega]; exact case10MRow_282_bind)
        else
          if h : i < 284 then
            (by rw [show i = 283 by omega]; exact case10MRow_283_bind)
          else
            (by rw [show i = 284 by omega]; exact case10MRow_284_bind)
  else
    if h : i < 292 then
      if h : i < 288 then
        if h : i < 286 then
          (by rw [show i = 285 by omega]; exact case10MRow_285_bind)
        else
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case10MRow_286_bind)
          else
            (by rw [show i = 287 by omega]; exact case10MRow_287_bind)
      else
        if h : i < 290 then
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case10MRow_288_bind)
          else
            (by rw [show i = 289 by omega]; exact case10MRow_289_bind)
        else
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case10MRow_290_bind)
          else
            (by rw [show i = 291 by omega]; exact case10MRow_291_bind)
    else
      if h : i < 296 then
        if h : i < 294 then
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case10MRow_292_bind)
          else
            (by rw [show i = 293 by omega]; exact case10MRow_293_bind)
        else
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case10MRow_294_bind)
          else
            (by rw [show i = 295 by omega]; exact case10MRow_295_bind)
      else
        if h : i < 298 then
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case10MRow_296_bind)
          else
            (by rw [show i = 297 by omega]; exact case10MRow_297_bind)
        else
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case10MRow_298_bind)
          else
            (by rw [show i = 299 by omega]; exact case10MRow_299_bind)

private theorem case10Row_ok_c4 (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 300) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_4.getD (i - 240) []) case10NPacked) = true := by
  exact if h : i < 270 then
  if h : i < 255 then
    if h : i < 247 then
      if h : i < 243 then
        if h : i < 241 then
          (by rw [show i = 240 by omega]; exact case10Row_240_ok)
        else
          if h : i < 242 then
            (by rw [show i = 241 by omega]; exact case10Row_241_ok)
          else
            (by rw [show i = 242 by omega]; exact case10Row_242_ok)
      else
        if h : i < 245 then
          if h : i < 244 then
            (by rw [show i = 243 by omega]; exact case10Row_243_ok)
          else
            (by rw [show i = 244 by omega]; exact case10Row_244_ok)
        else
          if h : i < 246 then
            (by rw [show i = 245 by omega]; exact case10Row_245_ok)
          else
            (by rw [show i = 246 by omega]; exact case10Row_246_ok)
    else
      if h : i < 251 then
        if h : i < 249 then
          if h : i < 248 then
            (by rw [show i = 247 by omega]; exact case10Row_247_ok)
          else
            (by rw [show i = 248 by omega]; exact case10Row_248_ok)
        else
          if h : i < 250 then
            (by rw [show i = 249 by omega]; exact case10Row_249_ok)
          else
            (by rw [show i = 250 by omega]; exact case10Row_250_ok)
      else
        if h : i < 253 then
          if h : i < 252 then
            (by rw [show i = 251 by omega]; exact case10Row_251_ok)
          else
            (by rw [show i = 252 by omega]; exact case10Row_252_ok)
        else
          if h : i < 254 then
            (by rw [show i = 253 by omega]; exact case10Row_253_ok)
          else
            (by rw [show i = 254 by omega]; exact case10Row_254_ok)
  else
    if h : i < 262 then
      if h : i < 258 then
        if h : i < 256 then
          (by rw [show i = 255 by omega]; exact case10Row_255_ok)
        else
          if h : i < 257 then
            (by rw [show i = 256 by omega]; exact case10Row_256_ok)
          else
            (by rw [show i = 257 by omega]; exact case10Row_257_ok)
      else
        if h : i < 260 then
          if h : i < 259 then
            (by rw [show i = 258 by omega]; exact case10Row_258_ok)
          else
            (by rw [show i = 259 by omega]; exact case10Row_259_ok)
        else
          if h : i < 261 then
            (by rw [show i = 260 by omega]; exact case10Row_260_ok)
          else
            (by rw [show i = 261 by omega]; exact case10Row_261_ok)
    else
      if h : i < 266 then
        if h : i < 264 then
          if h : i < 263 then
            (by rw [show i = 262 by omega]; exact case10Row_262_ok)
          else
            (by rw [show i = 263 by omega]; exact case10Row_263_ok)
        else
          if h : i < 265 then
            (by rw [show i = 264 by omega]; exact case10Row_264_ok)
          else
            (by rw [show i = 265 by omega]; exact case10Row_265_ok)
      else
        if h : i < 268 then
          if h : i < 267 then
            (by rw [show i = 266 by omega]; exact case10Row_266_ok)
          else
            (by rw [show i = 267 by omega]; exact case10Row_267_ok)
        else
          if h : i < 269 then
            (by rw [show i = 268 by omega]; exact case10Row_268_ok)
          else
            (by rw [show i = 269 by omega]; exact case10Row_269_ok)
else
  if h : i < 285 then
    if h : i < 277 then
      if h : i < 273 then
        if h : i < 271 then
          (by rw [show i = 270 by omega]; exact case10Row_270_ok)
        else
          if h : i < 272 then
            (by rw [show i = 271 by omega]; exact case10Row_271_ok)
          else
            (by rw [show i = 272 by omega]; exact case10Row_272_ok)
      else
        if h : i < 275 then
          if h : i < 274 then
            (by rw [show i = 273 by omega]; exact case10Row_273_ok)
          else
            (by rw [show i = 274 by omega]; exact case10Row_274_ok)
        else
          if h : i < 276 then
            (by rw [show i = 275 by omega]; exact case10Row_275_ok)
          else
            (by rw [show i = 276 by omega]; exact case10Row_276_ok)
    else
      if h : i < 281 then
        if h : i < 279 then
          if h : i < 278 then
            (by rw [show i = 277 by omega]; exact case10Row_277_ok)
          else
            (by rw [show i = 278 by omega]; exact case10Row_278_ok)
        else
          if h : i < 280 then
            (by rw [show i = 279 by omega]; exact case10Row_279_ok)
          else
            (by rw [show i = 280 by omega]; exact case10Row_280_ok)
      else
        if h : i < 283 then
          if h : i < 282 then
            (by rw [show i = 281 by omega]; exact case10Row_281_ok)
          else
            (by rw [show i = 282 by omega]; exact case10Row_282_ok)
        else
          if h : i < 284 then
            (by rw [show i = 283 by omega]; exact case10Row_283_ok)
          else
            (by rw [show i = 284 by omega]; exact case10Row_284_ok)
  else
    if h : i < 292 then
      if h : i < 288 then
        if h : i < 286 then
          (by rw [show i = 285 by omega]; exact case10Row_285_ok)
        else
          if h : i < 287 then
            (by rw [show i = 286 by omega]; exact case10Row_286_ok)
          else
            (by rw [show i = 287 by omega]; exact case10Row_287_ok)
      else
        if h : i < 290 then
          if h : i < 289 then
            (by rw [show i = 288 by omega]; exact case10Row_288_ok)
          else
            (by rw [show i = 289 by omega]; exact case10Row_289_ok)
        else
          if h : i < 291 then
            (by rw [show i = 290 by omega]; exact case10Row_290_ok)
          else
            (by rw [show i = 291 by omega]; exact case10Row_291_ok)
    else
      if h : i < 296 then
        if h : i < 294 then
          if h : i < 293 then
            (by rw [show i = 292 by omega]; exact case10Row_292_ok)
          else
            (by rw [show i = 293 by omega]; exact case10Row_293_ok)
        else
          if h : i < 295 then
            (by rw [show i = 294 by omega]; exact case10Row_294_ok)
          else
            (by rw [show i = 295 by omega]; exact case10Row_295_ok)
      else
        if h : i < 298 then
          if h : i < 297 then
            (by rw [show i = 296 by omega]; exact case10Row_296_ok)
          else
            (by rw [show i = 297 by omega]; exact case10Row_297_ok)
        else
          if h : i < 299 then
            (by rw [show i = 298 by omega]; exact case10Row_298_ok)
          else
            (by rw [show i = 299 by omega]; exact case10Row_299_ok)

private theorem case10NBound_c5 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 360) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 330 then
  if h : i < 315 then
    if h : i < 307 then
      if h : i < 303 then
        if h : i < 301 then
          (by rw [show i = 300 by omega]; exact case10NBound_300_ok)
        else
          if h : i < 302 then
            (by rw [show i = 301 by omega]; exact case10NBound_301_ok)
          else
            (by rw [show i = 302 by omega]; exact case10NBound_302_ok)
      else
        if h : i < 305 then
          if h : i < 304 then
            (by rw [show i = 303 by omega]; exact case10NBound_303_ok)
          else
            (by rw [show i = 304 by omega]; exact case10NBound_304_ok)
        else
          if h : i < 306 then
            (by rw [show i = 305 by omega]; exact case10NBound_305_ok)
          else
            (by rw [show i = 306 by omega]; exact case10NBound_306_ok)
    else
      if h : i < 311 then
        if h : i < 309 then
          if h : i < 308 then
            (by rw [show i = 307 by omega]; exact case10NBound_307_ok)
          else
            (by rw [show i = 308 by omega]; exact case10NBound_308_ok)
        else
          if h : i < 310 then
            (by rw [show i = 309 by omega]; exact case10NBound_309_ok)
          else
            (by rw [show i = 310 by omega]; exact case10NBound_310_ok)
      else
        if h : i < 313 then
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case10NBound_311_ok)
          else
            (by rw [show i = 312 by omega]; exact case10NBound_312_ok)
        else
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case10NBound_313_ok)
          else
            (by rw [show i = 314 by omega]; exact case10NBound_314_ok)
  else
    if h : i < 322 then
      if h : i < 318 then
        if h : i < 316 then
          (by rw [show i = 315 by omega]; exact case10NBound_315_ok)
        else
          if h : i < 317 then
            (by rw [show i = 316 by omega]; exact case10NBound_316_ok)
          else
            (by rw [show i = 317 by omega]; exact case10NBound_317_ok)
      else
        if h : i < 320 then
          if h : i < 319 then
            (by rw [show i = 318 by omega]; exact case10NBound_318_ok)
          else
            (by rw [show i = 319 by omega]; exact case10NBound_319_ok)
        else
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case10NBound_320_ok)
          else
            (by rw [show i = 321 by omega]; exact case10NBound_321_ok)
    else
      if h : i < 326 then
        if h : i < 324 then
          if h : i < 323 then
            (by rw [show i = 322 by omega]; exact case10NBound_322_ok)
          else
            (by rw [show i = 323 by omega]; exact case10NBound_323_ok)
        else
          if h : i < 325 then
            (by rw [show i = 324 by omega]; exact case10NBound_324_ok)
          else
            (by rw [show i = 325 by omega]; exact case10NBound_325_ok)
      else
        if h : i < 328 then
          if h : i < 327 then
            (by rw [show i = 326 by omega]; exact case10NBound_326_ok)
          else
            (by rw [show i = 327 by omega]; exact case10NBound_327_ok)
        else
          if h : i < 329 then
            (by rw [show i = 328 by omega]; exact case10NBound_328_ok)
          else
            (by rw [show i = 329 by omega]; exact case10NBound_329_ok)
else
  if h : i < 345 then
    if h : i < 337 then
      if h : i < 333 then
        if h : i < 331 then
          (by rw [show i = 330 by omega]; exact case10NBound_330_ok)
        else
          if h : i < 332 then
            (by rw [show i = 331 by omega]; exact case10NBound_331_ok)
          else
            (by rw [show i = 332 by omega]; exact case10NBound_332_ok)
      else
        if h : i < 335 then
          if h : i < 334 then
            (by rw [show i = 333 by omega]; exact case10NBound_333_ok)
          else
            (by rw [show i = 334 by omega]; exact case10NBound_334_ok)
        else
          if h : i < 336 then
            (by rw [show i = 335 by omega]; exact case10NBound_335_ok)
          else
            (by rw [show i = 336 by omega]; exact case10NBound_336_ok)
    else
      if h : i < 341 then
        if h : i < 339 then
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case10NBound_337_ok)
          else
            (by rw [show i = 338 by omega]; exact case10NBound_338_ok)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case10NBound_339_ok)
          else
            (by rw [show i = 340 by omega]; exact case10NBound_340_ok)
      else
        if h : i < 343 then
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case10NBound_341_ok)
          else
            (by rw [show i = 342 by omega]; exact case10NBound_342_ok)
        else
          if h : i < 344 then
            (by rw [show i = 343 by omega]; exact case10NBound_343_ok)
          else
            (by rw [show i = 344 by omega]; exact case10NBound_344_ok)
  else
    if h : i < 352 then
      if h : i < 348 then
        if h : i < 346 then
          (by rw [show i = 345 by omega]; exact case10NBound_345_ok)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case10NBound_346_ok)
          else
            (by rw [show i = 347 by omega]; exact case10NBound_347_ok)
      else
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case10NBound_348_ok)
          else
            (by rw [show i = 349 by omega]; exact case10NBound_349_ok)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case10NBound_350_ok)
          else
            (by rw [show i = 351 by omega]; exact case10NBound_351_ok)
    else
      if h : i < 356 then
        if h : i < 354 then
          if h : i < 353 then
            (by rw [show i = 352 by omega]; exact case10NBound_352_ok)
          else
            (by rw [show i = 353 by omega]; exact case10NBound_353_ok)
        else
          if h : i < 355 then
            (by rw [show i = 354 by omega]; exact case10NBound_354_ok)
          else
            (by rw [show i = 355 by omega]; exact case10NBound_355_ok)
      else
        if h : i < 358 then
          if h : i < 357 then
            (by rw [show i = 356 by omega]; exact case10NBound_356_ok)
          else
            (by rw [show i = 357 by omega]; exact case10NBound_357_ok)
        else
          if h : i < 359 then
            (by rw [show i = 358 by omega]; exact case10NBound_358_ok)
          else
            (by rw [show i = 359 by omega]; exact case10NBound_359_ok)

private theorem case10MRow_bind_c5 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 360) :
    case10MRows_5.getD (i - 300) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 330 then
  if h : i < 315 then
    if h : i < 307 then
      if h : i < 303 then
        if h : i < 301 then
          (by rw [show i = 300 by omega]; exact case10MRow_300_bind)
        else
          if h : i < 302 then
            (by rw [show i = 301 by omega]; exact case10MRow_301_bind)
          else
            (by rw [show i = 302 by omega]; exact case10MRow_302_bind)
      else
        if h : i < 305 then
          if h : i < 304 then
            (by rw [show i = 303 by omega]; exact case10MRow_303_bind)
          else
            (by rw [show i = 304 by omega]; exact case10MRow_304_bind)
        else
          if h : i < 306 then
            (by rw [show i = 305 by omega]; exact case10MRow_305_bind)
          else
            (by rw [show i = 306 by omega]; exact case10MRow_306_bind)
    else
      if h : i < 311 then
        if h : i < 309 then
          if h : i < 308 then
            (by rw [show i = 307 by omega]; exact case10MRow_307_bind)
          else
            (by rw [show i = 308 by omega]; exact case10MRow_308_bind)
        else
          if h : i < 310 then
            (by rw [show i = 309 by omega]; exact case10MRow_309_bind)
          else
            (by rw [show i = 310 by omega]; exact case10MRow_310_bind)
      else
        if h : i < 313 then
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case10MRow_311_bind)
          else
            (by rw [show i = 312 by omega]; exact case10MRow_312_bind)
        else
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case10MRow_313_bind)
          else
            (by rw [show i = 314 by omega]; exact case10MRow_314_bind)
  else
    if h : i < 322 then
      if h : i < 318 then
        if h : i < 316 then
          (by rw [show i = 315 by omega]; exact case10MRow_315_bind)
        else
          if h : i < 317 then
            (by rw [show i = 316 by omega]; exact case10MRow_316_bind)
          else
            (by rw [show i = 317 by omega]; exact case10MRow_317_bind)
      else
        if h : i < 320 then
          if h : i < 319 then
            (by rw [show i = 318 by omega]; exact case10MRow_318_bind)
          else
            (by rw [show i = 319 by omega]; exact case10MRow_319_bind)
        else
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case10MRow_320_bind)
          else
            (by rw [show i = 321 by omega]; exact case10MRow_321_bind)
    else
      if h : i < 326 then
        if h : i < 324 then
          if h : i < 323 then
            (by rw [show i = 322 by omega]; exact case10MRow_322_bind)
          else
            (by rw [show i = 323 by omega]; exact case10MRow_323_bind)
        else
          if h : i < 325 then
            (by rw [show i = 324 by omega]; exact case10MRow_324_bind)
          else
            (by rw [show i = 325 by omega]; exact case10MRow_325_bind)
      else
        if h : i < 328 then
          if h : i < 327 then
            (by rw [show i = 326 by omega]; exact case10MRow_326_bind)
          else
            (by rw [show i = 327 by omega]; exact case10MRow_327_bind)
        else
          if h : i < 329 then
            (by rw [show i = 328 by omega]; exact case10MRow_328_bind)
          else
            (by rw [show i = 329 by omega]; exact case10MRow_329_bind)
else
  if h : i < 345 then
    if h : i < 337 then
      if h : i < 333 then
        if h : i < 331 then
          (by rw [show i = 330 by omega]; exact case10MRow_330_bind)
        else
          if h : i < 332 then
            (by rw [show i = 331 by omega]; exact case10MRow_331_bind)
          else
            (by rw [show i = 332 by omega]; exact case10MRow_332_bind)
      else
        if h : i < 335 then
          if h : i < 334 then
            (by rw [show i = 333 by omega]; exact case10MRow_333_bind)
          else
            (by rw [show i = 334 by omega]; exact case10MRow_334_bind)
        else
          if h : i < 336 then
            (by rw [show i = 335 by omega]; exact case10MRow_335_bind)
          else
            (by rw [show i = 336 by omega]; exact case10MRow_336_bind)
    else
      if h : i < 341 then
        if h : i < 339 then
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case10MRow_337_bind)
          else
            (by rw [show i = 338 by omega]; exact case10MRow_338_bind)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case10MRow_339_bind)
          else
            (by rw [show i = 340 by omega]; exact case10MRow_340_bind)
      else
        if h : i < 343 then
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case10MRow_341_bind)
          else
            (by rw [show i = 342 by omega]; exact case10MRow_342_bind)
        else
          if h : i < 344 then
            (by rw [show i = 343 by omega]; exact case10MRow_343_bind)
          else
            (by rw [show i = 344 by omega]; exact case10MRow_344_bind)
  else
    if h : i < 352 then
      if h : i < 348 then
        if h : i < 346 then
          (by rw [show i = 345 by omega]; exact case10MRow_345_bind)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case10MRow_346_bind)
          else
            (by rw [show i = 347 by omega]; exact case10MRow_347_bind)
      else
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case10MRow_348_bind)
          else
            (by rw [show i = 349 by omega]; exact case10MRow_349_bind)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case10MRow_350_bind)
          else
            (by rw [show i = 351 by omega]; exact case10MRow_351_bind)
    else
      if h : i < 356 then
        if h : i < 354 then
          if h : i < 353 then
            (by rw [show i = 352 by omega]; exact case10MRow_352_bind)
          else
            (by rw [show i = 353 by omega]; exact case10MRow_353_bind)
        else
          if h : i < 355 then
            (by rw [show i = 354 by omega]; exact case10MRow_354_bind)
          else
            (by rw [show i = 355 by omega]; exact case10MRow_355_bind)
      else
        if h : i < 358 then
          if h : i < 357 then
            (by rw [show i = 356 by omega]; exact case10MRow_356_bind)
          else
            (by rw [show i = 357 by omega]; exact case10MRow_357_bind)
        else
          if h : i < 359 then
            (by rw [show i = 358 by omega]; exact case10MRow_358_bind)
          else
            (by rw [show i = 359 by omega]; exact case10MRow_359_bind)

private theorem case10Row_ok_c5 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 360) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_5.getD (i - 300) []) case10NPacked) = true := by
  exact if h : i < 330 then
  if h : i < 315 then
    if h : i < 307 then
      if h : i < 303 then
        if h : i < 301 then
          (by rw [show i = 300 by omega]; exact case10Row_300_ok)
        else
          if h : i < 302 then
            (by rw [show i = 301 by omega]; exact case10Row_301_ok)
          else
            (by rw [show i = 302 by omega]; exact case10Row_302_ok)
      else
        if h : i < 305 then
          if h : i < 304 then
            (by rw [show i = 303 by omega]; exact case10Row_303_ok)
          else
            (by rw [show i = 304 by omega]; exact case10Row_304_ok)
        else
          if h : i < 306 then
            (by rw [show i = 305 by omega]; exact case10Row_305_ok)
          else
            (by rw [show i = 306 by omega]; exact case10Row_306_ok)
    else
      if h : i < 311 then
        if h : i < 309 then
          if h : i < 308 then
            (by rw [show i = 307 by omega]; exact case10Row_307_ok)
          else
            (by rw [show i = 308 by omega]; exact case10Row_308_ok)
        else
          if h : i < 310 then
            (by rw [show i = 309 by omega]; exact case10Row_309_ok)
          else
            (by rw [show i = 310 by omega]; exact case10Row_310_ok)
      else
        if h : i < 313 then
          if h : i < 312 then
            (by rw [show i = 311 by omega]; exact case10Row_311_ok)
          else
            (by rw [show i = 312 by omega]; exact case10Row_312_ok)
        else
          if h : i < 314 then
            (by rw [show i = 313 by omega]; exact case10Row_313_ok)
          else
            (by rw [show i = 314 by omega]; exact case10Row_314_ok)
  else
    if h : i < 322 then
      if h : i < 318 then
        if h : i < 316 then
          (by rw [show i = 315 by omega]; exact case10Row_315_ok)
        else
          if h : i < 317 then
            (by rw [show i = 316 by omega]; exact case10Row_316_ok)
          else
            (by rw [show i = 317 by omega]; exact case10Row_317_ok)
      else
        if h : i < 320 then
          if h : i < 319 then
            (by rw [show i = 318 by omega]; exact case10Row_318_ok)
          else
            (by rw [show i = 319 by omega]; exact case10Row_319_ok)
        else
          if h : i < 321 then
            (by rw [show i = 320 by omega]; exact case10Row_320_ok)
          else
            (by rw [show i = 321 by omega]; exact case10Row_321_ok)
    else
      if h : i < 326 then
        if h : i < 324 then
          if h : i < 323 then
            (by rw [show i = 322 by omega]; exact case10Row_322_ok)
          else
            (by rw [show i = 323 by omega]; exact case10Row_323_ok)
        else
          if h : i < 325 then
            (by rw [show i = 324 by omega]; exact case10Row_324_ok)
          else
            (by rw [show i = 325 by omega]; exact case10Row_325_ok)
      else
        if h : i < 328 then
          if h : i < 327 then
            (by rw [show i = 326 by omega]; exact case10Row_326_ok)
          else
            (by rw [show i = 327 by omega]; exact case10Row_327_ok)
        else
          if h : i < 329 then
            (by rw [show i = 328 by omega]; exact case10Row_328_ok)
          else
            (by rw [show i = 329 by omega]; exact case10Row_329_ok)
else
  if h : i < 345 then
    if h : i < 337 then
      if h : i < 333 then
        if h : i < 331 then
          (by rw [show i = 330 by omega]; exact case10Row_330_ok)
        else
          if h : i < 332 then
            (by rw [show i = 331 by omega]; exact case10Row_331_ok)
          else
            (by rw [show i = 332 by omega]; exact case10Row_332_ok)
      else
        if h : i < 335 then
          if h : i < 334 then
            (by rw [show i = 333 by omega]; exact case10Row_333_ok)
          else
            (by rw [show i = 334 by omega]; exact case10Row_334_ok)
        else
          if h : i < 336 then
            (by rw [show i = 335 by omega]; exact case10Row_335_ok)
          else
            (by rw [show i = 336 by omega]; exact case10Row_336_ok)
    else
      if h : i < 341 then
        if h : i < 339 then
          if h : i < 338 then
            (by rw [show i = 337 by omega]; exact case10Row_337_ok)
          else
            (by rw [show i = 338 by omega]; exact case10Row_338_ok)
        else
          if h : i < 340 then
            (by rw [show i = 339 by omega]; exact case10Row_339_ok)
          else
            (by rw [show i = 340 by omega]; exact case10Row_340_ok)
      else
        if h : i < 343 then
          if h : i < 342 then
            (by rw [show i = 341 by omega]; exact case10Row_341_ok)
          else
            (by rw [show i = 342 by omega]; exact case10Row_342_ok)
        else
          if h : i < 344 then
            (by rw [show i = 343 by omega]; exact case10Row_343_ok)
          else
            (by rw [show i = 344 by omega]; exact case10Row_344_ok)
  else
    if h : i < 352 then
      if h : i < 348 then
        if h : i < 346 then
          (by rw [show i = 345 by omega]; exact case10Row_345_ok)
        else
          if h : i < 347 then
            (by rw [show i = 346 by omega]; exact case10Row_346_ok)
          else
            (by rw [show i = 347 by omega]; exact case10Row_347_ok)
      else
        if h : i < 350 then
          if h : i < 349 then
            (by rw [show i = 348 by omega]; exact case10Row_348_ok)
          else
            (by rw [show i = 349 by omega]; exact case10Row_349_ok)
        else
          if h : i < 351 then
            (by rw [show i = 350 by omega]; exact case10Row_350_ok)
          else
            (by rw [show i = 351 by omega]; exact case10Row_351_ok)
    else
      if h : i < 356 then
        if h : i < 354 then
          if h : i < 353 then
            (by rw [show i = 352 by omega]; exact case10Row_352_ok)
          else
            (by rw [show i = 353 by omega]; exact case10Row_353_ok)
        else
          if h : i < 355 then
            (by rw [show i = 354 by omega]; exact case10Row_354_ok)
          else
            (by rw [show i = 355 by omega]; exact case10Row_355_ok)
      else
        if h : i < 358 then
          if h : i < 357 then
            (by rw [show i = 356 by omega]; exact case10Row_356_ok)
          else
            (by rw [show i = 357 by omega]; exact case10Row_357_ok)
        else
          if h : i < 359 then
            (by rw [show i = 358 by omega]; exact case10Row_358_ok)
          else
            (by rw [show i = 359 by omega]; exact case10Row_359_ok)

private theorem case10NBound_c6 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 420) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 390 then
  if h : i < 375 then
    if h : i < 367 then
      if h : i < 363 then
        if h : i < 361 then
          (by rw [show i = 360 by omega]; exact case10NBound_360_ok)
        else
          if h : i < 362 then
            (by rw [show i = 361 by omega]; exact case10NBound_361_ok)
          else
            (by rw [show i = 362 by omega]; exact case10NBound_362_ok)
      else
        if h : i < 365 then
          if h : i < 364 then
            (by rw [show i = 363 by omega]; exact case10NBound_363_ok)
          else
            (by rw [show i = 364 by omega]; exact case10NBound_364_ok)
        else
          if h : i < 366 then
            (by rw [show i = 365 by omega]; exact case10NBound_365_ok)
          else
            (by rw [show i = 366 by omega]; exact case10NBound_366_ok)
    else
      if h : i < 371 then
        if h : i < 369 then
          if h : i < 368 then
            (by rw [show i = 367 by omega]; exact case10NBound_367_ok)
          else
            (by rw [show i = 368 by omega]; exact case10NBound_368_ok)
        else
          if h : i < 370 then
            (by rw [show i = 369 by omega]; exact case10NBound_369_ok)
          else
            (by rw [show i = 370 by omega]; exact case10NBound_370_ok)
      else
        if h : i < 373 then
          if h : i < 372 then
            (by rw [show i = 371 by omega]; exact case10NBound_371_ok)
          else
            (by rw [show i = 372 by omega]; exact case10NBound_372_ok)
        else
          if h : i < 374 then
            (by rw [show i = 373 by omega]; exact case10NBound_373_ok)
          else
            (by rw [show i = 374 by omega]; exact case10NBound_374_ok)
  else
    if h : i < 382 then
      if h : i < 378 then
        if h : i < 376 then
          (by rw [show i = 375 by omega]; exact case10NBound_375_ok)
        else
          if h : i < 377 then
            (by rw [show i = 376 by omega]; exact case10NBound_376_ok)
          else
            (by rw [show i = 377 by omega]; exact case10NBound_377_ok)
      else
        if h : i < 380 then
          if h : i < 379 then
            (by rw [show i = 378 by omega]; exact case10NBound_378_ok)
          else
            (by rw [show i = 379 by omega]; exact case10NBound_379_ok)
        else
          if h : i < 381 then
            (by rw [show i = 380 by omega]; exact case10NBound_380_ok)
          else
            (by rw [show i = 381 by omega]; exact case10NBound_381_ok)
    else
      if h : i < 386 then
        if h : i < 384 then
          if h : i < 383 then
            (by rw [show i = 382 by omega]; exact case10NBound_382_ok)
          else
            (by rw [show i = 383 by omega]; exact case10NBound_383_ok)
        else
          if h : i < 385 then
            (by rw [show i = 384 by omega]; exact case10NBound_384_ok)
          else
            (by rw [show i = 385 by omega]; exact case10NBound_385_ok)
      else
        if h : i < 388 then
          if h : i < 387 then
            (by rw [show i = 386 by omega]; exact case10NBound_386_ok)
          else
            (by rw [show i = 387 by omega]; exact case10NBound_387_ok)
        else
          if h : i < 389 then
            (by rw [show i = 388 by omega]; exact case10NBound_388_ok)
          else
            (by rw [show i = 389 by omega]; exact case10NBound_389_ok)
else
  if h : i < 405 then
    if h : i < 397 then
      if h : i < 393 then
        if h : i < 391 then
          (by rw [show i = 390 by omega]; exact case10NBound_390_ok)
        else
          if h : i < 392 then
            (by rw [show i = 391 by omega]; exact case10NBound_391_ok)
          else
            (by rw [show i = 392 by omega]; exact case10NBound_392_ok)
      else
        if h : i < 395 then
          if h : i < 394 then
            (by rw [show i = 393 by omega]; exact case10NBound_393_ok)
          else
            (by rw [show i = 394 by omega]; exact case10NBound_394_ok)
        else
          if h : i < 396 then
            (by rw [show i = 395 by omega]; exact case10NBound_395_ok)
          else
            (by rw [show i = 396 by omega]; exact case10NBound_396_ok)
    else
      if h : i < 401 then
        if h : i < 399 then
          if h : i < 398 then
            (by rw [show i = 397 by omega]; exact case10NBound_397_ok)
          else
            (by rw [show i = 398 by omega]; exact case10NBound_398_ok)
        else
          if h : i < 400 then
            (by rw [show i = 399 by omega]; exact case10NBound_399_ok)
          else
            (by rw [show i = 400 by omega]; exact case10NBound_400_ok)
      else
        if h : i < 403 then
          if h : i < 402 then
            (by rw [show i = 401 by omega]; exact case10NBound_401_ok)
          else
            (by rw [show i = 402 by omega]; exact case10NBound_402_ok)
        else
          if h : i < 404 then
            (by rw [show i = 403 by omega]; exact case10NBound_403_ok)
          else
            (by rw [show i = 404 by omega]; exact case10NBound_404_ok)
  else
    if h : i < 412 then
      if h : i < 408 then
        if h : i < 406 then
          (by rw [show i = 405 by omega]; exact case10NBound_405_ok)
        else
          if h : i < 407 then
            (by rw [show i = 406 by omega]; exact case10NBound_406_ok)
          else
            (by rw [show i = 407 by omega]; exact case10NBound_407_ok)
      else
        if h : i < 410 then
          if h : i < 409 then
            (by rw [show i = 408 by omega]; exact case10NBound_408_ok)
          else
            (by rw [show i = 409 by omega]; exact case10NBound_409_ok)
        else
          if h : i < 411 then
            (by rw [show i = 410 by omega]; exact case10NBound_410_ok)
          else
            (by rw [show i = 411 by omega]; exact case10NBound_411_ok)
    else
      if h : i < 416 then
        if h : i < 414 then
          if h : i < 413 then
            (by rw [show i = 412 by omega]; exact case10NBound_412_ok)
          else
            (by rw [show i = 413 by omega]; exact case10NBound_413_ok)
        else
          if h : i < 415 then
            (by rw [show i = 414 by omega]; exact case10NBound_414_ok)
          else
            (by rw [show i = 415 by omega]; exact case10NBound_415_ok)
      else
        if h : i < 418 then
          if h : i < 417 then
            (by rw [show i = 416 by omega]; exact case10NBound_416_ok)
          else
            (by rw [show i = 417 by omega]; exact case10NBound_417_ok)
        else
          if h : i < 419 then
            (by rw [show i = 418 by omega]; exact case10NBound_418_ok)
          else
            (by rw [show i = 419 by omega]; exact case10NBound_419_ok)

private theorem case10MRow_bind_c6 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 420) :
    case10MRows_6.getD (i - 360) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 390 then
  if h : i < 375 then
    if h : i < 367 then
      if h : i < 363 then
        if h : i < 361 then
          (by rw [show i = 360 by omega]; exact case10MRow_360_bind)
        else
          if h : i < 362 then
            (by rw [show i = 361 by omega]; exact case10MRow_361_bind)
          else
            (by rw [show i = 362 by omega]; exact case10MRow_362_bind)
      else
        if h : i < 365 then
          if h : i < 364 then
            (by rw [show i = 363 by omega]; exact case10MRow_363_bind)
          else
            (by rw [show i = 364 by omega]; exact case10MRow_364_bind)
        else
          if h : i < 366 then
            (by rw [show i = 365 by omega]; exact case10MRow_365_bind)
          else
            (by rw [show i = 366 by omega]; exact case10MRow_366_bind)
    else
      if h : i < 371 then
        if h : i < 369 then
          if h : i < 368 then
            (by rw [show i = 367 by omega]; exact case10MRow_367_bind)
          else
            (by rw [show i = 368 by omega]; exact case10MRow_368_bind)
        else
          if h : i < 370 then
            (by rw [show i = 369 by omega]; exact case10MRow_369_bind)
          else
            (by rw [show i = 370 by omega]; exact case10MRow_370_bind)
      else
        if h : i < 373 then
          if h : i < 372 then
            (by rw [show i = 371 by omega]; exact case10MRow_371_bind)
          else
            (by rw [show i = 372 by omega]; exact case10MRow_372_bind)
        else
          if h : i < 374 then
            (by rw [show i = 373 by omega]; exact case10MRow_373_bind)
          else
            (by rw [show i = 374 by omega]; exact case10MRow_374_bind)
  else
    if h : i < 382 then
      if h : i < 378 then
        if h : i < 376 then
          (by rw [show i = 375 by omega]; exact case10MRow_375_bind)
        else
          if h : i < 377 then
            (by rw [show i = 376 by omega]; exact case10MRow_376_bind)
          else
            (by rw [show i = 377 by omega]; exact case10MRow_377_bind)
      else
        if h : i < 380 then
          if h : i < 379 then
            (by rw [show i = 378 by omega]; exact case10MRow_378_bind)
          else
            (by rw [show i = 379 by omega]; exact case10MRow_379_bind)
        else
          if h : i < 381 then
            (by rw [show i = 380 by omega]; exact case10MRow_380_bind)
          else
            (by rw [show i = 381 by omega]; exact case10MRow_381_bind)
    else
      if h : i < 386 then
        if h : i < 384 then
          if h : i < 383 then
            (by rw [show i = 382 by omega]; exact case10MRow_382_bind)
          else
            (by rw [show i = 383 by omega]; exact case10MRow_383_bind)
        else
          if h : i < 385 then
            (by rw [show i = 384 by omega]; exact case10MRow_384_bind)
          else
            (by rw [show i = 385 by omega]; exact case10MRow_385_bind)
      else
        if h : i < 388 then
          if h : i < 387 then
            (by rw [show i = 386 by omega]; exact case10MRow_386_bind)
          else
            (by rw [show i = 387 by omega]; exact case10MRow_387_bind)
        else
          if h : i < 389 then
            (by rw [show i = 388 by omega]; exact case10MRow_388_bind)
          else
            (by rw [show i = 389 by omega]; exact case10MRow_389_bind)
else
  if h : i < 405 then
    if h : i < 397 then
      if h : i < 393 then
        if h : i < 391 then
          (by rw [show i = 390 by omega]; exact case10MRow_390_bind)
        else
          if h : i < 392 then
            (by rw [show i = 391 by omega]; exact case10MRow_391_bind)
          else
            (by rw [show i = 392 by omega]; exact case10MRow_392_bind)
      else
        if h : i < 395 then
          if h : i < 394 then
            (by rw [show i = 393 by omega]; exact case10MRow_393_bind)
          else
            (by rw [show i = 394 by omega]; exact case10MRow_394_bind)
        else
          if h : i < 396 then
            (by rw [show i = 395 by omega]; exact case10MRow_395_bind)
          else
            (by rw [show i = 396 by omega]; exact case10MRow_396_bind)
    else
      if h : i < 401 then
        if h : i < 399 then
          if h : i < 398 then
            (by rw [show i = 397 by omega]; exact case10MRow_397_bind)
          else
            (by rw [show i = 398 by omega]; exact case10MRow_398_bind)
        else
          if h : i < 400 then
            (by rw [show i = 399 by omega]; exact case10MRow_399_bind)
          else
            (by rw [show i = 400 by omega]; exact case10MRow_400_bind)
      else
        if h : i < 403 then
          if h : i < 402 then
            (by rw [show i = 401 by omega]; exact case10MRow_401_bind)
          else
            (by rw [show i = 402 by omega]; exact case10MRow_402_bind)
        else
          if h : i < 404 then
            (by rw [show i = 403 by omega]; exact case10MRow_403_bind)
          else
            (by rw [show i = 404 by omega]; exact case10MRow_404_bind)
  else
    if h : i < 412 then
      if h : i < 408 then
        if h : i < 406 then
          (by rw [show i = 405 by omega]; exact case10MRow_405_bind)
        else
          if h : i < 407 then
            (by rw [show i = 406 by omega]; exact case10MRow_406_bind)
          else
            (by rw [show i = 407 by omega]; exact case10MRow_407_bind)
      else
        if h : i < 410 then
          if h : i < 409 then
            (by rw [show i = 408 by omega]; exact case10MRow_408_bind)
          else
            (by rw [show i = 409 by omega]; exact case10MRow_409_bind)
        else
          if h : i < 411 then
            (by rw [show i = 410 by omega]; exact case10MRow_410_bind)
          else
            (by rw [show i = 411 by omega]; exact case10MRow_411_bind)
    else
      if h : i < 416 then
        if h : i < 414 then
          if h : i < 413 then
            (by rw [show i = 412 by omega]; exact case10MRow_412_bind)
          else
            (by rw [show i = 413 by omega]; exact case10MRow_413_bind)
        else
          if h : i < 415 then
            (by rw [show i = 414 by omega]; exact case10MRow_414_bind)
          else
            (by rw [show i = 415 by omega]; exact case10MRow_415_bind)
      else
        if h : i < 418 then
          if h : i < 417 then
            (by rw [show i = 416 by omega]; exact case10MRow_416_bind)
          else
            (by rw [show i = 417 by omega]; exact case10MRow_417_bind)
        else
          if h : i < 419 then
            (by rw [show i = 418 by omega]; exact case10MRow_418_bind)
          else
            (by rw [show i = 419 by omega]; exact case10MRow_419_bind)

private theorem case10Row_ok_c6 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 420) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_6.getD (i - 360) []) case10NPacked) = true := by
  exact if h : i < 390 then
  if h : i < 375 then
    if h : i < 367 then
      if h : i < 363 then
        if h : i < 361 then
          (by rw [show i = 360 by omega]; exact case10Row_360_ok)
        else
          if h : i < 362 then
            (by rw [show i = 361 by omega]; exact case10Row_361_ok)
          else
            (by rw [show i = 362 by omega]; exact case10Row_362_ok)
      else
        if h : i < 365 then
          if h : i < 364 then
            (by rw [show i = 363 by omega]; exact case10Row_363_ok)
          else
            (by rw [show i = 364 by omega]; exact case10Row_364_ok)
        else
          if h : i < 366 then
            (by rw [show i = 365 by omega]; exact case10Row_365_ok)
          else
            (by rw [show i = 366 by omega]; exact case10Row_366_ok)
    else
      if h : i < 371 then
        if h : i < 369 then
          if h : i < 368 then
            (by rw [show i = 367 by omega]; exact case10Row_367_ok)
          else
            (by rw [show i = 368 by omega]; exact case10Row_368_ok)
        else
          if h : i < 370 then
            (by rw [show i = 369 by omega]; exact case10Row_369_ok)
          else
            (by rw [show i = 370 by omega]; exact case10Row_370_ok)
      else
        if h : i < 373 then
          if h : i < 372 then
            (by rw [show i = 371 by omega]; exact case10Row_371_ok)
          else
            (by rw [show i = 372 by omega]; exact case10Row_372_ok)
        else
          if h : i < 374 then
            (by rw [show i = 373 by omega]; exact case10Row_373_ok)
          else
            (by rw [show i = 374 by omega]; exact case10Row_374_ok)
  else
    if h : i < 382 then
      if h : i < 378 then
        if h : i < 376 then
          (by rw [show i = 375 by omega]; exact case10Row_375_ok)
        else
          if h : i < 377 then
            (by rw [show i = 376 by omega]; exact case10Row_376_ok)
          else
            (by rw [show i = 377 by omega]; exact case10Row_377_ok)
      else
        if h : i < 380 then
          if h : i < 379 then
            (by rw [show i = 378 by omega]; exact case10Row_378_ok)
          else
            (by rw [show i = 379 by omega]; exact case10Row_379_ok)
        else
          if h : i < 381 then
            (by rw [show i = 380 by omega]; exact case10Row_380_ok)
          else
            (by rw [show i = 381 by omega]; exact case10Row_381_ok)
    else
      if h : i < 386 then
        if h : i < 384 then
          if h : i < 383 then
            (by rw [show i = 382 by omega]; exact case10Row_382_ok)
          else
            (by rw [show i = 383 by omega]; exact case10Row_383_ok)
        else
          if h : i < 385 then
            (by rw [show i = 384 by omega]; exact case10Row_384_ok)
          else
            (by rw [show i = 385 by omega]; exact case10Row_385_ok)
      else
        if h : i < 388 then
          if h : i < 387 then
            (by rw [show i = 386 by omega]; exact case10Row_386_ok)
          else
            (by rw [show i = 387 by omega]; exact case10Row_387_ok)
        else
          if h : i < 389 then
            (by rw [show i = 388 by omega]; exact case10Row_388_ok)
          else
            (by rw [show i = 389 by omega]; exact case10Row_389_ok)
else
  if h : i < 405 then
    if h : i < 397 then
      if h : i < 393 then
        if h : i < 391 then
          (by rw [show i = 390 by omega]; exact case10Row_390_ok)
        else
          if h : i < 392 then
            (by rw [show i = 391 by omega]; exact case10Row_391_ok)
          else
            (by rw [show i = 392 by omega]; exact case10Row_392_ok)
      else
        if h : i < 395 then
          if h : i < 394 then
            (by rw [show i = 393 by omega]; exact case10Row_393_ok)
          else
            (by rw [show i = 394 by omega]; exact case10Row_394_ok)
        else
          if h : i < 396 then
            (by rw [show i = 395 by omega]; exact case10Row_395_ok)
          else
            (by rw [show i = 396 by omega]; exact case10Row_396_ok)
    else
      if h : i < 401 then
        if h : i < 399 then
          if h : i < 398 then
            (by rw [show i = 397 by omega]; exact case10Row_397_ok)
          else
            (by rw [show i = 398 by omega]; exact case10Row_398_ok)
        else
          if h : i < 400 then
            (by rw [show i = 399 by omega]; exact case10Row_399_ok)
          else
            (by rw [show i = 400 by omega]; exact case10Row_400_ok)
      else
        if h : i < 403 then
          if h : i < 402 then
            (by rw [show i = 401 by omega]; exact case10Row_401_ok)
          else
            (by rw [show i = 402 by omega]; exact case10Row_402_ok)
        else
          if h : i < 404 then
            (by rw [show i = 403 by omega]; exact case10Row_403_ok)
          else
            (by rw [show i = 404 by omega]; exact case10Row_404_ok)
  else
    if h : i < 412 then
      if h : i < 408 then
        if h : i < 406 then
          (by rw [show i = 405 by omega]; exact case10Row_405_ok)
        else
          if h : i < 407 then
            (by rw [show i = 406 by omega]; exact case10Row_406_ok)
          else
            (by rw [show i = 407 by omega]; exact case10Row_407_ok)
      else
        if h : i < 410 then
          if h : i < 409 then
            (by rw [show i = 408 by omega]; exact case10Row_408_ok)
          else
            (by rw [show i = 409 by omega]; exact case10Row_409_ok)
        else
          if h : i < 411 then
            (by rw [show i = 410 by omega]; exact case10Row_410_ok)
          else
            (by rw [show i = 411 by omega]; exact case10Row_411_ok)
    else
      if h : i < 416 then
        if h : i < 414 then
          if h : i < 413 then
            (by rw [show i = 412 by omega]; exact case10Row_412_ok)
          else
            (by rw [show i = 413 by omega]; exact case10Row_413_ok)
        else
          if h : i < 415 then
            (by rw [show i = 414 by omega]; exact case10Row_414_ok)
          else
            (by rw [show i = 415 by omega]; exact case10Row_415_ok)
      else
        if h : i < 418 then
          if h : i < 417 then
            (by rw [show i = 416 by omega]; exact case10Row_416_ok)
          else
            (by rw [show i = 417 by omega]; exact case10Row_417_ok)
        else
          if h : i < 419 then
            (by rw [show i = 418 by omega]; exact case10Row_418_ok)
          else
            (by rw [show i = 419 by omega]; exact case10Row_419_ok)

private theorem case10NBound_c7 (i : ℕ) (h1 : 420 ≤ i) (h2 : i < 480) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 450 then
  if h : i < 435 then
    if h : i < 427 then
      if h : i < 423 then
        if h : i < 421 then
          (by rw [show i = 420 by omega]; exact case10NBound_420_ok)
        else
          if h : i < 422 then
            (by rw [show i = 421 by omega]; exact case10NBound_421_ok)
          else
            (by rw [show i = 422 by omega]; exact case10NBound_422_ok)
      else
        if h : i < 425 then
          if h : i < 424 then
            (by rw [show i = 423 by omega]; exact case10NBound_423_ok)
          else
            (by rw [show i = 424 by omega]; exact case10NBound_424_ok)
        else
          if h : i < 426 then
            (by rw [show i = 425 by omega]; exact case10NBound_425_ok)
          else
            (by rw [show i = 426 by omega]; exact case10NBound_426_ok)
    else
      if h : i < 431 then
        if h : i < 429 then
          if h : i < 428 then
            (by rw [show i = 427 by omega]; exact case10NBound_427_ok)
          else
            (by rw [show i = 428 by omega]; exact case10NBound_428_ok)
        else
          if h : i < 430 then
            (by rw [show i = 429 by omega]; exact case10NBound_429_ok)
          else
            (by rw [show i = 430 by omega]; exact case10NBound_430_ok)
      else
        if h : i < 433 then
          if h : i < 432 then
            (by rw [show i = 431 by omega]; exact case10NBound_431_ok)
          else
            (by rw [show i = 432 by omega]; exact case10NBound_432_ok)
        else
          if h : i < 434 then
            (by rw [show i = 433 by omega]; exact case10NBound_433_ok)
          else
            (by rw [show i = 434 by omega]; exact case10NBound_434_ok)
  else
    if h : i < 442 then
      if h : i < 438 then
        if h : i < 436 then
          (by rw [show i = 435 by omega]; exact case10NBound_435_ok)
        else
          if h : i < 437 then
            (by rw [show i = 436 by omega]; exact case10NBound_436_ok)
          else
            (by rw [show i = 437 by omega]; exact case10NBound_437_ok)
      else
        if h : i < 440 then
          if h : i < 439 then
            (by rw [show i = 438 by omega]; exact case10NBound_438_ok)
          else
            (by rw [show i = 439 by omega]; exact case10NBound_439_ok)
        else
          if h : i < 441 then
            (by rw [show i = 440 by omega]; exact case10NBound_440_ok)
          else
            (by rw [show i = 441 by omega]; exact case10NBound_441_ok)
    else
      if h : i < 446 then
        if h : i < 444 then
          if h : i < 443 then
            (by rw [show i = 442 by omega]; exact case10NBound_442_ok)
          else
            (by rw [show i = 443 by omega]; exact case10NBound_443_ok)
        else
          if h : i < 445 then
            (by rw [show i = 444 by omega]; exact case10NBound_444_ok)
          else
            (by rw [show i = 445 by omega]; exact case10NBound_445_ok)
      else
        if h : i < 448 then
          if h : i < 447 then
            (by rw [show i = 446 by omega]; exact case10NBound_446_ok)
          else
            (by rw [show i = 447 by omega]; exact case10NBound_447_ok)
        else
          if h : i < 449 then
            (by rw [show i = 448 by omega]; exact case10NBound_448_ok)
          else
            (by rw [show i = 449 by omega]; exact case10NBound_449_ok)
else
  if h : i < 465 then
    if h : i < 457 then
      if h : i < 453 then
        if h : i < 451 then
          (by rw [show i = 450 by omega]; exact case10NBound_450_ok)
        else
          if h : i < 452 then
            (by rw [show i = 451 by omega]; exact case10NBound_451_ok)
          else
            (by rw [show i = 452 by omega]; exact case10NBound_452_ok)
      else
        if h : i < 455 then
          if h : i < 454 then
            (by rw [show i = 453 by omega]; exact case10NBound_453_ok)
          else
            (by rw [show i = 454 by omega]; exact case10NBound_454_ok)
        else
          if h : i < 456 then
            (by rw [show i = 455 by omega]; exact case10NBound_455_ok)
          else
            (by rw [show i = 456 by omega]; exact case10NBound_456_ok)
    else
      if h : i < 461 then
        if h : i < 459 then
          if h : i < 458 then
            (by rw [show i = 457 by omega]; exact case10NBound_457_ok)
          else
            (by rw [show i = 458 by omega]; exact case10NBound_458_ok)
        else
          if h : i < 460 then
            (by rw [show i = 459 by omega]; exact case10NBound_459_ok)
          else
            (by rw [show i = 460 by omega]; exact case10NBound_460_ok)
      else
        if h : i < 463 then
          if h : i < 462 then
            (by rw [show i = 461 by omega]; exact case10NBound_461_ok)
          else
            (by rw [show i = 462 by omega]; exact case10NBound_462_ok)
        else
          if h : i < 464 then
            (by rw [show i = 463 by omega]; exact case10NBound_463_ok)
          else
            (by rw [show i = 464 by omega]; exact case10NBound_464_ok)
  else
    if h : i < 472 then
      if h : i < 468 then
        if h : i < 466 then
          (by rw [show i = 465 by omega]; exact case10NBound_465_ok)
        else
          if h : i < 467 then
            (by rw [show i = 466 by omega]; exact case10NBound_466_ok)
          else
            (by rw [show i = 467 by omega]; exact case10NBound_467_ok)
      else
        if h : i < 470 then
          if h : i < 469 then
            (by rw [show i = 468 by omega]; exact case10NBound_468_ok)
          else
            (by rw [show i = 469 by omega]; exact case10NBound_469_ok)
        else
          if h : i < 471 then
            (by rw [show i = 470 by omega]; exact case10NBound_470_ok)
          else
            (by rw [show i = 471 by omega]; exact case10NBound_471_ok)
    else
      if h : i < 476 then
        if h : i < 474 then
          if h : i < 473 then
            (by rw [show i = 472 by omega]; exact case10NBound_472_ok)
          else
            (by rw [show i = 473 by omega]; exact case10NBound_473_ok)
        else
          if h : i < 475 then
            (by rw [show i = 474 by omega]; exact case10NBound_474_ok)
          else
            (by rw [show i = 475 by omega]; exact case10NBound_475_ok)
      else
        if h : i < 478 then
          if h : i < 477 then
            (by rw [show i = 476 by omega]; exact case10NBound_476_ok)
          else
            (by rw [show i = 477 by omega]; exact case10NBound_477_ok)
        else
          if h : i < 479 then
            (by rw [show i = 478 by omega]; exact case10NBound_478_ok)
          else
            (by rw [show i = 479 by omega]; exact case10NBound_479_ok)

private theorem case10MRow_bind_c7 (i : ℕ) (h1 : 420 ≤ i) (h2 : i < 480) :
    case10MRows_7.getD (i - 420) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 450 then
  if h : i < 435 then
    if h : i < 427 then
      if h : i < 423 then
        if h : i < 421 then
          (by rw [show i = 420 by omega]; exact case10MRow_420_bind)
        else
          if h : i < 422 then
            (by rw [show i = 421 by omega]; exact case10MRow_421_bind)
          else
            (by rw [show i = 422 by omega]; exact case10MRow_422_bind)
      else
        if h : i < 425 then
          if h : i < 424 then
            (by rw [show i = 423 by omega]; exact case10MRow_423_bind)
          else
            (by rw [show i = 424 by omega]; exact case10MRow_424_bind)
        else
          if h : i < 426 then
            (by rw [show i = 425 by omega]; exact case10MRow_425_bind)
          else
            (by rw [show i = 426 by omega]; exact case10MRow_426_bind)
    else
      if h : i < 431 then
        if h : i < 429 then
          if h : i < 428 then
            (by rw [show i = 427 by omega]; exact case10MRow_427_bind)
          else
            (by rw [show i = 428 by omega]; exact case10MRow_428_bind)
        else
          if h : i < 430 then
            (by rw [show i = 429 by omega]; exact case10MRow_429_bind)
          else
            (by rw [show i = 430 by omega]; exact case10MRow_430_bind)
      else
        if h : i < 433 then
          if h : i < 432 then
            (by rw [show i = 431 by omega]; exact case10MRow_431_bind)
          else
            (by rw [show i = 432 by omega]; exact case10MRow_432_bind)
        else
          if h : i < 434 then
            (by rw [show i = 433 by omega]; exact case10MRow_433_bind)
          else
            (by rw [show i = 434 by omega]; exact case10MRow_434_bind)
  else
    if h : i < 442 then
      if h : i < 438 then
        if h : i < 436 then
          (by rw [show i = 435 by omega]; exact case10MRow_435_bind)
        else
          if h : i < 437 then
            (by rw [show i = 436 by omega]; exact case10MRow_436_bind)
          else
            (by rw [show i = 437 by omega]; exact case10MRow_437_bind)
      else
        if h : i < 440 then
          if h : i < 439 then
            (by rw [show i = 438 by omega]; exact case10MRow_438_bind)
          else
            (by rw [show i = 439 by omega]; exact case10MRow_439_bind)
        else
          if h : i < 441 then
            (by rw [show i = 440 by omega]; exact case10MRow_440_bind)
          else
            (by rw [show i = 441 by omega]; exact case10MRow_441_bind)
    else
      if h : i < 446 then
        if h : i < 444 then
          if h : i < 443 then
            (by rw [show i = 442 by omega]; exact case10MRow_442_bind)
          else
            (by rw [show i = 443 by omega]; exact case10MRow_443_bind)
        else
          if h : i < 445 then
            (by rw [show i = 444 by omega]; exact case10MRow_444_bind)
          else
            (by rw [show i = 445 by omega]; exact case10MRow_445_bind)
      else
        if h : i < 448 then
          if h : i < 447 then
            (by rw [show i = 446 by omega]; exact case10MRow_446_bind)
          else
            (by rw [show i = 447 by omega]; exact case10MRow_447_bind)
        else
          if h : i < 449 then
            (by rw [show i = 448 by omega]; exact case10MRow_448_bind)
          else
            (by rw [show i = 449 by omega]; exact case10MRow_449_bind)
else
  if h : i < 465 then
    if h : i < 457 then
      if h : i < 453 then
        if h : i < 451 then
          (by rw [show i = 450 by omega]; exact case10MRow_450_bind)
        else
          if h : i < 452 then
            (by rw [show i = 451 by omega]; exact case10MRow_451_bind)
          else
            (by rw [show i = 452 by omega]; exact case10MRow_452_bind)
      else
        if h : i < 455 then
          if h : i < 454 then
            (by rw [show i = 453 by omega]; exact case10MRow_453_bind)
          else
            (by rw [show i = 454 by omega]; exact case10MRow_454_bind)
        else
          if h : i < 456 then
            (by rw [show i = 455 by omega]; exact case10MRow_455_bind)
          else
            (by rw [show i = 456 by omega]; exact case10MRow_456_bind)
    else
      if h : i < 461 then
        if h : i < 459 then
          if h : i < 458 then
            (by rw [show i = 457 by omega]; exact case10MRow_457_bind)
          else
            (by rw [show i = 458 by omega]; exact case10MRow_458_bind)
        else
          if h : i < 460 then
            (by rw [show i = 459 by omega]; exact case10MRow_459_bind)
          else
            (by rw [show i = 460 by omega]; exact case10MRow_460_bind)
      else
        if h : i < 463 then
          if h : i < 462 then
            (by rw [show i = 461 by omega]; exact case10MRow_461_bind)
          else
            (by rw [show i = 462 by omega]; exact case10MRow_462_bind)
        else
          if h : i < 464 then
            (by rw [show i = 463 by omega]; exact case10MRow_463_bind)
          else
            (by rw [show i = 464 by omega]; exact case10MRow_464_bind)
  else
    if h : i < 472 then
      if h : i < 468 then
        if h : i < 466 then
          (by rw [show i = 465 by omega]; exact case10MRow_465_bind)
        else
          if h : i < 467 then
            (by rw [show i = 466 by omega]; exact case10MRow_466_bind)
          else
            (by rw [show i = 467 by omega]; exact case10MRow_467_bind)
      else
        if h : i < 470 then
          if h : i < 469 then
            (by rw [show i = 468 by omega]; exact case10MRow_468_bind)
          else
            (by rw [show i = 469 by omega]; exact case10MRow_469_bind)
        else
          if h : i < 471 then
            (by rw [show i = 470 by omega]; exact case10MRow_470_bind)
          else
            (by rw [show i = 471 by omega]; exact case10MRow_471_bind)
    else
      if h : i < 476 then
        if h : i < 474 then
          if h : i < 473 then
            (by rw [show i = 472 by omega]; exact case10MRow_472_bind)
          else
            (by rw [show i = 473 by omega]; exact case10MRow_473_bind)
        else
          if h : i < 475 then
            (by rw [show i = 474 by omega]; exact case10MRow_474_bind)
          else
            (by rw [show i = 475 by omega]; exact case10MRow_475_bind)
      else
        if h : i < 478 then
          if h : i < 477 then
            (by rw [show i = 476 by omega]; exact case10MRow_476_bind)
          else
            (by rw [show i = 477 by omega]; exact case10MRow_477_bind)
        else
          if h : i < 479 then
            (by rw [show i = 478 by omega]; exact case10MRow_478_bind)
          else
            (by rw [show i = 479 by omega]; exact case10MRow_479_bind)

private theorem case10Row_ok_c7 (i : ℕ) (h1 : 420 ≤ i) (h2 : i < 480) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_7.getD (i - 420) []) case10NPacked) = true := by
  exact if h : i < 450 then
  if h : i < 435 then
    if h : i < 427 then
      if h : i < 423 then
        if h : i < 421 then
          (by rw [show i = 420 by omega]; exact case10Row_420_ok)
        else
          if h : i < 422 then
            (by rw [show i = 421 by omega]; exact case10Row_421_ok)
          else
            (by rw [show i = 422 by omega]; exact case10Row_422_ok)
      else
        if h : i < 425 then
          if h : i < 424 then
            (by rw [show i = 423 by omega]; exact case10Row_423_ok)
          else
            (by rw [show i = 424 by omega]; exact case10Row_424_ok)
        else
          if h : i < 426 then
            (by rw [show i = 425 by omega]; exact case10Row_425_ok)
          else
            (by rw [show i = 426 by omega]; exact case10Row_426_ok)
    else
      if h : i < 431 then
        if h : i < 429 then
          if h : i < 428 then
            (by rw [show i = 427 by omega]; exact case10Row_427_ok)
          else
            (by rw [show i = 428 by omega]; exact case10Row_428_ok)
        else
          if h : i < 430 then
            (by rw [show i = 429 by omega]; exact case10Row_429_ok)
          else
            (by rw [show i = 430 by omega]; exact case10Row_430_ok)
      else
        if h : i < 433 then
          if h : i < 432 then
            (by rw [show i = 431 by omega]; exact case10Row_431_ok)
          else
            (by rw [show i = 432 by omega]; exact case10Row_432_ok)
        else
          if h : i < 434 then
            (by rw [show i = 433 by omega]; exact case10Row_433_ok)
          else
            (by rw [show i = 434 by omega]; exact case10Row_434_ok)
  else
    if h : i < 442 then
      if h : i < 438 then
        if h : i < 436 then
          (by rw [show i = 435 by omega]; exact case10Row_435_ok)
        else
          if h : i < 437 then
            (by rw [show i = 436 by omega]; exact case10Row_436_ok)
          else
            (by rw [show i = 437 by omega]; exact case10Row_437_ok)
      else
        if h : i < 440 then
          if h : i < 439 then
            (by rw [show i = 438 by omega]; exact case10Row_438_ok)
          else
            (by rw [show i = 439 by omega]; exact case10Row_439_ok)
        else
          if h : i < 441 then
            (by rw [show i = 440 by omega]; exact case10Row_440_ok)
          else
            (by rw [show i = 441 by omega]; exact case10Row_441_ok)
    else
      if h : i < 446 then
        if h : i < 444 then
          if h : i < 443 then
            (by rw [show i = 442 by omega]; exact case10Row_442_ok)
          else
            (by rw [show i = 443 by omega]; exact case10Row_443_ok)
        else
          if h : i < 445 then
            (by rw [show i = 444 by omega]; exact case10Row_444_ok)
          else
            (by rw [show i = 445 by omega]; exact case10Row_445_ok)
      else
        if h : i < 448 then
          if h : i < 447 then
            (by rw [show i = 446 by omega]; exact case10Row_446_ok)
          else
            (by rw [show i = 447 by omega]; exact case10Row_447_ok)
        else
          if h : i < 449 then
            (by rw [show i = 448 by omega]; exact case10Row_448_ok)
          else
            (by rw [show i = 449 by omega]; exact case10Row_449_ok)
else
  if h : i < 465 then
    if h : i < 457 then
      if h : i < 453 then
        if h : i < 451 then
          (by rw [show i = 450 by omega]; exact case10Row_450_ok)
        else
          if h : i < 452 then
            (by rw [show i = 451 by omega]; exact case10Row_451_ok)
          else
            (by rw [show i = 452 by omega]; exact case10Row_452_ok)
      else
        if h : i < 455 then
          if h : i < 454 then
            (by rw [show i = 453 by omega]; exact case10Row_453_ok)
          else
            (by rw [show i = 454 by omega]; exact case10Row_454_ok)
        else
          if h : i < 456 then
            (by rw [show i = 455 by omega]; exact case10Row_455_ok)
          else
            (by rw [show i = 456 by omega]; exact case10Row_456_ok)
    else
      if h : i < 461 then
        if h : i < 459 then
          if h : i < 458 then
            (by rw [show i = 457 by omega]; exact case10Row_457_ok)
          else
            (by rw [show i = 458 by omega]; exact case10Row_458_ok)
        else
          if h : i < 460 then
            (by rw [show i = 459 by omega]; exact case10Row_459_ok)
          else
            (by rw [show i = 460 by omega]; exact case10Row_460_ok)
      else
        if h : i < 463 then
          if h : i < 462 then
            (by rw [show i = 461 by omega]; exact case10Row_461_ok)
          else
            (by rw [show i = 462 by omega]; exact case10Row_462_ok)
        else
          if h : i < 464 then
            (by rw [show i = 463 by omega]; exact case10Row_463_ok)
          else
            (by rw [show i = 464 by omega]; exact case10Row_464_ok)
  else
    if h : i < 472 then
      if h : i < 468 then
        if h : i < 466 then
          (by rw [show i = 465 by omega]; exact case10Row_465_ok)
        else
          if h : i < 467 then
            (by rw [show i = 466 by omega]; exact case10Row_466_ok)
          else
            (by rw [show i = 467 by omega]; exact case10Row_467_ok)
      else
        if h : i < 470 then
          if h : i < 469 then
            (by rw [show i = 468 by omega]; exact case10Row_468_ok)
          else
            (by rw [show i = 469 by omega]; exact case10Row_469_ok)
        else
          if h : i < 471 then
            (by rw [show i = 470 by omega]; exact case10Row_470_ok)
          else
            (by rw [show i = 471 by omega]; exact case10Row_471_ok)
    else
      if h : i < 476 then
        if h : i < 474 then
          if h : i < 473 then
            (by rw [show i = 472 by omega]; exact case10Row_472_ok)
          else
            (by rw [show i = 473 by omega]; exact case10Row_473_ok)
        else
          if h : i < 475 then
            (by rw [show i = 474 by omega]; exact case10Row_474_ok)
          else
            (by rw [show i = 475 by omega]; exact case10Row_475_ok)
      else
        if h : i < 478 then
          if h : i < 477 then
            (by rw [show i = 476 by omega]; exact case10Row_476_ok)
          else
            (by rw [show i = 477 by omega]; exact case10Row_477_ok)
        else
          if h : i < 479 then
            (by rw [show i = 478 by omega]; exact case10Row_478_ok)
          else
            (by rw [show i = 479 by omega]; exact case10Row_479_ok)

private theorem case10NBound_c8 (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 540) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 510 then
  if h : i < 495 then
    if h : i < 487 then
      if h : i < 483 then
        if h : i < 481 then
          (by rw [show i = 480 by omega]; exact case10NBound_480_ok)
        else
          if h : i < 482 then
            (by rw [show i = 481 by omega]; exact case10NBound_481_ok)
          else
            (by rw [show i = 482 by omega]; exact case10NBound_482_ok)
      else
        if h : i < 485 then
          if h : i < 484 then
            (by rw [show i = 483 by omega]; exact case10NBound_483_ok)
          else
            (by rw [show i = 484 by omega]; exact case10NBound_484_ok)
        else
          if h : i < 486 then
            (by rw [show i = 485 by omega]; exact case10NBound_485_ok)
          else
            (by rw [show i = 486 by omega]; exact case10NBound_486_ok)
    else
      if h : i < 491 then
        if h : i < 489 then
          if h : i < 488 then
            (by rw [show i = 487 by omega]; exact case10NBound_487_ok)
          else
            (by rw [show i = 488 by omega]; exact case10NBound_488_ok)
        else
          if h : i < 490 then
            (by rw [show i = 489 by omega]; exact case10NBound_489_ok)
          else
            (by rw [show i = 490 by omega]; exact case10NBound_490_ok)
      else
        if h : i < 493 then
          if h : i < 492 then
            (by rw [show i = 491 by omega]; exact case10NBound_491_ok)
          else
            (by rw [show i = 492 by omega]; exact case10NBound_492_ok)
        else
          if h : i < 494 then
            (by rw [show i = 493 by omega]; exact case10NBound_493_ok)
          else
            (by rw [show i = 494 by omega]; exact case10NBound_494_ok)
  else
    if h : i < 502 then
      if h : i < 498 then
        if h : i < 496 then
          (by rw [show i = 495 by omega]; exact case10NBound_495_ok)
        else
          if h : i < 497 then
            (by rw [show i = 496 by omega]; exact case10NBound_496_ok)
          else
            (by rw [show i = 497 by omega]; exact case10NBound_497_ok)
      else
        if h : i < 500 then
          if h : i < 499 then
            (by rw [show i = 498 by omega]; exact case10NBound_498_ok)
          else
            (by rw [show i = 499 by omega]; exact case10NBound_499_ok)
        else
          if h : i < 501 then
            (by rw [show i = 500 by omega]; exact case10NBound_500_ok)
          else
            (by rw [show i = 501 by omega]; exact case10NBound_501_ok)
    else
      if h : i < 506 then
        if h : i < 504 then
          if h : i < 503 then
            (by rw [show i = 502 by omega]; exact case10NBound_502_ok)
          else
            (by rw [show i = 503 by omega]; exact case10NBound_503_ok)
        else
          if h : i < 505 then
            (by rw [show i = 504 by omega]; exact case10NBound_504_ok)
          else
            (by rw [show i = 505 by omega]; exact case10NBound_505_ok)
      else
        if h : i < 508 then
          if h : i < 507 then
            (by rw [show i = 506 by omega]; exact case10NBound_506_ok)
          else
            (by rw [show i = 507 by omega]; exact case10NBound_507_ok)
        else
          if h : i < 509 then
            (by rw [show i = 508 by omega]; exact case10NBound_508_ok)
          else
            (by rw [show i = 509 by omega]; exact case10NBound_509_ok)
else
  if h : i < 525 then
    if h : i < 517 then
      if h : i < 513 then
        if h : i < 511 then
          (by rw [show i = 510 by omega]; exact case10NBound_510_ok)
        else
          if h : i < 512 then
            (by rw [show i = 511 by omega]; exact case10NBound_511_ok)
          else
            (by rw [show i = 512 by omega]; exact case10NBound_512_ok)
      else
        if h : i < 515 then
          if h : i < 514 then
            (by rw [show i = 513 by omega]; exact case10NBound_513_ok)
          else
            (by rw [show i = 514 by omega]; exact case10NBound_514_ok)
        else
          if h : i < 516 then
            (by rw [show i = 515 by omega]; exact case10NBound_515_ok)
          else
            (by rw [show i = 516 by omega]; exact case10NBound_516_ok)
    else
      if h : i < 521 then
        if h : i < 519 then
          if h : i < 518 then
            (by rw [show i = 517 by omega]; exact case10NBound_517_ok)
          else
            (by rw [show i = 518 by omega]; exact case10NBound_518_ok)
        else
          if h : i < 520 then
            (by rw [show i = 519 by omega]; exact case10NBound_519_ok)
          else
            (by rw [show i = 520 by omega]; exact case10NBound_520_ok)
      else
        if h : i < 523 then
          if h : i < 522 then
            (by rw [show i = 521 by omega]; exact case10NBound_521_ok)
          else
            (by rw [show i = 522 by omega]; exact case10NBound_522_ok)
        else
          if h : i < 524 then
            (by rw [show i = 523 by omega]; exact case10NBound_523_ok)
          else
            (by rw [show i = 524 by omega]; exact case10NBound_524_ok)
  else
    if h : i < 532 then
      if h : i < 528 then
        if h : i < 526 then
          (by rw [show i = 525 by omega]; exact case10NBound_525_ok)
        else
          if h : i < 527 then
            (by rw [show i = 526 by omega]; exact case10NBound_526_ok)
          else
            (by rw [show i = 527 by omega]; exact case10NBound_527_ok)
      else
        if h : i < 530 then
          if h : i < 529 then
            (by rw [show i = 528 by omega]; exact case10NBound_528_ok)
          else
            (by rw [show i = 529 by omega]; exact case10NBound_529_ok)
        else
          if h : i < 531 then
            (by rw [show i = 530 by omega]; exact case10NBound_530_ok)
          else
            (by rw [show i = 531 by omega]; exact case10NBound_531_ok)
    else
      if h : i < 536 then
        if h : i < 534 then
          if h : i < 533 then
            (by rw [show i = 532 by omega]; exact case10NBound_532_ok)
          else
            (by rw [show i = 533 by omega]; exact case10NBound_533_ok)
        else
          if h : i < 535 then
            (by rw [show i = 534 by omega]; exact case10NBound_534_ok)
          else
            (by rw [show i = 535 by omega]; exact case10NBound_535_ok)
      else
        if h : i < 538 then
          if h : i < 537 then
            (by rw [show i = 536 by omega]; exact case10NBound_536_ok)
          else
            (by rw [show i = 537 by omega]; exact case10NBound_537_ok)
        else
          if h : i < 539 then
            (by rw [show i = 538 by omega]; exact case10NBound_538_ok)
          else
            (by rw [show i = 539 by omega]; exact case10NBound_539_ok)

private theorem case10MRow_bind_c8 (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 540) :
    case10MRows_8.getD (i - 480) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 510 then
  if h : i < 495 then
    if h : i < 487 then
      if h : i < 483 then
        if h : i < 481 then
          (by rw [show i = 480 by omega]; exact case10MRow_480_bind)
        else
          if h : i < 482 then
            (by rw [show i = 481 by omega]; exact case10MRow_481_bind)
          else
            (by rw [show i = 482 by omega]; exact case10MRow_482_bind)
      else
        if h : i < 485 then
          if h : i < 484 then
            (by rw [show i = 483 by omega]; exact case10MRow_483_bind)
          else
            (by rw [show i = 484 by omega]; exact case10MRow_484_bind)
        else
          if h : i < 486 then
            (by rw [show i = 485 by omega]; exact case10MRow_485_bind)
          else
            (by rw [show i = 486 by omega]; exact case10MRow_486_bind)
    else
      if h : i < 491 then
        if h : i < 489 then
          if h : i < 488 then
            (by rw [show i = 487 by omega]; exact case10MRow_487_bind)
          else
            (by rw [show i = 488 by omega]; exact case10MRow_488_bind)
        else
          if h : i < 490 then
            (by rw [show i = 489 by omega]; exact case10MRow_489_bind)
          else
            (by rw [show i = 490 by omega]; exact case10MRow_490_bind)
      else
        if h : i < 493 then
          if h : i < 492 then
            (by rw [show i = 491 by omega]; exact case10MRow_491_bind)
          else
            (by rw [show i = 492 by omega]; exact case10MRow_492_bind)
        else
          if h : i < 494 then
            (by rw [show i = 493 by omega]; exact case10MRow_493_bind)
          else
            (by rw [show i = 494 by omega]; exact case10MRow_494_bind)
  else
    if h : i < 502 then
      if h : i < 498 then
        if h : i < 496 then
          (by rw [show i = 495 by omega]; exact case10MRow_495_bind)
        else
          if h : i < 497 then
            (by rw [show i = 496 by omega]; exact case10MRow_496_bind)
          else
            (by rw [show i = 497 by omega]; exact case10MRow_497_bind)
      else
        if h : i < 500 then
          if h : i < 499 then
            (by rw [show i = 498 by omega]; exact case10MRow_498_bind)
          else
            (by rw [show i = 499 by omega]; exact case10MRow_499_bind)
        else
          if h : i < 501 then
            (by rw [show i = 500 by omega]; exact case10MRow_500_bind)
          else
            (by rw [show i = 501 by omega]; exact case10MRow_501_bind)
    else
      if h : i < 506 then
        if h : i < 504 then
          if h : i < 503 then
            (by rw [show i = 502 by omega]; exact case10MRow_502_bind)
          else
            (by rw [show i = 503 by omega]; exact case10MRow_503_bind)
        else
          if h : i < 505 then
            (by rw [show i = 504 by omega]; exact case10MRow_504_bind)
          else
            (by rw [show i = 505 by omega]; exact case10MRow_505_bind)
      else
        if h : i < 508 then
          if h : i < 507 then
            (by rw [show i = 506 by omega]; exact case10MRow_506_bind)
          else
            (by rw [show i = 507 by omega]; exact case10MRow_507_bind)
        else
          if h : i < 509 then
            (by rw [show i = 508 by omega]; exact case10MRow_508_bind)
          else
            (by rw [show i = 509 by omega]; exact case10MRow_509_bind)
else
  if h : i < 525 then
    if h : i < 517 then
      if h : i < 513 then
        if h : i < 511 then
          (by rw [show i = 510 by omega]; exact case10MRow_510_bind)
        else
          if h : i < 512 then
            (by rw [show i = 511 by omega]; exact case10MRow_511_bind)
          else
            (by rw [show i = 512 by omega]; exact case10MRow_512_bind)
      else
        if h : i < 515 then
          if h : i < 514 then
            (by rw [show i = 513 by omega]; exact case10MRow_513_bind)
          else
            (by rw [show i = 514 by omega]; exact case10MRow_514_bind)
        else
          if h : i < 516 then
            (by rw [show i = 515 by omega]; exact case10MRow_515_bind)
          else
            (by rw [show i = 516 by omega]; exact case10MRow_516_bind)
    else
      if h : i < 521 then
        if h : i < 519 then
          if h : i < 518 then
            (by rw [show i = 517 by omega]; exact case10MRow_517_bind)
          else
            (by rw [show i = 518 by omega]; exact case10MRow_518_bind)
        else
          if h : i < 520 then
            (by rw [show i = 519 by omega]; exact case10MRow_519_bind)
          else
            (by rw [show i = 520 by omega]; exact case10MRow_520_bind)
      else
        if h : i < 523 then
          if h : i < 522 then
            (by rw [show i = 521 by omega]; exact case10MRow_521_bind)
          else
            (by rw [show i = 522 by omega]; exact case10MRow_522_bind)
        else
          if h : i < 524 then
            (by rw [show i = 523 by omega]; exact case10MRow_523_bind)
          else
            (by rw [show i = 524 by omega]; exact case10MRow_524_bind)
  else
    if h : i < 532 then
      if h : i < 528 then
        if h : i < 526 then
          (by rw [show i = 525 by omega]; exact case10MRow_525_bind)
        else
          if h : i < 527 then
            (by rw [show i = 526 by omega]; exact case10MRow_526_bind)
          else
            (by rw [show i = 527 by omega]; exact case10MRow_527_bind)
      else
        if h : i < 530 then
          if h : i < 529 then
            (by rw [show i = 528 by omega]; exact case10MRow_528_bind)
          else
            (by rw [show i = 529 by omega]; exact case10MRow_529_bind)
        else
          if h : i < 531 then
            (by rw [show i = 530 by omega]; exact case10MRow_530_bind)
          else
            (by rw [show i = 531 by omega]; exact case10MRow_531_bind)
    else
      if h : i < 536 then
        if h : i < 534 then
          if h : i < 533 then
            (by rw [show i = 532 by omega]; exact case10MRow_532_bind)
          else
            (by rw [show i = 533 by omega]; exact case10MRow_533_bind)
        else
          if h : i < 535 then
            (by rw [show i = 534 by omega]; exact case10MRow_534_bind)
          else
            (by rw [show i = 535 by omega]; exact case10MRow_535_bind)
      else
        if h : i < 538 then
          if h : i < 537 then
            (by rw [show i = 536 by omega]; exact case10MRow_536_bind)
          else
            (by rw [show i = 537 by omega]; exact case10MRow_537_bind)
        else
          if h : i < 539 then
            (by rw [show i = 538 by omega]; exact case10MRow_538_bind)
          else
            (by rw [show i = 539 by omega]; exact case10MRow_539_bind)

private theorem case10Row_ok_c8 (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 540) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_8.getD (i - 480) []) case10NPacked) = true := by
  exact if h : i < 510 then
  if h : i < 495 then
    if h : i < 487 then
      if h : i < 483 then
        if h : i < 481 then
          (by rw [show i = 480 by omega]; exact case10Row_480_ok)
        else
          if h : i < 482 then
            (by rw [show i = 481 by omega]; exact case10Row_481_ok)
          else
            (by rw [show i = 482 by omega]; exact case10Row_482_ok)
      else
        if h : i < 485 then
          if h : i < 484 then
            (by rw [show i = 483 by omega]; exact case10Row_483_ok)
          else
            (by rw [show i = 484 by omega]; exact case10Row_484_ok)
        else
          if h : i < 486 then
            (by rw [show i = 485 by omega]; exact case10Row_485_ok)
          else
            (by rw [show i = 486 by omega]; exact case10Row_486_ok)
    else
      if h : i < 491 then
        if h : i < 489 then
          if h : i < 488 then
            (by rw [show i = 487 by omega]; exact case10Row_487_ok)
          else
            (by rw [show i = 488 by omega]; exact case10Row_488_ok)
        else
          if h : i < 490 then
            (by rw [show i = 489 by omega]; exact case10Row_489_ok)
          else
            (by rw [show i = 490 by omega]; exact case10Row_490_ok)
      else
        if h : i < 493 then
          if h : i < 492 then
            (by rw [show i = 491 by omega]; exact case10Row_491_ok)
          else
            (by rw [show i = 492 by omega]; exact case10Row_492_ok)
        else
          if h : i < 494 then
            (by rw [show i = 493 by omega]; exact case10Row_493_ok)
          else
            (by rw [show i = 494 by omega]; exact case10Row_494_ok)
  else
    if h : i < 502 then
      if h : i < 498 then
        if h : i < 496 then
          (by rw [show i = 495 by omega]; exact case10Row_495_ok)
        else
          if h : i < 497 then
            (by rw [show i = 496 by omega]; exact case10Row_496_ok)
          else
            (by rw [show i = 497 by omega]; exact case10Row_497_ok)
      else
        if h : i < 500 then
          if h : i < 499 then
            (by rw [show i = 498 by omega]; exact case10Row_498_ok)
          else
            (by rw [show i = 499 by omega]; exact case10Row_499_ok)
        else
          if h : i < 501 then
            (by rw [show i = 500 by omega]; exact case10Row_500_ok)
          else
            (by rw [show i = 501 by omega]; exact case10Row_501_ok)
    else
      if h : i < 506 then
        if h : i < 504 then
          if h : i < 503 then
            (by rw [show i = 502 by omega]; exact case10Row_502_ok)
          else
            (by rw [show i = 503 by omega]; exact case10Row_503_ok)
        else
          if h : i < 505 then
            (by rw [show i = 504 by omega]; exact case10Row_504_ok)
          else
            (by rw [show i = 505 by omega]; exact case10Row_505_ok)
      else
        if h : i < 508 then
          if h : i < 507 then
            (by rw [show i = 506 by omega]; exact case10Row_506_ok)
          else
            (by rw [show i = 507 by omega]; exact case10Row_507_ok)
        else
          if h : i < 509 then
            (by rw [show i = 508 by omega]; exact case10Row_508_ok)
          else
            (by rw [show i = 509 by omega]; exact case10Row_509_ok)
else
  if h : i < 525 then
    if h : i < 517 then
      if h : i < 513 then
        if h : i < 511 then
          (by rw [show i = 510 by omega]; exact case10Row_510_ok)
        else
          if h : i < 512 then
            (by rw [show i = 511 by omega]; exact case10Row_511_ok)
          else
            (by rw [show i = 512 by omega]; exact case10Row_512_ok)
      else
        if h : i < 515 then
          if h : i < 514 then
            (by rw [show i = 513 by omega]; exact case10Row_513_ok)
          else
            (by rw [show i = 514 by omega]; exact case10Row_514_ok)
        else
          if h : i < 516 then
            (by rw [show i = 515 by omega]; exact case10Row_515_ok)
          else
            (by rw [show i = 516 by omega]; exact case10Row_516_ok)
    else
      if h : i < 521 then
        if h : i < 519 then
          if h : i < 518 then
            (by rw [show i = 517 by omega]; exact case10Row_517_ok)
          else
            (by rw [show i = 518 by omega]; exact case10Row_518_ok)
        else
          if h : i < 520 then
            (by rw [show i = 519 by omega]; exact case10Row_519_ok)
          else
            (by rw [show i = 520 by omega]; exact case10Row_520_ok)
      else
        if h : i < 523 then
          if h : i < 522 then
            (by rw [show i = 521 by omega]; exact case10Row_521_ok)
          else
            (by rw [show i = 522 by omega]; exact case10Row_522_ok)
        else
          if h : i < 524 then
            (by rw [show i = 523 by omega]; exact case10Row_523_ok)
          else
            (by rw [show i = 524 by omega]; exact case10Row_524_ok)
  else
    if h : i < 532 then
      if h : i < 528 then
        if h : i < 526 then
          (by rw [show i = 525 by omega]; exact case10Row_525_ok)
        else
          if h : i < 527 then
            (by rw [show i = 526 by omega]; exact case10Row_526_ok)
          else
            (by rw [show i = 527 by omega]; exact case10Row_527_ok)
      else
        if h : i < 530 then
          if h : i < 529 then
            (by rw [show i = 528 by omega]; exact case10Row_528_ok)
          else
            (by rw [show i = 529 by omega]; exact case10Row_529_ok)
        else
          if h : i < 531 then
            (by rw [show i = 530 by omega]; exact case10Row_530_ok)
          else
            (by rw [show i = 531 by omega]; exact case10Row_531_ok)
    else
      if h : i < 536 then
        if h : i < 534 then
          if h : i < 533 then
            (by rw [show i = 532 by omega]; exact case10Row_532_ok)
          else
            (by rw [show i = 533 by omega]; exact case10Row_533_ok)
        else
          if h : i < 535 then
            (by rw [show i = 534 by omega]; exact case10Row_534_ok)
          else
            (by rw [show i = 535 by omega]; exact case10Row_535_ok)
      else
        if h : i < 538 then
          if h : i < 537 then
            (by rw [show i = 536 by omega]; exact case10Row_536_ok)
          else
            (by rw [show i = 537 by omega]; exact case10Row_537_ok)
        else
          if h : i < 539 then
            (by rw [show i = 538 by omega]; exact case10Row_538_ok)
          else
            (by rw [show i = 539 by omega]; exact case10Row_539_ok)

private theorem case10NBound_c9 (i : ℕ) (h1 : 540 ≤ i) (h2 : i < 600) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 570 then
  if h : i < 555 then
    if h : i < 547 then
      if h : i < 543 then
        if h : i < 541 then
          (by rw [show i = 540 by omega]; exact case10NBound_540_ok)
        else
          if h : i < 542 then
            (by rw [show i = 541 by omega]; exact case10NBound_541_ok)
          else
            (by rw [show i = 542 by omega]; exact case10NBound_542_ok)
      else
        if h : i < 545 then
          if h : i < 544 then
            (by rw [show i = 543 by omega]; exact case10NBound_543_ok)
          else
            (by rw [show i = 544 by omega]; exact case10NBound_544_ok)
        else
          if h : i < 546 then
            (by rw [show i = 545 by omega]; exact case10NBound_545_ok)
          else
            (by rw [show i = 546 by omega]; exact case10NBound_546_ok)
    else
      if h : i < 551 then
        if h : i < 549 then
          if h : i < 548 then
            (by rw [show i = 547 by omega]; exact case10NBound_547_ok)
          else
            (by rw [show i = 548 by omega]; exact case10NBound_548_ok)
        else
          if h : i < 550 then
            (by rw [show i = 549 by omega]; exact case10NBound_549_ok)
          else
            (by rw [show i = 550 by omega]; exact case10NBound_550_ok)
      else
        if h : i < 553 then
          if h : i < 552 then
            (by rw [show i = 551 by omega]; exact case10NBound_551_ok)
          else
            (by rw [show i = 552 by omega]; exact case10NBound_552_ok)
        else
          if h : i < 554 then
            (by rw [show i = 553 by omega]; exact case10NBound_553_ok)
          else
            (by rw [show i = 554 by omega]; exact case10NBound_554_ok)
  else
    if h : i < 562 then
      if h : i < 558 then
        if h : i < 556 then
          (by rw [show i = 555 by omega]; exact case10NBound_555_ok)
        else
          if h : i < 557 then
            (by rw [show i = 556 by omega]; exact case10NBound_556_ok)
          else
            (by rw [show i = 557 by omega]; exact case10NBound_557_ok)
      else
        if h : i < 560 then
          if h : i < 559 then
            (by rw [show i = 558 by omega]; exact case10NBound_558_ok)
          else
            (by rw [show i = 559 by omega]; exact case10NBound_559_ok)
        else
          if h : i < 561 then
            (by rw [show i = 560 by omega]; exact case10NBound_560_ok)
          else
            (by rw [show i = 561 by omega]; exact case10NBound_561_ok)
    else
      if h : i < 566 then
        if h : i < 564 then
          if h : i < 563 then
            (by rw [show i = 562 by omega]; exact case10NBound_562_ok)
          else
            (by rw [show i = 563 by omega]; exact case10NBound_563_ok)
        else
          if h : i < 565 then
            (by rw [show i = 564 by omega]; exact case10NBound_564_ok)
          else
            (by rw [show i = 565 by omega]; exact case10NBound_565_ok)
      else
        if h : i < 568 then
          if h : i < 567 then
            (by rw [show i = 566 by omega]; exact case10NBound_566_ok)
          else
            (by rw [show i = 567 by omega]; exact case10NBound_567_ok)
        else
          if h : i < 569 then
            (by rw [show i = 568 by omega]; exact case10NBound_568_ok)
          else
            (by rw [show i = 569 by omega]; exact case10NBound_569_ok)
else
  if h : i < 585 then
    if h : i < 577 then
      if h : i < 573 then
        if h : i < 571 then
          (by rw [show i = 570 by omega]; exact case10NBound_570_ok)
        else
          if h : i < 572 then
            (by rw [show i = 571 by omega]; exact case10NBound_571_ok)
          else
            (by rw [show i = 572 by omega]; exact case10NBound_572_ok)
      else
        if h : i < 575 then
          if h : i < 574 then
            (by rw [show i = 573 by omega]; exact case10NBound_573_ok)
          else
            (by rw [show i = 574 by omega]; exact case10NBound_574_ok)
        else
          if h : i < 576 then
            (by rw [show i = 575 by omega]; exact case10NBound_575_ok)
          else
            (by rw [show i = 576 by omega]; exact case10NBound_576_ok)
    else
      if h : i < 581 then
        if h : i < 579 then
          if h : i < 578 then
            (by rw [show i = 577 by omega]; exact case10NBound_577_ok)
          else
            (by rw [show i = 578 by omega]; exact case10NBound_578_ok)
        else
          if h : i < 580 then
            (by rw [show i = 579 by omega]; exact case10NBound_579_ok)
          else
            (by rw [show i = 580 by omega]; exact case10NBound_580_ok)
      else
        if h : i < 583 then
          if h : i < 582 then
            (by rw [show i = 581 by omega]; exact case10NBound_581_ok)
          else
            (by rw [show i = 582 by omega]; exact case10NBound_582_ok)
        else
          if h : i < 584 then
            (by rw [show i = 583 by omega]; exact case10NBound_583_ok)
          else
            (by rw [show i = 584 by omega]; exact case10NBound_584_ok)
  else
    if h : i < 592 then
      if h : i < 588 then
        if h : i < 586 then
          (by rw [show i = 585 by omega]; exact case10NBound_585_ok)
        else
          if h : i < 587 then
            (by rw [show i = 586 by omega]; exact case10NBound_586_ok)
          else
            (by rw [show i = 587 by omega]; exact case10NBound_587_ok)
      else
        if h : i < 590 then
          if h : i < 589 then
            (by rw [show i = 588 by omega]; exact case10NBound_588_ok)
          else
            (by rw [show i = 589 by omega]; exact case10NBound_589_ok)
        else
          if h : i < 591 then
            (by rw [show i = 590 by omega]; exact case10NBound_590_ok)
          else
            (by rw [show i = 591 by omega]; exact case10NBound_591_ok)
    else
      if h : i < 596 then
        if h : i < 594 then
          if h : i < 593 then
            (by rw [show i = 592 by omega]; exact case10NBound_592_ok)
          else
            (by rw [show i = 593 by omega]; exact case10NBound_593_ok)
        else
          if h : i < 595 then
            (by rw [show i = 594 by omega]; exact case10NBound_594_ok)
          else
            (by rw [show i = 595 by omega]; exact case10NBound_595_ok)
      else
        if h : i < 598 then
          if h : i < 597 then
            (by rw [show i = 596 by omega]; exact case10NBound_596_ok)
          else
            (by rw [show i = 597 by omega]; exact case10NBound_597_ok)
        else
          if h : i < 599 then
            (by rw [show i = 598 by omega]; exact case10NBound_598_ok)
          else
            (by rw [show i = 599 by omega]; exact case10NBound_599_ok)

private theorem case10MRow_bind_c9 (i : ℕ) (h1 : 540 ≤ i) (h2 : i < 600) :
    case10MRows_9.getD (i - 540) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 570 then
  if h : i < 555 then
    if h : i < 547 then
      if h : i < 543 then
        if h : i < 541 then
          (by rw [show i = 540 by omega]; exact case10MRow_540_bind)
        else
          if h : i < 542 then
            (by rw [show i = 541 by omega]; exact case10MRow_541_bind)
          else
            (by rw [show i = 542 by omega]; exact case10MRow_542_bind)
      else
        if h : i < 545 then
          if h : i < 544 then
            (by rw [show i = 543 by omega]; exact case10MRow_543_bind)
          else
            (by rw [show i = 544 by omega]; exact case10MRow_544_bind)
        else
          if h : i < 546 then
            (by rw [show i = 545 by omega]; exact case10MRow_545_bind)
          else
            (by rw [show i = 546 by omega]; exact case10MRow_546_bind)
    else
      if h : i < 551 then
        if h : i < 549 then
          if h : i < 548 then
            (by rw [show i = 547 by omega]; exact case10MRow_547_bind)
          else
            (by rw [show i = 548 by omega]; exact case10MRow_548_bind)
        else
          if h : i < 550 then
            (by rw [show i = 549 by omega]; exact case10MRow_549_bind)
          else
            (by rw [show i = 550 by omega]; exact case10MRow_550_bind)
      else
        if h : i < 553 then
          if h : i < 552 then
            (by rw [show i = 551 by omega]; exact case10MRow_551_bind)
          else
            (by rw [show i = 552 by omega]; exact case10MRow_552_bind)
        else
          if h : i < 554 then
            (by rw [show i = 553 by omega]; exact case10MRow_553_bind)
          else
            (by rw [show i = 554 by omega]; exact case10MRow_554_bind)
  else
    if h : i < 562 then
      if h : i < 558 then
        if h : i < 556 then
          (by rw [show i = 555 by omega]; exact case10MRow_555_bind)
        else
          if h : i < 557 then
            (by rw [show i = 556 by omega]; exact case10MRow_556_bind)
          else
            (by rw [show i = 557 by omega]; exact case10MRow_557_bind)
      else
        if h : i < 560 then
          if h : i < 559 then
            (by rw [show i = 558 by omega]; exact case10MRow_558_bind)
          else
            (by rw [show i = 559 by omega]; exact case10MRow_559_bind)
        else
          if h : i < 561 then
            (by rw [show i = 560 by omega]; exact case10MRow_560_bind)
          else
            (by rw [show i = 561 by omega]; exact case10MRow_561_bind)
    else
      if h : i < 566 then
        if h : i < 564 then
          if h : i < 563 then
            (by rw [show i = 562 by omega]; exact case10MRow_562_bind)
          else
            (by rw [show i = 563 by omega]; exact case10MRow_563_bind)
        else
          if h : i < 565 then
            (by rw [show i = 564 by omega]; exact case10MRow_564_bind)
          else
            (by rw [show i = 565 by omega]; exact case10MRow_565_bind)
      else
        if h : i < 568 then
          if h : i < 567 then
            (by rw [show i = 566 by omega]; exact case10MRow_566_bind)
          else
            (by rw [show i = 567 by omega]; exact case10MRow_567_bind)
        else
          if h : i < 569 then
            (by rw [show i = 568 by omega]; exact case10MRow_568_bind)
          else
            (by rw [show i = 569 by omega]; exact case10MRow_569_bind)
else
  if h : i < 585 then
    if h : i < 577 then
      if h : i < 573 then
        if h : i < 571 then
          (by rw [show i = 570 by omega]; exact case10MRow_570_bind)
        else
          if h : i < 572 then
            (by rw [show i = 571 by omega]; exact case10MRow_571_bind)
          else
            (by rw [show i = 572 by omega]; exact case10MRow_572_bind)
      else
        if h : i < 575 then
          if h : i < 574 then
            (by rw [show i = 573 by omega]; exact case10MRow_573_bind)
          else
            (by rw [show i = 574 by omega]; exact case10MRow_574_bind)
        else
          if h : i < 576 then
            (by rw [show i = 575 by omega]; exact case10MRow_575_bind)
          else
            (by rw [show i = 576 by omega]; exact case10MRow_576_bind)
    else
      if h : i < 581 then
        if h : i < 579 then
          if h : i < 578 then
            (by rw [show i = 577 by omega]; exact case10MRow_577_bind)
          else
            (by rw [show i = 578 by omega]; exact case10MRow_578_bind)
        else
          if h : i < 580 then
            (by rw [show i = 579 by omega]; exact case10MRow_579_bind)
          else
            (by rw [show i = 580 by omega]; exact case10MRow_580_bind)
      else
        if h : i < 583 then
          if h : i < 582 then
            (by rw [show i = 581 by omega]; exact case10MRow_581_bind)
          else
            (by rw [show i = 582 by omega]; exact case10MRow_582_bind)
        else
          if h : i < 584 then
            (by rw [show i = 583 by omega]; exact case10MRow_583_bind)
          else
            (by rw [show i = 584 by omega]; exact case10MRow_584_bind)
  else
    if h : i < 592 then
      if h : i < 588 then
        if h : i < 586 then
          (by rw [show i = 585 by omega]; exact case10MRow_585_bind)
        else
          if h : i < 587 then
            (by rw [show i = 586 by omega]; exact case10MRow_586_bind)
          else
            (by rw [show i = 587 by omega]; exact case10MRow_587_bind)
      else
        if h : i < 590 then
          if h : i < 589 then
            (by rw [show i = 588 by omega]; exact case10MRow_588_bind)
          else
            (by rw [show i = 589 by omega]; exact case10MRow_589_bind)
        else
          if h : i < 591 then
            (by rw [show i = 590 by omega]; exact case10MRow_590_bind)
          else
            (by rw [show i = 591 by omega]; exact case10MRow_591_bind)
    else
      if h : i < 596 then
        if h : i < 594 then
          if h : i < 593 then
            (by rw [show i = 592 by omega]; exact case10MRow_592_bind)
          else
            (by rw [show i = 593 by omega]; exact case10MRow_593_bind)
        else
          if h : i < 595 then
            (by rw [show i = 594 by omega]; exact case10MRow_594_bind)
          else
            (by rw [show i = 595 by omega]; exact case10MRow_595_bind)
      else
        if h : i < 598 then
          if h : i < 597 then
            (by rw [show i = 596 by omega]; exact case10MRow_596_bind)
          else
            (by rw [show i = 597 by omega]; exact case10MRow_597_bind)
        else
          if h : i < 599 then
            (by rw [show i = 598 by omega]; exact case10MRow_598_bind)
          else
            (by rw [show i = 599 by omega]; exact case10MRow_599_bind)

private theorem case10Row_ok_c9 (i : ℕ) (h1 : 540 ≤ i) (h2 : i < 600) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_9.getD (i - 540) []) case10NPacked) = true := by
  exact if h : i < 570 then
  if h : i < 555 then
    if h : i < 547 then
      if h : i < 543 then
        if h : i < 541 then
          (by rw [show i = 540 by omega]; exact case10Row_540_ok)
        else
          if h : i < 542 then
            (by rw [show i = 541 by omega]; exact case10Row_541_ok)
          else
            (by rw [show i = 542 by omega]; exact case10Row_542_ok)
      else
        if h : i < 545 then
          if h : i < 544 then
            (by rw [show i = 543 by omega]; exact case10Row_543_ok)
          else
            (by rw [show i = 544 by omega]; exact case10Row_544_ok)
        else
          if h : i < 546 then
            (by rw [show i = 545 by omega]; exact case10Row_545_ok)
          else
            (by rw [show i = 546 by omega]; exact case10Row_546_ok)
    else
      if h : i < 551 then
        if h : i < 549 then
          if h : i < 548 then
            (by rw [show i = 547 by omega]; exact case10Row_547_ok)
          else
            (by rw [show i = 548 by omega]; exact case10Row_548_ok)
        else
          if h : i < 550 then
            (by rw [show i = 549 by omega]; exact case10Row_549_ok)
          else
            (by rw [show i = 550 by omega]; exact case10Row_550_ok)
      else
        if h : i < 553 then
          if h : i < 552 then
            (by rw [show i = 551 by omega]; exact case10Row_551_ok)
          else
            (by rw [show i = 552 by omega]; exact case10Row_552_ok)
        else
          if h : i < 554 then
            (by rw [show i = 553 by omega]; exact case10Row_553_ok)
          else
            (by rw [show i = 554 by omega]; exact case10Row_554_ok)
  else
    if h : i < 562 then
      if h : i < 558 then
        if h : i < 556 then
          (by rw [show i = 555 by omega]; exact case10Row_555_ok)
        else
          if h : i < 557 then
            (by rw [show i = 556 by omega]; exact case10Row_556_ok)
          else
            (by rw [show i = 557 by omega]; exact case10Row_557_ok)
      else
        if h : i < 560 then
          if h : i < 559 then
            (by rw [show i = 558 by omega]; exact case10Row_558_ok)
          else
            (by rw [show i = 559 by omega]; exact case10Row_559_ok)
        else
          if h : i < 561 then
            (by rw [show i = 560 by omega]; exact case10Row_560_ok)
          else
            (by rw [show i = 561 by omega]; exact case10Row_561_ok)
    else
      if h : i < 566 then
        if h : i < 564 then
          if h : i < 563 then
            (by rw [show i = 562 by omega]; exact case10Row_562_ok)
          else
            (by rw [show i = 563 by omega]; exact case10Row_563_ok)
        else
          if h : i < 565 then
            (by rw [show i = 564 by omega]; exact case10Row_564_ok)
          else
            (by rw [show i = 565 by omega]; exact case10Row_565_ok)
      else
        if h : i < 568 then
          if h : i < 567 then
            (by rw [show i = 566 by omega]; exact case10Row_566_ok)
          else
            (by rw [show i = 567 by omega]; exact case10Row_567_ok)
        else
          if h : i < 569 then
            (by rw [show i = 568 by omega]; exact case10Row_568_ok)
          else
            (by rw [show i = 569 by omega]; exact case10Row_569_ok)
else
  if h : i < 585 then
    if h : i < 577 then
      if h : i < 573 then
        if h : i < 571 then
          (by rw [show i = 570 by omega]; exact case10Row_570_ok)
        else
          if h : i < 572 then
            (by rw [show i = 571 by omega]; exact case10Row_571_ok)
          else
            (by rw [show i = 572 by omega]; exact case10Row_572_ok)
      else
        if h : i < 575 then
          if h : i < 574 then
            (by rw [show i = 573 by omega]; exact case10Row_573_ok)
          else
            (by rw [show i = 574 by omega]; exact case10Row_574_ok)
        else
          if h : i < 576 then
            (by rw [show i = 575 by omega]; exact case10Row_575_ok)
          else
            (by rw [show i = 576 by omega]; exact case10Row_576_ok)
    else
      if h : i < 581 then
        if h : i < 579 then
          if h : i < 578 then
            (by rw [show i = 577 by omega]; exact case10Row_577_ok)
          else
            (by rw [show i = 578 by omega]; exact case10Row_578_ok)
        else
          if h : i < 580 then
            (by rw [show i = 579 by omega]; exact case10Row_579_ok)
          else
            (by rw [show i = 580 by omega]; exact case10Row_580_ok)
      else
        if h : i < 583 then
          if h : i < 582 then
            (by rw [show i = 581 by omega]; exact case10Row_581_ok)
          else
            (by rw [show i = 582 by omega]; exact case10Row_582_ok)
        else
          if h : i < 584 then
            (by rw [show i = 583 by omega]; exact case10Row_583_ok)
          else
            (by rw [show i = 584 by omega]; exact case10Row_584_ok)
  else
    if h : i < 592 then
      if h : i < 588 then
        if h : i < 586 then
          (by rw [show i = 585 by omega]; exact case10Row_585_ok)
        else
          if h : i < 587 then
            (by rw [show i = 586 by omega]; exact case10Row_586_ok)
          else
            (by rw [show i = 587 by omega]; exact case10Row_587_ok)
      else
        if h : i < 590 then
          if h : i < 589 then
            (by rw [show i = 588 by omega]; exact case10Row_588_ok)
          else
            (by rw [show i = 589 by omega]; exact case10Row_589_ok)
        else
          if h : i < 591 then
            (by rw [show i = 590 by omega]; exact case10Row_590_ok)
          else
            (by rw [show i = 591 by omega]; exact case10Row_591_ok)
    else
      if h : i < 596 then
        if h : i < 594 then
          if h : i < 593 then
            (by rw [show i = 592 by omega]; exact case10Row_592_ok)
          else
            (by rw [show i = 593 by omega]; exact case10Row_593_ok)
        else
          if h : i < 595 then
            (by rw [show i = 594 by omega]; exact case10Row_594_ok)
          else
            (by rw [show i = 595 by omega]; exact case10Row_595_ok)
      else
        if h : i < 598 then
          if h : i < 597 then
            (by rw [show i = 596 by omega]; exact case10Row_596_ok)
          else
            (by rw [show i = 597 by omega]; exact case10Row_597_ok)
        else
          if h : i < 599 then
            (by rw [show i = 598 by omega]; exact case10Row_598_ok)
          else
            (by rw [show i = 599 by omega]; exact case10Row_599_ok)

private theorem case10NBound_c10 (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 660) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 630 then
  if h : i < 615 then
    if h : i < 607 then
      if h : i < 603 then
        if h : i < 601 then
          (by rw [show i = 600 by omega]; exact case10NBound_600_ok)
        else
          if h : i < 602 then
            (by rw [show i = 601 by omega]; exact case10NBound_601_ok)
          else
            (by rw [show i = 602 by omega]; exact case10NBound_602_ok)
      else
        if h : i < 605 then
          if h : i < 604 then
            (by rw [show i = 603 by omega]; exact case10NBound_603_ok)
          else
            (by rw [show i = 604 by omega]; exact case10NBound_604_ok)
        else
          if h : i < 606 then
            (by rw [show i = 605 by omega]; exact case10NBound_605_ok)
          else
            (by rw [show i = 606 by omega]; exact case10NBound_606_ok)
    else
      if h : i < 611 then
        if h : i < 609 then
          if h : i < 608 then
            (by rw [show i = 607 by omega]; exact case10NBound_607_ok)
          else
            (by rw [show i = 608 by omega]; exact case10NBound_608_ok)
        else
          if h : i < 610 then
            (by rw [show i = 609 by omega]; exact case10NBound_609_ok)
          else
            (by rw [show i = 610 by omega]; exact case10NBound_610_ok)
      else
        if h : i < 613 then
          if h : i < 612 then
            (by rw [show i = 611 by omega]; exact case10NBound_611_ok)
          else
            (by rw [show i = 612 by omega]; exact case10NBound_612_ok)
        else
          if h : i < 614 then
            (by rw [show i = 613 by omega]; exact case10NBound_613_ok)
          else
            (by rw [show i = 614 by omega]; exact case10NBound_614_ok)
  else
    if h : i < 622 then
      if h : i < 618 then
        if h : i < 616 then
          (by rw [show i = 615 by omega]; exact case10NBound_615_ok)
        else
          if h : i < 617 then
            (by rw [show i = 616 by omega]; exact case10NBound_616_ok)
          else
            (by rw [show i = 617 by omega]; exact case10NBound_617_ok)
      else
        if h : i < 620 then
          if h : i < 619 then
            (by rw [show i = 618 by omega]; exact case10NBound_618_ok)
          else
            (by rw [show i = 619 by omega]; exact case10NBound_619_ok)
        else
          if h : i < 621 then
            (by rw [show i = 620 by omega]; exact case10NBound_620_ok)
          else
            (by rw [show i = 621 by omega]; exact case10NBound_621_ok)
    else
      if h : i < 626 then
        if h : i < 624 then
          if h : i < 623 then
            (by rw [show i = 622 by omega]; exact case10NBound_622_ok)
          else
            (by rw [show i = 623 by omega]; exact case10NBound_623_ok)
        else
          if h : i < 625 then
            (by rw [show i = 624 by omega]; exact case10NBound_624_ok)
          else
            (by rw [show i = 625 by omega]; exact case10NBound_625_ok)
      else
        if h : i < 628 then
          if h : i < 627 then
            (by rw [show i = 626 by omega]; exact case10NBound_626_ok)
          else
            (by rw [show i = 627 by omega]; exact case10NBound_627_ok)
        else
          if h : i < 629 then
            (by rw [show i = 628 by omega]; exact case10NBound_628_ok)
          else
            (by rw [show i = 629 by omega]; exact case10NBound_629_ok)
else
  if h : i < 645 then
    if h : i < 637 then
      if h : i < 633 then
        if h : i < 631 then
          (by rw [show i = 630 by omega]; exact case10NBound_630_ok)
        else
          if h : i < 632 then
            (by rw [show i = 631 by omega]; exact case10NBound_631_ok)
          else
            (by rw [show i = 632 by omega]; exact case10NBound_632_ok)
      else
        if h : i < 635 then
          if h : i < 634 then
            (by rw [show i = 633 by omega]; exact case10NBound_633_ok)
          else
            (by rw [show i = 634 by omega]; exact case10NBound_634_ok)
        else
          if h : i < 636 then
            (by rw [show i = 635 by omega]; exact case10NBound_635_ok)
          else
            (by rw [show i = 636 by omega]; exact case10NBound_636_ok)
    else
      if h : i < 641 then
        if h : i < 639 then
          if h : i < 638 then
            (by rw [show i = 637 by omega]; exact case10NBound_637_ok)
          else
            (by rw [show i = 638 by omega]; exact case10NBound_638_ok)
        else
          if h : i < 640 then
            (by rw [show i = 639 by omega]; exact case10NBound_639_ok)
          else
            (by rw [show i = 640 by omega]; exact case10NBound_640_ok)
      else
        if h : i < 643 then
          if h : i < 642 then
            (by rw [show i = 641 by omega]; exact case10NBound_641_ok)
          else
            (by rw [show i = 642 by omega]; exact case10NBound_642_ok)
        else
          if h : i < 644 then
            (by rw [show i = 643 by omega]; exact case10NBound_643_ok)
          else
            (by rw [show i = 644 by omega]; exact case10NBound_644_ok)
  else
    if h : i < 652 then
      if h : i < 648 then
        if h : i < 646 then
          (by rw [show i = 645 by omega]; exact case10NBound_645_ok)
        else
          if h : i < 647 then
            (by rw [show i = 646 by omega]; exact case10NBound_646_ok)
          else
            (by rw [show i = 647 by omega]; exact case10NBound_647_ok)
      else
        if h : i < 650 then
          if h : i < 649 then
            (by rw [show i = 648 by omega]; exact case10NBound_648_ok)
          else
            (by rw [show i = 649 by omega]; exact case10NBound_649_ok)
        else
          if h : i < 651 then
            (by rw [show i = 650 by omega]; exact case10NBound_650_ok)
          else
            (by rw [show i = 651 by omega]; exact case10NBound_651_ok)
    else
      if h : i < 656 then
        if h : i < 654 then
          if h : i < 653 then
            (by rw [show i = 652 by omega]; exact case10NBound_652_ok)
          else
            (by rw [show i = 653 by omega]; exact case10NBound_653_ok)
        else
          if h : i < 655 then
            (by rw [show i = 654 by omega]; exact case10NBound_654_ok)
          else
            (by rw [show i = 655 by omega]; exact case10NBound_655_ok)
      else
        if h : i < 658 then
          if h : i < 657 then
            (by rw [show i = 656 by omega]; exact case10NBound_656_ok)
          else
            (by rw [show i = 657 by omega]; exact case10NBound_657_ok)
        else
          if h : i < 659 then
            (by rw [show i = 658 by omega]; exact case10NBound_658_ok)
          else
            (by rw [show i = 659 by omega]; exact case10NBound_659_ok)

private theorem case10MRow_bind_c10 (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 660) :
    case10MRows_10.getD (i - 600) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 630 then
  if h : i < 615 then
    if h : i < 607 then
      if h : i < 603 then
        if h : i < 601 then
          (by rw [show i = 600 by omega]; exact case10MRow_600_bind)
        else
          if h : i < 602 then
            (by rw [show i = 601 by omega]; exact case10MRow_601_bind)
          else
            (by rw [show i = 602 by omega]; exact case10MRow_602_bind)
      else
        if h : i < 605 then
          if h : i < 604 then
            (by rw [show i = 603 by omega]; exact case10MRow_603_bind)
          else
            (by rw [show i = 604 by omega]; exact case10MRow_604_bind)
        else
          if h : i < 606 then
            (by rw [show i = 605 by omega]; exact case10MRow_605_bind)
          else
            (by rw [show i = 606 by omega]; exact case10MRow_606_bind)
    else
      if h : i < 611 then
        if h : i < 609 then
          if h : i < 608 then
            (by rw [show i = 607 by omega]; exact case10MRow_607_bind)
          else
            (by rw [show i = 608 by omega]; exact case10MRow_608_bind)
        else
          if h : i < 610 then
            (by rw [show i = 609 by omega]; exact case10MRow_609_bind)
          else
            (by rw [show i = 610 by omega]; exact case10MRow_610_bind)
      else
        if h : i < 613 then
          if h : i < 612 then
            (by rw [show i = 611 by omega]; exact case10MRow_611_bind)
          else
            (by rw [show i = 612 by omega]; exact case10MRow_612_bind)
        else
          if h : i < 614 then
            (by rw [show i = 613 by omega]; exact case10MRow_613_bind)
          else
            (by rw [show i = 614 by omega]; exact case10MRow_614_bind)
  else
    if h : i < 622 then
      if h : i < 618 then
        if h : i < 616 then
          (by rw [show i = 615 by omega]; exact case10MRow_615_bind)
        else
          if h : i < 617 then
            (by rw [show i = 616 by omega]; exact case10MRow_616_bind)
          else
            (by rw [show i = 617 by omega]; exact case10MRow_617_bind)
      else
        if h : i < 620 then
          if h : i < 619 then
            (by rw [show i = 618 by omega]; exact case10MRow_618_bind)
          else
            (by rw [show i = 619 by omega]; exact case10MRow_619_bind)
        else
          if h : i < 621 then
            (by rw [show i = 620 by omega]; exact case10MRow_620_bind)
          else
            (by rw [show i = 621 by omega]; exact case10MRow_621_bind)
    else
      if h : i < 626 then
        if h : i < 624 then
          if h : i < 623 then
            (by rw [show i = 622 by omega]; exact case10MRow_622_bind)
          else
            (by rw [show i = 623 by omega]; exact case10MRow_623_bind)
        else
          if h : i < 625 then
            (by rw [show i = 624 by omega]; exact case10MRow_624_bind)
          else
            (by rw [show i = 625 by omega]; exact case10MRow_625_bind)
      else
        if h : i < 628 then
          if h : i < 627 then
            (by rw [show i = 626 by omega]; exact case10MRow_626_bind)
          else
            (by rw [show i = 627 by omega]; exact case10MRow_627_bind)
        else
          if h : i < 629 then
            (by rw [show i = 628 by omega]; exact case10MRow_628_bind)
          else
            (by rw [show i = 629 by omega]; exact case10MRow_629_bind)
else
  if h : i < 645 then
    if h : i < 637 then
      if h : i < 633 then
        if h : i < 631 then
          (by rw [show i = 630 by omega]; exact case10MRow_630_bind)
        else
          if h : i < 632 then
            (by rw [show i = 631 by omega]; exact case10MRow_631_bind)
          else
            (by rw [show i = 632 by omega]; exact case10MRow_632_bind)
      else
        if h : i < 635 then
          if h : i < 634 then
            (by rw [show i = 633 by omega]; exact case10MRow_633_bind)
          else
            (by rw [show i = 634 by omega]; exact case10MRow_634_bind)
        else
          if h : i < 636 then
            (by rw [show i = 635 by omega]; exact case10MRow_635_bind)
          else
            (by rw [show i = 636 by omega]; exact case10MRow_636_bind)
    else
      if h : i < 641 then
        if h : i < 639 then
          if h : i < 638 then
            (by rw [show i = 637 by omega]; exact case10MRow_637_bind)
          else
            (by rw [show i = 638 by omega]; exact case10MRow_638_bind)
        else
          if h : i < 640 then
            (by rw [show i = 639 by omega]; exact case10MRow_639_bind)
          else
            (by rw [show i = 640 by omega]; exact case10MRow_640_bind)
      else
        if h : i < 643 then
          if h : i < 642 then
            (by rw [show i = 641 by omega]; exact case10MRow_641_bind)
          else
            (by rw [show i = 642 by omega]; exact case10MRow_642_bind)
        else
          if h : i < 644 then
            (by rw [show i = 643 by omega]; exact case10MRow_643_bind)
          else
            (by rw [show i = 644 by omega]; exact case10MRow_644_bind)
  else
    if h : i < 652 then
      if h : i < 648 then
        if h : i < 646 then
          (by rw [show i = 645 by omega]; exact case10MRow_645_bind)
        else
          if h : i < 647 then
            (by rw [show i = 646 by omega]; exact case10MRow_646_bind)
          else
            (by rw [show i = 647 by omega]; exact case10MRow_647_bind)
      else
        if h : i < 650 then
          if h : i < 649 then
            (by rw [show i = 648 by omega]; exact case10MRow_648_bind)
          else
            (by rw [show i = 649 by omega]; exact case10MRow_649_bind)
        else
          if h : i < 651 then
            (by rw [show i = 650 by omega]; exact case10MRow_650_bind)
          else
            (by rw [show i = 651 by omega]; exact case10MRow_651_bind)
    else
      if h : i < 656 then
        if h : i < 654 then
          if h : i < 653 then
            (by rw [show i = 652 by omega]; exact case10MRow_652_bind)
          else
            (by rw [show i = 653 by omega]; exact case10MRow_653_bind)
        else
          if h : i < 655 then
            (by rw [show i = 654 by omega]; exact case10MRow_654_bind)
          else
            (by rw [show i = 655 by omega]; exact case10MRow_655_bind)
      else
        if h : i < 658 then
          if h : i < 657 then
            (by rw [show i = 656 by omega]; exact case10MRow_656_bind)
          else
            (by rw [show i = 657 by omega]; exact case10MRow_657_bind)
        else
          if h : i < 659 then
            (by rw [show i = 658 by omega]; exact case10MRow_658_bind)
          else
            (by rw [show i = 659 by omega]; exact case10MRow_659_bind)

private theorem case10Row_ok_c10 (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 660) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_10.getD (i - 600) []) case10NPacked) = true := by
  exact if h : i < 630 then
  if h : i < 615 then
    if h : i < 607 then
      if h : i < 603 then
        if h : i < 601 then
          (by rw [show i = 600 by omega]; exact case10Row_600_ok)
        else
          if h : i < 602 then
            (by rw [show i = 601 by omega]; exact case10Row_601_ok)
          else
            (by rw [show i = 602 by omega]; exact case10Row_602_ok)
      else
        if h : i < 605 then
          if h : i < 604 then
            (by rw [show i = 603 by omega]; exact case10Row_603_ok)
          else
            (by rw [show i = 604 by omega]; exact case10Row_604_ok)
        else
          if h : i < 606 then
            (by rw [show i = 605 by omega]; exact case10Row_605_ok)
          else
            (by rw [show i = 606 by omega]; exact case10Row_606_ok)
    else
      if h : i < 611 then
        if h : i < 609 then
          if h : i < 608 then
            (by rw [show i = 607 by omega]; exact case10Row_607_ok)
          else
            (by rw [show i = 608 by omega]; exact case10Row_608_ok)
        else
          if h : i < 610 then
            (by rw [show i = 609 by omega]; exact case10Row_609_ok)
          else
            (by rw [show i = 610 by omega]; exact case10Row_610_ok)
      else
        if h : i < 613 then
          if h : i < 612 then
            (by rw [show i = 611 by omega]; exact case10Row_611_ok)
          else
            (by rw [show i = 612 by omega]; exact case10Row_612_ok)
        else
          if h : i < 614 then
            (by rw [show i = 613 by omega]; exact case10Row_613_ok)
          else
            (by rw [show i = 614 by omega]; exact case10Row_614_ok)
  else
    if h : i < 622 then
      if h : i < 618 then
        if h : i < 616 then
          (by rw [show i = 615 by omega]; exact case10Row_615_ok)
        else
          if h : i < 617 then
            (by rw [show i = 616 by omega]; exact case10Row_616_ok)
          else
            (by rw [show i = 617 by omega]; exact case10Row_617_ok)
      else
        if h : i < 620 then
          if h : i < 619 then
            (by rw [show i = 618 by omega]; exact case10Row_618_ok)
          else
            (by rw [show i = 619 by omega]; exact case10Row_619_ok)
        else
          if h : i < 621 then
            (by rw [show i = 620 by omega]; exact case10Row_620_ok)
          else
            (by rw [show i = 621 by omega]; exact case10Row_621_ok)
    else
      if h : i < 626 then
        if h : i < 624 then
          if h : i < 623 then
            (by rw [show i = 622 by omega]; exact case10Row_622_ok)
          else
            (by rw [show i = 623 by omega]; exact case10Row_623_ok)
        else
          if h : i < 625 then
            (by rw [show i = 624 by omega]; exact case10Row_624_ok)
          else
            (by rw [show i = 625 by omega]; exact case10Row_625_ok)
      else
        if h : i < 628 then
          if h : i < 627 then
            (by rw [show i = 626 by omega]; exact case10Row_626_ok)
          else
            (by rw [show i = 627 by omega]; exact case10Row_627_ok)
        else
          if h : i < 629 then
            (by rw [show i = 628 by omega]; exact case10Row_628_ok)
          else
            (by rw [show i = 629 by omega]; exact case10Row_629_ok)
else
  if h : i < 645 then
    if h : i < 637 then
      if h : i < 633 then
        if h : i < 631 then
          (by rw [show i = 630 by omega]; exact case10Row_630_ok)
        else
          if h : i < 632 then
            (by rw [show i = 631 by omega]; exact case10Row_631_ok)
          else
            (by rw [show i = 632 by omega]; exact case10Row_632_ok)
      else
        if h : i < 635 then
          if h : i < 634 then
            (by rw [show i = 633 by omega]; exact case10Row_633_ok)
          else
            (by rw [show i = 634 by omega]; exact case10Row_634_ok)
        else
          if h : i < 636 then
            (by rw [show i = 635 by omega]; exact case10Row_635_ok)
          else
            (by rw [show i = 636 by omega]; exact case10Row_636_ok)
    else
      if h : i < 641 then
        if h : i < 639 then
          if h : i < 638 then
            (by rw [show i = 637 by omega]; exact case10Row_637_ok)
          else
            (by rw [show i = 638 by omega]; exact case10Row_638_ok)
        else
          if h : i < 640 then
            (by rw [show i = 639 by omega]; exact case10Row_639_ok)
          else
            (by rw [show i = 640 by omega]; exact case10Row_640_ok)
      else
        if h : i < 643 then
          if h : i < 642 then
            (by rw [show i = 641 by omega]; exact case10Row_641_ok)
          else
            (by rw [show i = 642 by omega]; exact case10Row_642_ok)
        else
          if h : i < 644 then
            (by rw [show i = 643 by omega]; exact case10Row_643_ok)
          else
            (by rw [show i = 644 by omega]; exact case10Row_644_ok)
  else
    if h : i < 652 then
      if h : i < 648 then
        if h : i < 646 then
          (by rw [show i = 645 by omega]; exact case10Row_645_ok)
        else
          if h : i < 647 then
            (by rw [show i = 646 by omega]; exact case10Row_646_ok)
          else
            (by rw [show i = 647 by omega]; exact case10Row_647_ok)
      else
        if h : i < 650 then
          if h : i < 649 then
            (by rw [show i = 648 by omega]; exact case10Row_648_ok)
          else
            (by rw [show i = 649 by omega]; exact case10Row_649_ok)
        else
          if h : i < 651 then
            (by rw [show i = 650 by omega]; exact case10Row_650_ok)
          else
            (by rw [show i = 651 by omega]; exact case10Row_651_ok)
    else
      if h : i < 656 then
        if h : i < 654 then
          if h : i < 653 then
            (by rw [show i = 652 by omega]; exact case10Row_652_ok)
          else
            (by rw [show i = 653 by omega]; exact case10Row_653_ok)
        else
          if h : i < 655 then
            (by rw [show i = 654 by omega]; exact case10Row_654_ok)
          else
            (by rw [show i = 655 by omega]; exact case10Row_655_ok)
      else
        if h : i < 658 then
          if h : i < 657 then
            (by rw [show i = 656 by omega]; exact case10Row_656_ok)
          else
            (by rw [show i = 657 by omega]; exact case10Row_657_ok)
        else
          if h : i < 659 then
            (by rw [show i = 658 by omega]; exact case10Row_658_ok)
          else
            (by rw [show i = 659 by omega]; exact case10Row_659_ok)

private theorem case10NBound_c11 (i : ℕ) (h1 : 660 ≤ i) (h2 : i < 720) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 690 then
  if h : i < 675 then
    if h : i < 667 then
      if h : i < 663 then
        if h : i < 661 then
          (by rw [show i = 660 by omega]; exact case10NBound_660_ok)
        else
          if h : i < 662 then
            (by rw [show i = 661 by omega]; exact case10NBound_661_ok)
          else
            (by rw [show i = 662 by omega]; exact case10NBound_662_ok)
      else
        if h : i < 665 then
          if h : i < 664 then
            (by rw [show i = 663 by omega]; exact case10NBound_663_ok)
          else
            (by rw [show i = 664 by omega]; exact case10NBound_664_ok)
        else
          if h : i < 666 then
            (by rw [show i = 665 by omega]; exact case10NBound_665_ok)
          else
            (by rw [show i = 666 by omega]; exact case10NBound_666_ok)
    else
      if h : i < 671 then
        if h : i < 669 then
          if h : i < 668 then
            (by rw [show i = 667 by omega]; exact case10NBound_667_ok)
          else
            (by rw [show i = 668 by omega]; exact case10NBound_668_ok)
        else
          if h : i < 670 then
            (by rw [show i = 669 by omega]; exact case10NBound_669_ok)
          else
            (by rw [show i = 670 by omega]; exact case10NBound_670_ok)
      else
        if h : i < 673 then
          if h : i < 672 then
            (by rw [show i = 671 by omega]; exact case10NBound_671_ok)
          else
            (by rw [show i = 672 by omega]; exact case10NBound_672_ok)
        else
          if h : i < 674 then
            (by rw [show i = 673 by omega]; exact case10NBound_673_ok)
          else
            (by rw [show i = 674 by omega]; exact case10NBound_674_ok)
  else
    if h : i < 682 then
      if h : i < 678 then
        if h : i < 676 then
          (by rw [show i = 675 by omega]; exact case10NBound_675_ok)
        else
          if h : i < 677 then
            (by rw [show i = 676 by omega]; exact case10NBound_676_ok)
          else
            (by rw [show i = 677 by omega]; exact case10NBound_677_ok)
      else
        if h : i < 680 then
          if h : i < 679 then
            (by rw [show i = 678 by omega]; exact case10NBound_678_ok)
          else
            (by rw [show i = 679 by omega]; exact case10NBound_679_ok)
        else
          if h : i < 681 then
            (by rw [show i = 680 by omega]; exact case10NBound_680_ok)
          else
            (by rw [show i = 681 by omega]; exact case10NBound_681_ok)
    else
      if h : i < 686 then
        if h : i < 684 then
          if h : i < 683 then
            (by rw [show i = 682 by omega]; exact case10NBound_682_ok)
          else
            (by rw [show i = 683 by omega]; exact case10NBound_683_ok)
        else
          if h : i < 685 then
            (by rw [show i = 684 by omega]; exact case10NBound_684_ok)
          else
            (by rw [show i = 685 by omega]; exact case10NBound_685_ok)
      else
        if h : i < 688 then
          if h : i < 687 then
            (by rw [show i = 686 by omega]; exact case10NBound_686_ok)
          else
            (by rw [show i = 687 by omega]; exact case10NBound_687_ok)
        else
          if h : i < 689 then
            (by rw [show i = 688 by omega]; exact case10NBound_688_ok)
          else
            (by rw [show i = 689 by omega]; exact case10NBound_689_ok)
else
  if h : i < 705 then
    if h : i < 697 then
      if h : i < 693 then
        if h : i < 691 then
          (by rw [show i = 690 by omega]; exact case10NBound_690_ok)
        else
          if h : i < 692 then
            (by rw [show i = 691 by omega]; exact case10NBound_691_ok)
          else
            (by rw [show i = 692 by omega]; exact case10NBound_692_ok)
      else
        if h : i < 695 then
          if h : i < 694 then
            (by rw [show i = 693 by omega]; exact case10NBound_693_ok)
          else
            (by rw [show i = 694 by omega]; exact case10NBound_694_ok)
        else
          if h : i < 696 then
            (by rw [show i = 695 by omega]; exact case10NBound_695_ok)
          else
            (by rw [show i = 696 by omega]; exact case10NBound_696_ok)
    else
      if h : i < 701 then
        if h : i < 699 then
          if h : i < 698 then
            (by rw [show i = 697 by omega]; exact case10NBound_697_ok)
          else
            (by rw [show i = 698 by omega]; exact case10NBound_698_ok)
        else
          if h : i < 700 then
            (by rw [show i = 699 by omega]; exact case10NBound_699_ok)
          else
            (by rw [show i = 700 by omega]; exact case10NBound_700_ok)
      else
        if h : i < 703 then
          if h : i < 702 then
            (by rw [show i = 701 by omega]; exact case10NBound_701_ok)
          else
            (by rw [show i = 702 by omega]; exact case10NBound_702_ok)
        else
          if h : i < 704 then
            (by rw [show i = 703 by omega]; exact case10NBound_703_ok)
          else
            (by rw [show i = 704 by omega]; exact case10NBound_704_ok)
  else
    if h : i < 712 then
      if h : i < 708 then
        if h : i < 706 then
          (by rw [show i = 705 by omega]; exact case10NBound_705_ok)
        else
          if h : i < 707 then
            (by rw [show i = 706 by omega]; exact case10NBound_706_ok)
          else
            (by rw [show i = 707 by omega]; exact case10NBound_707_ok)
      else
        if h : i < 710 then
          if h : i < 709 then
            (by rw [show i = 708 by omega]; exact case10NBound_708_ok)
          else
            (by rw [show i = 709 by omega]; exact case10NBound_709_ok)
        else
          if h : i < 711 then
            (by rw [show i = 710 by omega]; exact case10NBound_710_ok)
          else
            (by rw [show i = 711 by omega]; exact case10NBound_711_ok)
    else
      if h : i < 716 then
        if h : i < 714 then
          if h : i < 713 then
            (by rw [show i = 712 by omega]; exact case10NBound_712_ok)
          else
            (by rw [show i = 713 by omega]; exact case10NBound_713_ok)
        else
          if h : i < 715 then
            (by rw [show i = 714 by omega]; exact case10NBound_714_ok)
          else
            (by rw [show i = 715 by omega]; exact case10NBound_715_ok)
      else
        if h : i < 718 then
          if h : i < 717 then
            (by rw [show i = 716 by omega]; exact case10NBound_716_ok)
          else
            (by rw [show i = 717 by omega]; exact case10NBound_717_ok)
        else
          if h : i < 719 then
            (by rw [show i = 718 by omega]; exact case10NBound_718_ok)
          else
            (by rw [show i = 719 by omega]; exact case10NBound_719_ok)

private theorem case10MRow_bind_c11 (i : ℕ) (h1 : 660 ≤ i) (h2 : i < 720) :
    case10MRows_11.getD (i - 660) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 690 then
  if h : i < 675 then
    if h : i < 667 then
      if h : i < 663 then
        if h : i < 661 then
          (by rw [show i = 660 by omega]; exact case10MRow_660_bind)
        else
          if h : i < 662 then
            (by rw [show i = 661 by omega]; exact case10MRow_661_bind)
          else
            (by rw [show i = 662 by omega]; exact case10MRow_662_bind)
      else
        if h : i < 665 then
          if h : i < 664 then
            (by rw [show i = 663 by omega]; exact case10MRow_663_bind)
          else
            (by rw [show i = 664 by omega]; exact case10MRow_664_bind)
        else
          if h : i < 666 then
            (by rw [show i = 665 by omega]; exact case10MRow_665_bind)
          else
            (by rw [show i = 666 by omega]; exact case10MRow_666_bind)
    else
      if h : i < 671 then
        if h : i < 669 then
          if h : i < 668 then
            (by rw [show i = 667 by omega]; exact case10MRow_667_bind)
          else
            (by rw [show i = 668 by omega]; exact case10MRow_668_bind)
        else
          if h : i < 670 then
            (by rw [show i = 669 by omega]; exact case10MRow_669_bind)
          else
            (by rw [show i = 670 by omega]; exact case10MRow_670_bind)
      else
        if h : i < 673 then
          if h : i < 672 then
            (by rw [show i = 671 by omega]; exact case10MRow_671_bind)
          else
            (by rw [show i = 672 by omega]; exact case10MRow_672_bind)
        else
          if h : i < 674 then
            (by rw [show i = 673 by omega]; exact case10MRow_673_bind)
          else
            (by rw [show i = 674 by omega]; exact case10MRow_674_bind)
  else
    if h : i < 682 then
      if h : i < 678 then
        if h : i < 676 then
          (by rw [show i = 675 by omega]; exact case10MRow_675_bind)
        else
          if h : i < 677 then
            (by rw [show i = 676 by omega]; exact case10MRow_676_bind)
          else
            (by rw [show i = 677 by omega]; exact case10MRow_677_bind)
      else
        if h : i < 680 then
          if h : i < 679 then
            (by rw [show i = 678 by omega]; exact case10MRow_678_bind)
          else
            (by rw [show i = 679 by omega]; exact case10MRow_679_bind)
        else
          if h : i < 681 then
            (by rw [show i = 680 by omega]; exact case10MRow_680_bind)
          else
            (by rw [show i = 681 by omega]; exact case10MRow_681_bind)
    else
      if h : i < 686 then
        if h : i < 684 then
          if h : i < 683 then
            (by rw [show i = 682 by omega]; exact case10MRow_682_bind)
          else
            (by rw [show i = 683 by omega]; exact case10MRow_683_bind)
        else
          if h : i < 685 then
            (by rw [show i = 684 by omega]; exact case10MRow_684_bind)
          else
            (by rw [show i = 685 by omega]; exact case10MRow_685_bind)
      else
        if h : i < 688 then
          if h : i < 687 then
            (by rw [show i = 686 by omega]; exact case10MRow_686_bind)
          else
            (by rw [show i = 687 by omega]; exact case10MRow_687_bind)
        else
          if h : i < 689 then
            (by rw [show i = 688 by omega]; exact case10MRow_688_bind)
          else
            (by rw [show i = 689 by omega]; exact case10MRow_689_bind)
else
  if h : i < 705 then
    if h : i < 697 then
      if h : i < 693 then
        if h : i < 691 then
          (by rw [show i = 690 by omega]; exact case10MRow_690_bind)
        else
          if h : i < 692 then
            (by rw [show i = 691 by omega]; exact case10MRow_691_bind)
          else
            (by rw [show i = 692 by omega]; exact case10MRow_692_bind)
      else
        if h : i < 695 then
          if h : i < 694 then
            (by rw [show i = 693 by omega]; exact case10MRow_693_bind)
          else
            (by rw [show i = 694 by omega]; exact case10MRow_694_bind)
        else
          if h : i < 696 then
            (by rw [show i = 695 by omega]; exact case10MRow_695_bind)
          else
            (by rw [show i = 696 by omega]; exact case10MRow_696_bind)
    else
      if h : i < 701 then
        if h : i < 699 then
          if h : i < 698 then
            (by rw [show i = 697 by omega]; exact case10MRow_697_bind)
          else
            (by rw [show i = 698 by omega]; exact case10MRow_698_bind)
        else
          if h : i < 700 then
            (by rw [show i = 699 by omega]; exact case10MRow_699_bind)
          else
            (by rw [show i = 700 by omega]; exact case10MRow_700_bind)
      else
        if h : i < 703 then
          if h : i < 702 then
            (by rw [show i = 701 by omega]; exact case10MRow_701_bind)
          else
            (by rw [show i = 702 by omega]; exact case10MRow_702_bind)
        else
          if h : i < 704 then
            (by rw [show i = 703 by omega]; exact case10MRow_703_bind)
          else
            (by rw [show i = 704 by omega]; exact case10MRow_704_bind)
  else
    if h : i < 712 then
      if h : i < 708 then
        if h : i < 706 then
          (by rw [show i = 705 by omega]; exact case10MRow_705_bind)
        else
          if h : i < 707 then
            (by rw [show i = 706 by omega]; exact case10MRow_706_bind)
          else
            (by rw [show i = 707 by omega]; exact case10MRow_707_bind)
      else
        if h : i < 710 then
          if h : i < 709 then
            (by rw [show i = 708 by omega]; exact case10MRow_708_bind)
          else
            (by rw [show i = 709 by omega]; exact case10MRow_709_bind)
        else
          if h : i < 711 then
            (by rw [show i = 710 by omega]; exact case10MRow_710_bind)
          else
            (by rw [show i = 711 by omega]; exact case10MRow_711_bind)
    else
      if h : i < 716 then
        if h : i < 714 then
          if h : i < 713 then
            (by rw [show i = 712 by omega]; exact case10MRow_712_bind)
          else
            (by rw [show i = 713 by omega]; exact case10MRow_713_bind)
        else
          if h : i < 715 then
            (by rw [show i = 714 by omega]; exact case10MRow_714_bind)
          else
            (by rw [show i = 715 by omega]; exact case10MRow_715_bind)
      else
        if h : i < 718 then
          if h : i < 717 then
            (by rw [show i = 716 by omega]; exact case10MRow_716_bind)
          else
            (by rw [show i = 717 by omega]; exact case10MRow_717_bind)
        else
          if h : i < 719 then
            (by rw [show i = 718 by omega]; exact case10MRow_718_bind)
          else
            (by rw [show i = 719 by omega]; exact case10MRow_719_bind)

private theorem case10Row_ok_c11 (i : ℕ) (h1 : 660 ≤ i) (h2 : i < 720) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_11.getD (i - 660) []) case10NPacked) = true := by
  exact if h : i < 690 then
  if h : i < 675 then
    if h : i < 667 then
      if h : i < 663 then
        if h : i < 661 then
          (by rw [show i = 660 by omega]; exact case10Row_660_ok)
        else
          if h : i < 662 then
            (by rw [show i = 661 by omega]; exact case10Row_661_ok)
          else
            (by rw [show i = 662 by omega]; exact case10Row_662_ok)
      else
        if h : i < 665 then
          if h : i < 664 then
            (by rw [show i = 663 by omega]; exact case10Row_663_ok)
          else
            (by rw [show i = 664 by omega]; exact case10Row_664_ok)
        else
          if h : i < 666 then
            (by rw [show i = 665 by omega]; exact case10Row_665_ok)
          else
            (by rw [show i = 666 by omega]; exact case10Row_666_ok)
    else
      if h : i < 671 then
        if h : i < 669 then
          if h : i < 668 then
            (by rw [show i = 667 by omega]; exact case10Row_667_ok)
          else
            (by rw [show i = 668 by omega]; exact case10Row_668_ok)
        else
          if h : i < 670 then
            (by rw [show i = 669 by omega]; exact case10Row_669_ok)
          else
            (by rw [show i = 670 by omega]; exact case10Row_670_ok)
      else
        if h : i < 673 then
          if h : i < 672 then
            (by rw [show i = 671 by omega]; exact case10Row_671_ok)
          else
            (by rw [show i = 672 by omega]; exact case10Row_672_ok)
        else
          if h : i < 674 then
            (by rw [show i = 673 by omega]; exact case10Row_673_ok)
          else
            (by rw [show i = 674 by omega]; exact case10Row_674_ok)
  else
    if h : i < 682 then
      if h : i < 678 then
        if h : i < 676 then
          (by rw [show i = 675 by omega]; exact case10Row_675_ok)
        else
          if h : i < 677 then
            (by rw [show i = 676 by omega]; exact case10Row_676_ok)
          else
            (by rw [show i = 677 by omega]; exact case10Row_677_ok)
      else
        if h : i < 680 then
          if h : i < 679 then
            (by rw [show i = 678 by omega]; exact case10Row_678_ok)
          else
            (by rw [show i = 679 by omega]; exact case10Row_679_ok)
        else
          if h : i < 681 then
            (by rw [show i = 680 by omega]; exact case10Row_680_ok)
          else
            (by rw [show i = 681 by omega]; exact case10Row_681_ok)
    else
      if h : i < 686 then
        if h : i < 684 then
          if h : i < 683 then
            (by rw [show i = 682 by omega]; exact case10Row_682_ok)
          else
            (by rw [show i = 683 by omega]; exact case10Row_683_ok)
        else
          if h : i < 685 then
            (by rw [show i = 684 by omega]; exact case10Row_684_ok)
          else
            (by rw [show i = 685 by omega]; exact case10Row_685_ok)
      else
        if h : i < 688 then
          if h : i < 687 then
            (by rw [show i = 686 by omega]; exact case10Row_686_ok)
          else
            (by rw [show i = 687 by omega]; exact case10Row_687_ok)
        else
          if h : i < 689 then
            (by rw [show i = 688 by omega]; exact case10Row_688_ok)
          else
            (by rw [show i = 689 by omega]; exact case10Row_689_ok)
else
  if h : i < 705 then
    if h : i < 697 then
      if h : i < 693 then
        if h : i < 691 then
          (by rw [show i = 690 by omega]; exact case10Row_690_ok)
        else
          if h : i < 692 then
            (by rw [show i = 691 by omega]; exact case10Row_691_ok)
          else
            (by rw [show i = 692 by omega]; exact case10Row_692_ok)
      else
        if h : i < 695 then
          if h : i < 694 then
            (by rw [show i = 693 by omega]; exact case10Row_693_ok)
          else
            (by rw [show i = 694 by omega]; exact case10Row_694_ok)
        else
          if h : i < 696 then
            (by rw [show i = 695 by omega]; exact case10Row_695_ok)
          else
            (by rw [show i = 696 by omega]; exact case10Row_696_ok)
    else
      if h : i < 701 then
        if h : i < 699 then
          if h : i < 698 then
            (by rw [show i = 697 by omega]; exact case10Row_697_ok)
          else
            (by rw [show i = 698 by omega]; exact case10Row_698_ok)
        else
          if h : i < 700 then
            (by rw [show i = 699 by omega]; exact case10Row_699_ok)
          else
            (by rw [show i = 700 by omega]; exact case10Row_700_ok)
      else
        if h : i < 703 then
          if h : i < 702 then
            (by rw [show i = 701 by omega]; exact case10Row_701_ok)
          else
            (by rw [show i = 702 by omega]; exact case10Row_702_ok)
        else
          if h : i < 704 then
            (by rw [show i = 703 by omega]; exact case10Row_703_ok)
          else
            (by rw [show i = 704 by omega]; exact case10Row_704_ok)
  else
    if h : i < 712 then
      if h : i < 708 then
        if h : i < 706 then
          (by rw [show i = 705 by omega]; exact case10Row_705_ok)
        else
          if h : i < 707 then
            (by rw [show i = 706 by omega]; exact case10Row_706_ok)
          else
            (by rw [show i = 707 by omega]; exact case10Row_707_ok)
      else
        if h : i < 710 then
          if h : i < 709 then
            (by rw [show i = 708 by omega]; exact case10Row_708_ok)
          else
            (by rw [show i = 709 by omega]; exact case10Row_709_ok)
        else
          if h : i < 711 then
            (by rw [show i = 710 by omega]; exact case10Row_710_ok)
          else
            (by rw [show i = 711 by omega]; exact case10Row_711_ok)
    else
      if h : i < 716 then
        if h : i < 714 then
          if h : i < 713 then
            (by rw [show i = 712 by omega]; exact case10Row_712_ok)
          else
            (by rw [show i = 713 by omega]; exact case10Row_713_ok)
        else
          if h : i < 715 then
            (by rw [show i = 714 by omega]; exact case10Row_714_ok)
          else
            (by rw [show i = 715 by omega]; exact case10Row_715_ok)
      else
        if h : i < 718 then
          if h : i < 717 then
            (by rw [show i = 716 by omega]; exact case10Row_716_ok)
          else
            (by rw [show i = 717 by omega]; exact case10Row_717_ok)
        else
          if h : i < 719 then
            (by rw [show i = 718 by omega]; exact case10Row_718_ok)
          else
            (by rw [show i = 719 by omega]; exact case10Row_719_ok)

private theorem case10NBound_c12 (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 780) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 750 then
  if h : i < 735 then
    if h : i < 727 then
      if h : i < 723 then
        if h : i < 721 then
          (by rw [show i = 720 by omega]; exact case10NBound_720_ok)
        else
          if h : i < 722 then
            (by rw [show i = 721 by omega]; exact case10NBound_721_ok)
          else
            (by rw [show i = 722 by omega]; exact case10NBound_722_ok)
      else
        if h : i < 725 then
          if h : i < 724 then
            (by rw [show i = 723 by omega]; exact case10NBound_723_ok)
          else
            (by rw [show i = 724 by omega]; exact case10NBound_724_ok)
        else
          if h : i < 726 then
            (by rw [show i = 725 by omega]; exact case10NBound_725_ok)
          else
            (by rw [show i = 726 by omega]; exact case10NBound_726_ok)
    else
      if h : i < 731 then
        if h : i < 729 then
          if h : i < 728 then
            (by rw [show i = 727 by omega]; exact case10NBound_727_ok)
          else
            (by rw [show i = 728 by omega]; exact case10NBound_728_ok)
        else
          if h : i < 730 then
            (by rw [show i = 729 by omega]; exact case10NBound_729_ok)
          else
            (by rw [show i = 730 by omega]; exact case10NBound_730_ok)
      else
        if h : i < 733 then
          if h : i < 732 then
            (by rw [show i = 731 by omega]; exact case10NBound_731_ok)
          else
            (by rw [show i = 732 by omega]; exact case10NBound_732_ok)
        else
          if h : i < 734 then
            (by rw [show i = 733 by omega]; exact case10NBound_733_ok)
          else
            (by rw [show i = 734 by omega]; exact case10NBound_734_ok)
  else
    if h : i < 742 then
      if h : i < 738 then
        if h : i < 736 then
          (by rw [show i = 735 by omega]; exact case10NBound_735_ok)
        else
          if h : i < 737 then
            (by rw [show i = 736 by omega]; exact case10NBound_736_ok)
          else
            (by rw [show i = 737 by omega]; exact case10NBound_737_ok)
      else
        if h : i < 740 then
          if h : i < 739 then
            (by rw [show i = 738 by omega]; exact case10NBound_738_ok)
          else
            (by rw [show i = 739 by omega]; exact case10NBound_739_ok)
        else
          if h : i < 741 then
            (by rw [show i = 740 by omega]; exact case10NBound_740_ok)
          else
            (by rw [show i = 741 by omega]; exact case10NBound_741_ok)
    else
      if h : i < 746 then
        if h : i < 744 then
          if h : i < 743 then
            (by rw [show i = 742 by omega]; exact case10NBound_742_ok)
          else
            (by rw [show i = 743 by omega]; exact case10NBound_743_ok)
        else
          if h : i < 745 then
            (by rw [show i = 744 by omega]; exact case10NBound_744_ok)
          else
            (by rw [show i = 745 by omega]; exact case10NBound_745_ok)
      else
        if h : i < 748 then
          if h : i < 747 then
            (by rw [show i = 746 by omega]; exact case10NBound_746_ok)
          else
            (by rw [show i = 747 by omega]; exact case10NBound_747_ok)
        else
          if h : i < 749 then
            (by rw [show i = 748 by omega]; exact case10NBound_748_ok)
          else
            (by rw [show i = 749 by omega]; exact case10NBound_749_ok)
else
  if h : i < 765 then
    if h : i < 757 then
      if h : i < 753 then
        if h : i < 751 then
          (by rw [show i = 750 by omega]; exact case10NBound_750_ok)
        else
          if h : i < 752 then
            (by rw [show i = 751 by omega]; exact case10NBound_751_ok)
          else
            (by rw [show i = 752 by omega]; exact case10NBound_752_ok)
      else
        if h : i < 755 then
          if h : i < 754 then
            (by rw [show i = 753 by omega]; exact case10NBound_753_ok)
          else
            (by rw [show i = 754 by omega]; exact case10NBound_754_ok)
        else
          if h : i < 756 then
            (by rw [show i = 755 by omega]; exact case10NBound_755_ok)
          else
            (by rw [show i = 756 by omega]; exact case10NBound_756_ok)
    else
      if h : i < 761 then
        if h : i < 759 then
          if h : i < 758 then
            (by rw [show i = 757 by omega]; exact case10NBound_757_ok)
          else
            (by rw [show i = 758 by omega]; exact case10NBound_758_ok)
        else
          if h : i < 760 then
            (by rw [show i = 759 by omega]; exact case10NBound_759_ok)
          else
            (by rw [show i = 760 by omega]; exact case10NBound_760_ok)
      else
        if h : i < 763 then
          if h : i < 762 then
            (by rw [show i = 761 by omega]; exact case10NBound_761_ok)
          else
            (by rw [show i = 762 by omega]; exact case10NBound_762_ok)
        else
          if h : i < 764 then
            (by rw [show i = 763 by omega]; exact case10NBound_763_ok)
          else
            (by rw [show i = 764 by omega]; exact case10NBound_764_ok)
  else
    if h : i < 772 then
      if h : i < 768 then
        if h : i < 766 then
          (by rw [show i = 765 by omega]; exact case10NBound_765_ok)
        else
          if h : i < 767 then
            (by rw [show i = 766 by omega]; exact case10NBound_766_ok)
          else
            (by rw [show i = 767 by omega]; exact case10NBound_767_ok)
      else
        if h : i < 770 then
          if h : i < 769 then
            (by rw [show i = 768 by omega]; exact case10NBound_768_ok)
          else
            (by rw [show i = 769 by omega]; exact case10NBound_769_ok)
        else
          if h : i < 771 then
            (by rw [show i = 770 by omega]; exact case10NBound_770_ok)
          else
            (by rw [show i = 771 by omega]; exact case10NBound_771_ok)
    else
      if h : i < 776 then
        if h : i < 774 then
          if h : i < 773 then
            (by rw [show i = 772 by omega]; exact case10NBound_772_ok)
          else
            (by rw [show i = 773 by omega]; exact case10NBound_773_ok)
        else
          if h : i < 775 then
            (by rw [show i = 774 by omega]; exact case10NBound_774_ok)
          else
            (by rw [show i = 775 by omega]; exact case10NBound_775_ok)
      else
        if h : i < 778 then
          if h : i < 777 then
            (by rw [show i = 776 by omega]; exact case10NBound_776_ok)
          else
            (by rw [show i = 777 by omega]; exact case10NBound_777_ok)
        else
          if h : i < 779 then
            (by rw [show i = 778 by omega]; exact case10NBound_778_ok)
          else
            (by rw [show i = 779 by omega]; exact case10NBound_779_ok)

private theorem case10MRow_bind_c12 (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 780) :
    case10MRows_12.getD (i - 720) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 750 then
  if h : i < 735 then
    if h : i < 727 then
      if h : i < 723 then
        if h : i < 721 then
          (by rw [show i = 720 by omega]; exact case10MRow_720_bind)
        else
          if h : i < 722 then
            (by rw [show i = 721 by omega]; exact case10MRow_721_bind)
          else
            (by rw [show i = 722 by omega]; exact case10MRow_722_bind)
      else
        if h : i < 725 then
          if h : i < 724 then
            (by rw [show i = 723 by omega]; exact case10MRow_723_bind)
          else
            (by rw [show i = 724 by omega]; exact case10MRow_724_bind)
        else
          if h : i < 726 then
            (by rw [show i = 725 by omega]; exact case10MRow_725_bind)
          else
            (by rw [show i = 726 by omega]; exact case10MRow_726_bind)
    else
      if h : i < 731 then
        if h : i < 729 then
          if h : i < 728 then
            (by rw [show i = 727 by omega]; exact case10MRow_727_bind)
          else
            (by rw [show i = 728 by omega]; exact case10MRow_728_bind)
        else
          if h : i < 730 then
            (by rw [show i = 729 by omega]; exact case10MRow_729_bind)
          else
            (by rw [show i = 730 by omega]; exact case10MRow_730_bind)
      else
        if h : i < 733 then
          if h : i < 732 then
            (by rw [show i = 731 by omega]; exact case10MRow_731_bind)
          else
            (by rw [show i = 732 by omega]; exact case10MRow_732_bind)
        else
          if h : i < 734 then
            (by rw [show i = 733 by omega]; exact case10MRow_733_bind)
          else
            (by rw [show i = 734 by omega]; exact case10MRow_734_bind)
  else
    if h : i < 742 then
      if h : i < 738 then
        if h : i < 736 then
          (by rw [show i = 735 by omega]; exact case10MRow_735_bind)
        else
          if h : i < 737 then
            (by rw [show i = 736 by omega]; exact case10MRow_736_bind)
          else
            (by rw [show i = 737 by omega]; exact case10MRow_737_bind)
      else
        if h : i < 740 then
          if h : i < 739 then
            (by rw [show i = 738 by omega]; exact case10MRow_738_bind)
          else
            (by rw [show i = 739 by omega]; exact case10MRow_739_bind)
        else
          if h : i < 741 then
            (by rw [show i = 740 by omega]; exact case10MRow_740_bind)
          else
            (by rw [show i = 741 by omega]; exact case10MRow_741_bind)
    else
      if h : i < 746 then
        if h : i < 744 then
          if h : i < 743 then
            (by rw [show i = 742 by omega]; exact case10MRow_742_bind)
          else
            (by rw [show i = 743 by omega]; exact case10MRow_743_bind)
        else
          if h : i < 745 then
            (by rw [show i = 744 by omega]; exact case10MRow_744_bind)
          else
            (by rw [show i = 745 by omega]; exact case10MRow_745_bind)
      else
        if h : i < 748 then
          if h : i < 747 then
            (by rw [show i = 746 by omega]; exact case10MRow_746_bind)
          else
            (by rw [show i = 747 by omega]; exact case10MRow_747_bind)
        else
          if h : i < 749 then
            (by rw [show i = 748 by omega]; exact case10MRow_748_bind)
          else
            (by rw [show i = 749 by omega]; exact case10MRow_749_bind)
else
  if h : i < 765 then
    if h : i < 757 then
      if h : i < 753 then
        if h : i < 751 then
          (by rw [show i = 750 by omega]; exact case10MRow_750_bind)
        else
          if h : i < 752 then
            (by rw [show i = 751 by omega]; exact case10MRow_751_bind)
          else
            (by rw [show i = 752 by omega]; exact case10MRow_752_bind)
      else
        if h : i < 755 then
          if h : i < 754 then
            (by rw [show i = 753 by omega]; exact case10MRow_753_bind)
          else
            (by rw [show i = 754 by omega]; exact case10MRow_754_bind)
        else
          if h : i < 756 then
            (by rw [show i = 755 by omega]; exact case10MRow_755_bind)
          else
            (by rw [show i = 756 by omega]; exact case10MRow_756_bind)
    else
      if h : i < 761 then
        if h : i < 759 then
          if h : i < 758 then
            (by rw [show i = 757 by omega]; exact case10MRow_757_bind)
          else
            (by rw [show i = 758 by omega]; exact case10MRow_758_bind)
        else
          if h : i < 760 then
            (by rw [show i = 759 by omega]; exact case10MRow_759_bind)
          else
            (by rw [show i = 760 by omega]; exact case10MRow_760_bind)
      else
        if h : i < 763 then
          if h : i < 762 then
            (by rw [show i = 761 by omega]; exact case10MRow_761_bind)
          else
            (by rw [show i = 762 by omega]; exact case10MRow_762_bind)
        else
          if h : i < 764 then
            (by rw [show i = 763 by omega]; exact case10MRow_763_bind)
          else
            (by rw [show i = 764 by omega]; exact case10MRow_764_bind)
  else
    if h : i < 772 then
      if h : i < 768 then
        if h : i < 766 then
          (by rw [show i = 765 by omega]; exact case10MRow_765_bind)
        else
          if h : i < 767 then
            (by rw [show i = 766 by omega]; exact case10MRow_766_bind)
          else
            (by rw [show i = 767 by omega]; exact case10MRow_767_bind)
      else
        if h : i < 770 then
          if h : i < 769 then
            (by rw [show i = 768 by omega]; exact case10MRow_768_bind)
          else
            (by rw [show i = 769 by omega]; exact case10MRow_769_bind)
        else
          if h : i < 771 then
            (by rw [show i = 770 by omega]; exact case10MRow_770_bind)
          else
            (by rw [show i = 771 by omega]; exact case10MRow_771_bind)
    else
      if h : i < 776 then
        if h : i < 774 then
          if h : i < 773 then
            (by rw [show i = 772 by omega]; exact case10MRow_772_bind)
          else
            (by rw [show i = 773 by omega]; exact case10MRow_773_bind)
        else
          if h : i < 775 then
            (by rw [show i = 774 by omega]; exact case10MRow_774_bind)
          else
            (by rw [show i = 775 by omega]; exact case10MRow_775_bind)
      else
        if h : i < 778 then
          if h : i < 777 then
            (by rw [show i = 776 by omega]; exact case10MRow_776_bind)
          else
            (by rw [show i = 777 by omega]; exact case10MRow_777_bind)
        else
          if h : i < 779 then
            (by rw [show i = 778 by omega]; exact case10MRow_778_bind)
          else
            (by rw [show i = 779 by omega]; exact case10MRow_779_bind)

private theorem case10Row_ok_c12 (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 780) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_12.getD (i - 720) []) case10NPacked) = true := by
  exact if h : i < 750 then
  if h : i < 735 then
    if h : i < 727 then
      if h : i < 723 then
        if h : i < 721 then
          (by rw [show i = 720 by omega]; exact case10Row_720_ok)
        else
          if h : i < 722 then
            (by rw [show i = 721 by omega]; exact case10Row_721_ok)
          else
            (by rw [show i = 722 by omega]; exact case10Row_722_ok)
      else
        if h : i < 725 then
          if h : i < 724 then
            (by rw [show i = 723 by omega]; exact case10Row_723_ok)
          else
            (by rw [show i = 724 by omega]; exact case10Row_724_ok)
        else
          if h : i < 726 then
            (by rw [show i = 725 by omega]; exact case10Row_725_ok)
          else
            (by rw [show i = 726 by omega]; exact case10Row_726_ok)
    else
      if h : i < 731 then
        if h : i < 729 then
          if h : i < 728 then
            (by rw [show i = 727 by omega]; exact case10Row_727_ok)
          else
            (by rw [show i = 728 by omega]; exact case10Row_728_ok)
        else
          if h : i < 730 then
            (by rw [show i = 729 by omega]; exact case10Row_729_ok)
          else
            (by rw [show i = 730 by omega]; exact case10Row_730_ok)
      else
        if h : i < 733 then
          if h : i < 732 then
            (by rw [show i = 731 by omega]; exact case10Row_731_ok)
          else
            (by rw [show i = 732 by omega]; exact case10Row_732_ok)
        else
          if h : i < 734 then
            (by rw [show i = 733 by omega]; exact case10Row_733_ok)
          else
            (by rw [show i = 734 by omega]; exact case10Row_734_ok)
  else
    if h : i < 742 then
      if h : i < 738 then
        if h : i < 736 then
          (by rw [show i = 735 by omega]; exact case10Row_735_ok)
        else
          if h : i < 737 then
            (by rw [show i = 736 by omega]; exact case10Row_736_ok)
          else
            (by rw [show i = 737 by omega]; exact case10Row_737_ok)
      else
        if h : i < 740 then
          if h : i < 739 then
            (by rw [show i = 738 by omega]; exact case10Row_738_ok)
          else
            (by rw [show i = 739 by omega]; exact case10Row_739_ok)
        else
          if h : i < 741 then
            (by rw [show i = 740 by omega]; exact case10Row_740_ok)
          else
            (by rw [show i = 741 by omega]; exact case10Row_741_ok)
    else
      if h : i < 746 then
        if h : i < 744 then
          if h : i < 743 then
            (by rw [show i = 742 by omega]; exact case10Row_742_ok)
          else
            (by rw [show i = 743 by omega]; exact case10Row_743_ok)
        else
          if h : i < 745 then
            (by rw [show i = 744 by omega]; exact case10Row_744_ok)
          else
            (by rw [show i = 745 by omega]; exact case10Row_745_ok)
      else
        if h : i < 748 then
          if h : i < 747 then
            (by rw [show i = 746 by omega]; exact case10Row_746_ok)
          else
            (by rw [show i = 747 by omega]; exact case10Row_747_ok)
        else
          if h : i < 749 then
            (by rw [show i = 748 by omega]; exact case10Row_748_ok)
          else
            (by rw [show i = 749 by omega]; exact case10Row_749_ok)
else
  if h : i < 765 then
    if h : i < 757 then
      if h : i < 753 then
        if h : i < 751 then
          (by rw [show i = 750 by omega]; exact case10Row_750_ok)
        else
          if h : i < 752 then
            (by rw [show i = 751 by omega]; exact case10Row_751_ok)
          else
            (by rw [show i = 752 by omega]; exact case10Row_752_ok)
      else
        if h : i < 755 then
          if h : i < 754 then
            (by rw [show i = 753 by omega]; exact case10Row_753_ok)
          else
            (by rw [show i = 754 by omega]; exact case10Row_754_ok)
        else
          if h : i < 756 then
            (by rw [show i = 755 by omega]; exact case10Row_755_ok)
          else
            (by rw [show i = 756 by omega]; exact case10Row_756_ok)
    else
      if h : i < 761 then
        if h : i < 759 then
          if h : i < 758 then
            (by rw [show i = 757 by omega]; exact case10Row_757_ok)
          else
            (by rw [show i = 758 by omega]; exact case10Row_758_ok)
        else
          if h : i < 760 then
            (by rw [show i = 759 by omega]; exact case10Row_759_ok)
          else
            (by rw [show i = 760 by omega]; exact case10Row_760_ok)
      else
        if h : i < 763 then
          if h : i < 762 then
            (by rw [show i = 761 by omega]; exact case10Row_761_ok)
          else
            (by rw [show i = 762 by omega]; exact case10Row_762_ok)
        else
          if h : i < 764 then
            (by rw [show i = 763 by omega]; exact case10Row_763_ok)
          else
            (by rw [show i = 764 by omega]; exact case10Row_764_ok)
  else
    if h : i < 772 then
      if h : i < 768 then
        if h : i < 766 then
          (by rw [show i = 765 by omega]; exact case10Row_765_ok)
        else
          if h : i < 767 then
            (by rw [show i = 766 by omega]; exact case10Row_766_ok)
          else
            (by rw [show i = 767 by omega]; exact case10Row_767_ok)
      else
        if h : i < 770 then
          if h : i < 769 then
            (by rw [show i = 768 by omega]; exact case10Row_768_ok)
          else
            (by rw [show i = 769 by omega]; exact case10Row_769_ok)
        else
          if h : i < 771 then
            (by rw [show i = 770 by omega]; exact case10Row_770_ok)
          else
            (by rw [show i = 771 by omega]; exact case10Row_771_ok)
    else
      if h : i < 776 then
        if h : i < 774 then
          if h : i < 773 then
            (by rw [show i = 772 by omega]; exact case10Row_772_ok)
          else
            (by rw [show i = 773 by omega]; exact case10Row_773_ok)
        else
          if h : i < 775 then
            (by rw [show i = 774 by omega]; exact case10Row_774_ok)
          else
            (by rw [show i = 775 by omega]; exact case10Row_775_ok)
      else
        if h : i < 778 then
          if h : i < 777 then
            (by rw [show i = 776 by omega]; exact case10Row_776_ok)
          else
            (by rw [show i = 777 by omega]; exact case10Row_777_ok)
        else
          if h : i < 779 then
            (by rw [show i = 778 by omega]; exact case10Row_778_ok)
          else
            (by rw [show i = 779 by omega]; exact case10Row_779_ok)

private theorem case10NBound_c13 (i : ℕ) (h1 : 780 ≤ i) (h2 : i < 840) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 810 then
  if h : i < 795 then
    if h : i < 787 then
      if h : i < 783 then
        if h : i < 781 then
          (by rw [show i = 780 by omega]; exact case10NBound_780_ok)
        else
          if h : i < 782 then
            (by rw [show i = 781 by omega]; exact case10NBound_781_ok)
          else
            (by rw [show i = 782 by omega]; exact case10NBound_782_ok)
      else
        if h : i < 785 then
          if h : i < 784 then
            (by rw [show i = 783 by omega]; exact case10NBound_783_ok)
          else
            (by rw [show i = 784 by omega]; exact case10NBound_784_ok)
        else
          if h : i < 786 then
            (by rw [show i = 785 by omega]; exact case10NBound_785_ok)
          else
            (by rw [show i = 786 by omega]; exact case10NBound_786_ok)
    else
      if h : i < 791 then
        if h : i < 789 then
          if h : i < 788 then
            (by rw [show i = 787 by omega]; exact case10NBound_787_ok)
          else
            (by rw [show i = 788 by omega]; exact case10NBound_788_ok)
        else
          if h : i < 790 then
            (by rw [show i = 789 by omega]; exact case10NBound_789_ok)
          else
            (by rw [show i = 790 by omega]; exact case10NBound_790_ok)
      else
        if h : i < 793 then
          if h : i < 792 then
            (by rw [show i = 791 by omega]; exact case10NBound_791_ok)
          else
            (by rw [show i = 792 by omega]; exact case10NBound_792_ok)
        else
          if h : i < 794 then
            (by rw [show i = 793 by omega]; exact case10NBound_793_ok)
          else
            (by rw [show i = 794 by omega]; exact case10NBound_794_ok)
  else
    if h : i < 802 then
      if h : i < 798 then
        if h : i < 796 then
          (by rw [show i = 795 by omega]; exact case10NBound_795_ok)
        else
          if h : i < 797 then
            (by rw [show i = 796 by omega]; exact case10NBound_796_ok)
          else
            (by rw [show i = 797 by omega]; exact case10NBound_797_ok)
      else
        if h : i < 800 then
          if h : i < 799 then
            (by rw [show i = 798 by omega]; exact case10NBound_798_ok)
          else
            (by rw [show i = 799 by omega]; exact case10NBound_799_ok)
        else
          if h : i < 801 then
            (by rw [show i = 800 by omega]; exact case10NBound_800_ok)
          else
            (by rw [show i = 801 by omega]; exact case10NBound_801_ok)
    else
      if h : i < 806 then
        if h : i < 804 then
          if h : i < 803 then
            (by rw [show i = 802 by omega]; exact case10NBound_802_ok)
          else
            (by rw [show i = 803 by omega]; exact case10NBound_803_ok)
        else
          if h : i < 805 then
            (by rw [show i = 804 by omega]; exact case10NBound_804_ok)
          else
            (by rw [show i = 805 by omega]; exact case10NBound_805_ok)
      else
        if h : i < 808 then
          if h : i < 807 then
            (by rw [show i = 806 by omega]; exact case10NBound_806_ok)
          else
            (by rw [show i = 807 by omega]; exact case10NBound_807_ok)
        else
          if h : i < 809 then
            (by rw [show i = 808 by omega]; exact case10NBound_808_ok)
          else
            (by rw [show i = 809 by omega]; exact case10NBound_809_ok)
else
  if h : i < 825 then
    if h : i < 817 then
      if h : i < 813 then
        if h : i < 811 then
          (by rw [show i = 810 by omega]; exact case10NBound_810_ok)
        else
          if h : i < 812 then
            (by rw [show i = 811 by omega]; exact case10NBound_811_ok)
          else
            (by rw [show i = 812 by omega]; exact case10NBound_812_ok)
      else
        if h : i < 815 then
          if h : i < 814 then
            (by rw [show i = 813 by omega]; exact case10NBound_813_ok)
          else
            (by rw [show i = 814 by omega]; exact case10NBound_814_ok)
        else
          if h : i < 816 then
            (by rw [show i = 815 by omega]; exact case10NBound_815_ok)
          else
            (by rw [show i = 816 by omega]; exact case10NBound_816_ok)
    else
      if h : i < 821 then
        if h : i < 819 then
          if h : i < 818 then
            (by rw [show i = 817 by omega]; exact case10NBound_817_ok)
          else
            (by rw [show i = 818 by omega]; exact case10NBound_818_ok)
        else
          if h : i < 820 then
            (by rw [show i = 819 by omega]; exact case10NBound_819_ok)
          else
            (by rw [show i = 820 by omega]; exact case10NBound_820_ok)
      else
        if h : i < 823 then
          if h : i < 822 then
            (by rw [show i = 821 by omega]; exact case10NBound_821_ok)
          else
            (by rw [show i = 822 by omega]; exact case10NBound_822_ok)
        else
          if h : i < 824 then
            (by rw [show i = 823 by omega]; exact case10NBound_823_ok)
          else
            (by rw [show i = 824 by omega]; exact case10NBound_824_ok)
  else
    if h : i < 832 then
      if h : i < 828 then
        if h : i < 826 then
          (by rw [show i = 825 by omega]; exact case10NBound_825_ok)
        else
          if h : i < 827 then
            (by rw [show i = 826 by omega]; exact case10NBound_826_ok)
          else
            (by rw [show i = 827 by omega]; exact case10NBound_827_ok)
      else
        if h : i < 830 then
          if h : i < 829 then
            (by rw [show i = 828 by omega]; exact case10NBound_828_ok)
          else
            (by rw [show i = 829 by omega]; exact case10NBound_829_ok)
        else
          if h : i < 831 then
            (by rw [show i = 830 by omega]; exact case10NBound_830_ok)
          else
            (by rw [show i = 831 by omega]; exact case10NBound_831_ok)
    else
      if h : i < 836 then
        if h : i < 834 then
          if h : i < 833 then
            (by rw [show i = 832 by omega]; exact case10NBound_832_ok)
          else
            (by rw [show i = 833 by omega]; exact case10NBound_833_ok)
        else
          if h : i < 835 then
            (by rw [show i = 834 by omega]; exact case10NBound_834_ok)
          else
            (by rw [show i = 835 by omega]; exact case10NBound_835_ok)
      else
        if h : i < 838 then
          if h : i < 837 then
            (by rw [show i = 836 by omega]; exact case10NBound_836_ok)
          else
            (by rw [show i = 837 by omega]; exact case10NBound_837_ok)
        else
          if h : i < 839 then
            (by rw [show i = 838 by omega]; exact case10NBound_838_ok)
          else
            (by rw [show i = 839 by omega]; exact case10NBound_839_ok)

private theorem case10MRow_bind_c13 (i : ℕ) (h1 : 780 ≤ i) (h2 : i < 840) :
    case10MRows_13.getD (i - 780) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 810 then
  if h : i < 795 then
    if h : i < 787 then
      if h : i < 783 then
        if h : i < 781 then
          (by rw [show i = 780 by omega]; exact case10MRow_780_bind)
        else
          if h : i < 782 then
            (by rw [show i = 781 by omega]; exact case10MRow_781_bind)
          else
            (by rw [show i = 782 by omega]; exact case10MRow_782_bind)
      else
        if h : i < 785 then
          if h : i < 784 then
            (by rw [show i = 783 by omega]; exact case10MRow_783_bind)
          else
            (by rw [show i = 784 by omega]; exact case10MRow_784_bind)
        else
          if h : i < 786 then
            (by rw [show i = 785 by omega]; exact case10MRow_785_bind)
          else
            (by rw [show i = 786 by omega]; exact case10MRow_786_bind)
    else
      if h : i < 791 then
        if h : i < 789 then
          if h : i < 788 then
            (by rw [show i = 787 by omega]; exact case10MRow_787_bind)
          else
            (by rw [show i = 788 by omega]; exact case10MRow_788_bind)
        else
          if h : i < 790 then
            (by rw [show i = 789 by omega]; exact case10MRow_789_bind)
          else
            (by rw [show i = 790 by omega]; exact case10MRow_790_bind)
      else
        if h : i < 793 then
          if h : i < 792 then
            (by rw [show i = 791 by omega]; exact case10MRow_791_bind)
          else
            (by rw [show i = 792 by omega]; exact case10MRow_792_bind)
        else
          if h : i < 794 then
            (by rw [show i = 793 by omega]; exact case10MRow_793_bind)
          else
            (by rw [show i = 794 by omega]; exact case10MRow_794_bind)
  else
    if h : i < 802 then
      if h : i < 798 then
        if h : i < 796 then
          (by rw [show i = 795 by omega]; exact case10MRow_795_bind)
        else
          if h : i < 797 then
            (by rw [show i = 796 by omega]; exact case10MRow_796_bind)
          else
            (by rw [show i = 797 by omega]; exact case10MRow_797_bind)
      else
        if h : i < 800 then
          if h : i < 799 then
            (by rw [show i = 798 by omega]; exact case10MRow_798_bind)
          else
            (by rw [show i = 799 by omega]; exact case10MRow_799_bind)
        else
          if h : i < 801 then
            (by rw [show i = 800 by omega]; exact case10MRow_800_bind)
          else
            (by rw [show i = 801 by omega]; exact case10MRow_801_bind)
    else
      if h : i < 806 then
        if h : i < 804 then
          if h : i < 803 then
            (by rw [show i = 802 by omega]; exact case10MRow_802_bind)
          else
            (by rw [show i = 803 by omega]; exact case10MRow_803_bind)
        else
          if h : i < 805 then
            (by rw [show i = 804 by omega]; exact case10MRow_804_bind)
          else
            (by rw [show i = 805 by omega]; exact case10MRow_805_bind)
      else
        if h : i < 808 then
          if h : i < 807 then
            (by rw [show i = 806 by omega]; exact case10MRow_806_bind)
          else
            (by rw [show i = 807 by omega]; exact case10MRow_807_bind)
        else
          if h : i < 809 then
            (by rw [show i = 808 by omega]; exact case10MRow_808_bind)
          else
            (by rw [show i = 809 by omega]; exact case10MRow_809_bind)
else
  if h : i < 825 then
    if h : i < 817 then
      if h : i < 813 then
        if h : i < 811 then
          (by rw [show i = 810 by omega]; exact case10MRow_810_bind)
        else
          if h : i < 812 then
            (by rw [show i = 811 by omega]; exact case10MRow_811_bind)
          else
            (by rw [show i = 812 by omega]; exact case10MRow_812_bind)
      else
        if h : i < 815 then
          if h : i < 814 then
            (by rw [show i = 813 by omega]; exact case10MRow_813_bind)
          else
            (by rw [show i = 814 by omega]; exact case10MRow_814_bind)
        else
          if h : i < 816 then
            (by rw [show i = 815 by omega]; exact case10MRow_815_bind)
          else
            (by rw [show i = 816 by omega]; exact case10MRow_816_bind)
    else
      if h : i < 821 then
        if h : i < 819 then
          if h : i < 818 then
            (by rw [show i = 817 by omega]; exact case10MRow_817_bind)
          else
            (by rw [show i = 818 by omega]; exact case10MRow_818_bind)
        else
          if h : i < 820 then
            (by rw [show i = 819 by omega]; exact case10MRow_819_bind)
          else
            (by rw [show i = 820 by omega]; exact case10MRow_820_bind)
      else
        if h : i < 823 then
          if h : i < 822 then
            (by rw [show i = 821 by omega]; exact case10MRow_821_bind)
          else
            (by rw [show i = 822 by omega]; exact case10MRow_822_bind)
        else
          if h : i < 824 then
            (by rw [show i = 823 by omega]; exact case10MRow_823_bind)
          else
            (by rw [show i = 824 by omega]; exact case10MRow_824_bind)
  else
    if h : i < 832 then
      if h : i < 828 then
        if h : i < 826 then
          (by rw [show i = 825 by omega]; exact case10MRow_825_bind)
        else
          if h : i < 827 then
            (by rw [show i = 826 by omega]; exact case10MRow_826_bind)
          else
            (by rw [show i = 827 by omega]; exact case10MRow_827_bind)
      else
        if h : i < 830 then
          if h : i < 829 then
            (by rw [show i = 828 by omega]; exact case10MRow_828_bind)
          else
            (by rw [show i = 829 by omega]; exact case10MRow_829_bind)
        else
          if h : i < 831 then
            (by rw [show i = 830 by omega]; exact case10MRow_830_bind)
          else
            (by rw [show i = 831 by omega]; exact case10MRow_831_bind)
    else
      if h : i < 836 then
        if h : i < 834 then
          if h : i < 833 then
            (by rw [show i = 832 by omega]; exact case10MRow_832_bind)
          else
            (by rw [show i = 833 by omega]; exact case10MRow_833_bind)
        else
          if h : i < 835 then
            (by rw [show i = 834 by omega]; exact case10MRow_834_bind)
          else
            (by rw [show i = 835 by omega]; exact case10MRow_835_bind)
      else
        if h : i < 838 then
          if h : i < 837 then
            (by rw [show i = 836 by omega]; exact case10MRow_836_bind)
          else
            (by rw [show i = 837 by omega]; exact case10MRow_837_bind)
        else
          if h : i < 839 then
            (by rw [show i = 838 by omega]; exact case10MRow_838_bind)
          else
            (by rw [show i = 839 by omega]; exact case10MRow_839_bind)

private theorem case10Row_ok_c13 (i : ℕ) (h1 : 780 ≤ i) (h2 : i < 840) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_13.getD (i - 780) []) case10NPacked) = true := by
  exact if h : i < 810 then
  if h : i < 795 then
    if h : i < 787 then
      if h : i < 783 then
        if h : i < 781 then
          (by rw [show i = 780 by omega]; exact case10Row_780_ok)
        else
          if h : i < 782 then
            (by rw [show i = 781 by omega]; exact case10Row_781_ok)
          else
            (by rw [show i = 782 by omega]; exact case10Row_782_ok)
      else
        if h : i < 785 then
          if h : i < 784 then
            (by rw [show i = 783 by omega]; exact case10Row_783_ok)
          else
            (by rw [show i = 784 by omega]; exact case10Row_784_ok)
        else
          if h : i < 786 then
            (by rw [show i = 785 by omega]; exact case10Row_785_ok)
          else
            (by rw [show i = 786 by omega]; exact case10Row_786_ok)
    else
      if h : i < 791 then
        if h : i < 789 then
          if h : i < 788 then
            (by rw [show i = 787 by omega]; exact case10Row_787_ok)
          else
            (by rw [show i = 788 by omega]; exact case10Row_788_ok)
        else
          if h : i < 790 then
            (by rw [show i = 789 by omega]; exact case10Row_789_ok)
          else
            (by rw [show i = 790 by omega]; exact case10Row_790_ok)
      else
        if h : i < 793 then
          if h : i < 792 then
            (by rw [show i = 791 by omega]; exact case10Row_791_ok)
          else
            (by rw [show i = 792 by omega]; exact case10Row_792_ok)
        else
          if h : i < 794 then
            (by rw [show i = 793 by omega]; exact case10Row_793_ok)
          else
            (by rw [show i = 794 by omega]; exact case10Row_794_ok)
  else
    if h : i < 802 then
      if h : i < 798 then
        if h : i < 796 then
          (by rw [show i = 795 by omega]; exact case10Row_795_ok)
        else
          if h : i < 797 then
            (by rw [show i = 796 by omega]; exact case10Row_796_ok)
          else
            (by rw [show i = 797 by omega]; exact case10Row_797_ok)
      else
        if h : i < 800 then
          if h : i < 799 then
            (by rw [show i = 798 by omega]; exact case10Row_798_ok)
          else
            (by rw [show i = 799 by omega]; exact case10Row_799_ok)
        else
          if h : i < 801 then
            (by rw [show i = 800 by omega]; exact case10Row_800_ok)
          else
            (by rw [show i = 801 by omega]; exact case10Row_801_ok)
    else
      if h : i < 806 then
        if h : i < 804 then
          if h : i < 803 then
            (by rw [show i = 802 by omega]; exact case10Row_802_ok)
          else
            (by rw [show i = 803 by omega]; exact case10Row_803_ok)
        else
          if h : i < 805 then
            (by rw [show i = 804 by omega]; exact case10Row_804_ok)
          else
            (by rw [show i = 805 by omega]; exact case10Row_805_ok)
      else
        if h : i < 808 then
          if h : i < 807 then
            (by rw [show i = 806 by omega]; exact case10Row_806_ok)
          else
            (by rw [show i = 807 by omega]; exact case10Row_807_ok)
        else
          if h : i < 809 then
            (by rw [show i = 808 by omega]; exact case10Row_808_ok)
          else
            (by rw [show i = 809 by omega]; exact case10Row_809_ok)
else
  if h : i < 825 then
    if h : i < 817 then
      if h : i < 813 then
        if h : i < 811 then
          (by rw [show i = 810 by omega]; exact case10Row_810_ok)
        else
          if h : i < 812 then
            (by rw [show i = 811 by omega]; exact case10Row_811_ok)
          else
            (by rw [show i = 812 by omega]; exact case10Row_812_ok)
      else
        if h : i < 815 then
          if h : i < 814 then
            (by rw [show i = 813 by omega]; exact case10Row_813_ok)
          else
            (by rw [show i = 814 by omega]; exact case10Row_814_ok)
        else
          if h : i < 816 then
            (by rw [show i = 815 by omega]; exact case10Row_815_ok)
          else
            (by rw [show i = 816 by omega]; exact case10Row_816_ok)
    else
      if h : i < 821 then
        if h : i < 819 then
          if h : i < 818 then
            (by rw [show i = 817 by omega]; exact case10Row_817_ok)
          else
            (by rw [show i = 818 by omega]; exact case10Row_818_ok)
        else
          if h : i < 820 then
            (by rw [show i = 819 by omega]; exact case10Row_819_ok)
          else
            (by rw [show i = 820 by omega]; exact case10Row_820_ok)
      else
        if h : i < 823 then
          if h : i < 822 then
            (by rw [show i = 821 by omega]; exact case10Row_821_ok)
          else
            (by rw [show i = 822 by omega]; exact case10Row_822_ok)
        else
          if h : i < 824 then
            (by rw [show i = 823 by omega]; exact case10Row_823_ok)
          else
            (by rw [show i = 824 by omega]; exact case10Row_824_ok)
  else
    if h : i < 832 then
      if h : i < 828 then
        if h : i < 826 then
          (by rw [show i = 825 by omega]; exact case10Row_825_ok)
        else
          if h : i < 827 then
            (by rw [show i = 826 by omega]; exact case10Row_826_ok)
          else
            (by rw [show i = 827 by omega]; exact case10Row_827_ok)
      else
        if h : i < 830 then
          if h : i < 829 then
            (by rw [show i = 828 by omega]; exact case10Row_828_ok)
          else
            (by rw [show i = 829 by omega]; exact case10Row_829_ok)
        else
          if h : i < 831 then
            (by rw [show i = 830 by omega]; exact case10Row_830_ok)
          else
            (by rw [show i = 831 by omega]; exact case10Row_831_ok)
    else
      if h : i < 836 then
        if h : i < 834 then
          if h : i < 833 then
            (by rw [show i = 832 by omega]; exact case10Row_832_ok)
          else
            (by rw [show i = 833 by omega]; exact case10Row_833_ok)
        else
          if h : i < 835 then
            (by rw [show i = 834 by omega]; exact case10Row_834_ok)
          else
            (by rw [show i = 835 by omega]; exact case10Row_835_ok)
      else
        if h : i < 838 then
          if h : i < 837 then
            (by rw [show i = 836 by omega]; exact case10Row_836_ok)
          else
            (by rw [show i = 837 by omega]; exact case10Row_837_ok)
        else
          if h : i < 839 then
            (by rw [show i = 838 by omega]; exact case10Row_838_ok)
          else
            (by rw [show i = 839 by omega]; exact case10Row_839_ok)

private theorem case10NBound_c14 (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 900) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 870 then
  if h : i < 855 then
    if h : i < 847 then
      if h : i < 843 then
        if h : i < 841 then
          (by rw [show i = 840 by omega]; exact case10NBound_840_ok)
        else
          if h : i < 842 then
            (by rw [show i = 841 by omega]; exact case10NBound_841_ok)
          else
            (by rw [show i = 842 by omega]; exact case10NBound_842_ok)
      else
        if h : i < 845 then
          if h : i < 844 then
            (by rw [show i = 843 by omega]; exact case10NBound_843_ok)
          else
            (by rw [show i = 844 by omega]; exact case10NBound_844_ok)
        else
          if h : i < 846 then
            (by rw [show i = 845 by omega]; exact case10NBound_845_ok)
          else
            (by rw [show i = 846 by omega]; exact case10NBound_846_ok)
    else
      if h : i < 851 then
        if h : i < 849 then
          if h : i < 848 then
            (by rw [show i = 847 by omega]; exact case10NBound_847_ok)
          else
            (by rw [show i = 848 by omega]; exact case10NBound_848_ok)
        else
          if h : i < 850 then
            (by rw [show i = 849 by omega]; exact case10NBound_849_ok)
          else
            (by rw [show i = 850 by omega]; exact case10NBound_850_ok)
      else
        if h : i < 853 then
          if h : i < 852 then
            (by rw [show i = 851 by omega]; exact case10NBound_851_ok)
          else
            (by rw [show i = 852 by omega]; exact case10NBound_852_ok)
        else
          if h : i < 854 then
            (by rw [show i = 853 by omega]; exact case10NBound_853_ok)
          else
            (by rw [show i = 854 by omega]; exact case10NBound_854_ok)
  else
    if h : i < 862 then
      if h : i < 858 then
        if h : i < 856 then
          (by rw [show i = 855 by omega]; exact case10NBound_855_ok)
        else
          if h : i < 857 then
            (by rw [show i = 856 by omega]; exact case10NBound_856_ok)
          else
            (by rw [show i = 857 by omega]; exact case10NBound_857_ok)
      else
        if h : i < 860 then
          if h : i < 859 then
            (by rw [show i = 858 by omega]; exact case10NBound_858_ok)
          else
            (by rw [show i = 859 by omega]; exact case10NBound_859_ok)
        else
          if h : i < 861 then
            (by rw [show i = 860 by omega]; exact case10NBound_860_ok)
          else
            (by rw [show i = 861 by omega]; exact case10NBound_861_ok)
    else
      if h : i < 866 then
        if h : i < 864 then
          if h : i < 863 then
            (by rw [show i = 862 by omega]; exact case10NBound_862_ok)
          else
            (by rw [show i = 863 by omega]; exact case10NBound_863_ok)
        else
          if h : i < 865 then
            (by rw [show i = 864 by omega]; exact case10NBound_864_ok)
          else
            (by rw [show i = 865 by omega]; exact case10NBound_865_ok)
      else
        if h : i < 868 then
          if h : i < 867 then
            (by rw [show i = 866 by omega]; exact case10NBound_866_ok)
          else
            (by rw [show i = 867 by omega]; exact case10NBound_867_ok)
        else
          if h : i < 869 then
            (by rw [show i = 868 by omega]; exact case10NBound_868_ok)
          else
            (by rw [show i = 869 by omega]; exact case10NBound_869_ok)
else
  if h : i < 885 then
    if h : i < 877 then
      if h : i < 873 then
        if h : i < 871 then
          (by rw [show i = 870 by omega]; exact case10NBound_870_ok)
        else
          if h : i < 872 then
            (by rw [show i = 871 by omega]; exact case10NBound_871_ok)
          else
            (by rw [show i = 872 by omega]; exact case10NBound_872_ok)
      else
        if h : i < 875 then
          if h : i < 874 then
            (by rw [show i = 873 by omega]; exact case10NBound_873_ok)
          else
            (by rw [show i = 874 by omega]; exact case10NBound_874_ok)
        else
          if h : i < 876 then
            (by rw [show i = 875 by omega]; exact case10NBound_875_ok)
          else
            (by rw [show i = 876 by omega]; exact case10NBound_876_ok)
    else
      if h : i < 881 then
        if h : i < 879 then
          if h : i < 878 then
            (by rw [show i = 877 by omega]; exact case10NBound_877_ok)
          else
            (by rw [show i = 878 by omega]; exact case10NBound_878_ok)
        else
          if h : i < 880 then
            (by rw [show i = 879 by omega]; exact case10NBound_879_ok)
          else
            (by rw [show i = 880 by omega]; exact case10NBound_880_ok)
      else
        if h : i < 883 then
          if h : i < 882 then
            (by rw [show i = 881 by omega]; exact case10NBound_881_ok)
          else
            (by rw [show i = 882 by omega]; exact case10NBound_882_ok)
        else
          if h : i < 884 then
            (by rw [show i = 883 by omega]; exact case10NBound_883_ok)
          else
            (by rw [show i = 884 by omega]; exact case10NBound_884_ok)
  else
    if h : i < 892 then
      if h : i < 888 then
        if h : i < 886 then
          (by rw [show i = 885 by omega]; exact case10NBound_885_ok)
        else
          if h : i < 887 then
            (by rw [show i = 886 by omega]; exact case10NBound_886_ok)
          else
            (by rw [show i = 887 by omega]; exact case10NBound_887_ok)
      else
        if h : i < 890 then
          if h : i < 889 then
            (by rw [show i = 888 by omega]; exact case10NBound_888_ok)
          else
            (by rw [show i = 889 by omega]; exact case10NBound_889_ok)
        else
          if h : i < 891 then
            (by rw [show i = 890 by omega]; exact case10NBound_890_ok)
          else
            (by rw [show i = 891 by omega]; exact case10NBound_891_ok)
    else
      if h : i < 896 then
        if h : i < 894 then
          if h : i < 893 then
            (by rw [show i = 892 by omega]; exact case10NBound_892_ok)
          else
            (by rw [show i = 893 by omega]; exact case10NBound_893_ok)
        else
          if h : i < 895 then
            (by rw [show i = 894 by omega]; exact case10NBound_894_ok)
          else
            (by rw [show i = 895 by omega]; exact case10NBound_895_ok)
      else
        if h : i < 898 then
          if h : i < 897 then
            (by rw [show i = 896 by omega]; exact case10NBound_896_ok)
          else
            (by rw [show i = 897 by omega]; exact case10NBound_897_ok)
        else
          if h : i < 899 then
            (by rw [show i = 898 by omega]; exact case10NBound_898_ok)
          else
            (by rw [show i = 899 by omega]; exact case10NBound_899_ok)

private theorem case10MRow_bind_c14 (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 900) :
    case10MRows_14.getD (i - 840) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 870 then
  if h : i < 855 then
    if h : i < 847 then
      if h : i < 843 then
        if h : i < 841 then
          (by rw [show i = 840 by omega]; exact case10MRow_840_bind)
        else
          if h : i < 842 then
            (by rw [show i = 841 by omega]; exact case10MRow_841_bind)
          else
            (by rw [show i = 842 by omega]; exact case10MRow_842_bind)
      else
        if h : i < 845 then
          if h : i < 844 then
            (by rw [show i = 843 by omega]; exact case10MRow_843_bind)
          else
            (by rw [show i = 844 by omega]; exact case10MRow_844_bind)
        else
          if h : i < 846 then
            (by rw [show i = 845 by omega]; exact case10MRow_845_bind)
          else
            (by rw [show i = 846 by omega]; exact case10MRow_846_bind)
    else
      if h : i < 851 then
        if h : i < 849 then
          if h : i < 848 then
            (by rw [show i = 847 by omega]; exact case10MRow_847_bind)
          else
            (by rw [show i = 848 by omega]; exact case10MRow_848_bind)
        else
          if h : i < 850 then
            (by rw [show i = 849 by omega]; exact case10MRow_849_bind)
          else
            (by rw [show i = 850 by omega]; exact case10MRow_850_bind)
      else
        if h : i < 853 then
          if h : i < 852 then
            (by rw [show i = 851 by omega]; exact case10MRow_851_bind)
          else
            (by rw [show i = 852 by omega]; exact case10MRow_852_bind)
        else
          if h : i < 854 then
            (by rw [show i = 853 by omega]; exact case10MRow_853_bind)
          else
            (by rw [show i = 854 by omega]; exact case10MRow_854_bind)
  else
    if h : i < 862 then
      if h : i < 858 then
        if h : i < 856 then
          (by rw [show i = 855 by omega]; exact case10MRow_855_bind)
        else
          if h : i < 857 then
            (by rw [show i = 856 by omega]; exact case10MRow_856_bind)
          else
            (by rw [show i = 857 by omega]; exact case10MRow_857_bind)
      else
        if h : i < 860 then
          if h : i < 859 then
            (by rw [show i = 858 by omega]; exact case10MRow_858_bind)
          else
            (by rw [show i = 859 by omega]; exact case10MRow_859_bind)
        else
          if h : i < 861 then
            (by rw [show i = 860 by omega]; exact case10MRow_860_bind)
          else
            (by rw [show i = 861 by omega]; exact case10MRow_861_bind)
    else
      if h : i < 866 then
        if h : i < 864 then
          if h : i < 863 then
            (by rw [show i = 862 by omega]; exact case10MRow_862_bind)
          else
            (by rw [show i = 863 by omega]; exact case10MRow_863_bind)
        else
          if h : i < 865 then
            (by rw [show i = 864 by omega]; exact case10MRow_864_bind)
          else
            (by rw [show i = 865 by omega]; exact case10MRow_865_bind)
      else
        if h : i < 868 then
          if h : i < 867 then
            (by rw [show i = 866 by omega]; exact case10MRow_866_bind)
          else
            (by rw [show i = 867 by omega]; exact case10MRow_867_bind)
        else
          if h : i < 869 then
            (by rw [show i = 868 by omega]; exact case10MRow_868_bind)
          else
            (by rw [show i = 869 by omega]; exact case10MRow_869_bind)
else
  if h : i < 885 then
    if h : i < 877 then
      if h : i < 873 then
        if h : i < 871 then
          (by rw [show i = 870 by omega]; exact case10MRow_870_bind)
        else
          if h : i < 872 then
            (by rw [show i = 871 by omega]; exact case10MRow_871_bind)
          else
            (by rw [show i = 872 by omega]; exact case10MRow_872_bind)
      else
        if h : i < 875 then
          if h : i < 874 then
            (by rw [show i = 873 by omega]; exact case10MRow_873_bind)
          else
            (by rw [show i = 874 by omega]; exact case10MRow_874_bind)
        else
          if h : i < 876 then
            (by rw [show i = 875 by omega]; exact case10MRow_875_bind)
          else
            (by rw [show i = 876 by omega]; exact case10MRow_876_bind)
    else
      if h : i < 881 then
        if h : i < 879 then
          if h : i < 878 then
            (by rw [show i = 877 by omega]; exact case10MRow_877_bind)
          else
            (by rw [show i = 878 by omega]; exact case10MRow_878_bind)
        else
          if h : i < 880 then
            (by rw [show i = 879 by omega]; exact case10MRow_879_bind)
          else
            (by rw [show i = 880 by omega]; exact case10MRow_880_bind)
      else
        if h : i < 883 then
          if h : i < 882 then
            (by rw [show i = 881 by omega]; exact case10MRow_881_bind)
          else
            (by rw [show i = 882 by omega]; exact case10MRow_882_bind)
        else
          if h : i < 884 then
            (by rw [show i = 883 by omega]; exact case10MRow_883_bind)
          else
            (by rw [show i = 884 by omega]; exact case10MRow_884_bind)
  else
    if h : i < 892 then
      if h : i < 888 then
        if h : i < 886 then
          (by rw [show i = 885 by omega]; exact case10MRow_885_bind)
        else
          if h : i < 887 then
            (by rw [show i = 886 by omega]; exact case10MRow_886_bind)
          else
            (by rw [show i = 887 by omega]; exact case10MRow_887_bind)
      else
        if h : i < 890 then
          if h : i < 889 then
            (by rw [show i = 888 by omega]; exact case10MRow_888_bind)
          else
            (by rw [show i = 889 by omega]; exact case10MRow_889_bind)
        else
          if h : i < 891 then
            (by rw [show i = 890 by omega]; exact case10MRow_890_bind)
          else
            (by rw [show i = 891 by omega]; exact case10MRow_891_bind)
    else
      if h : i < 896 then
        if h : i < 894 then
          if h : i < 893 then
            (by rw [show i = 892 by omega]; exact case10MRow_892_bind)
          else
            (by rw [show i = 893 by omega]; exact case10MRow_893_bind)
        else
          if h : i < 895 then
            (by rw [show i = 894 by omega]; exact case10MRow_894_bind)
          else
            (by rw [show i = 895 by omega]; exact case10MRow_895_bind)
      else
        if h : i < 898 then
          if h : i < 897 then
            (by rw [show i = 896 by omega]; exact case10MRow_896_bind)
          else
            (by rw [show i = 897 by omega]; exact case10MRow_897_bind)
        else
          if h : i < 899 then
            (by rw [show i = 898 by omega]; exact case10MRow_898_bind)
          else
            (by rw [show i = 899 by omega]; exact case10MRow_899_bind)

private theorem case10Row_ok_c14 (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 900) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_14.getD (i - 840) []) case10NPacked) = true := by
  exact if h : i < 870 then
  if h : i < 855 then
    if h : i < 847 then
      if h : i < 843 then
        if h : i < 841 then
          (by rw [show i = 840 by omega]; exact case10Row_840_ok)
        else
          if h : i < 842 then
            (by rw [show i = 841 by omega]; exact case10Row_841_ok)
          else
            (by rw [show i = 842 by omega]; exact case10Row_842_ok)
      else
        if h : i < 845 then
          if h : i < 844 then
            (by rw [show i = 843 by omega]; exact case10Row_843_ok)
          else
            (by rw [show i = 844 by omega]; exact case10Row_844_ok)
        else
          if h : i < 846 then
            (by rw [show i = 845 by omega]; exact case10Row_845_ok)
          else
            (by rw [show i = 846 by omega]; exact case10Row_846_ok)
    else
      if h : i < 851 then
        if h : i < 849 then
          if h : i < 848 then
            (by rw [show i = 847 by omega]; exact case10Row_847_ok)
          else
            (by rw [show i = 848 by omega]; exact case10Row_848_ok)
        else
          if h : i < 850 then
            (by rw [show i = 849 by omega]; exact case10Row_849_ok)
          else
            (by rw [show i = 850 by omega]; exact case10Row_850_ok)
      else
        if h : i < 853 then
          if h : i < 852 then
            (by rw [show i = 851 by omega]; exact case10Row_851_ok)
          else
            (by rw [show i = 852 by omega]; exact case10Row_852_ok)
        else
          if h : i < 854 then
            (by rw [show i = 853 by omega]; exact case10Row_853_ok)
          else
            (by rw [show i = 854 by omega]; exact case10Row_854_ok)
  else
    if h : i < 862 then
      if h : i < 858 then
        if h : i < 856 then
          (by rw [show i = 855 by omega]; exact case10Row_855_ok)
        else
          if h : i < 857 then
            (by rw [show i = 856 by omega]; exact case10Row_856_ok)
          else
            (by rw [show i = 857 by omega]; exact case10Row_857_ok)
      else
        if h : i < 860 then
          if h : i < 859 then
            (by rw [show i = 858 by omega]; exact case10Row_858_ok)
          else
            (by rw [show i = 859 by omega]; exact case10Row_859_ok)
        else
          if h : i < 861 then
            (by rw [show i = 860 by omega]; exact case10Row_860_ok)
          else
            (by rw [show i = 861 by omega]; exact case10Row_861_ok)
    else
      if h : i < 866 then
        if h : i < 864 then
          if h : i < 863 then
            (by rw [show i = 862 by omega]; exact case10Row_862_ok)
          else
            (by rw [show i = 863 by omega]; exact case10Row_863_ok)
        else
          if h : i < 865 then
            (by rw [show i = 864 by omega]; exact case10Row_864_ok)
          else
            (by rw [show i = 865 by omega]; exact case10Row_865_ok)
      else
        if h : i < 868 then
          if h : i < 867 then
            (by rw [show i = 866 by omega]; exact case10Row_866_ok)
          else
            (by rw [show i = 867 by omega]; exact case10Row_867_ok)
        else
          if h : i < 869 then
            (by rw [show i = 868 by omega]; exact case10Row_868_ok)
          else
            (by rw [show i = 869 by omega]; exact case10Row_869_ok)
else
  if h : i < 885 then
    if h : i < 877 then
      if h : i < 873 then
        if h : i < 871 then
          (by rw [show i = 870 by omega]; exact case10Row_870_ok)
        else
          if h : i < 872 then
            (by rw [show i = 871 by omega]; exact case10Row_871_ok)
          else
            (by rw [show i = 872 by omega]; exact case10Row_872_ok)
      else
        if h : i < 875 then
          if h : i < 874 then
            (by rw [show i = 873 by omega]; exact case10Row_873_ok)
          else
            (by rw [show i = 874 by omega]; exact case10Row_874_ok)
        else
          if h : i < 876 then
            (by rw [show i = 875 by omega]; exact case10Row_875_ok)
          else
            (by rw [show i = 876 by omega]; exact case10Row_876_ok)
    else
      if h : i < 881 then
        if h : i < 879 then
          if h : i < 878 then
            (by rw [show i = 877 by omega]; exact case10Row_877_ok)
          else
            (by rw [show i = 878 by omega]; exact case10Row_878_ok)
        else
          if h : i < 880 then
            (by rw [show i = 879 by omega]; exact case10Row_879_ok)
          else
            (by rw [show i = 880 by omega]; exact case10Row_880_ok)
      else
        if h : i < 883 then
          if h : i < 882 then
            (by rw [show i = 881 by omega]; exact case10Row_881_ok)
          else
            (by rw [show i = 882 by omega]; exact case10Row_882_ok)
        else
          if h : i < 884 then
            (by rw [show i = 883 by omega]; exact case10Row_883_ok)
          else
            (by rw [show i = 884 by omega]; exact case10Row_884_ok)
  else
    if h : i < 892 then
      if h : i < 888 then
        if h : i < 886 then
          (by rw [show i = 885 by omega]; exact case10Row_885_ok)
        else
          if h : i < 887 then
            (by rw [show i = 886 by omega]; exact case10Row_886_ok)
          else
            (by rw [show i = 887 by omega]; exact case10Row_887_ok)
      else
        if h : i < 890 then
          if h : i < 889 then
            (by rw [show i = 888 by omega]; exact case10Row_888_ok)
          else
            (by rw [show i = 889 by omega]; exact case10Row_889_ok)
        else
          if h : i < 891 then
            (by rw [show i = 890 by omega]; exact case10Row_890_ok)
          else
            (by rw [show i = 891 by omega]; exact case10Row_891_ok)
    else
      if h : i < 896 then
        if h : i < 894 then
          if h : i < 893 then
            (by rw [show i = 892 by omega]; exact case10Row_892_ok)
          else
            (by rw [show i = 893 by omega]; exact case10Row_893_ok)
        else
          if h : i < 895 then
            (by rw [show i = 894 by omega]; exact case10Row_894_ok)
          else
            (by rw [show i = 895 by omega]; exact case10Row_895_ok)
      else
        if h : i < 898 then
          if h : i < 897 then
            (by rw [show i = 896 by omega]; exact case10Row_896_ok)
          else
            (by rw [show i = 897 by omega]; exact case10Row_897_ok)
        else
          if h : i < 899 then
            (by rw [show i = 898 by omega]; exact case10Row_898_ok)
          else
            (by rw [show i = 899 by omega]; exact case10Row_899_ok)

private theorem case10NBound_c15 (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 960) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 930 then
  if h : i < 915 then
    if h : i < 907 then
      if h : i < 903 then
        if h : i < 901 then
          (by rw [show i = 900 by omega]; exact case10NBound_900_ok)
        else
          if h : i < 902 then
            (by rw [show i = 901 by omega]; exact case10NBound_901_ok)
          else
            (by rw [show i = 902 by omega]; exact case10NBound_902_ok)
      else
        if h : i < 905 then
          if h : i < 904 then
            (by rw [show i = 903 by omega]; exact case10NBound_903_ok)
          else
            (by rw [show i = 904 by omega]; exact case10NBound_904_ok)
        else
          if h : i < 906 then
            (by rw [show i = 905 by omega]; exact case10NBound_905_ok)
          else
            (by rw [show i = 906 by omega]; exact case10NBound_906_ok)
    else
      if h : i < 911 then
        if h : i < 909 then
          if h : i < 908 then
            (by rw [show i = 907 by omega]; exact case10NBound_907_ok)
          else
            (by rw [show i = 908 by omega]; exact case10NBound_908_ok)
        else
          if h : i < 910 then
            (by rw [show i = 909 by omega]; exact case10NBound_909_ok)
          else
            (by rw [show i = 910 by omega]; exact case10NBound_910_ok)
      else
        if h : i < 913 then
          if h : i < 912 then
            (by rw [show i = 911 by omega]; exact case10NBound_911_ok)
          else
            (by rw [show i = 912 by omega]; exact case10NBound_912_ok)
        else
          if h : i < 914 then
            (by rw [show i = 913 by omega]; exact case10NBound_913_ok)
          else
            (by rw [show i = 914 by omega]; exact case10NBound_914_ok)
  else
    if h : i < 922 then
      if h : i < 918 then
        if h : i < 916 then
          (by rw [show i = 915 by omega]; exact case10NBound_915_ok)
        else
          if h : i < 917 then
            (by rw [show i = 916 by omega]; exact case10NBound_916_ok)
          else
            (by rw [show i = 917 by omega]; exact case10NBound_917_ok)
      else
        if h : i < 920 then
          if h : i < 919 then
            (by rw [show i = 918 by omega]; exact case10NBound_918_ok)
          else
            (by rw [show i = 919 by omega]; exact case10NBound_919_ok)
        else
          if h : i < 921 then
            (by rw [show i = 920 by omega]; exact case10NBound_920_ok)
          else
            (by rw [show i = 921 by omega]; exact case10NBound_921_ok)
    else
      if h : i < 926 then
        if h : i < 924 then
          if h : i < 923 then
            (by rw [show i = 922 by omega]; exact case10NBound_922_ok)
          else
            (by rw [show i = 923 by omega]; exact case10NBound_923_ok)
        else
          if h : i < 925 then
            (by rw [show i = 924 by omega]; exact case10NBound_924_ok)
          else
            (by rw [show i = 925 by omega]; exact case10NBound_925_ok)
      else
        if h : i < 928 then
          if h : i < 927 then
            (by rw [show i = 926 by omega]; exact case10NBound_926_ok)
          else
            (by rw [show i = 927 by omega]; exact case10NBound_927_ok)
        else
          if h : i < 929 then
            (by rw [show i = 928 by omega]; exact case10NBound_928_ok)
          else
            (by rw [show i = 929 by omega]; exact case10NBound_929_ok)
else
  if h : i < 945 then
    if h : i < 937 then
      if h : i < 933 then
        if h : i < 931 then
          (by rw [show i = 930 by omega]; exact case10NBound_930_ok)
        else
          if h : i < 932 then
            (by rw [show i = 931 by omega]; exact case10NBound_931_ok)
          else
            (by rw [show i = 932 by omega]; exact case10NBound_932_ok)
      else
        if h : i < 935 then
          if h : i < 934 then
            (by rw [show i = 933 by omega]; exact case10NBound_933_ok)
          else
            (by rw [show i = 934 by omega]; exact case10NBound_934_ok)
        else
          if h : i < 936 then
            (by rw [show i = 935 by omega]; exact case10NBound_935_ok)
          else
            (by rw [show i = 936 by omega]; exact case10NBound_936_ok)
    else
      if h : i < 941 then
        if h : i < 939 then
          if h : i < 938 then
            (by rw [show i = 937 by omega]; exact case10NBound_937_ok)
          else
            (by rw [show i = 938 by omega]; exact case10NBound_938_ok)
        else
          if h : i < 940 then
            (by rw [show i = 939 by omega]; exact case10NBound_939_ok)
          else
            (by rw [show i = 940 by omega]; exact case10NBound_940_ok)
      else
        if h : i < 943 then
          if h : i < 942 then
            (by rw [show i = 941 by omega]; exact case10NBound_941_ok)
          else
            (by rw [show i = 942 by omega]; exact case10NBound_942_ok)
        else
          if h : i < 944 then
            (by rw [show i = 943 by omega]; exact case10NBound_943_ok)
          else
            (by rw [show i = 944 by omega]; exact case10NBound_944_ok)
  else
    if h : i < 952 then
      if h : i < 948 then
        if h : i < 946 then
          (by rw [show i = 945 by omega]; exact case10NBound_945_ok)
        else
          if h : i < 947 then
            (by rw [show i = 946 by omega]; exact case10NBound_946_ok)
          else
            (by rw [show i = 947 by omega]; exact case10NBound_947_ok)
      else
        if h : i < 950 then
          if h : i < 949 then
            (by rw [show i = 948 by omega]; exact case10NBound_948_ok)
          else
            (by rw [show i = 949 by omega]; exact case10NBound_949_ok)
        else
          if h : i < 951 then
            (by rw [show i = 950 by omega]; exact case10NBound_950_ok)
          else
            (by rw [show i = 951 by omega]; exact case10NBound_951_ok)
    else
      if h : i < 956 then
        if h : i < 954 then
          if h : i < 953 then
            (by rw [show i = 952 by omega]; exact case10NBound_952_ok)
          else
            (by rw [show i = 953 by omega]; exact case10NBound_953_ok)
        else
          if h : i < 955 then
            (by rw [show i = 954 by omega]; exact case10NBound_954_ok)
          else
            (by rw [show i = 955 by omega]; exact case10NBound_955_ok)
      else
        if h : i < 958 then
          if h : i < 957 then
            (by rw [show i = 956 by omega]; exact case10NBound_956_ok)
          else
            (by rw [show i = 957 by omega]; exact case10NBound_957_ok)
        else
          if h : i < 959 then
            (by rw [show i = 958 by omega]; exact case10NBound_958_ok)
          else
            (by rw [show i = 959 by omega]; exact case10NBound_959_ok)

private theorem case10MRow_bind_c15 (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 960) :
    case10MRows_15.getD (i - 900) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 930 then
  if h : i < 915 then
    if h : i < 907 then
      if h : i < 903 then
        if h : i < 901 then
          (by rw [show i = 900 by omega]; exact case10MRow_900_bind)
        else
          if h : i < 902 then
            (by rw [show i = 901 by omega]; exact case10MRow_901_bind)
          else
            (by rw [show i = 902 by omega]; exact case10MRow_902_bind)
      else
        if h : i < 905 then
          if h : i < 904 then
            (by rw [show i = 903 by omega]; exact case10MRow_903_bind)
          else
            (by rw [show i = 904 by omega]; exact case10MRow_904_bind)
        else
          if h : i < 906 then
            (by rw [show i = 905 by omega]; exact case10MRow_905_bind)
          else
            (by rw [show i = 906 by omega]; exact case10MRow_906_bind)
    else
      if h : i < 911 then
        if h : i < 909 then
          if h : i < 908 then
            (by rw [show i = 907 by omega]; exact case10MRow_907_bind)
          else
            (by rw [show i = 908 by omega]; exact case10MRow_908_bind)
        else
          if h : i < 910 then
            (by rw [show i = 909 by omega]; exact case10MRow_909_bind)
          else
            (by rw [show i = 910 by omega]; exact case10MRow_910_bind)
      else
        if h : i < 913 then
          if h : i < 912 then
            (by rw [show i = 911 by omega]; exact case10MRow_911_bind)
          else
            (by rw [show i = 912 by omega]; exact case10MRow_912_bind)
        else
          if h : i < 914 then
            (by rw [show i = 913 by omega]; exact case10MRow_913_bind)
          else
            (by rw [show i = 914 by omega]; exact case10MRow_914_bind)
  else
    if h : i < 922 then
      if h : i < 918 then
        if h : i < 916 then
          (by rw [show i = 915 by omega]; exact case10MRow_915_bind)
        else
          if h : i < 917 then
            (by rw [show i = 916 by omega]; exact case10MRow_916_bind)
          else
            (by rw [show i = 917 by omega]; exact case10MRow_917_bind)
      else
        if h : i < 920 then
          if h : i < 919 then
            (by rw [show i = 918 by omega]; exact case10MRow_918_bind)
          else
            (by rw [show i = 919 by omega]; exact case10MRow_919_bind)
        else
          if h : i < 921 then
            (by rw [show i = 920 by omega]; exact case10MRow_920_bind)
          else
            (by rw [show i = 921 by omega]; exact case10MRow_921_bind)
    else
      if h : i < 926 then
        if h : i < 924 then
          if h : i < 923 then
            (by rw [show i = 922 by omega]; exact case10MRow_922_bind)
          else
            (by rw [show i = 923 by omega]; exact case10MRow_923_bind)
        else
          if h : i < 925 then
            (by rw [show i = 924 by omega]; exact case10MRow_924_bind)
          else
            (by rw [show i = 925 by omega]; exact case10MRow_925_bind)
      else
        if h : i < 928 then
          if h : i < 927 then
            (by rw [show i = 926 by omega]; exact case10MRow_926_bind)
          else
            (by rw [show i = 927 by omega]; exact case10MRow_927_bind)
        else
          if h : i < 929 then
            (by rw [show i = 928 by omega]; exact case10MRow_928_bind)
          else
            (by rw [show i = 929 by omega]; exact case10MRow_929_bind)
else
  if h : i < 945 then
    if h : i < 937 then
      if h : i < 933 then
        if h : i < 931 then
          (by rw [show i = 930 by omega]; exact case10MRow_930_bind)
        else
          if h : i < 932 then
            (by rw [show i = 931 by omega]; exact case10MRow_931_bind)
          else
            (by rw [show i = 932 by omega]; exact case10MRow_932_bind)
      else
        if h : i < 935 then
          if h : i < 934 then
            (by rw [show i = 933 by omega]; exact case10MRow_933_bind)
          else
            (by rw [show i = 934 by omega]; exact case10MRow_934_bind)
        else
          if h : i < 936 then
            (by rw [show i = 935 by omega]; exact case10MRow_935_bind)
          else
            (by rw [show i = 936 by omega]; exact case10MRow_936_bind)
    else
      if h : i < 941 then
        if h : i < 939 then
          if h : i < 938 then
            (by rw [show i = 937 by omega]; exact case10MRow_937_bind)
          else
            (by rw [show i = 938 by omega]; exact case10MRow_938_bind)
        else
          if h : i < 940 then
            (by rw [show i = 939 by omega]; exact case10MRow_939_bind)
          else
            (by rw [show i = 940 by omega]; exact case10MRow_940_bind)
      else
        if h : i < 943 then
          if h : i < 942 then
            (by rw [show i = 941 by omega]; exact case10MRow_941_bind)
          else
            (by rw [show i = 942 by omega]; exact case10MRow_942_bind)
        else
          if h : i < 944 then
            (by rw [show i = 943 by omega]; exact case10MRow_943_bind)
          else
            (by rw [show i = 944 by omega]; exact case10MRow_944_bind)
  else
    if h : i < 952 then
      if h : i < 948 then
        if h : i < 946 then
          (by rw [show i = 945 by omega]; exact case10MRow_945_bind)
        else
          if h : i < 947 then
            (by rw [show i = 946 by omega]; exact case10MRow_946_bind)
          else
            (by rw [show i = 947 by omega]; exact case10MRow_947_bind)
      else
        if h : i < 950 then
          if h : i < 949 then
            (by rw [show i = 948 by omega]; exact case10MRow_948_bind)
          else
            (by rw [show i = 949 by omega]; exact case10MRow_949_bind)
        else
          if h : i < 951 then
            (by rw [show i = 950 by omega]; exact case10MRow_950_bind)
          else
            (by rw [show i = 951 by omega]; exact case10MRow_951_bind)
    else
      if h : i < 956 then
        if h : i < 954 then
          if h : i < 953 then
            (by rw [show i = 952 by omega]; exact case10MRow_952_bind)
          else
            (by rw [show i = 953 by omega]; exact case10MRow_953_bind)
        else
          if h : i < 955 then
            (by rw [show i = 954 by omega]; exact case10MRow_954_bind)
          else
            (by rw [show i = 955 by omega]; exact case10MRow_955_bind)
      else
        if h : i < 958 then
          if h : i < 957 then
            (by rw [show i = 956 by omega]; exact case10MRow_956_bind)
          else
            (by rw [show i = 957 by omega]; exact case10MRow_957_bind)
        else
          if h : i < 959 then
            (by rw [show i = 958 by omega]; exact case10MRow_958_bind)
          else
            (by rw [show i = 959 by omega]; exact case10MRow_959_bind)

private theorem case10Row_ok_c15 (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 960) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_15.getD (i - 900) []) case10NPacked) = true := by
  exact if h : i < 930 then
  if h : i < 915 then
    if h : i < 907 then
      if h : i < 903 then
        if h : i < 901 then
          (by rw [show i = 900 by omega]; exact case10Row_900_ok)
        else
          if h : i < 902 then
            (by rw [show i = 901 by omega]; exact case10Row_901_ok)
          else
            (by rw [show i = 902 by omega]; exact case10Row_902_ok)
      else
        if h : i < 905 then
          if h : i < 904 then
            (by rw [show i = 903 by omega]; exact case10Row_903_ok)
          else
            (by rw [show i = 904 by omega]; exact case10Row_904_ok)
        else
          if h : i < 906 then
            (by rw [show i = 905 by omega]; exact case10Row_905_ok)
          else
            (by rw [show i = 906 by omega]; exact case10Row_906_ok)
    else
      if h : i < 911 then
        if h : i < 909 then
          if h : i < 908 then
            (by rw [show i = 907 by omega]; exact case10Row_907_ok)
          else
            (by rw [show i = 908 by omega]; exact case10Row_908_ok)
        else
          if h : i < 910 then
            (by rw [show i = 909 by omega]; exact case10Row_909_ok)
          else
            (by rw [show i = 910 by omega]; exact case10Row_910_ok)
      else
        if h : i < 913 then
          if h : i < 912 then
            (by rw [show i = 911 by omega]; exact case10Row_911_ok)
          else
            (by rw [show i = 912 by omega]; exact case10Row_912_ok)
        else
          if h : i < 914 then
            (by rw [show i = 913 by omega]; exact case10Row_913_ok)
          else
            (by rw [show i = 914 by omega]; exact case10Row_914_ok)
  else
    if h : i < 922 then
      if h : i < 918 then
        if h : i < 916 then
          (by rw [show i = 915 by omega]; exact case10Row_915_ok)
        else
          if h : i < 917 then
            (by rw [show i = 916 by omega]; exact case10Row_916_ok)
          else
            (by rw [show i = 917 by omega]; exact case10Row_917_ok)
      else
        if h : i < 920 then
          if h : i < 919 then
            (by rw [show i = 918 by omega]; exact case10Row_918_ok)
          else
            (by rw [show i = 919 by omega]; exact case10Row_919_ok)
        else
          if h : i < 921 then
            (by rw [show i = 920 by omega]; exact case10Row_920_ok)
          else
            (by rw [show i = 921 by omega]; exact case10Row_921_ok)
    else
      if h : i < 926 then
        if h : i < 924 then
          if h : i < 923 then
            (by rw [show i = 922 by omega]; exact case10Row_922_ok)
          else
            (by rw [show i = 923 by omega]; exact case10Row_923_ok)
        else
          if h : i < 925 then
            (by rw [show i = 924 by omega]; exact case10Row_924_ok)
          else
            (by rw [show i = 925 by omega]; exact case10Row_925_ok)
      else
        if h : i < 928 then
          if h : i < 927 then
            (by rw [show i = 926 by omega]; exact case10Row_926_ok)
          else
            (by rw [show i = 927 by omega]; exact case10Row_927_ok)
        else
          if h : i < 929 then
            (by rw [show i = 928 by omega]; exact case10Row_928_ok)
          else
            (by rw [show i = 929 by omega]; exact case10Row_929_ok)
else
  if h : i < 945 then
    if h : i < 937 then
      if h : i < 933 then
        if h : i < 931 then
          (by rw [show i = 930 by omega]; exact case10Row_930_ok)
        else
          if h : i < 932 then
            (by rw [show i = 931 by omega]; exact case10Row_931_ok)
          else
            (by rw [show i = 932 by omega]; exact case10Row_932_ok)
      else
        if h : i < 935 then
          if h : i < 934 then
            (by rw [show i = 933 by omega]; exact case10Row_933_ok)
          else
            (by rw [show i = 934 by omega]; exact case10Row_934_ok)
        else
          if h : i < 936 then
            (by rw [show i = 935 by omega]; exact case10Row_935_ok)
          else
            (by rw [show i = 936 by omega]; exact case10Row_936_ok)
    else
      if h : i < 941 then
        if h : i < 939 then
          if h : i < 938 then
            (by rw [show i = 937 by omega]; exact case10Row_937_ok)
          else
            (by rw [show i = 938 by omega]; exact case10Row_938_ok)
        else
          if h : i < 940 then
            (by rw [show i = 939 by omega]; exact case10Row_939_ok)
          else
            (by rw [show i = 940 by omega]; exact case10Row_940_ok)
      else
        if h : i < 943 then
          if h : i < 942 then
            (by rw [show i = 941 by omega]; exact case10Row_941_ok)
          else
            (by rw [show i = 942 by omega]; exact case10Row_942_ok)
        else
          if h : i < 944 then
            (by rw [show i = 943 by omega]; exact case10Row_943_ok)
          else
            (by rw [show i = 944 by omega]; exact case10Row_944_ok)
  else
    if h : i < 952 then
      if h : i < 948 then
        if h : i < 946 then
          (by rw [show i = 945 by omega]; exact case10Row_945_ok)
        else
          if h : i < 947 then
            (by rw [show i = 946 by omega]; exact case10Row_946_ok)
          else
            (by rw [show i = 947 by omega]; exact case10Row_947_ok)
      else
        if h : i < 950 then
          if h : i < 949 then
            (by rw [show i = 948 by omega]; exact case10Row_948_ok)
          else
            (by rw [show i = 949 by omega]; exact case10Row_949_ok)
        else
          if h : i < 951 then
            (by rw [show i = 950 by omega]; exact case10Row_950_ok)
          else
            (by rw [show i = 951 by omega]; exact case10Row_951_ok)
    else
      if h : i < 956 then
        if h : i < 954 then
          if h : i < 953 then
            (by rw [show i = 952 by omega]; exact case10Row_952_ok)
          else
            (by rw [show i = 953 by omega]; exact case10Row_953_ok)
        else
          if h : i < 955 then
            (by rw [show i = 954 by omega]; exact case10Row_954_ok)
          else
            (by rw [show i = 955 by omega]; exact case10Row_955_ok)
      else
        if h : i < 958 then
          if h : i < 957 then
            (by rw [show i = 956 by omega]; exact case10Row_956_ok)
          else
            (by rw [show i = 957 by omega]; exact case10Row_957_ok)
        else
          if h : i < 959 then
            (by rw [show i = 958 by omega]; exact case10Row_958_ok)
          else
            (by rw [show i = 959 by omega]; exact case10Row_959_ok)

private theorem case10NBound_c16 (i : ℕ) (h1 : 960 ≤ i) (h2 : i < 1017) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  exact if h : i < 988 then
  if h : i < 974 then
    if h : i < 967 then
      if h : i < 963 then
        if h : i < 961 then
          (by rw [show i = 960 by omega]; exact case10NBound_960_ok)
        else
          if h : i < 962 then
            (by rw [show i = 961 by omega]; exact case10NBound_961_ok)
          else
            (by rw [show i = 962 by omega]; exact case10NBound_962_ok)
      else
        if h : i < 965 then
          if h : i < 964 then
            (by rw [show i = 963 by omega]; exact case10NBound_963_ok)
          else
            (by rw [show i = 964 by omega]; exact case10NBound_964_ok)
        else
          if h : i < 966 then
            (by rw [show i = 965 by omega]; exact case10NBound_965_ok)
          else
            (by rw [show i = 966 by omega]; exact case10NBound_966_ok)
    else
      if h : i < 970 then
        if h : i < 968 then
          (by rw [show i = 967 by omega]; exact case10NBound_967_ok)
        else
          if h : i < 969 then
            (by rw [show i = 968 by omega]; exact case10NBound_968_ok)
          else
            (by rw [show i = 969 by omega]; exact case10NBound_969_ok)
      else
        if h : i < 972 then
          if h : i < 971 then
            (by rw [show i = 970 by omega]; exact case10NBound_970_ok)
          else
            (by rw [show i = 971 by omega]; exact case10NBound_971_ok)
        else
          if h : i < 973 then
            (by rw [show i = 972 by omega]; exact case10NBound_972_ok)
          else
            (by rw [show i = 973 by omega]; exact case10NBound_973_ok)
  else
    if h : i < 981 then
      if h : i < 977 then
        if h : i < 975 then
          (by rw [show i = 974 by omega]; exact case10NBound_974_ok)
        else
          if h : i < 976 then
            (by rw [show i = 975 by omega]; exact case10NBound_975_ok)
          else
            (by rw [show i = 976 by omega]; exact case10NBound_976_ok)
      else
        if h : i < 979 then
          if h : i < 978 then
            (by rw [show i = 977 by omega]; exact case10NBound_977_ok)
          else
            (by rw [show i = 978 by omega]; exact case10NBound_978_ok)
        else
          if h : i < 980 then
            (by rw [show i = 979 by omega]; exact case10NBound_979_ok)
          else
            (by rw [show i = 980 by omega]; exact case10NBound_980_ok)
    else
      if h : i < 984 then
        if h : i < 982 then
          (by rw [show i = 981 by omega]; exact case10NBound_981_ok)
        else
          if h : i < 983 then
            (by rw [show i = 982 by omega]; exact case10NBound_982_ok)
          else
            (by rw [show i = 983 by omega]; exact case10NBound_983_ok)
      else
        if h : i < 986 then
          if h : i < 985 then
            (by rw [show i = 984 by omega]; exact case10NBound_984_ok)
          else
            (by rw [show i = 985 by omega]; exact case10NBound_985_ok)
        else
          if h : i < 987 then
            (by rw [show i = 986 by omega]; exact case10NBound_986_ok)
          else
            (by rw [show i = 987 by omega]; exact case10NBound_987_ok)
else
  if h : i < 1002 then
    if h : i < 995 then
      if h : i < 991 then
        if h : i < 989 then
          (by rw [show i = 988 by omega]; exact case10NBound_988_ok)
        else
          if h : i < 990 then
            (by rw [show i = 989 by omega]; exact case10NBound_989_ok)
          else
            (by rw [show i = 990 by omega]; exact case10NBound_990_ok)
      else
        if h : i < 993 then
          if h : i < 992 then
            (by rw [show i = 991 by omega]; exact case10NBound_991_ok)
          else
            (by rw [show i = 992 by omega]; exact case10NBound_992_ok)
        else
          if h : i < 994 then
            (by rw [show i = 993 by omega]; exact case10NBound_993_ok)
          else
            (by rw [show i = 994 by omega]; exact case10NBound_994_ok)
    else
      if h : i < 998 then
        if h : i < 996 then
          (by rw [show i = 995 by omega]; exact case10NBound_995_ok)
        else
          if h : i < 997 then
            (by rw [show i = 996 by omega]; exact case10NBound_996_ok)
          else
            (by rw [show i = 997 by omega]; exact case10NBound_997_ok)
      else
        if h : i < 1000 then
          if h : i < 999 then
            (by rw [show i = 998 by omega]; exact case10NBound_998_ok)
          else
            (by rw [show i = 999 by omega]; exact case10NBound_999_ok)
        else
          if h : i < 1001 then
            (by rw [show i = 1000 by omega]; exact case10NBound_1000_ok)
          else
            (by rw [show i = 1001 by omega]; exact case10NBound_1001_ok)
  else
    if h : i < 1009 then
      if h : i < 1005 then
        if h : i < 1003 then
          (by rw [show i = 1002 by omega]; exact case10NBound_1002_ok)
        else
          if h : i < 1004 then
            (by rw [show i = 1003 by omega]; exact case10NBound_1003_ok)
          else
            (by rw [show i = 1004 by omega]; exact case10NBound_1004_ok)
      else
        if h : i < 1007 then
          if h : i < 1006 then
            (by rw [show i = 1005 by omega]; exact case10NBound_1005_ok)
          else
            (by rw [show i = 1006 by omega]; exact case10NBound_1006_ok)
        else
          if h : i < 1008 then
            (by rw [show i = 1007 by omega]; exact case10NBound_1007_ok)
          else
            (by rw [show i = 1008 by omega]; exact case10NBound_1008_ok)
    else
      if h : i < 1013 then
        if h : i < 1011 then
          if h : i < 1010 then
            (by rw [show i = 1009 by omega]; exact case10NBound_1009_ok)
          else
            (by rw [show i = 1010 by omega]; exact case10NBound_1010_ok)
        else
          if h : i < 1012 then
            (by rw [show i = 1011 by omega]; exact case10NBound_1011_ok)
          else
            (by rw [show i = 1012 by omega]; exact case10NBound_1012_ok)
      else
        if h : i < 1015 then
          if h : i < 1014 then
            (by rw [show i = 1013 by omega]; exact case10NBound_1013_ok)
          else
            (by rw [show i = 1014 by omega]; exact case10NBound_1014_ok)
        else
          if h : i < 1016 then
            (by rw [show i = 1015 by omega]; exact case10NBound_1015_ok)
          else
            (by rw [show i = 1016 by omega]; exact case10NBound_1016_ok)

private theorem case10MRow_bind_c16 (i : ℕ) (h1 : 960 ≤ i) (h2 : i < 1017) :
    case10MRows_16.getD (i - 960) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  exact if h : i < 988 then
  if h : i < 974 then
    if h : i < 967 then
      if h : i < 963 then
        if h : i < 961 then
          (by rw [show i = 960 by omega]; exact case10MRow_960_bind)
        else
          if h : i < 962 then
            (by rw [show i = 961 by omega]; exact case10MRow_961_bind)
          else
            (by rw [show i = 962 by omega]; exact case10MRow_962_bind)
      else
        if h : i < 965 then
          if h : i < 964 then
            (by rw [show i = 963 by omega]; exact case10MRow_963_bind)
          else
            (by rw [show i = 964 by omega]; exact case10MRow_964_bind)
        else
          if h : i < 966 then
            (by rw [show i = 965 by omega]; exact case10MRow_965_bind)
          else
            (by rw [show i = 966 by omega]; exact case10MRow_966_bind)
    else
      if h : i < 970 then
        if h : i < 968 then
          (by rw [show i = 967 by omega]; exact case10MRow_967_bind)
        else
          if h : i < 969 then
            (by rw [show i = 968 by omega]; exact case10MRow_968_bind)
          else
            (by rw [show i = 969 by omega]; exact case10MRow_969_bind)
      else
        if h : i < 972 then
          if h : i < 971 then
            (by rw [show i = 970 by omega]; exact case10MRow_970_bind)
          else
            (by rw [show i = 971 by omega]; exact case10MRow_971_bind)
        else
          if h : i < 973 then
            (by rw [show i = 972 by omega]; exact case10MRow_972_bind)
          else
            (by rw [show i = 973 by omega]; exact case10MRow_973_bind)
  else
    if h : i < 981 then
      if h : i < 977 then
        if h : i < 975 then
          (by rw [show i = 974 by omega]; exact case10MRow_974_bind)
        else
          if h : i < 976 then
            (by rw [show i = 975 by omega]; exact case10MRow_975_bind)
          else
            (by rw [show i = 976 by omega]; exact case10MRow_976_bind)
      else
        if h : i < 979 then
          if h : i < 978 then
            (by rw [show i = 977 by omega]; exact case10MRow_977_bind)
          else
            (by rw [show i = 978 by omega]; exact case10MRow_978_bind)
        else
          if h : i < 980 then
            (by rw [show i = 979 by omega]; exact case10MRow_979_bind)
          else
            (by rw [show i = 980 by omega]; exact case10MRow_980_bind)
    else
      if h : i < 984 then
        if h : i < 982 then
          (by rw [show i = 981 by omega]; exact case10MRow_981_bind)
        else
          if h : i < 983 then
            (by rw [show i = 982 by omega]; exact case10MRow_982_bind)
          else
            (by rw [show i = 983 by omega]; exact case10MRow_983_bind)
      else
        if h : i < 986 then
          if h : i < 985 then
            (by rw [show i = 984 by omega]; exact case10MRow_984_bind)
          else
            (by rw [show i = 985 by omega]; exact case10MRow_985_bind)
        else
          if h : i < 987 then
            (by rw [show i = 986 by omega]; exact case10MRow_986_bind)
          else
            (by rw [show i = 987 by omega]; exact case10MRow_987_bind)
else
  if h : i < 1002 then
    if h : i < 995 then
      if h : i < 991 then
        if h : i < 989 then
          (by rw [show i = 988 by omega]; exact case10MRow_988_bind)
        else
          if h : i < 990 then
            (by rw [show i = 989 by omega]; exact case10MRow_989_bind)
          else
            (by rw [show i = 990 by omega]; exact case10MRow_990_bind)
      else
        if h : i < 993 then
          if h : i < 992 then
            (by rw [show i = 991 by omega]; exact case10MRow_991_bind)
          else
            (by rw [show i = 992 by omega]; exact case10MRow_992_bind)
        else
          if h : i < 994 then
            (by rw [show i = 993 by omega]; exact case10MRow_993_bind)
          else
            (by rw [show i = 994 by omega]; exact case10MRow_994_bind)
    else
      if h : i < 998 then
        if h : i < 996 then
          (by rw [show i = 995 by omega]; exact case10MRow_995_bind)
        else
          if h : i < 997 then
            (by rw [show i = 996 by omega]; exact case10MRow_996_bind)
          else
            (by rw [show i = 997 by omega]; exact case10MRow_997_bind)
      else
        if h : i < 1000 then
          if h : i < 999 then
            (by rw [show i = 998 by omega]; exact case10MRow_998_bind)
          else
            (by rw [show i = 999 by omega]; exact case10MRow_999_bind)
        else
          if h : i < 1001 then
            (by rw [show i = 1000 by omega]; exact case10MRow_1000_bind)
          else
            (by rw [show i = 1001 by omega]; exact case10MRow_1001_bind)
  else
    if h : i < 1009 then
      if h : i < 1005 then
        if h : i < 1003 then
          (by rw [show i = 1002 by omega]; exact case10MRow_1002_bind)
        else
          if h : i < 1004 then
            (by rw [show i = 1003 by omega]; exact case10MRow_1003_bind)
          else
            (by rw [show i = 1004 by omega]; exact case10MRow_1004_bind)
      else
        if h : i < 1007 then
          if h : i < 1006 then
            (by rw [show i = 1005 by omega]; exact case10MRow_1005_bind)
          else
            (by rw [show i = 1006 by omega]; exact case10MRow_1006_bind)
        else
          if h : i < 1008 then
            (by rw [show i = 1007 by omega]; exact case10MRow_1007_bind)
          else
            (by rw [show i = 1008 by omega]; exact case10MRow_1008_bind)
    else
      if h : i < 1013 then
        if h : i < 1011 then
          if h : i < 1010 then
            (by rw [show i = 1009 by omega]; exact case10MRow_1009_bind)
          else
            (by rw [show i = 1010 by omega]; exact case10MRow_1010_bind)
        else
          if h : i < 1012 then
            (by rw [show i = 1011 by omega]; exact case10MRow_1011_bind)
          else
            (by rw [show i = 1012 by omega]; exact case10MRow_1012_bind)
      else
        if h : i < 1015 then
          if h : i < 1014 then
            (by rw [show i = 1013 by omega]; exact case10MRow_1013_bind)
          else
            (by rw [show i = 1014 by omega]; exact case10MRow_1014_bind)
        else
          if h : i < 1016 then
            (by rw [show i = 1015 by omega]; exact case10MRow_1015_bind)
          else
            (by rw [show i = 1016 by omega]; exact case10MRow_1016_bind)

private theorem case10Row_ok_c16 (i : ℕ) (h1 : 960 ≤ i) (h2 : i < 1017) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_16.getD (i - 960) []) case10NPacked) = true := by
  exact if h : i < 988 then
  if h : i < 974 then
    if h : i < 967 then
      if h : i < 963 then
        if h : i < 961 then
          (by rw [show i = 960 by omega]; exact case10Row_960_ok)
        else
          if h : i < 962 then
            (by rw [show i = 961 by omega]; exact case10Row_961_ok)
          else
            (by rw [show i = 962 by omega]; exact case10Row_962_ok)
      else
        if h : i < 965 then
          if h : i < 964 then
            (by rw [show i = 963 by omega]; exact case10Row_963_ok)
          else
            (by rw [show i = 964 by omega]; exact case10Row_964_ok)
        else
          if h : i < 966 then
            (by rw [show i = 965 by omega]; exact case10Row_965_ok)
          else
            (by rw [show i = 966 by omega]; exact case10Row_966_ok)
    else
      if h : i < 970 then
        if h : i < 968 then
          (by rw [show i = 967 by omega]; exact case10Row_967_ok)
        else
          if h : i < 969 then
            (by rw [show i = 968 by omega]; exact case10Row_968_ok)
          else
            (by rw [show i = 969 by omega]; exact case10Row_969_ok)
      else
        if h : i < 972 then
          if h : i < 971 then
            (by rw [show i = 970 by omega]; exact case10Row_970_ok)
          else
            (by rw [show i = 971 by omega]; exact case10Row_971_ok)
        else
          if h : i < 973 then
            (by rw [show i = 972 by omega]; exact case10Row_972_ok)
          else
            (by rw [show i = 973 by omega]; exact case10Row_973_ok)
  else
    if h : i < 981 then
      if h : i < 977 then
        if h : i < 975 then
          (by rw [show i = 974 by omega]; exact case10Row_974_ok)
        else
          if h : i < 976 then
            (by rw [show i = 975 by omega]; exact case10Row_975_ok)
          else
            (by rw [show i = 976 by omega]; exact case10Row_976_ok)
      else
        if h : i < 979 then
          if h : i < 978 then
            (by rw [show i = 977 by omega]; exact case10Row_977_ok)
          else
            (by rw [show i = 978 by omega]; exact case10Row_978_ok)
        else
          if h : i < 980 then
            (by rw [show i = 979 by omega]; exact case10Row_979_ok)
          else
            (by rw [show i = 980 by omega]; exact case10Row_980_ok)
    else
      if h : i < 984 then
        if h : i < 982 then
          (by rw [show i = 981 by omega]; exact case10Row_981_ok)
        else
          if h : i < 983 then
            (by rw [show i = 982 by omega]; exact case10Row_982_ok)
          else
            (by rw [show i = 983 by omega]; exact case10Row_983_ok)
      else
        if h : i < 986 then
          if h : i < 985 then
            (by rw [show i = 984 by omega]; exact case10Row_984_ok)
          else
            (by rw [show i = 985 by omega]; exact case10Row_985_ok)
        else
          if h : i < 987 then
            (by rw [show i = 986 by omega]; exact case10Row_986_ok)
          else
            (by rw [show i = 987 by omega]; exact case10Row_987_ok)
else
  if h : i < 1002 then
    if h : i < 995 then
      if h : i < 991 then
        if h : i < 989 then
          (by rw [show i = 988 by omega]; exact case10Row_988_ok)
        else
          if h : i < 990 then
            (by rw [show i = 989 by omega]; exact case10Row_989_ok)
          else
            (by rw [show i = 990 by omega]; exact case10Row_990_ok)
      else
        if h : i < 993 then
          if h : i < 992 then
            (by rw [show i = 991 by omega]; exact case10Row_991_ok)
          else
            (by rw [show i = 992 by omega]; exact case10Row_992_ok)
        else
          if h : i < 994 then
            (by rw [show i = 993 by omega]; exact case10Row_993_ok)
          else
            (by rw [show i = 994 by omega]; exact case10Row_994_ok)
    else
      if h : i < 998 then
        if h : i < 996 then
          (by rw [show i = 995 by omega]; exact case10Row_995_ok)
        else
          if h : i < 997 then
            (by rw [show i = 996 by omega]; exact case10Row_996_ok)
          else
            (by rw [show i = 997 by omega]; exact case10Row_997_ok)
      else
        if h : i < 1000 then
          if h : i < 999 then
            (by rw [show i = 998 by omega]; exact case10Row_998_ok)
          else
            (by rw [show i = 999 by omega]; exact case10Row_999_ok)
        else
          if h : i < 1001 then
            (by rw [show i = 1000 by omega]; exact case10Row_1000_ok)
          else
            (by rw [show i = 1001 by omega]; exact case10Row_1001_ok)
  else
    if h : i < 1009 then
      if h : i < 1005 then
        if h : i < 1003 then
          (by rw [show i = 1002 by omega]; exact case10Row_1002_ok)
        else
          if h : i < 1004 then
            (by rw [show i = 1003 by omega]; exact case10Row_1003_ok)
          else
            (by rw [show i = 1004 by omega]; exact case10Row_1004_ok)
      else
        if h : i < 1007 then
          if h : i < 1006 then
            (by rw [show i = 1005 by omega]; exact case10Row_1005_ok)
          else
            (by rw [show i = 1006 by omega]; exact case10Row_1006_ok)
        else
          if h : i < 1008 then
            (by rw [show i = 1007 by omega]; exact case10Row_1007_ok)
          else
            (by rw [show i = 1008 by omega]; exact case10Row_1008_ok)
    else
      if h : i < 1013 then
        if h : i < 1011 then
          if h : i < 1010 then
            (by rw [show i = 1009 by omega]; exact case10Row_1009_ok)
          else
            (by rw [show i = 1010 by omega]; exact case10Row_1010_ok)
        else
          if h : i < 1012 then
            (by rw [show i = 1011 by omega]; exact case10Row_1011_ok)
          else
            (by rw [show i = 1012 by omega]; exact case10Row_1012_ok)
      else
        if h : i < 1015 then
          if h : i < 1014 then
            (by rw [show i = 1013 by omega]; exact case10Row_1013_ok)
          else
            (by rw [show i = 1014 by omega]; exact case10Row_1014_ok)
        else
          if h : i < 1016 then
            (by rw [show i = 1015 by omega]; exact case10Row_1015_ok)
          else
            (by rw [show i = 1016 by omega]; exact case10Row_1016_ok)

private theorem case10MTree_0_2_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 120) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 60 then case10NBound_c0 i h1 h else case10NBound_c1 i (by omega) h2

private theorem case10MTree_0_2_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 120) :
    case10MTree_0_2.getD (i - 0) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_0_2
  by_cases h : i < 60
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_0_len]; omega)]; exact case10MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_0_len]; omega), case10MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (60 - 0) = 60 by omega] using case10MRow_bind_c1 i (by omega) h2

private theorem case10MTree_0_2_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 120) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_0_2.getD (i - 0) []) case10NPacked) = true := by
  unfold case10MTree_0_2
  by_cases h : i < 60
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_0_len]; omega)]; exact case10Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_0_len]; omega), case10MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (60 - 0) = 60 by omega] using case10Row_ok_c1 i (by omega) h2

private theorem case10MTree_2_4_nb (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 240) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 180 then case10NBound_c2 i h1 h else case10NBound_c3 i (by omega) h2

private theorem case10MTree_2_4_mb (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 240) :
    case10MTree_2_4.getD (i - 120) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_2_4
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_2_len]; omega)]; exact case10MRow_bind_c2 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_2_len]; omega), case10MRows_2_len, Nat.sub_sub]
    simpa [show 120 + (180 - 120) = 180 by omega] using case10MRow_bind_c3 i (by omega) h2

private theorem case10MTree_2_4_rk (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 240) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_2_4.getD (i - 120) []) case10NPacked) = true := by
  unfold case10MTree_2_4
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_2_len]; omega)]; exact case10Row_ok_c2 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_2_len]; omega), case10MRows_2_len, Nat.sub_sub]
    simpa [show 120 + (180 - 120) = 180 by omega] using case10Row_ok_c3 i (by omega) h2

private theorem case10MTree_0_4_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 240) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 120 then case10MTree_0_2_nb i h1 h else case10MTree_2_4_nb i (by omega) h2

private theorem case10MTree_0_4_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 240) :
    case10MTree_0_4.getD (i - 0) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_0_4
  by_cases h : i < 120
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_0_2_len]; omega)]; exact case10MTree_0_2_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_0_2_len]; omega), case10MTree_0_2_len, Nat.sub_sub]
    simpa [show 0 + (120 - 0) = 120 by omega] using case10MTree_2_4_mb i (by omega) h2

private theorem case10MTree_0_4_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 240) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_0_4.getD (i - 0) []) case10NPacked) = true := by
  unfold case10MTree_0_4
  by_cases h : i < 120
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_0_2_len]; omega)]; exact case10MTree_0_2_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_0_2_len]; omega), case10MTree_0_2_len, Nat.sub_sub]
    simpa [show 0 + (120 - 0) = 120 by omega] using case10MTree_2_4_rk i (by omega) h2

private theorem case10MTree_4_6_nb (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 360) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 300 then case10NBound_c4 i h1 h else case10NBound_c5 i (by omega) h2

private theorem case10MTree_4_6_mb (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 360) :
    case10MTree_4_6.getD (i - 240) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_4_6
  by_cases h : i < 300
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_4_len]; omega)]; exact case10MRow_bind_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_4_len]; omega), case10MRows_4_len, Nat.sub_sub]
    simpa [show 240 + (300 - 240) = 300 by omega] using case10MRow_bind_c5 i (by omega) h2

private theorem case10MTree_4_6_rk (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 360) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_4_6.getD (i - 240) []) case10NPacked) = true := by
  unfold case10MTree_4_6
  by_cases h : i < 300
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_4_len]; omega)]; exact case10Row_ok_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_4_len]; omega), case10MRows_4_len, Nat.sub_sub]
    simpa [show 240 + (300 - 240) = 300 by omega] using case10Row_ok_c5 i (by omega) h2

private theorem case10MTree_6_8_nb (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 480) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 420 then case10NBound_c6 i h1 h else case10NBound_c7 i (by omega) h2

private theorem case10MTree_6_8_mb (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 480) :
    case10MTree_6_8.getD (i - 360) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_6_8
  by_cases h : i < 420
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_6_len]; omega)]; exact case10MRow_bind_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_6_len]; omega), case10MRows_6_len, Nat.sub_sub]
    simpa [show 360 + (420 - 360) = 420 by omega] using case10MRow_bind_c7 i (by omega) h2

private theorem case10MTree_6_8_rk (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 480) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_6_8.getD (i - 360) []) case10NPacked) = true := by
  unfold case10MTree_6_8
  by_cases h : i < 420
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_6_len]; omega)]; exact case10Row_ok_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_6_len]; omega), case10MRows_6_len, Nat.sub_sub]
    simpa [show 360 + (420 - 360) = 420 by omega] using case10Row_ok_c7 i (by omega) h2

private theorem case10MTree_4_8_nb (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 480) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 360 then case10MTree_4_6_nb i h1 h else case10MTree_6_8_nb i (by omega) h2

private theorem case10MTree_4_8_mb (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 480) :
    case10MTree_4_8.getD (i - 240) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_4_8
  by_cases h : i < 360
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_4_6_len]; omega)]; exact case10MTree_4_6_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_4_6_len]; omega), case10MTree_4_6_len, Nat.sub_sub]
    simpa [show 240 + (360 - 240) = 360 by omega] using case10MTree_6_8_mb i (by omega) h2

private theorem case10MTree_4_8_rk (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 480) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_4_8.getD (i - 240) []) case10NPacked) = true := by
  unfold case10MTree_4_8
  by_cases h : i < 360
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_4_6_len]; omega)]; exact case10MTree_4_6_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_4_6_len]; omega), case10MTree_4_6_len, Nat.sub_sub]
    simpa [show 240 + (360 - 240) = 360 by omega] using case10MTree_6_8_rk i (by omega) h2

private theorem case10MTree_0_8_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 480) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 240 then case10MTree_0_4_nb i h1 h else case10MTree_4_8_nb i (by omega) h2

private theorem case10MTree_0_8_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 480) :
    case10MTree_0_8.getD (i - 0) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_0_8
  by_cases h : i < 240
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_0_4_len]; omega)]; exact case10MTree_0_4_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_0_4_len]; omega), case10MTree_0_4_len, Nat.sub_sub]
    simpa [show 0 + (240 - 0) = 240 by omega] using case10MTree_4_8_mb i (by omega) h2

private theorem case10MTree_0_8_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 480) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_0_8.getD (i - 0) []) case10NPacked) = true := by
  unfold case10MTree_0_8
  by_cases h : i < 240
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_0_4_len]; omega)]; exact case10MTree_0_4_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_0_4_len]; omega), case10MTree_0_4_len, Nat.sub_sub]
    simpa [show 0 + (240 - 0) = 240 by omega] using case10MTree_4_8_rk i (by omega) h2

private theorem case10MTree_8_10_nb (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 600) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 540 then case10NBound_c8 i h1 h else case10NBound_c9 i (by omega) h2

private theorem case10MTree_8_10_mb (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 600) :
    case10MTree_8_10.getD (i - 480) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_8_10
  by_cases h : i < 540
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_8_len]; omega)]; exact case10MRow_bind_c8 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_8_len]; omega), case10MRows_8_len, Nat.sub_sub]
    simpa [show 480 + (540 - 480) = 540 by omega] using case10MRow_bind_c9 i (by omega) h2

private theorem case10MTree_8_10_rk (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 600) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_8_10.getD (i - 480) []) case10NPacked) = true := by
  unfold case10MTree_8_10
  by_cases h : i < 540
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_8_len]; omega)]; exact case10Row_ok_c8 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_8_len]; omega), case10MRows_8_len, Nat.sub_sub]
    simpa [show 480 + (540 - 480) = 540 by omega] using case10Row_ok_c9 i (by omega) h2

private theorem case10MTree_10_12_nb (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 720) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 660 then case10NBound_c10 i h1 h else case10NBound_c11 i (by omega) h2

private theorem case10MTree_10_12_mb (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 720) :
    case10MTree_10_12.getD (i - 600) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_10_12
  by_cases h : i < 660
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_10_len]; omega)]; exact case10MRow_bind_c10 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_10_len]; omega), case10MRows_10_len, Nat.sub_sub]
    simpa [show 600 + (660 - 600) = 660 by omega] using case10MRow_bind_c11 i (by omega) h2

private theorem case10MTree_10_12_rk (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 720) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_10_12.getD (i - 600) []) case10NPacked) = true := by
  unfold case10MTree_10_12
  by_cases h : i < 660
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_10_len]; omega)]; exact case10Row_ok_c10 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_10_len]; omega), case10MRows_10_len, Nat.sub_sub]
    simpa [show 600 + (660 - 600) = 660 by omega] using case10Row_ok_c11 i (by omega) h2

private theorem case10MTree_8_12_nb (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 720) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 600 then case10MTree_8_10_nb i h1 h else case10MTree_10_12_nb i (by omega) h2

private theorem case10MTree_8_12_mb (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 720) :
    case10MTree_8_12.getD (i - 480) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_8_12
  by_cases h : i < 600
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_8_10_len]; omega)]; exact case10MTree_8_10_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_8_10_len]; omega), case10MTree_8_10_len, Nat.sub_sub]
    simpa [show 480 + (600 - 480) = 600 by omega] using case10MTree_10_12_mb i (by omega) h2

private theorem case10MTree_8_12_rk (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 720) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_8_12.getD (i - 480) []) case10NPacked) = true := by
  unfold case10MTree_8_12
  by_cases h : i < 600
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_8_10_len]; omega)]; exact case10MTree_8_10_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_8_10_len]; omega), case10MTree_8_10_len, Nat.sub_sub]
    simpa [show 480 + (600 - 480) = 600 by omega] using case10MTree_10_12_rk i (by omega) h2

private theorem case10MTree_12_14_nb (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 840) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 780 then case10NBound_c12 i h1 h else case10NBound_c13 i (by omega) h2

private theorem case10MTree_12_14_mb (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 840) :
    case10MTree_12_14.getD (i - 720) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_12_14
  by_cases h : i < 780
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_12_len]; omega)]; exact case10MRow_bind_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_12_len]; omega), case10MRows_12_len, Nat.sub_sub]
    simpa [show 720 + (780 - 720) = 780 by omega] using case10MRow_bind_c13 i (by omega) h2

private theorem case10MTree_12_14_rk (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 840) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_12_14.getD (i - 720) []) case10NPacked) = true := by
  unfold case10MTree_12_14
  by_cases h : i < 780
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_12_len]; omega)]; exact case10Row_ok_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_12_len]; omega), case10MRows_12_len, Nat.sub_sub]
    simpa [show 720 + (780 - 720) = 780 by omega] using case10Row_ok_c13 i (by omega) h2

private theorem case10MTree_15_17_nb (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 1017) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 960 then case10NBound_c15 i h1 h else case10NBound_c16 i (by omega) h2

private theorem case10MTree_15_17_mb (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 1017) :
    case10MTree_15_17.getD (i - 900) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_15_17
  by_cases h : i < 960
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_15_len]; omega)]; exact case10MRow_bind_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_15_len]; omega), case10MRows_15_len, Nat.sub_sub]
    simpa [show 900 + (960 - 900) = 960 by omega] using case10MRow_bind_c16 i (by omega) h2

private theorem case10MTree_15_17_rk (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 1017) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_15_17.getD (i - 900) []) case10NPacked) = true := by
  unfold case10MTree_15_17
  by_cases h : i < 960
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_15_len]; omega)]; exact case10Row_ok_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_15_len]; omega), case10MRows_15_len, Nat.sub_sub]
    simpa [show 900 + (960 - 900) = 960 by omega] using case10Row_ok_c16 i (by omega) h2

private theorem case10MTree_14_17_nb (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 1017) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 900 then case10NBound_c14 i h1 h else case10MTree_15_17_nb i (by omega) h2

private theorem case10MTree_14_17_mb (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 1017) :
    case10MTree_14_17.getD (i - 840) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_14_17
  by_cases h : i < 900
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_14_len]; omega)]; exact case10MRow_bind_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_14_len]; omega), case10MRows_14_len, Nat.sub_sub]
    simpa [show 840 + (900 - 840) = 900 by omega] using case10MTree_15_17_mb i (by omega) h2

private theorem case10MTree_14_17_rk (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 1017) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_14_17.getD (i - 840) []) case10NPacked) = true := by
  unfold case10MTree_14_17
  by_cases h : i < 900
  · rw [getD_append_left_eq _ _ _ (by rw [case10MRows_14_len]; omega)]; exact case10Row_ok_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MRows_14_len]; omega), case10MRows_14_len, Nat.sub_sub]
    simpa [show 840 + (900 - 840) = 900 by omega] using case10MTree_15_17_rk i (by omega) h2

private theorem case10MTree_12_17_nb (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 1017) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 840 then case10MTree_12_14_nb i h1 h else case10MTree_14_17_nb i (by omega) h2

private theorem case10MTree_12_17_mb (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 1017) :
    case10MTree_12_17.getD (i - 720) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_12_17
  by_cases h : i < 840
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_12_14_len]; omega)]; exact case10MTree_12_14_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_12_14_len]; omega), case10MTree_12_14_len, Nat.sub_sub]
    simpa [show 720 + (840 - 720) = 840 by omega] using case10MTree_14_17_mb i (by omega) h2

private theorem case10MTree_12_17_rk (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 1017) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_12_17.getD (i - 720) []) case10NPacked) = true := by
  unfold case10MTree_12_17
  by_cases h : i < 840
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_12_14_len]; omega)]; exact case10MTree_12_14_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_12_14_len]; omega), case10MTree_12_14_len, Nat.sub_sub]
    simpa [show 720 + (840 - 720) = 840 by omega] using case10MTree_14_17_rk i (by omega) h2

private theorem case10MTree_8_17_nb (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 1017) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 720 then case10MTree_8_12_nb i h1 h else case10MTree_12_17_nb i (by omega) h2

private theorem case10MTree_8_17_mb (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 1017) :
    case10MTree_8_17.getD (i - 480) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_8_17
  by_cases h : i < 720
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_8_12_len]; omega)]; exact case10MTree_8_12_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_8_12_len]; omega), case10MTree_8_12_len, Nat.sub_sub]
    simpa [show 480 + (720 - 480) = 720 by omega] using case10MTree_12_17_mb i (by omega) h2

private theorem case10MTree_8_17_rk (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 1017) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_8_17.getD (i - 480) []) case10NPacked) = true := by
  unfold case10MTree_8_17
  by_cases h : i < 720
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_8_12_len]; omega)]; exact case10MTree_8_12_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_8_12_len]; omega), case10MTree_8_12_len, Nat.sub_sub]
    simpa [show 480 + (720 - 480) = 720 by omega] using case10MTree_12_17_rk i (by omega) h2

private theorem case10MTree_0_17_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1017) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true :=
  if h : i < 480 then case10MTree_0_8_nb i h1 h else case10MTree_8_17_nb i (by omega) h2

private theorem case10MTree_0_17_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1017) :
    case10MTree_0_17.getD (i - 0) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case10MTree_0_17
  by_cases h : i < 480
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_0_8_len]; omega)]; exact case10MTree_0_8_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_0_8_len]; omega), case10MTree_0_8_len, Nat.sub_sub]
    simpa [show 0 + (480 - 0) = 480 by omega] using case10MTree_8_17_mb i (by omega) h2

private theorem case10MTree_0_17_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1017) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MTree_0_17.getD (i - 0) []) case10NPacked) = true := by
  unfold case10MTree_0_17
  by_cases h : i < 480
  · rw [getD_append_left_eq _ _ _ (by rw [case10MTree_0_8_len]; omega)]; exact case10MTree_0_8_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case10MTree_0_8_len]; omega), case10MTree_0_8_len, Nat.sub_sub]
    simpa [show 0 + (480 - 0) = 480 by omega] using case10MTree_8_17_rk i (by omega) h2

private theorem case10NPacked_all_ok : ∀ x ∈ case10NPacked, checkLimbBoundB 32 4294967296 1009 1017 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1017 := by simpa [case10NPacked_length] using hi
  have hx_eq : x = case10NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case10MTree_0_17_nb i (Nat.zero_le _) hi'

private theorem case10N_bound : ∀ r ∈ case10N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1017 x (case10NPacked_all_ok x hx)).1 j

private theorem case10NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
    (hok : ∀ x ∈ l, checkLimbBoundB 32 4294967296 1009 w x = true) :
    l = (l.map (fun x => (List.range w).map (getLimb 32 x))).map (packLimbs 32) := by
  rw [List.map_map]
  have hbase : (4294967296 : ℕ) = 1 <<< 32 := by decide
  have hcongr : l.map (packLimbs 32 ∘ fun x => (List.range w).map (getLimb 32 x)) = l.map id :=
    List.map_congr_left fun x hx =>
      packLimbs_getLimb_eq_B 32 w x
        (checkLimbBoundB_sound 32 4294967296 1009 hbase (by omega) (by omega) w x (hok x hx)).2
  rw [List.map_id] at hcongr
  exact hcongr.symm

private theorem case10NPacked_eq_map : case10NPacked = case10N.map (packLimbs 32) :=
  case10NPacked_eq_map_gen 1017 case10NPacked case10NPacked_all_ok

private theorem case10MRow_getD_bind (i : ℕ) (hi : i < 1017) :
    case10MRows.getD i [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case10MTree_0_17_mb i (Nat.zero_le _) hi

private theorem case10_row_checks : ∀ i : ℕ, i < 1017 →
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows.getD i []) case10NPacked) = true := fun i hi => by
  simpa using case10MTree_0_17_rk i (Nat.zero_le _) hi

private theorem case10MRows_len : ∀ r ∈ case10MRows, r.length ≤ 1017 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1017 := by simpa [case10MRows_length] using hi
  have hr_eq : r = case10MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case10MRow_getD_bind i hi', List.length_map, case10PivLow_length]

private theorem case10MRows_bound : ∀ r ∈ case10MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1017 := by simpa [case10MRows_length] using hi
  have hr_eq : r = case10MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case10MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case10M_bind (i j : Fin 1017) :
    (case10MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case10.n case10.V (case10Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case10Low.getD (case10Cols j).val ⟨0, 0, 0⟩) := by
  rw [case10MRow_getD_bind i.val i.isLt]
  have hj : j.val < case10PivLow.length := by rw [case10PivLow_length]; exact j.isLt
  simp only [case10]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case10PivLow ⟨0, 0, 0⟩ hj, case10PivLow_getD j]

theorem fiveThreeWitness_case10 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case10 :=
  fiveThreeWitness_of_row_checks_B case10_valid (R := 1017) (N := 1019) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case10Cols case10Cols_inj
    case10Low case10Low_length case10Low_nodup case10Low_all_lower
    case10Rows case10Rows_length (expectedAllRows53_cover case10_valid case10Rows_eq_expected)
    case10MRows case10N case10MRows_length case10N_length case10MRows_len
    case10MRows_bound case10N_bound (by norm_num)
    case10M_bind case10NPacked case10NPacked_eq_map case10_row_checks

/-- Unconditional exclusion of slope cell `(2, 9/4)` for 5+3. -/
theorem fiveThree_case10_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case10.left case10.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case10.left case10.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case10_mem fiveThreeWitness_case10 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case10
#print axioms Conjectures.Erdos.P931.fiveThree_case10_excludes
