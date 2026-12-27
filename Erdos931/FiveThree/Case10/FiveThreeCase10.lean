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
  revert i
  exact (Packed53.rangeSplit 30
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case10NBound_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case10NBound_1_ok)
              (Packed53.rangeOne case10NBound_2_ok)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case10NBound_3_ok)
              (Packed53.rangeOne case10NBound_4_ok))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case10NBound_5_ok)
              (Packed53.rangeOne case10NBound_6_ok))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case10NBound_7_ok)
              (Packed53.rangeOne case10NBound_8_ok))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case10NBound_9_ok)
              (Packed53.rangeOne case10NBound_10_ok)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case10NBound_11_ok)
              (Packed53.rangeOne case10NBound_12_ok))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case10NBound_13_ok)
              (Packed53.rangeOne case10NBound_14_ok)))))
      (Packed53.rangeSplit 22
        (Packed53.rangeSplit 18
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case10NBound_15_ok)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case10NBound_16_ok)
              (Packed53.rangeOne case10NBound_17_ok)))
          (Packed53.rangeSplit 20
            (Packed53.rangeSplit 19
              (Packed53.rangeOne case10NBound_18_ok)
              (Packed53.rangeOne case10NBound_19_ok))
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case10NBound_20_ok)
              (Packed53.rangeOne case10NBound_21_ok))))
        (Packed53.rangeSplit 26
          (Packed53.rangeSplit 24
            (Packed53.rangeSplit 23
              (Packed53.rangeOne case10NBound_22_ok)
              (Packed53.rangeOne case10NBound_23_ok))
            (Packed53.rangeSplit 25
              (Packed53.rangeOne case10NBound_24_ok)
              (Packed53.rangeOne case10NBound_25_ok)))
          (Packed53.rangeSplit 28
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case10NBound_26_ok)
              (Packed53.rangeOne case10NBound_27_ok))
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case10NBound_28_ok)
              (Packed53.rangeOne case10NBound_29_ok))))))
    (Packed53.rangeSplit 45
      (Packed53.rangeSplit 37
        (Packed53.rangeSplit 33
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case10NBound_30_ok)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case10NBound_31_ok)
              (Packed53.rangeOne case10NBound_32_ok)))
          (Packed53.rangeSplit 35
            (Packed53.rangeSplit 34
              (Packed53.rangeOne case10NBound_33_ok)
              (Packed53.rangeOne case10NBound_34_ok))
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case10NBound_35_ok)
              (Packed53.rangeOne case10NBound_36_ok))))
        (Packed53.rangeSplit 41
          (Packed53.rangeSplit 39
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case10NBound_37_ok)
              (Packed53.rangeOne case10NBound_38_ok))
            (Packed53.rangeSplit 40
              (Packed53.rangeOne case10NBound_39_ok)
              (Packed53.rangeOne case10NBound_40_ok)))
          (Packed53.rangeSplit 43
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case10NBound_41_ok)
              (Packed53.rangeOne case10NBound_42_ok))
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case10NBound_43_ok)
              (Packed53.rangeOne case10NBound_44_ok)))))
      (Packed53.rangeSplit 52
        (Packed53.rangeSplit 48
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case10NBound_45_ok)
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case10NBound_46_ok)
              (Packed53.rangeOne case10NBound_47_ok)))
          (Packed53.rangeSplit 50
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case10NBound_48_ok)
              (Packed53.rangeOne case10NBound_49_ok))
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case10NBound_50_ok)
              (Packed53.rangeOne case10NBound_51_ok))))
        (Packed53.rangeSplit 56
          (Packed53.rangeSplit 54
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case10NBound_52_ok)
              (Packed53.rangeOne case10NBound_53_ok))
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case10NBound_54_ok)
              (Packed53.rangeOne case10NBound_55_ok)))
          (Packed53.rangeSplit 58
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case10NBound_56_ok)
              (Packed53.rangeOne case10NBound_57_ok))
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case10NBound_58_ok)
              (Packed53.rangeOne case10NBound_59_ok)))))))

private theorem case10MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 60) :
    case10MRows_0.getD (i - 0) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 30
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case10MRow_0_bind)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case10MRow_1_bind)
              (Packed53.rangeOne case10MRow_2_bind)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case10MRow_3_bind)
              (Packed53.rangeOne case10MRow_4_bind))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case10MRow_5_bind)
              (Packed53.rangeOne case10MRow_6_bind))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case10MRow_7_bind)
              (Packed53.rangeOne case10MRow_8_bind))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case10MRow_9_bind)
              (Packed53.rangeOne case10MRow_10_bind)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case10MRow_11_bind)
              (Packed53.rangeOne case10MRow_12_bind))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case10MRow_13_bind)
              (Packed53.rangeOne case10MRow_14_bind)))))
      (Packed53.rangeSplit 22
        (Packed53.rangeSplit 18
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case10MRow_15_bind)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case10MRow_16_bind)
              (Packed53.rangeOne case10MRow_17_bind)))
          (Packed53.rangeSplit 20
            (Packed53.rangeSplit 19
              (Packed53.rangeOne case10MRow_18_bind)
              (Packed53.rangeOne case10MRow_19_bind))
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case10MRow_20_bind)
              (Packed53.rangeOne case10MRow_21_bind))))
        (Packed53.rangeSplit 26
          (Packed53.rangeSplit 24
            (Packed53.rangeSplit 23
              (Packed53.rangeOne case10MRow_22_bind)
              (Packed53.rangeOne case10MRow_23_bind))
            (Packed53.rangeSplit 25
              (Packed53.rangeOne case10MRow_24_bind)
              (Packed53.rangeOne case10MRow_25_bind)))
          (Packed53.rangeSplit 28
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case10MRow_26_bind)
              (Packed53.rangeOne case10MRow_27_bind))
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case10MRow_28_bind)
              (Packed53.rangeOne case10MRow_29_bind))))))
    (Packed53.rangeSplit 45
      (Packed53.rangeSplit 37
        (Packed53.rangeSplit 33
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case10MRow_30_bind)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case10MRow_31_bind)
              (Packed53.rangeOne case10MRow_32_bind)))
          (Packed53.rangeSplit 35
            (Packed53.rangeSplit 34
              (Packed53.rangeOne case10MRow_33_bind)
              (Packed53.rangeOne case10MRow_34_bind))
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case10MRow_35_bind)
              (Packed53.rangeOne case10MRow_36_bind))))
        (Packed53.rangeSplit 41
          (Packed53.rangeSplit 39
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case10MRow_37_bind)
              (Packed53.rangeOne case10MRow_38_bind))
            (Packed53.rangeSplit 40
              (Packed53.rangeOne case10MRow_39_bind)
              (Packed53.rangeOne case10MRow_40_bind)))
          (Packed53.rangeSplit 43
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case10MRow_41_bind)
              (Packed53.rangeOne case10MRow_42_bind))
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case10MRow_43_bind)
              (Packed53.rangeOne case10MRow_44_bind)))))
      (Packed53.rangeSplit 52
        (Packed53.rangeSplit 48
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case10MRow_45_bind)
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case10MRow_46_bind)
              (Packed53.rangeOne case10MRow_47_bind)))
          (Packed53.rangeSplit 50
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case10MRow_48_bind)
              (Packed53.rangeOne case10MRow_49_bind))
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case10MRow_50_bind)
              (Packed53.rangeOne case10MRow_51_bind))))
        (Packed53.rangeSplit 56
          (Packed53.rangeSplit 54
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case10MRow_52_bind)
              (Packed53.rangeOne case10MRow_53_bind))
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case10MRow_54_bind)
              (Packed53.rangeOne case10MRow_55_bind)))
          (Packed53.rangeSplit 58
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case10MRow_56_bind)
              (Packed53.rangeOne case10MRow_57_bind))
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case10MRow_58_bind)
              (Packed53.rangeOne case10MRow_59_bind)))))))

private theorem case10Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 60) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_0.getD (i - 0) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 30
    (Packed53.rangeSplit 15
      (Packed53.rangeSplit 7
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case10Row_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case10Row_1_ok)
              (Packed53.rangeOne case10Row_2_ok)))
          (Packed53.rangeSplit 5
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case10Row_3_ok)
              (Packed53.rangeOne case10Row_4_ok))
            (Packed53.rangeSplit 6
              (Packed53.rangeOne case10Row_5_ok)
              (Packed53.rangeOne case10Row_6_ok))))
        (Packed53.rangeSplit 11
          (Packed53.rangeSplit 9
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case10Row_7_ok)
              (Packed53.rangeOne case10Row_8_ok))
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case10Row_9_ok)
              (Packed53.rangeOne case10Row_10_ok)))
          (Packed53.rangeSplit 13
            (Packed53.rangeSplit 12
              (Packed53.rangeOne case10Row_11_ok)
              (Packed53.rangeOne case10Row_12_ok))
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case10Row_13_ok)
              (Packed53.rangeOne case10Row_14_ok)))))
      (Packed53.rangeSplit 22
        (Packed53.rangeSplit 18
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case10Row_15_ok)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case10Row_16_ok)
              (Packed53.rangeOne case10Row_17_ok)))
          (Packed53.rangeSplit 20
            (Packed53.rangeSplit 19
              (Packed53.rangeOne case10Row_18_ok)
              (Packed53.rangeOne case10Row_19_ok))
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case10Row_20_ok)
              (Packed53.rangeOne case10Row_21_ok))))
        (Packed53.rangeSplit 26
          (Packed53.rangeSplit 24
            (Packed53.rangeSplit 23
              (Packed53.rangeOne case10Row_22_ok)
              (Packed53.rangeOne case10Row_23_ok))
            (Packed53.rangeSplit 25
              (Packed53.rangeOne case10Row_24_ok)
              (Packed53.rangeOne case10Row_25_ok)))
          (Packed53.rangeSplit 28
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case10Row_26_ok)
              (Packed53.rangeOne case10Row_27_ok))
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case10Row_28_ok)
              (Packed53.rangeOne case10Row_29_ok))))))
    (Packed53.rangeSplit 45
      (Packed53.rangeSplit 37
        (Packed53.rangeSplit 33
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case10Row_30_ok)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case10Row_31_ok)
              (Packed53.rangeOne case10Row_32_ok)))
          (Packed53.rangeSplit 35
            (Packed53.rangeSplit 34
              (Packed53.rangeOne case10Row_33_ok)
              (Packed53.rangeOne case10Row_34_ok))
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case10Row_35_ok)
              (Packed53.rangeOne case10Row_36_ok))))
        (Packed53.rangeSplit 41
          (Packed53.rangeSplit 39
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case10Row_37_ok)
              (Packed53.rangeOne case10Row_38_ok))
            (Packed53.rangeSplit 40
              (Packed53.rangeOne case10Row_39_ok)
              (Packed53.rangeOne case10Row_40_ok)))
          (Packed53.rangeSplit 43
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case10Row_41_ok)
              (Packed53.rangeOne case10Row_42_ok))
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case10Row_43_ok)
              (Packed53.rangeOne case10Row_44_ok)))))
      (Packed53.rangeSplit 52
        (Packed53.rangeSplit 48
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case10Row_45_ok)
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case10Row_46_ok)
              (Packed53.rangeOne case10Row_47_ok)))
          (Packed53.rangeSplit 50
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case10Row_48_ok)
              (Packed53.rangeOne case10Row_49_ok))
            (Packed53.rangeSplit 51
              (Packed53.rangeOne case10Row_50_ok)
              (Packed53.rangeOne case10Row_51_ok))))
        (Packed53.rangeSplit 56
          (Packed53.rangeSplit 54
            (Packed53.rangeSplit 53
              (Packed53.rangeOne case10Row_52_ok)
              (Packed53.rangeOne case10Row_53_ok))
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case10Row_54_ok)
              (Packed53.rangeOne case10Row_55_ok)))
          (Packed53.rangeSplit 58
            (Packed53.rangeSplit 57
              (Packed53.rangeOne case10Row_56_ok)
              (Packed53.rangeOne case10Row_57_ok))
            (Packed53.rangeSplit 59
              (Packed53.rangeOne case10Row_58_ok)
              (Packed53.rangeOne case10Row_59_ok)))))))

private theorem case10NBound_c1 (i : ℕ) (h1 : 60 ≤ i) (h2 : i < 120) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 90
    (Packed53.rangeSplit 75
      (Packed53.rangeSplit 67
        (Packed53.rangeSplit 63
          (Packed53.rangeSplit 61
            (Packed53.rangeOne case10NBound_60_ok)
            (Packed53.rangeSplit 62
              (Packed53.rangeOne case10NBound_61_ok)
              (Packed53.rangeOne case10NBound_62_ok)))
          (Packed53.rangeSplit 65
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case10NBound_63_ok)
              (Packed53.rangeOne case10NBound_64_ok))
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case10NBound_65_ok)
              (Packed53.rangeOne case10NBound_66_ok))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case10NBound_67_ok)
              (Packed53.rangeOne case10NBound_68_ok))
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case10NBound_69_ok)
              (Packed53.rangeOne case10NBound_70_ok)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case10NBound_71_ok)
              (Packed53.rangeOne case10NBound_72_ok))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case10NBound_73_ok)
              (Packed53.rangeOne case10NBound_74_ok)))))
      (Packed53.rangeSplit 82
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case10NBound_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case10NBound_76_ok)
              (Packed53.rangeOne case10NBound_77_ok)))
          (Packed53.rangeSplit 80
            (Packed53.rangeSplit 79
              (Packed53.rangeOne case10NBound_78_ok)
              (Packed53.rangeOne case10NBound_79_ok))
            (Packed53.rangeSplit 81
              (Packed53.rangeOne case10NBound_80_ok)
              (Packed53.rangeOne case10NBound_81_ok))))
        (Packed53.rangeSplit 86
          (Packed53.rangeSplit 84
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case10NBound_82_ok)
              (Packed53.rangeOne case10NBound_83_ok))
            (Packed53.rangeSplit 85
              (Packed53.rangeOne case10NBound_84_ok)
              (Packed53.rangeOne case10NBound_85_ok)))
          (Packed53.rangeSplit 88
            (Packed53.rangeSplit 87
              (Packed53.rangeOne case10NBound_86_ok)
              (Packed53.rangeOne case10NBound_87_ok))
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case10NBound_88_ok)
              (Packed53.rangeOne case10NBound_89_ok))))))
    (Packed53.rangeSplit 105
      (Packed53.rangeSplit 97
        (Packed53.rangeSplit 93
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case10NBound_90_ok)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case10NBound_91_ok)
              (Packed53.rangeOne case10NBound_92_ok)))
          (Packed53.rangeSplit 95
            (Packed53.rangeSplit 94
              (Packed53.rangeOne case10NBound_93_ok)
              (Packed53.rangeOne case10NBound_94_ok))
            (Packed53.rangeSplit 96
              (Packed53.rangeOne case10NBound_95_ok)
              (Packed53.rangeOne case10NBound_96_ok))))
        (Packed53.rangeSplit 101
          (Packed53.rangeSplit 99
            (Packed53.rangeSplit 98
              (Packed53.rangeOne case10NBound_97_ok)
              (Packed53.rangeOne case10NBound_98_ok))
            (Packed53.rangeSplit 100
              (Packed53.rangeOne case10NBound_99_ok)
              (Packed53.rangeOne case10NBound_100_ok)))
          (Packed53.rangeSplit 103
            (Packed53.rangeSplit 102
              (Packed53.rangeOne case10NBound_101_ok)
              (Packed53.rangeOne case10NBound_102_ok))
            (Packed53.rangeSplit 104
              (Packed53.rangeOne case10NBound_103_ok)
              (Packed53.rangeOne case10NBound_104_ok)))))
      (Packed53.rangeSplit 112
        (Packed53.rangeSplit 108
          (Packed53.rangeSplit 106
            (Packed53.rangeOne case10NBound_105_ok)
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case10NBound_106_ok)
              (Packed53.rangeOne case10NBound_107_ok)))
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case10NBound_108_ok)
              (Packed53.rangeOne case10NBound_109_ok))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case10NBound_110_ok)
              (Packed53.rangeOne case10NBound_111_ok))))
        (Packed53.rangeSplit 116
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case10NBound_112_ok)
              (Packed53.rangeOne case10NBound_113_ok))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case10NBound_114_ok)
              (Packed53.rangeOne case10NBound_115_ok)))
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case10NBound_116_ok)
              (Packed53.rangeOne case10NBound_117_ok))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case10NBound_118_ok)
              (Packed53.rangeOne case10NBound_119_ok)))))))

private theorem case10MRow_bind_c1 (i : ℕ) (h1 : 60 ≤ i) (h2 : i < 120) :
    case10MRows_1.getD (i - 60) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 90
    (Packed53.rangeSplit 75
      (Packed53.rangeSplit 67
        (Packed53.rangeSplit 63
          (Packed53.rangeSplit 61
            (Packed53.rangeOne case10MRow_60_bind)
            (Packed53.rangeSplit 62
              (Packed53.rangeOne case10MRow_61_bind)
              (Packed53.rangeOne case10MRow_62_bind)))
          (Packed53.rangeSplit 65
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case10MRow_63_bind)
              (Packed53.rangeOne case10MRow_64_bind))
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case10MRow_65_bind)
              (Packed53.rangeOne case10MRow_66_bind))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case10MRow_67_bind)
              (Packed53.rangeOne case10MRow_68_bind))
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case10MRow_69_bind)
              (Packed53.rangeOne case10MRow_70_bind)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case10MRow_71_bind)
              (Packed53.rangeOne case10MRow_72_bind))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case10MRow_73_bind)
              (Packed53.rangeOne case10MRow_74_bind)))))
      (Packed53.rangeSplit 82
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case10MRow_75_bind)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case10MRow_76_bind)
              (Packed53.rangeOne case10MRow_77_bind)))
          (Packed53.rangeSplit 80
            (Packed53.rangeSplit 79
              (Packed53.rangeOne case10MRow_78_bind)
              (Packed53.rangeOne case10MRow_79_bind))
            (Packed53.rangeSplit 81
              (Packed53.rangeOne case10MRow_80_bind)
              (Packed53.rangeOne case10MRow_81_bind))))
        (Packed53.rangeSplit 86
          (Packed53.rangeSplit 84
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case10MRow_82_bind)
              (Packed53.rangeOne case10MRow_83_bind))
            (Packed53.rangeSplit 85
              (Packed53.rangeOne case10MRow_84_bind)
              (Packed53.rangeOne case10MRow_85_bind)))
          (Packed53.rangeSplit 88
            (Packed53.rangeSplit 87
              (Packed53.rangeOne case10MRow_86_bind)
              (Packed53.rangeOne case10MRow_87_bind))
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case10MRow_88_bind)
              (Packed53.rangeOne case10MRow_89_bind))))))
    (Packed53.rangeSplit 105
      (Packed53.rangeSplit 97
        (Packed53.rangeSplit 93
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case10MRow_90_bind)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case10MRow_91_bind)
              (Packed53.rangeOne case10MRow_92_bind)))
          (Packed53.rangeSplit 95
            (Packed53.rangeSplit 94
              (Packed53.rangeOne case10MRow_93_bind)
              (Packed53.rangeOne case10MRow_94_bind))
            (Packed53.rangeSplit 96
              (Packed53.rangeOne case10MRow_95_bind)
              (Packed53.rangeOne case10MRow_96_bind))))
        (Packed53.rangeSplit 101
          (Packed53.rangeSplit 99
            (Packed53.rangeSplit 98
              (Packed53.rangeOne case10MRow_97_bind)
              (Packed53.rangeOne case10MRow_98_bind))
            (Packed53.rangeSplit 100
              (Packed53.rangeOne case10MRow_99_bind)
              (Packed53.rangeOne case10MRow_100_bind)))
          (Packed53.rangeSplit 103
            (Packed53.rangeSplit 102
              (Packed53.rangeOne case10MRow_101_bind)
              (Packed53.rangeOne case10MRow_102_bind))
            (Packed53.rangeSplit 104
              (Packed53.rangeOne case10MRow_103_bind)
              (Packed53.rangeOne case10MRow_104_bind)))))
      (Packed53.rangeSplit 112
        (Packed53.rangeSplit 108
          (Packed53.rangeSplit 106
            (Packed53.rangeOne case10MRow_105_bind)
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case10MRow_106_bind)
              (Packed53.rangeOne case10MRow_107_bind)))
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case10MRow_108_bind)
              (Packed53.rangeOne case10MRow_109_bind))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case10MRow_110_bind)
              (Packed53.rangeOne case10MRow_111_bind))))
        (Packed53.rangeSplit 116
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case10MRow_112_bind)
              (Packed53.rangeOne case10MRow_113_bind))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case10MRow_114_bind)
              (Packed53.rangeOne case10MRow_115_bind)))
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case10MRow_116_bind)
              (Packed53.rangeOne case10MRow_117_bind))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case10MRow_118_bind)
              (Packed53.rangeOne case10MRow_119_bind)))))))

private theorem case10Row_ok_c1 (i : ℕ) (h1 : 60 ≤ i) (h2 : i < 120) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_1.getD (i - 60) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 90
    (Packed53.rangeSplit 75
      (Packed53.rangeSplit 67
        (Packed53.rangeSplit 63
          (Packed53.rangeSplit 61
            (Packed53.rangeOne case10Row_60_ok)
            (Packed53.rangeSplit 62
              (Packed53.rangeOne case10Row_61_ok)
              (Packed53.rangeOne case10Row_62_ok)))
          (Packed53.rangeSplit 65
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case10Row_63_ok)
              (Packed53.rangeOne case10Row_64_ok))
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case10Row_65_ok)
              (Packed53.rangeOne case10Row_66_ok))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeSplit 68
              (Packed53.rangeOne case10Row_67_ok)
              (Packed53.rangeOne case10Row_68_ok))
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case10Row_69_ok)
              (Packed53.rangeOne case10Row_70_ok)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case10Row_71_ok)
              (Packed53.rangeOne case10Row_72_ok))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case10Row_73_ok)
              (Packed53.rangeOne case10Row_74_ok)))))
      (Packed53.rangeSplit 82
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case10Row_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case10Row_76_ok)
              (Packed53.rangeOne case10Row_77_ok)))
          (Packed53.rangeSplit 80
            (Packed53.rangeSplit 79
              (Packed53.rangeOne case10Row_78_ok)
              (Packed53.rangeOne case10Row_79_ok))
            (Packed53.rangeSplit 81
              (Packed53.rangeOne case10Row_80_ok)
              (Packed53.rangeOne case10Row_81_ok))))
        (Packed53.rangeSplit 86
          (Packed53.rangeSplit 84
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case10Row_82_ok)
              (Packed53.rangeOne case10Row_83_ok))
            (Packed53.rangeSplit 85
              (Packed53.rangeOne case10Row_84_ok)
              (Packed53.rangeOne case10Row_85_ok)))
          (Packed53.rangeSplit 88
            (Packed53.rangeSplit 87
              (Packed53.rangeOne case10Row_86_ok)
              (Packed53.rangeOne case10Row_87_ok))
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case10Row_88_ok)
              (Packed53.rangeOne case10Row_89_ok))))))
    (Packed53.rangeSplit 105
      (Packed53.rangeSplit 97
        (Packed53.rangeSplit 93
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case10Row_90_ok)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case10Row_91_ok)
              (Packed53.rangeOne case10Row_92_ok)))
          (Packed53.rangeSplit 95
            (Packed53.rangeSplit 94
              (Packed53.rangeOne case10Row_93_ok)
              (Packed53.rangeOne case10Row_94_ok))
            (Packed53.rangeSplit 96
              (Packed53.rangeOne case10Row_95_ok)
              (Packed53.rangeOne case10Row_96_ok))))
        (Packed53.rangeSplit 101
          (Packed53.rangeSplit 99
            (Packed53.rangeSplit 98
              (Packed53.rangeOne case10Row_97_ok)
              (Packed53.rangeOne case10Row_98_ok))
            (Packed53.rangeSplit 100
              (Packed53.rangeOne case10Row_99_ok)
              (Packed53.rangeOne case10Row_100_ok)))
          (Packed53.rangeSplit 103
            (Packed53.rangeSplit 102
              (Packed53.rangeOne case10Row_101_ok)
              (Packed53.rangeOne case10Row_102_ok))
            (Packed53.rangeSplit 104
              (Packed53.rangeOne case10Row_103_ok)
              (Packed53.rangeOne case10Row_104_ok)))))
      (Packed53.rangeSplit 112
        (Packed53.rangeSplit 108
          (Packed53.rangeSplit 106
            (Packed53.rangeOne case10Row_105_ok)
            (Packed53.rangeSplit 107
              (Packed53.rangeOne case10Row_106_ok)
              (Packed53.rangeOne case10Row_107_ok)))
          (Packed53.rangeSplit 110
            (Packed53.rangeSplit 109
              (Packed53.rangeOne case10Row_108_ok)
              (Packed53.rangeOne case10Row_109_ok))
            (Packed53.rangeSplit 111
              (Packed53.rangeOne case10Row_110_ok)
              (Packed53.rangeOne case10Row_111_ok))))
        (Packed53.rangeSplit 116
          (Packed53.rangeSplit 114
            (Packed53.rangeSplit 113
              (Packed53.rangeOne case10Row_112_ok)
              (Packed53.rangeOne case10Row_113_ok))
            (Packed53.rangeSplit 115
              (Packed53.rangeOne case10Row_114_ok)
              (Packed53.rangeOne case10Row_115_ok)))
          (Packed53.rangeSplit 118
            (Packed53.rangeSplit 117
              (Packed53.rangeOne case10Row_116_ok)
              (Packed53.rangeOne case10Row_117_ok))
            (Packed53.rangeSplit 119
              (Packed53.rangeOne case10Row_118_ok)
              (Packed53.rangeOne case10Row_119_ok)))))))

private theorem case10NBound_c2 (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 180) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 150
    (Packed53.rangeSplit 135
      (Packed53.rangeSplit 127
        (Packed53.rangeSplit 123
          (Packed53.rangeSplit 121
            (Packed53.rangeOne case10NBound_120_ok)
            (Packed53.rangeSplit 122
              (Packed53.rangeOne case10NBound_121_ok)
              (Packed53.rangeOne case10NBound_122_ok)))
          (Packed53.rangeSplit 125
            (Packed53.rangeSplit 124
              (Packed53.rangeOne case10NBound_123_ok)
              (Packed53.rangeOne case10NBound_124_ok))
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case10NBound_125_ok)
              (Packed53.rangeOne case10NBound_126_ok))))
        (Packed53.rangeSplit 131
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case10NBound_127_ok)
              (Packed53.rangeOne case10NBound_128_ok))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case10NBound_129_ok)
              (Packed53.rangeOne case10NBound_130_ok)))
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case10NBound_131_ok)
              (Packed53.rangeOne case10NBound_132_ok))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case10NBound_133_ok)
              (Packed53.rangeOne case10NBound_134_ok)))))
      (Packed53.rangeSplit 142
        (Packed53.rangeSplit 138
          (Packed53.rangeSplit 136
            (Packed53.rangeOne case10NBound_135_ok)
            (Packed53.rangeSplit 137
              (Packed53.rangeOne case10NBound_136_ok)
              (Packed53.rangeOne case10NBound_137_ok)))
          (Packed53.rangeSplit 140
            (Packed53.rangeSplit 139
              (Packed53.rangeOne case10NBound_138_ok)
              (Packed53.rangeOne case10NBound_139_ok))
            (Packed53.rangeSplit 141
              (Packed53.rangeOne case10NBound_140_ok)
              (Packed53.rangeOne case10NBound_141_ok))))
        (Packed53.rangeSplit 146
          (Packed53.rangeSplit 144
            (Packed53.rangeSplit 143
              (Packed53.rangeOne case10NBound_142_ok)
              (Packed53.rangeOne case10NBound_143_ok))
            (Packed53.rangeSplit 145
              (Packed53.rangeOne case10NBound_144_ok)
              (Packed53.rangeOne case10NBound_145_ok)))
          (Packed53.rangeSplit 148
            (Packed53.rangeSplit 147
              (Packed53.rangeOne case10NBound_146_ok)
              (Packed53.rangeOne case10NBound_147_ok))
            (Packed53.rangeSplit 149
              (Packed53.rangeOne case10NBound_148_ok)
              (Packed53.rangeOne case10NBound_149_ok))))))
    (Packed53.rangeSplit 165
      (Packed53.rangeSplit 157
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case10NBound_150_ok)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case10NBound_151_ok)
              (Packed53.rangeOne case10NBound_152_ok)))
          (Packed53.rangeSplit 155
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case10NBound_153_ok)
              (Packed53.rangeOne case10NBound_154_ok))
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case10NBound_155_ok)
              (Packed53.rangeOne case10NBound_156_ok))))
        (Packed53.rangeSplit 161
          (Packed53.rangeSplit 159
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case10NBound_157_ok)
              (Packed53.rangeOne case10NBound_158_ok))
            (Packed53.rangeSplit 160
              (Packed53.rangeOne case10NBound_159_ok)
              (Packed53.rangeOne case10NBound_160_ok)))
          (Packed53.rangeSplit 163
            (Packed53.rangeSplit 162
              (Packed53.rangeOne case10NBound_161_ok)
              (Packed53.rangeOne case10NBound_162_ok))
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case10NBound_163_ok)
              (Packed53.rangeOne case10NBound_164_ok)))))
      (Packed53.rangeSplit 172
        (Packed53.rangeSplit 168
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case10NBound_165_ok)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case10NBound_166_ok)
              (Packed53.rangeOne case10NBound_167_ok)))
          (Packed53.rangeSplit 170
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case10NBound_168_ok)
              (Packed53.rangeOne case10NBound_169_ok))
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case10NBound_170_ok)
              (Packed53.rangeOne case10NBound_171_ok))))
        (Packed53.rangeSplit 176
          (Packed53.rangeSplit 174
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case10NBound_172_ok)
              (Packed53.rangeOne case10NBound_173_ok))
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case10NBound_174_ok)
              (Packed53.rangeOne case10NBound_175_ok)))
          (Packed53.rangeSplit 178
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case10NBound_176_ok)
              (Packed53.rangeOne case10NBound_177_ok))
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case10NBound_178_ok)
              (Packed53.rangeOne case10NBound_179_ok)))))))

private theorem case10MRow_bind_c2 (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 180) :
    case10MRows_2.getD (i - 120) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 150
    (Packed53.rangeSplit 135
      (Packed53.rangeSplit 127
        (Packed53.rangeSplit 123
          (Packed53.rangeSplit 121
            (Packed53.rangeOne case10MRow_120_bind)
            (Packed53.rangeSplit 122
              (Packed53.rangeOne case10MRow_121_bind)
              (Packed53.rangeOne case10MRow_122_bind)))
          (Packed53.rangeSplit 125
            (Packed53.rangeSplit 124
              (Packed53.rangeOne case10MRow_123_bind)
              (Packed53.rangeOne case10MRow_124_bind))
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case10MRow_125_bind)
              (Packed53.rangeOne case10MRow_126_bind))))
        (Packed53.rangeSplit 131
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case10MRow_127_bind)
              (Packed53.rangeOne case10MRow_128_bind))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case10MRow_129_bind)
              (Packed53.rangeOne case10MRow_130_bind)))
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case10MRow_131_bind)
              (Packed53.rangeOne case10MRow_132_bind))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case10MRow_133_bind)
              (Packed53.rangeOne case10MRow_134_bind)))))
      (Packed53.rangeSplit 142
        (Packed53.rangeSplit 138
          (Packed53.rangeSplit 136
            (Packed53.rangeOne case10MRow_135_bind)
            (Packed53.rangeSplit 137
              (Packed53.rangeOne case10MRow_136_bind)
              (Packed53.rangeOne case10MRow_137_bind)))
          (Packed53.rangeSplit 140
            (Packed53.rangeSplit 139
              (Packed53.rangeOne case10MRow_138_bind)
              (Packed53.rangeOne case10MRow_139_bind))
            (Packed53.rangeSplit 141
              (Packed53.rangeOne case10MRow_140_bind)
              (Packed53.rangeOne case10MRow_141_bind))))
        (Packed53.rangeSplit 146
          (Packed53.rangeSplit 144
            (Packed53.rangeSplit 143
              (Packed53.rangeOne case10MRow_142_bind)
              (Packed53.rangeOne case10MRow_143_bind))
            (Packed53.rangeSplit 145
              (Packed53.rangeOne case10MRow_144_bind)
              (Packed53.rangeOne case10MRow_145_bind)))
          (Packed53.rangeSplit 148
            (Packed53.rangeSplit 147
              (Packed53.rangeOne case10MRow_146_bind)
              (Packed53.rangeOne case10MRow_147_bind))
            (Packed53.rangeSplit 149
              (Packed53.rangeOne case10MRow_148_bind)
              (Packed53.rangeOne case10MRow_149_bind))))))
    (Packed53.rangeSplit 165
      (Packed53.rangeSplit 157
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case10MRow_150_bind)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case10MRow_151_bind)
              (Packed53.rangeOne case10MRow_152_bind)))
          (Packed53.rangeSplit 155
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case10MRow_153_bind)
              (Packed53.rangeOne case10MRow_154_bind))
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case10MRow_155_bind)
              (Packed53.rangeOne case10MRow_156_bind))))
        (Packed53.rangeSplit 161
          (Packed53.rangeSplit 159
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case10MRow_157_bind)
              (Packed53.rangeOne case10MRow_158_bind))
            (Packed53.rangeSplit 160
              (Packed53.rangeOne case10MRow_159_bind)
              (Packed53.rangeOne case10MRow_160_bind)))
          (Packed53.rangeSplit 163
            (Packed53.rangeSplit 162
              (Packed53.rangeOne case10MRow_161_bind)
              (Packed53.rangeOne case10MRow_162_bind))
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case10MRow_163_bind)
              (Packed53.rangeOne case10MRow_164_bind)))))
      (Packed53.rangeSplit 172
        (Packed53.rangeSplit 168
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case10MRow_165_bind)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case10MRow_166_bind)
              (Packed53.rangeOne case10MRow_167_bind)))
          (Packed53.rangeSplit 170
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case10MRow_168_bind)
              (Packed53.rangeOne case10MRow_169_bind))
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case10MRow_170_bind)
              (Packed53.rangeOne case10MRow_171_bind))))
        (Packed53.rangeSplit 176
          (Packed53.rangeSplit 174
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case10MRow_172_bind)
              (Packed53.rangeOne case10MRow_173_bind))
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case10MRow_174_bind)
              (Packed53.rangeOne case10MRow_175_bind)))
          (Packed53.rangeSplit 178
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case10MRow_176_bind)
              (Packed53.rangeOne case10MRow_177_bind))
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case10MRow_178_bind)
              (Packed53.rangeOne case10MRow_179_bind)))))))

private theorem case10Row_ok_c2 (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 180) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_2.getD (i - 120) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 150
    (Packed53.rangeSplit 135
      (Packed53.rangeSplit 127
        (Packed53.rangeSplit 123
          (Packed53.rangeSplit 121
            (Packed53.rangeOne case10Row_120_ok)
            (Packed53.rangeSplit 122
              (Packed53.rangeOne case10Row_121_ok)
              (Packed53.rangeOne case10Row_122_ok)))
          (Packed53.rangeSplit 125
            (Packed53.rangeSplit 124
              (Packed53.rangeOne case10Row_123_ok)
              (Packed53.rangeOne case10Row_124_ok))
            (Packed53.rangeSplit 126
              (Packed53.rangeOne case10Row_125_ok)
              (Packed53.rangeOne case10Row_126_ok))))
        (Packed53.rangeSplit 131
          (Packed53.rangeSplit 129
            (Packed53.rangeSplit 128
              (Packed53.rangeOne case10Row_127_ok)
              (Packed53.rangeOne case10Row_128_ok))
            (Packed53.rangeSplit 130
              (Packed53.rangeOne case10Row_129_ok)
              (Packed53.rangeOne case10Row_130_ok)))
          (Packed53.rangeSplit 133
            (Packed53.rangeSplit 132
              (Packed53.rangeOne case10Row_131_ok)
              (Packed53.rangeOne case10Row_132_ok))
            (Packed53.rangeSplit 134
              (Packed53.rangeOne case10Row_133_ok)
              (Packed53.rangeOne case10Row_134_ok)))))
      (Packed53.rangeSplit 142
        (Packed53.rangeSplit 138
          (Packed53.rangeSplit 136
            (Packed53.rangeOne case10Row_135_ok)
            (Packed53.rangeSplit 137
              (Packed53.rangeOne case10Row_136_ok)
              (Packed53.rangeOne case10Row_137_ok)))
          (Packed53.rangeSplit 140
            (Packed53.rangeSplit 139
              (Packed53.rangeOne case10Row_138_ok)
              (Packed53.rangeOne case10Row_139_ok))
            (Packed53.rangeSplit 141
              (Packed53.rangeOne case10Row_140_ok)
              (Packed53.rangeOne case10Row_141_ok))))
        (Packed53.rangeSplit 146
          (Packed53.rangeSplit 144
            (Packed53.rangeSplit 143
              (Packed53.rangeOne case10Row_142_ok)
              (Packed53.rangeOne case10Row_143_ok))
            (Packed53.rangeSplit 145
              (Packed53.rangeOne case10Row_144_ok)
              (Packed53.rangeOne case10Row_145_ok)))
          (Packed53.rangeSplit 148
            (Packed53.rangeSplit 147
              (Packed53.rangeOne case10Row_146_ok)
              (Packed53.rangeOne case10Row_147_ok))
            (Packed53.rangeSplit 149
              (Packed53.rangeOne case10Row_148_ok)
              (Packed53.rangeOne case10Row_149_ok))))))
    (Packed53.rangeSplit 165
      (Packed53.rangeSplit 157
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case10Row_150_ok)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case10Row_151_ok)
              (Packed53.rangeOne case10Row_152_ok)))
          (Packed53.rangeSplit 155
            (Packed53.rangeSplit 154
              (Packed53.rangeOne case10Row_153_ok)
              (Packed53.rangeOne case10Row_154_ok))
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case10Row_155_ok)
              (Packed53.rangeOne case10Row_156_ok))))
        (Packed53.rangeSplit 161
          (Packed53.rangeSplit 159
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case10Row_157_ok)
              (Packed53.rangeOne case10Row_158_ok))
            (Packed53.rangeSplit 160
              (Packed53.rangeOne case10Row_159_ok)
              (Packed53.rangeOne case10Row_160_ok)))
          (Packed53.rangeSplit 163
            (Packed53.rangeSplit 162
              (Packed53.rangeOne case10Row_161_ok)
              (Packed53.rangeOne case10Row_162_ok))
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case10Row_163_ok)
              (Packed53.rangeOne case10Row_164_ok)))))
      (Packed53.rangeSplit 172
        (Packed53.rangeSplit 168
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case10Row_165_ok)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case10Row_166_ok)
              (Packed53.rangeOne case10Row_167_ok)))
          (Packed53.rangeSplit 170
            (Packed53.rangeSplit 169
              (Packed53.rangeOne case10Row_168_ok)
              (Packed53.rangeOne case10Row_169_ok))
            (Packed53.rangeSplit 171
              (Packed53.rangeOne case10Row_170_ok)
              (Packed53.rangeOne case10Row_171_ok))))
        (Packed53.rangeSplit 176
          (Packed53.rangeSplit 174
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case10Row_172_ok)
              (Packed53.rangeOne case10Row_173_ok))
            (Packed53.rangeSplit 175
              (Packed53.rangeOne case10Row_174_ok)
              (Packed53.rangeOne case10Row_175_ok)))
          (Packed53.rangeSplit 178
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case10Row_176_ok)
              (Packed53.rangeOne case10Row_177_ok))
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case10Row_178_ok)
              (Packed53.rangeOne case10Row_179_ok)))))))

private theorem case10NBound_c3 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 240) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 210
    (Packed53.rangeSplit 195
      (Packed53.rangeSplit 187
        (Packed53.rangeSplit 183
          (Packed53.rangeSplit 181
            (Packed53.rangeOne case10NBound_180_ok)
            (Packed53.rangeSplit 182
              (Packed53.rangeOne case10NBound_181_ok)
              (Packed53.rangeOne case10NBound_182_ok)))
          (Packed53.rangeSplit 185
            (Packed53.rangeSplit 184
              (Packed53.rangeOne case10NBound_183_ok)
              (Packed53.rangeOne case10NBound_184_ok))
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case10NBound_185_ok)
              (Packed53.rangeOne case10NBound_186_ok))))
        (Packed53.rangeSplit 191
          (Packed53.rangeSplit 189
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case10NBound_187_ok)
              (Packed53.rangeOne case10NBound_188_ok))
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case10NBound_189_ok)
              (Packed53.rangeOne case10NBound_190_ok)))
          (Packed53.rangeSplit 193
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case10NBound_191_ok)
              (Packed53.rangeOne case10NBound_192_ok))
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case10NBound_193_ok)
              (Packed53.rangeOne case10NBound_194_ok)))))
      (Packed53.rangeSplit 202
        (Packed53.rangeSplit 198
          (Packed53.rangeSplit 196
            (Packed53.rangeOne case10NBound_195_ok)
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case10NBound_196_ok)
              (Packed53.rangeOne case10NBound_197_ok)))
          (Packed53.rangeSplit 200
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case10NBound_198_ok)
              (Packed53.rangeOne case10NBound_199_ok))
            (Packed53.rangeSplit 201
              (Packed53.rangeOne case10NBound_200_ok)
              (Packed53.rangeOne case10NBound_201_ok))))
        (Packed53.rangeSplit 206
          (Packed53.rangeSplit 204
            (Packed53.rangeSplit 203
              (Packed53.rangeOne case10NBound_202_ok)
              (Packed53.rangeOne case10NBound_203_ok))
            (Packed53.rangeSplit 205
              (Packed53.rangeOne case10NBound_204_ok)
              (Packed53.rangeOne case10NBound_205_ok)))
          (Packed53.rangeSplit 208
            (Packed53.rangeSplit 207
              (Packed53.rangeOne case10NBound_206_ok)
              (Packed53.rangeOne case10NBound_207_ok))
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case10NBound_208_ok)
              (Packed53.rangeOne case10NBound_209_ok))))))
    (Packed53.rangeSplit 225
      (Packed53.rangeSplit 217
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case10NBound_210_ok)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case10NBound_211_ok)
              (Packed53.rangeOne case10NBound_212_ok)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case10NBound_213_ok)
              (Packed53.rangeOne case10NBound_214_ok))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case10NBound_215_ok)
              (Packed53.rangeOne case10NBound_216_ok))))
        (Packed53.rangeSplit 221
          (Packed53.rangeSplit 219
            (Packed53.rangeSplit 218
              (Packed53.rangeOne case10NBound_217_ok)
              (Packed53.rangeOne case10NBound_218_ok))
            (Packed53.rangeSplit 220
              (Packed53.rangeOne case10NBound_219_ok)
              (Packed53.rangeOne case10NBound_220_ok)))
          (Packed53.rangeSplit 223
            (Packed53.rangeSplit 222
              (Packed53.rangeOne case10NBound_221_ok)
              (Packed53.rangeOne case10NBound_222_ok))
            (Packed53.rangeSplit 224
              (Packed53.rangeOne case10NBound_223_ok)
              (Packed53.rangeOne case10NBound_224_ok)))))
      (Packed53.rangeSplit 232
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeOne case10NBound_225_ok)
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case10NBound_226_ok)
              (Packed53.rangeOne case10NBound_227_ok)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case10NBound_228_ok)
              (Packed53.rangeOne case10NBound_229_ok))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case10NBound_230_ok)
              (Packed53.rangeOne case10NBound_231_ok))))
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case10NBound_232_ok)
              (Packed53.rangeOne case10NBound_233_ok))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case10NBound_234_ok)
              (Packed53.rangeOne case10NBound_235_ok)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case10NBound_236_ok)
              (Packed53.rangeOne case10NBound_237_ok))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case10NBound_238_ok)
              (Packed53.rangeOne case10NBound_239_ok)))))))

private theorem case10MRow_bind_c3 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 240) :
    case10MRows_3.getD (i - 180) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 210
    (Packed53.rangeSplit 195
      (Packed53.rangeSplit 187
        (Packed53.rangeSplit 183
          (Packed53.rangeSplit 181
            (Packed53.rangeOne case10MRow_180_bind)
            (Packed53.rangeSplit 182
              (Packed53.rangeOne case10MRow_181_bind)
              (Packed53.rangeOne case10MRow_182_bind)))
          (Packed53.rangeSplit 185
            (Packed53.rangeSplit 184
              (Packed53.rangeOne case10MRow_183_bind)
              (Packed53.rangeOne case10MRow_184_bind))
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case10MRow_185_bind)
              (Packed53.rangeOne case10MRow_186_bind))))
        (Packed53.rangeSplit 191
          (Packed53.rangeSplit 189
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case10MRow_187_bind)
              (Packed53.rangeOne case10MRow_188_bind))
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case10MRow_189_bind)
              (Packed53.rangeOne case10MRow_190_bind)))
          (Packed53.rangeSplit 193
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case10MRow_191_bind)
              (Packed53.rangeOne case10MRow_192_bind))
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case10MRow_193_bind)
              (Packed53.rangeOne case10MRow_194_bind)))))
      (Packed53.rangeSplit 202
        (Packed53.rangeSplit 198
          (Packed53.rangeSplit 196
            (Packed53.rangeOne case10MRow_195_bind)
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case10MRow_196_bind)
              (Packed53.rangeOne case10MRow_197_bind)))
          (Packed53.rangeSplit 200
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case10MRow_198_bind)
              (Packed53.rangeOne case10MRow_199_bind))
            (Packed53.rangeSplit 201
              (Packed53.rangeOne case10MRow_200_bind)
              (Packed53.rangeOne case10MRow_201_bind))))
        (Packed53.rangeSplit 206
          (Packed53.rangeSplit 204
            (Packed53.rangeSplit 203
              (Packed53.rangeOne case10MRow_202_bind)
              (Packed53.rangeOne case10MRow_203_bind))
            (Packed53.rangeSplit 205
              (Packed53.rangeOne case10MRow_204_bind)
              (Packed53.rangeOne case10MRow_205_bind)))
          (Packed53.rangeSplit 208
            (Packed53.rangeSplit 207
              (Packed53.rangeOne case10MRow_206_bind)
              (Packed53.rangeOne case10MRow_207_bind))
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case10MRow_208_bind)
              (Packed53.rangeOne case10MRow_209_bind))))))
    (Packed53.rangeSplit 225
      (Packed53.rangeSplit 217
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case10MRow_210_bind)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case10MRow_211_bind)
              (Packed53.rangeOne case10MRow_212_bind)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case10MRow_213_bind)
              (Packed53.rangeOne case10MRow_214_bind))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case10MRow_215_bind)
              (Packed53.rangeOne case10MRow_216_bind))))
        (Packed53.rangeSplit 221
          (Packed53.rangeSplit 219
            (Packed53.rangeSplit 218
              (Packed53.rangeOne case10MRow_217_bind)
              (Packed53.rangeOne case10MRow_218_bind))
            (Packed53.rangeSplit 220
              (Packed53.rangeOne case10MRow_219_bind)
              (Packed53.rangeOne case10MRow_220_bind)))
          (Packed53.rangeSplit 223
            (Packed53.rangeSplit 222
              (Packed53.rangeOne case10MRow_221_bind)
              (Packed53.rangeOne case10MRow_222_bind))
            (Packed53.rangeSplit 224
              (Packed53.rangeOne case10MRow_223_bind)
              (Packed53.rangeOne case10MRow_224_bind)))))
      (Packed53.rangeSplit 232
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeOne case10MRow_225_bind)
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case10MRow_226_bind)
              (Packed53.rangeOne case10MRow_227_bind)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case10MRow_228_bind)
              (Packed53.rangeOne case10MRow_229_bind))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case10MRow_230_bind)
              (Packed53.rangeOne case10MRow_231_bind))))
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case10MRow_232_bind)
              (Packed53.rangeOne case10MRow_233_bind))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case10MRow_234_bind)
              (Packed53.rangeOne case10MRow_235_bind)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case10MRow_236_bind)
              (Packed53.rangeOne case10MRow_237_bind))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case10MRow_238_bind)
              (Packed53.rangeOne case10MRow_239_bind)))))))

private theorem case10Row_ok_c3 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 240) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_3.getD (i - 180) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 210
    (Packed53.rangeSplit 195
      (Packed53.rangeSplit 187
        (Packed53.rangeSplit 183
          (Packed53.rangeSplit 181
            (Packed53.rangeOne case10Row_180_ok)
            (Packed53.rangeSplit 182
              (Packed53.rangeOne case10Row_181_ok)
              (Packed53.rangeOne case10Row_182_ok)))
          (Packed53.rangeSplit 185
            (Packed53.rangeSplit 184
              (Packed53.rangeOne case10Row_183_ok)
              (Packed53.rangeOne case10Row_184_ok))
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case10Row_185_ok)
              (Packed53.rangeOne case10Row_186_ok))))
        (Packed53.rangeSplit 191
          (Packed53.rangeSplit 189
            (Packed53.rangeSplit 188
              (Packed53.rangeOne case10Row_187_ok)
              (Packed53.rangeOne case10Row_188_ok))
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case10Row_189_ok)
              (Packed53.rangeOne case10Row_190_ok)))
          (Packed53.rangeSplit 193
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case10Row_191_ok)
              (Packed53.rangeOne case10Row_192_ok))
            (Packed53.rangeSplit 194
              (Packed53.rangeOne case10Row_193_ok)
              (Packed53.rangeOne case10Row_194_ok)))))
      (Packed53.rangeSplit 202
        (Packed53.rangeSplit 198
          (Packed53.rangeSplit 196
            (Packed53.rangeOne case10Row_195_ok)
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case10Row_196_ok)
              (Packed53.rangeOne case10Row_197_ok)))
          (Packed53.rangeSplit 200
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case10Row_198_ok)
              (Packed53.rangeOne case10Row_199_ok))
            (Packed53.rangeSplit 201
              (Packed53.rangeOne case10Row_200_ok)
              (Packed53.rangeOne case10Row_201_ok))))
        (Packed53.rangeSplit 206
          (Packed53.rangeSplit 204
            (Packed53.rangeSplit 203
              (Packed53.rangeOne case10Row_202_ok)
              (Packed53.rangeOne case10Row_203_ok))
            (Packed53.rangeSplit 205
              (Packed53.rangeOne case10Row_204_ok)
              (Packed53.rangeOne case10Row_205_ok)))
          (Packed53.rangeSplit 208
            (Packed53.rangeSplit 207
              (Packed53.rangeOne case10Row_206_ok)
              (Packed53.rangeOne case10Row_207_ok))
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case10Row_208_ok)
              (Packed53.rangeOne case10Row_209_ok))))))
    (Packed53.rangeSplit 225
      (Packed53.rangeSplit 217
        (Packed53.rangeSplit 213
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case10Row_210_ok)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case10Row_211_ok)
              (Packed53.rangeOne case10Row_212_ok)))
          (Packed53.rangeSplit 215
            (Packed53.rangeSplit 214
              (Packed53.rangeOne case10Row_213_ok)
              (Packed53.rangeOne case10Row_214_ok))
            (Packed53.rangeSplit 216
              (Packed53.rangeOne case10Row_215_ok)
              (Packed53.rangeOne case10Row_216_ok))))
        (Packed53.rangeSplit 221
          (Packed53.rangeSplit 219
            (Packed53.rangeSplit 218
              (Packed53.rangeOne case10Row_217_ok)
              (Packed53.rangeOne case10Row_218_ok))
            (Packed53.rangeSplit 220
              (Packed53.rangeOne case10Row_219_ok)
              (Packed53.rangeOne case10Row_220_ok)))
          (Packed53.rangeSplit 223
            (Packed53.rangeSplit 222
              (Packed53.rangeOne case10Row_221_ok)
              (Packed53.rangeOne case10Row_222_ok))
            (Packed53.rangeSplit 224
              (Packed53.rangeOne case10Row_223_ok)
              (Packed53.rangeOne case10Row_224_ok)))))
      (Packed53.rangeSplit 232
        (Packed53.rangeSplit 228
          (Packed53.rangeSplit 226
            (Packed53.rangeOne case10Row_225_ok)
            (Packed53.rangeSplit 227
              (Packed53.rangeOne case10Row_226_ok)
              (Packed53.rangeOne case10Row_227_ok)))
          (Packed53.rangeSplit 230
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case10Row_228_ok)
              (Packed53.rangeOne case10Row_229_ok))
            (Packed53.rangeSplit 231
              (Packed53.rangeOne case10Row_230_ok)
              (Packed53.rangeOne case10Row_231_ok))))
        (Packed53.rangeSplit 236
          (Packed53.rangeSplit 234
            (Packed53.rangeSplit 233
              (Packed53.rangeOne case10Row_232_ok)
              (Packed53.rangeOne case10Row_233_ok))
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case10Row_234_ok)
              (Packed53.rangeOne case10Row_235_ok)))
          (Packed53.rangeSplit 238
            (Packed53.rangeSplit 237
              (Packed53.rangeOne case10Row_236_ok)
              (Packed53.rangeOne case10Row_237_ok))
            (Packed53.rangeSplit 239
              (Packed53.rangeOne case10Row_238_ok)
              (Packed53.rangeOne case10Row_239_ok)))))))

private theorem case10NBound_c4 (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 300) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 270
    (Packed53.rangeSplit 255
      (Packed53.rangeSplit 247
        (Packed53.rangeSplit 243
          (Packed53.rangeSplit 241
            (Packed53.rangeOne case10NBound_240_ok)
            (Packed53.rangeSplit 242
              (Packed53.rangeOne case10NBound_241_ok)
              (Packed53.rangeOne case10NBound_242_ok)))
          (Packed53.rangeSplit 245
            (Packed53.rangeSplit 244
              (Packed53.rangeOne case10NBound_243_ok)
              (Packed53.rangeOne case10NBound_244_ok))
            (Packed53.rangeSplit 246
              (Packed53.rangeOne case10NBound_245_ok)
              (Packed53.rangeOne case10NBound_246_ok))))
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeSplit 248
              (Packed53.rangeOne case10NBound_247_ok)
              (Packed53.rangeOne case10NBound_248_ok))
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case10NBound_249_ok)
              (Packed53.rangeOne case10NBound_250_ok)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case10NBound_251_ok)
              (Packed53.rangeOne case10NBound_252_ok))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case10NBound_253_ok)
              (Packed53.rangeOne case10NBound_254_ok)))))
      (Packed53.rangeSplit 262
        (Packed53.rangeSplit 258
          (Packed53.rangeSplit 256
            (Packed53.rangeOne case10NBound_255_ok)
            (Packed53.rangeSplit 257
              (Packed53.rangeOne case10NBound_256_ok)
              (Packed53.rangeOne case10NBound_257_ok)))
          (Packed53.rangeSplit 260
            (Packed53.rangeSplit 259
              (Packed53.rangeOne case10NBound_258_ok)
              (Packed53.rangeOne case10NBound_259_ok))
            (Packed53.rangeSplit 261
              (Packed53.rangeOne case10NBound_260_ok)
              (Packed53.rangeOne case10NBound_261_ok))))
        (Packed53.rangeSplit 266
          (Packed53.rangeSplit 264
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case10NBound_262_ok)
              (Packed53.rangeOne case10NBound_263_ok))
            (Packed53.rangeSplit 265
              (Packed53.rangeOne case10NBound_264_ok)
              (Packed53.rangeOne case10NBound_265_ok)))
          (Packed53.rangeSplit 268
            (Packed53.rangeSplit 267
              (Packed53.rangeOne case10NBound_266_ok)
              (Packed53.rangeOne case10NBound_267_ok))
            (Packed53.rangeSplit 269
              (Packed53.rangeOne case10NBound_268_ok)
              (Packed53.rangeOne case10NBound_269_ok))))))
    (Packed53.rangeSplit 285
      (Packed53.rangeSplit 277
        (Packed53.rangeSplit 273
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case10NBound_270_ok)
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case10NBound_271_ok)
              (Packed53.rangeOne case10NBound_272_ok)))
          (Packed53.rangeSplit 275
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case10NBound_273_ok)
              (Packed53.rangeOne case10NBound_274_ok))
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case10NBound_275_ok)
              (Packed53.rangeOne case10NBound_276_ok))))
        (Packed53.rangeSplit 281
          (Packed53.rangeSplit 279
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case10NBound_277_ok)
              (Packed53.rangeOne case10NBound_278_ok))
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case10NBound_279_ok)
              (Packed53.rangeOne case10NBound_280_ok)))
          (Packed53.rangeSplit 283
            (Packed53.rangeSplit 282
              (Packed53.rangeOne case10NBound_281_ok)
              (Packed53.rangeOne case10NBound_282_ok))
            (Packed53.rangeSplit 284
              (Packed53.rangeOne case10NBound_283_ok)
              (Packed53.rangeOne case10NBound_284_ok)))))
      (Packed53.rangeSplit 292
        (Packed53.rangeSplit 288
          (Packed53.rangeSplit 286
            (Packed53.rangeOne case10NBound_285_ok)
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case10NBound_286_ok)
              (Packed53.rangeOne case10NBound_287_ok)))
          (Packed53.rangeSplit 290
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case10NBound_288_ok)
              (Packed53.rangeOne case10NBound_289_ok))
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case10NBound_290_ok)
              (Packed53.rangeOne case10NBound_291_ok))))
        (Packed53.rangeSplit 296
          (Packed53.rangeSplit 294
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case10NBound_292_ok)
              (Packed53.rangeOne case10NBound_293_ok))
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case10NBound_294_ok)
              (Packed53.rangeOne case10NBound_295_ok)))
          (Packed53.rangeSplit 298
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case10NBound_296_ok)
              (Packed53.rangeOne case10NBound_297_ok))
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case10NBound_298_ok)
              (Packed53.rangeOne case10NBound_299_ok)))))))

private theorem case10MRow_bind_c4 (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 300) :
    case10MRows_4.getD (i - 240) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 270
    (Packed53.rangeSplit 255
      (Packed53.rangeSplit 247
        (Packed53.rangeSplit 243
          (Packed53.rangeSplit 241
            (Packed53.rangeOne case10MRow_240_bind)
            (Packed53.rangeSplit 242
              (Packed53.rangeOne case10MRow_241_bind)
              (Packed53.rangeOne case10MRow_242_bind)))
          (Packed53.rangeSplit 245
            (Packed53.rangeSplit 244
              (Packed53.rangeOne case10MRow_243_bind)
              (Packed53.rangeOne case10MRow_244_bind))
            (Packed53.rangeSplit 246
              (Packed53.rangeOne case10MRow_245_bind)
              (Packed53.rangeOne case10MRow_246_bind))))
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeSplit 248
              (Packed53.rangeOne case10MRow_247_bind)
              (Packed53.rangeOne case10MRow_248_bind))
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case10MRow_249_bind)
              (Packed53.rangeOne case10MRow_250_bind)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case10MRow_251_bind)
              (Packed53.rangeOne case10MRow_252_bind))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case10MRow_253_bind)
              (Packed53.rangeOne case10MRow_254_bind)))))
      (Packed53.rangeSplit 262
        (Packed53.rangeSplit 258
          (Packed53.rangeSplit 256
            (Packed53.rangeOne case10MRow_255_bind)
            (Packed53.rangeSplit 257
              (Packed53.rangeOne case10MRow_256_bind)
              (Packed53.rangeOne case10MRow_257_bind)))
          (Packed53.rangeSplit 260
            (Packed53.rangeSplit 259
              (Packed53.rangeOne case10MRow_258_bind)
              (Packed53.rangeOne case10MRow_259_bind))
            (Packed53.rangeSplit 261
              (Packed53.rangeOne case10MRow_260_bind)
              (Packed53.rangeOne case10MRow_261_bind))))
        (Packed53.rangeSplit 266
          (Packed53.rangeSplit 264
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case10MRow_262_bind)
              (Packed53.rangeOne case10MRow_263_bind))
            (Packed53.rangeSplit 265
              (Packed53.rangeOne case10MRow_264_bind)
              (Packed53.rangeOne case10MRow_265_bind)))
          (Packed53.rangeSplit 268
            (Packed53.rangeSplit 267
              (Packed53.rangeOne case10MRow_266_bind)
              (Packed53.rangeOne case10MRow_267_bind))
            (Packed53.rangeSplit 269
              (Packed53.rangeOne case10MRow_268_bind)
              (Packed53.rangeOne case10MRow_269_bind))))))
    (Packed53.rangeSplit 285
      (Packed53.rangeSplit 277
        (Packed53.rangeSplit 273
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case10MRow_270_bind)
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case10MRow_271_bind)
              (Packed53.rangeOne case10MRow_272_bind)))
          (Packed53.rangeSplit 275
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case10MRow_273_bind)
              (Packed53.rangeOne case10MRow_274_bind))
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case10MRow_275_bind)
              (Packed53.rangeOne case10MRow_276_bind))))
        (Packed53.rangeSplit 281
          (Packed53.rangeSplit 279
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case10MRow_277_bind)
              (Packed53.rangeOne case10MRow_278_bind))
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case10MRow_279_bind)
              (Packed53.rangeOne case10MRow_280_bind)))
          (Packed53.rangeSplit 283
            (Packed53.rangeSplit 282
              (Packed53.rangeOne case10MRow_281_bind)
              (Packed53.rangeOne case10MRow_282_bind))
            (Packed53.rangeSplit 284
              (Packed53.rangeOne case10MRow_283_bind)
              (Packed53.rangeOne case10MRow_284_bind)))))
      (Packed53.rangeSplit 292
        (Packed53.rangeSplit 288
          (Packed53.rangeSplit 286
            (Packed53.rangeOne case10MRow_285_bind)
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case10MRow_286_bind)
              (Packed53.rangeOne case10MRow_287_bind)))
          (Packed53.rangeSplit 290
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case10MRow_288_bind)
              (Packed53.rangeOne case10MRow_289_bind))
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case10MRow_290_bind)
              (Packed53.rangeOne case10MRow_291_bind))))
        (Packed53.rangeSplit 296
          (Packed53.rangeSplit 294
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case10MRow_292_bind)
              (Packed53.rangeOne case10MRow_293_bind))
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case10MRow_294_bind)
              (Packed53.rangeOne case10MRow_295_bind)))
          (Packed53.rangeSplit 298
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case10MRow_296_bind)
              (Packed53.rangeOne case10MRow_297_bind))
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case10MRow_298_bind)
              (Packed53.rangeOne case10MRow_299_bind)))))))

private theorem case10Row_ok_c4 (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 300) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_4.getD (i - 240) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 270
    (Packed53.rangeSplit 255
      (Packed53.rangeSplit 247
        (Packed53.rangeSplit 243
          (Packed53.rangeSplit 241
            (Packed53.rangeOne case10Row_240_ok)
            (Packed53.rangeSplit 242
              (Packed53.rangeOne case10Row_241_ok)
              (Packed53.rangeOne case10Row_242_ok)))
          (Packed53.rangeSplit 245
            (Packed53.rangeSplit 244
              (Packed53.rangeOne case10Row_243_ok)
              (Packed53.rangeOne case10Row_244_ok))
            (Packed53.rangeSplit 246
              (Packed53.rangeOne case10Row_245_ok)
              (Packed53.rangeOne case10Row_246_ok))))
        (Packed53.rangeSplit 251
          (Packed53.rangeSplit 249
            (Packed53.rangeSplit 248
              (Packed53.rangeOne case10Row_247_ok)
              (Packed53.rangeOne case10Row_248_ok))
            (Packed53.rangeSplit 250
              (Packed53.rangeOne case10Row_249_ok)
              (Packed53.rangeOne case10Row_250_ok)))
          (Packed53.rangeSplit 253
            (Packed53.rangeSplit 252
              (Packed53.rangeOne case10Row_251_ok)
              (Packed53.rangeOne case10Row_252_ok))
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case10Row_253_ok)
              (Packed53.rangeOne case10Row_254_ok)))))
      (Packed53.rangeSplit 262
        (Packed53.rangeSplit 258
          (Packed53.rangeSplit 256
            (Packed53.rangeOne case10Row_255_ok)
            (Packed53.rangeSplit 257
              (Packed53.rangeOne case10Row_256_ok)
              (Packed53.rangeOne case10Row_257_ok)))
          (Packed53.rangeSplit 260
            (Packed53.rangeSplit 259
              (Packed53.rangeOne case10Row_258_ok)
              (Packed53.rangeOne case10Row_259_ok))
            (Packed53.rangeSplit 261
              (Packed53.rangeOne case10Row_260_ok)
              (Packed53.rangeOne case10Row_261_ok))))
        (Packed53.rangeSplit 266
          (Packed53.rangeSplit 264
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case10Row_262_ok)
              (Packed53.rangeOne case10Row_263_ok))
            (Packed53.rangeSplit 265
              (Packed53.rangeOne case10Row_264_ok)
              (Packed53.rangeOne case10Row_265_ok)))
          (Packed53.rangeSplit 268
            (Packed53.rangeSplit 267
              (Packed53.rangeOne case10Row_266_ok)
              (Packed53.rangeOne case10Row_267_ok))
            (Packed53.rangeSplit 269
              (Packed53.rangeOne case10Row_268_ok)
              (Packed53.rangeOne case10Row_269_ok))))))
    (Packed53.rangeSplit 285
      (Packed53.rangeSplit 277
        (Packed53.rangeSplit 273
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case10Row_270_ok)
            (Packed53.rangeSplit 272
              (Packed53.rangeOne case10Row_271_ok)
              (Packed53.rangeOne case10Row_272_ok)))
          (Packed53.rangeSplit 275
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case10Row_273_ok)
              (Packed53.rangeOne case10Row_274_ok))
            (Packed53.rangeSplit 276
              (Packed53.rangeOne case10Row_275_ok)
              (Packed53.rangeOne case10Row_276_ok))))
        (Packed53.rangeSplit 281
          (Packed53.rangeSplit 279
            (Packed53.rangeSplit 278
              (Packed53.rangeOne case10Row_277_ok)
              (Packed53.rangeOne case10Row_278_ok))
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case10Row_279_ok)
              (Packed53.rangeOne case10Row_280_ok)))
          (Packed53.rangeSplit 283
            (Packed53.rangeSplit 282
              (Packed53.rangeOne case10Row_281_ok)
              (Packed53.rangeOne case10Row_282_ok))
            (Packed53.rangeSplit 284
              (Packed53.rangeOne case10Row_283_ok)
              (Packed53.rangeOne case10Row_284_ok)))))
      (Packed53.rangeSplit 292
        (Packed53.rangeSplit 288
          (Packed53.rangeSplit 286
            (Packed53.rangeOne case10Row_285_ok)
            (Packed53.rangeSplit 287
              (Packed53.rangeOne case10Row_286_ok)
              (Packed53.rangeOne case10Row_287_ok)))
          (Packed53.rangeSplit 290
            (Packed53.rangeSplit 289
              (Packed53.rangeOne case10Row_288_ok)
              (Packed53.rangeOne case10Row_289_ok))
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case10Row_290_ok)
              (Packed53.rangeOne case10Row_291_ok))))
        (Packed53.rangeSplit 296
          (Packed53.rangeSplit 294
            (Packed53.rangeSplit 293
              (Packed53.rangeOne case10Row_292_ok)
              (Packed53.rangeOne case10Row_293_ok))
            (Packed53.rangeSplit 295
              (Packed53.rangeOne case10Row_294_ok)
              (Packed53.rangeOne case10Row_295_ok)))
          (Packed53.rangeSplit 298
            (Packed53.rangeSplit 297
              (Packed53.rangeOne case10Row_296_ok)
              (Packed53.rangeOne case10Row_297_ok))
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case10Row_298_ok)
              (Packed53.rangeOne case10Row_299_ok)))))))

private theorem case10NBound_c5 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 360) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 330
    (Packed53.rangeSplit 315
      (Packed53.rangeSplit 307
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case10NBound_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case10NBound_301_ok)
              (Packed53.rangeOne case10NBound_302_ok)))
          (Packed53.rangeSplit 305
            (Packed53.rangeSplit 304
              (Packed53.rangeOne case10NBound_303_ok)
              (Packed53.rangeOne case10NBound_304_ok))
            (Packed53.rangeSplit 306
              (Packed53.rangeOne case10NBound_305_ok)
              (Packed53.rangeOne case10NBound_306_ok))))
        (Packed53.rangeSplit 311
          (Packed53.rangeSplit 309
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case10NBound_307_ok)
              (Packed53.rangeOne case10NBound_308_ok))
            (Packed53.rangeSplit 310
              (Packed53.rangeOne case10NBound_309_ok)
              (Packed53.rangeOne case10NBound_310_ok)))
          (Packed53.rangeSplit 313
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case10NBound_311_ok)
              (Packed53.rangeOne case10NBound_312_ok))
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case10NBound_313_ok)
              (Packed53.rangeOne case10NBound_314_ok)))))
      (Packed53.rangeSplit 322
        (Packed53.rangeSplit 318
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case10NBound_315_ok)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case10NBound_316_ok)
              (Packed53.rangeOne case10NBound_317_ok)))
          (Packed53.rangeSplit 320
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case10NBound_318_ok)
              (Packed53.rangeOne case10NBound_319_ok))
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case10NBound_320_ok)
              (Packed53.rangeOne case10NBound_321_ok))))
        (Packed53.rangeSplit 326
          (Packed53.rangeSplit 324
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case10NBound_322_ok)
              (Packed53.rangeOne case10NBound_323_ok))
            (Packed53.rangeSplit 325
              (Packed53.rangeOne case10NBound_324_ok)
              (Packed53.rangeOne case10NBound_325_ok)))
          (Packed53.rangeSplit 328
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case10NBound_326_ok)
              (Packed53.rangeOne case10NBound_327_ok))
            (Packed53.rangeSplit 329
              (Packed53.rangeOne case10NBound_328_ok)
              (Packed53.rangeOne case10NBound_329_ok))))))
    (Packed53.rangeSplit 345
      (Packed53.rangeSplit 337
        (Packed53.rangeSplit 333
          (Packed53.rangeSplit 331
            (Packed53.rangeOne case10NBound_330_ok)
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case10NBound_331_ok)
              (Packed53.rangeOne case10NBound_332_ok)))
          (Packed53.rangeSplit 335
            (Packed53.rangeSplit 334
              (Packed53.rangeOne case10NBound_333_ok)
              (Packed53.rangeOne case10NBound_334_ok))
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case10NBound_335_ok)
              (Packed53.rangeOne case10NBound_336_ok))))
        (Packed53.rangeSplit 341
          (Packed53.rangeSplit 339
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case10NBound_337_ok)
              (Packed53.rangeOne case10NBound_338_ok))
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case10NBound_339_ok)
              (Packed53.rangeOne case10NBound_340_ok)))
          (Packed53.rangeSplit 343
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case10NBound_341_ok)
              (Packed53.rangeOne case10NBound_342_ok))
            (Packed53.rangeSplit 344
              (Packed53.rangeOne case10NBound_343_ok)
              (Packed53.rangeOne case10NBound_344_ok)))))
      (Packed53.rangeSplit 352
        (Packed53.rangeSplit 348
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case10NBound_345_ok)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case10NBound_346_ok)
              (Packed53.rangeOne case10NBound_347_ok)))
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case10NBound_348_ok)
              (Packed53.rangeOne case10NBound_349_ok))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case10NBound_350_ok)
              (Packed53.rangeOne case10NBound_351_ok))))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 354
            (Packed53.rangeSplit 353
              (Packed53.rangeOne case10NBound_352_ok)
              (Packed53.rangeOne case10NBound_353_ok))
            (Packed53.rangeSplit 355
              (Packed53.rangeOne case10NBound_354_ok)
              (Packed53.rangeOne case10NBound_355_ok)))
          (Packed53.rangeSplit 358
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case10NBound_356_ok)
              (Packed53.rangeOne case10NBound_357_ok))
            (Packed53.rangeSplit 359
              (Packed53.rangeOne case10NBound_358_ok)
              (Packed53.rangeOne case10NBound_359_ok)))))))

private theorem case10MRow_bind_c5 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 360) :
    case10MRows_5.getD (i - 300) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 330
    (Packed53.rangeSplit 315
      (Packed53.rangeSplit 307
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case10MRow_300_bind)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case10MRow_301_bind)
              (Packed53.rangeOne case10MRow_302_bind)))
          (Packed53.rangeSplit 305
            (Packed53.rangeSplit 304
              (Packed53.rangeOne case10MRow_303_bind)
              (Packed53.rangeOne case10MRow_304_bind))
            (Packed53.rangeSplit 306
              (Packed53.rangeOne case10MRow_305_bind)
              (Packed53.rangeOne case10MRow_306_bind))))
        (Packed53.rangeSplit 311
          (Packed53.rangeSplit 309
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case10MRow_307_bind)
              (Packed53.rangeOne case10MRow_308_bind))
            (Packed53.rangeSplit 310
              (Packed53.rangeOne case10MRow_309_bind)
              (Packed53.rangeOne case10MRow_310_bind)))
          (Packed53.rangeSplit 313
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case10MRow_311_bind)
              (Packed53.rangeOne case10MRow_312_bind))
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case10MRow_313_bind)
              (Packed53.rangeOne case10MRow_314_bind)))))
      (Packed53.rangeSplit 322
        (Packed53.rangeSplit 318
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case10MRow_315_bind)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case10MRow_316_bind)
              (Packed53.rangeOne case10MRow_317_bind)))
          (Packed53.rangeSplit 320
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case10MRow_318_bind)
              (Packed53.rangeOne case10MRow_319_bind))
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case10MRow_320_bind)
              (Packed53.rangeOne case10MRow_321_bind))))
        (Packed53.rangeSplit 326
          (Packed53.rangeSplit 324
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case10MRow_322_bind)
              (Packed53.rangeOne case10MRow_323_bind))
            (Packed53.rangeSplit 325
              (Packed53.rangeOne case10MRow_324_bind)
              (Packed53.rangeOne case10MRow_325_bind)))
          (Packed53.rangeSplit 328
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case10MRow_326_bind)
              (Packed53.rangeOne case10MRow_327_bind))
            (Packed53.rangeSplit 329
              (Packed53.rangeOne case10MRow_328_bind)
              (Packed53.rangeOne case10MRow_329_bind))))))
    (Packed53.rangeSplit 345
      (Packed53.rangeSplit 337
        (Packed53.rangeSplit 333
          (Packed53.rangeSplit 331
            (Packed53.rangeOne case10MRow_330_bind)
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case10MRow_331_bind)
              (Packed53.rangeOne case10MRow_332_bind)))
          (Packed53.rangeSplit 335
            (Packed53.rangeSplit 334
              (Packed53.rangeOne case10MRow_333_bind)
              (Packed53.rangeOne case10MRow_334_bind))
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case10MRow_335_bind)
              (Packed53.rangeOne case10MRow_336_bind))))
        (Packed53.rangeSplit 341
          (Packed53.rangeSplit 339
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case10MRow_337_bind)
              (Packed53.rangeOne case10MRow_338_bind))
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case10MRow_339_bind)
              (Packed53.rangeOne case10MRow_340_bind)))
          (Packed53.rangeSplit 343
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case10MRow_341_bind)
              (Packed53.rangeOne case10MRow_342_bind))
            (Packed53.rangeSplit 344
              (Packed53.rangeOne case10MRow_343_bind)
              (Packed53.rangeOne case10MRow_344_bind)))))
      (Packed53.rangeSplit 352
        (Packed53.rangeSplit 348
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case10MRow_345_bind)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case10MRow_346_bind)
              (Packed53.rangeOne case10MRow_347_bind)))
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case10MRow_348_bind)
              (Packed53.rangeOne case10MRow_349_bind))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case10MRow_350_bind)
              (Packed53.rangeOne case10MRow_351_bind))))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 354
            (Packed53.rangeSplit 353
              (Packed53.rangeOne case10MRow_352_bind)
              (Packed53.rangeOne case10MRow_353_bind))
            (Packed53.rangeSplit 355
              (Packed53.rangeOne case10MRow_354_bind)
              (Packed53.rangeOne case10MRow_355_bind)))
          (Packed53.rangeSplit 358
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case10MRow_356_bind)
              (Packed53.rangeOne case10MRow_357_bind))
            (Packed53.rangeSplit 359
              (Packed53.rangeOne case10MRow_358_bind)
              (Packed53.rangeOne case10MRow_359_bind)))))))

private theorem case10Row_ok_c5 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 360) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_5.getD (i - 300) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 330
    (Packed53.rangeSplit 315
      (Packed53.rangeSplit 307
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case10Row_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case10Row_301_ok)
              (Packed53.rangeOne case10Row_302_ok)))
          (Packed53.rangeSplit 305
            (Packed53.rangeSplit 304
              (Packed53.rangeOne case10Row_303_ok)
              (Packed53.rangeOne case10Row_304_ok))
            (Packed53.rangeSplit 306
              (Packed53.rangeOne case10Row_305_ok)
              (Packed53.rangeOne case10Row_306_ok))))
        (Packed53.rangeSplit 311
          (Packed53.rangeSplit 309
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case10Row_307_ok)
              (Packed53.rangeOne case10Row_308_ok))
            (Packed53.rangeSplit 310
              (Packed53.rangeOne case10Row_309_ok)
              (Packed53.rangeOne case10Row_310_ok)))
          (Packed53.rangeSplit 313
            (Packed53.rangeSplit 312
              (Packed53.rangeOne case10Row_311_ok)
              (Packed53.rangeOne case10Row_312_ok))
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case10Row_313_ok)
              (Packed53.rangeOne case10Row_314_ok)))))
      (Packed53.rangeSplit 322
        (Packed53.rangeSplit 318
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case10Row_315_ok)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case10Row_316_ok)
              (Packed53.rangeOne case10Row_317_ok)))
          (Packed53.rangeSplit 320
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case10Row_318_ok)
              (Packed53.rangeOne case10Row_319_ok))
            (Packed53.rangeSplit 321
              (Packed53.rangeOne case10Row_320_ok)
              (Packed53.rangeOne case10Row_321_ok))))
        (Packed53.rangeSplit 326
          (Packed53.rangeSplit 324
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case10Row_322_ok)
              (Packed53.rangeOne case10Row_323_ok))
            (Packed53.rangeSplit 325
              (Packed53.rangeOne case10Row_324_ok)
              (Packed53.rangeOne case10Row_325_ok)))
          (Packed53.rangeSplit 328
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case10Row_326_ok)
              (Packed53.rangeOne case10Row_327_ok))
            (Packed53.rangeSplit 329
              (Packed53.rangeOne case10Row_328_ok)
              (Packed53.rangeOne case10Row_329_ok))))))
    (Packed53.rangeSplit 345
      (Packed53.rangeSplit 337
        (Packed53.rangeSplit 333
          (Packed53.rangeSplit 331
            (Packed53.rangeOne case10Row_330_ok)
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case10Row_331_ok)
              (Packed53.rangeOne case10Row_332_ok)))
          (Packed53.rangeSplit 335
            (Packed53.rangeSplit 334
              (Packed53.rangeOne case10Row_333_ok)
              (Packed53.rangeOne case10Row_334_ok))
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case10Row_335_ok)
              (Packed53.rangeOne case10Row_336_ok))))
        (Packed53.rangeSplit 341
          (Packed53.rangeSplit 339
            (Packed53.rangeSplit 338
              (Packed53.rangeOne case10Row_337_ok)
              (Packed53.rangeOne case10Row_338_ok))
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case10Row_339_ok)
              (Packed53.rangeOne case10Row_340_ok)))
          (Packed53.rangeSplit 343
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case10Row_341_ok)
              (Packed53.rangeOne case10Row_342_ok))
            (Packed53.rangeSplit 344
              (Packed53.rangeOne case10Row_343_ok)
              (Packed53.rangeOne case10Row_344_ok)))))
      (Packed53.rangeSplit 352
        (Packed53.rangeSplit 348
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case10Row_345_ok)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case10Row_346_ok)
              (Packed53.rangeOne case10Row_347_ok)))
          (Packed53.rangeSplit 350
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case10Row_348_ok)
              (Packed53.rangeOne case10Row_349_ok))
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case10Row_350_ok)
              (Packed53.rangeOne case10Row_351_ok))))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 354
            (Packed53.rangeSplit 353
              (Packed53.rangeOne case10Row_352_ok)
              (Packed53.rangeOne case10Row_353_ok))
            (Packed53.rangeSplit 355
              (Packed53.rangeOne case10Row_354_ok)
              (Packed53.rangeOne case10Row_355_ok)))
          (Packed53.rangeSplit 358
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case10Row_356_ok)
              (Packed53.rangeOne case10Row_357_ok))
            (Packed53.rangeSplit 359
              (Packed53.rangeOne case10Row_358_ok)
              (Packed53.rangeOne case10Row_359_ok)))))))

private theorem case10NBound_c6 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 420) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 390
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 367
        (Packed53.rangeSplit 363
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case10NBound_360_ok)
            (Packed53.rangeSplit 362
              (Packed53.rangeOne case10NBound_361_ok)
              (Packed53.rangeOne case10NBound_362_ok)))
          (Packed53.rangeSplit 365
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case10NBound_363_ok)
              (Packed53.rangeOne case10NBound_364_ok))
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case10NBound_365_ok)
              (Packed53.rangeOne case10NBound_366_ok))))
        (Packed53.rangeSplit 371
          (Packed53.rangeSplit 369
            (Packed53.rangeSplit 368
              (Packed53.rangeOne case10NBound_367_ok)
              (Packed53.rangeOne case10NBound_368_ok))
            (Packed53.rangeSplit 370
              (Packed53.rangeOne case10NBound_369_ok)
              (Packed53.rangeOne case10NBound_370_ok)))
          (Packed53.rangeSplit 373
            (Packed53.rangeSplit 372
              (Packed53.rangeOne case10NBound_371_ok)
              (Packed53.rangeOne case10NBound_372_ok))
            (Packed53.rangeSplit 374
              (Packed53.rangeOne case10NBound_373_ok)
              (Packed53.rangeOne case10NBound_374_ok)))))
      (Packed53.rangeSplit 382
        (Packed53.rangeSplit 378
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case10NBound_375_ok)
            (Packed53.rangeSplit 377
              (Packed53.rangeOne case10NBound_376_ok)
              (Packed53.rangeOne case10NBound_377_ok)))
          (Packed53.rangeSplit 380
            (Packed53.rangeSplit 379
              (Packed53.rangeOne case10NBound_378_ok)
              (Packed53.rangeOne case10NBound_379_ok))
            (Packed53.rangeSplit 381
              (Packed53.rangeOne case10NBound_380_ok)
              (Packed53.rangeOne case10NBound_381_ok))))
        (Packed53.rangeSplit 386
          (Packed53.rangeSplit 384
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case10NBound_382_ok)
              (Packed53.rangeOne case10NBound_383_ok))
            (Packed53.rangeSplit 385
              (Packed53.rangeOne case10NBound_384_ok)
              (Packed53.rangeOne case10NBound_385_ok)))
          (Packed53.rangeSplit 388
            (Packed53.rangeSplit 387
              (Packed53.rangeOne case10NBound_386_ok)
              (Packed53.rangeOne case10NBound_387_ok))
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case10NBound_388_ok)
              (Packed53.rangeOne case10NBound_389_ok))))))
    (Packed53.rangeSplit 405
      (Packed53.rangeSplit 397
        (Packed53.rangeSplit 393
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case10NBound_390_ok)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case10NBound_391_ok)
              (Packed53.rangeOne case10NBound_392_ok)))
          (Packed53.rangeSplit 395
            (Packed53.rangeSplit 394
              (Packed53.rangeOne case10NBound_393_ok)
              (Packed53.rangeOne case10NBound_394_ok))
            (Packed53.rangeSplit 396
              (Packed53.rangeOne case10NBound_395_ok)
              (Packed53.rangeOne case10NBound_396_ok))))
        (Packed53.rangeSplit 401
          (Packed53.rangeSplit 399
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case10NBound_397_ok)
              (Packed53.rangeOne case10NBound_398_ok))
            (Packed53.rangeSplit 400
              (Packed53.rangeOne case10NBound_399_ok)
              (Packed53.rangeOne case10NBound_400_ok)))
          (Packed53.rangeSplit 403
            (Packed53.rangeSplit 402
              (Packed53.rangeOne case10NBound_401_ok)
              (Packed53.rangeOne case10NBound_402_ok))
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case10NBound_403_ok)
              (Packed53.rangeOne case10NBound_404_ok)))))
      (Packed53.rangeSplit 412
        (Packed53.rangeSplit 408
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case10NBound_405_ok)
            (Packed53.rangeSplit 407
              (Packed53.rangeOne case10NBound_406_ok)
              (Packed53.rangeOne case10NBound_407_ok)))
          (Packed53.rangeSplit 410
            (Packed53.rangeSplit 409
              (Packed53.rangeOne case10NBound_408_ok)
              (Packed53.rangeOne case10NBound_409_ok))
            (Packed53.rangeSplit 411
              (Packed53.rangeOne case10NBound_410_ok)
              (Packed53.rangeOne case10NBound_411_ok))))
        (Packed53.rangeSplit 416
          (Packed53.rangeSplit 414
            (Packed53.rangeSplit 413
              (Packed53.rangeOne case10NBound_412_ok)
              (Packed53.rangeOne case10NBound_413_ok))
            (Packed53.rangeSplit 415
              (Packed53.rangeOne case10NBound_414_ok)
              (Packed53.rangeOne case10NBound_415_ok)))
          (Packed53.rangeSplit 418
            (Packed53.rangeSplit 417
              (Packed53.rangeOne case10NBound_416_ok)
              (Packed53.rangeOne case10NBound_417_ok))
            (Packed53.rangeSplit 419
              (Packed53.rangeOne case10NBound_418_ok)
              (Packed53.rangeOne case10NBound_419_ok)))))))

private theorem case10MRow_bind_c6 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 420) :
    case10MRows_6.getD (i - 360) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 390
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 367
        (Packed53.rangeSplit 363
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case10MRow_360_bind)
            (Packed53.rangeSplit 362
              (Packed53.rangeOne case10MRow_361_bind)
              (Packed53.rangeOne case10MRow_362_bind)))
          (Packed53.rangeSplit 365
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case10MRow_363_bind)
              (Packed53.rangeOne case10MRow_364_bind))
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case10MRow_365_bind)
              (Packed53.rangeOne case10MRow_366_bind))))
        (Packed53.rangeSplit 371
          (Packed53.rangeSplit 369
            (Packed53.rangeSplit 368
              (Packed53.rangeOne case10MRow_367_bind)
              (Packed53.rangeOne case10MRow_368_bind))
            (Packed53.rangeSplit 370
              (Packed53.rangeOne case10MRow_369_bind)
              (Packed53.rangeOne case10MRow_370_bind)))
          (Packed53.rangeSplit 373
            (Packed53.rangeSplit 372
              (Packed53.rangeOne case10MRow_371_bind)
              (Packed53.rangeOne case10MRow_372_bind))
            (Packed53.rangeSplit 374
              (Packed53.rangeOne case10MRow_373_bind)
              (Packed53.rangeOne case10MRow_374_bind)))))
      (Packed53.rangeSplit 382
        (Packed53.rangeSplit 378
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case10MRow_375_bind)
            (Packed53.rangeSplit 377
              (Packed53.rangeOne case10MRow_376_bind)
              (Packed53.rangeOne case10MRow_377_bind)))
          (Packed53.rangeSplit 380
            (Packed53.rangeSplit 379
              (Packed53.rangeOne case10MRow_378_bind)
              (Packed53.rangeOne case10MRow_379_bind))
            (Packed53.rangeSplit 381
              (Packed53.rangeOne case10MRow_380_bind)
              (Packed53.rangeOne case10MRow_381_bind))))
        (Packed53.rangeSplit 386
          (Packed53.rangeSplit 384
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case10MRow_382_bind)
              (Packed53.rangeOne case10MRow_383_bind))
            (Packed53.rangeSplit 385
              (Packed53.rangeOne case10MRow_384_bind)
              (Packed53.rangeOne case10MRow_385_bind)))
          (Packed53.rangeSplit 388
            (Packed53.rangeSplit 387
              (Packed53.rangeOne case10MRow_386_bind)
              (Packed53.rangeOne case10MRow_387_bind))
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case10MRow_388_bind)
              (Packed53.rangeOne case10MRow_389_bind))))))
    (Packed53.rangeSplit 405
      (Packed53.rangeSplit 397
        (Packed53.rangeSplit 393
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case10MRow_390_bind)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case10MRow_391_bind)
              (Packed53.rangeOne case10MRow_392_bind)))
          (Packed53.rangeSplit 395
            (Packed53.rangeSplit 394
              (Packed53.rangeOne case10MRow_393_bind)
              (Packed53.rangeOne case10MRow_394_bind))
            (Packed53.rangeSplit 396
              (Packed53.rangeOne case10MRow_395_bind)
              (Packed53.rangeOne case10MRow_396_bind))))
        (Packed53.rangeSplit 401
          (Packed53.rangeSplit 399
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case10MRow_397_bind)
              (Packed53.rangeOne case10MRow_398_bind))
            (Packed53.rangeSplit 400
              (Packed53.rangeOne case10MRow_399_bind)
              (Packed53.rangeOne case10MRow_400_bind)))
          (Packed53.rangeSplit 403
            (Packed53.rangeSplit 402
              (Packed53.rangeOne case10MRow_401_bind)
              (Packed53.rangeOne case10MRow_402_bind))
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case10MRow_403_bind)
              (Packed53.rangeOne case10MRow_404_bind)))))
      (Packed53.rangeSplit 412
        (Packed53.rangeSplit 408
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case10MRow_405_bind)
            (Packed53.rangeSplit 407
              (Packed53.rangeOne case10MRow_406_bind)
              (Packed53.rangeOne case10MRow_407_bind)))
          (Packed53.rangeSplit 410
            (Packed53.rangeSplit 409
              (Packed53.rangeOne case10MRow_408_bind)
              (Packed53.rangeOne case10MRow_409_bind))
            (Packed53.rangeSplit 411
              (Packed53.rangeOne case10MRow_410_bind)
              (Packed53.rangeOne case10MRow_411_bind))))
        (Packed53.rangeSplit 416
          (Packed53.rangeSplit 414
            (Packed53.rangeSplit 413
              (Packed53.rangeOne case10MRow_412_bind)
              (Packed53.rangeOne case10MRow_413_bind))
            (Packed53.rangeSplit 415
              (Packed53.rangeOne case10MRow_414_bind)
              (Packed53.rangeOne case10MRow_415_bind)))
          (Packed53.rangeSplit 418
            (Packed53.rangeSplit 417
              (Packed53.rangeOne case10MRow_416_bind)
              (Packed53.rangeOne case10MRow_417_bind))
            (Packed53.rangeSplit 419
              (Packed53.rangeOne case10MRow_418_bind)
              (Packed53.rangeOne case10MRow_419_bind)))))))

private theorem case10Row_ok_c6 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 420) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_6.getD (i - 360) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 390
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 367
        (Packed53.rangeSplit 363
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case10Row_360_ok)
            (Packed53.rangeSplit 362
              (Packed53.rangeOne case10Row_361_ok)
              (Packed53.rangeOne case10Row_362_ok)))
          (Packed53.rangeSplit 365
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case10Row_363_ok)
              (Packed53.rangeOne case10Row_364_ok))
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case10Row_365_ok)
              (Packed53.rangeOne case10Row_366_ok))))
        (Packed53.rangeSplit 371
          (Packed53.rangeSplit 369
            (Packed53.rangeSplit 368
              (Packed53.rangeOne case10Row_367_ok)
              (Packed53.rangeOne case10Row_368_ok))
            (Packed53.rangeSplit 370
              (Packed53.rangeOne case10Row_369_ok)
              (Packed53.rangeOne case10Row_370_ok)))
          (Packed53.rangeSplit 373
            (Packed53.rangeSplit 372
              (Packed53.rangeOne case10Row_371_ok)
              (Packed53.rangeOne case10Row_372_ok))
            (Packed53.rangeSplit 374
              (Packed53.rangeOne case10Row_373_ok)
              (Packed53.rangeOne case10Row_374_ok)))))
      (Packed53.rangeSplit 382
        (Packed53.rangeSplit 378
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case10Row_375_ok)
            (Packed53.rangeSplit 377
              (Packed53.rangeOne case10Row_376_ok)
              (Packed53.rangeOne case10Row_377_ok)))
          (Packed53.rangeSplit 380
            (Packed53.rangeSplit 379
              (Packed53.rangeOne case10Row_378_ok)
              (Packed53.rangeOne case10Row_379_ok))
            (Packed53.rangeSplit 381
              (Packed53.rangeOne case10Row_380_ok)
              (Packed53.rangeOne case10Row_381_ok))))
        (Packed53.rangeSplit 386
          (Packed53.rangeSplit 384
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case10Row_382_ok)
              (Packed53.rangeOne case10Row_383_ok))
            (Packed53.rangeSplit 385
              (Packed53.rangeOne case10Row_384_ok)
              (Packed53.rangeOne case10Row_385_ok)))
          (Packed53.rangeSplit 388
            (Packed53.rangeSplit 387
              (Packed53.rangeOne case10Row_386_ok)
              (Packed53.rangeOne case10Row_387_ok))
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case10Row_388_ok)
              (Packed53.rangeOne case10Row_389_ok))))))
    (Packed53.rangeSplit 405
      (Packed53.rangeSplit 397
        (Packed53.rangeSplit 393
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case10Row_390_ok)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case10Row_391_ok)
              (Packed53.rangeOne case10Row_392_ok)))
          (Packed53.rangeSplit 395
            (Packed53.rangeSplit 394
              (Packed53.rangeOne case10Row_393_ok)
              (Packed53.rangeOne case10Row_394_ok))
            (Packed53.rangeSplit 396
              (Packed53.rangeOne case10Row_395_ok)
              (Packed53.rangeOne case10Row_396_ok))))
        (Packed53.rangeSplit 401
          (Packed53.rangeSplit 399
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case10Row_397_ok)
              (Packed53.rangeOne case10Row_398_ok))
            (Packed53.rangeSplit 400
              (Packed53.rangeOne case10Row_399_ok)
              (Packed53.rangeOne case10Row_400_ok)))
          (Packed53.rangeSplit 403
            (Packed53.rangeSplit 402
              (Packed53.rangeOne case10Row_401_ok)
              (Packed53.rangeOne case10Row_402_ok))
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case10Row_403_ok)
              (Packed53.rangeOne case10Row_404_ok)))))
      (Packed53.rangeSplit 412
        (Packed53.rangeSplit 408
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case10Row_405_ok)
            (Packed53.rangeSplit 407
              (Packed53.rangeOne case10Row_406_ok)
              (Packed53.rangeOne case10Row_407_ok)))
          (Packed53.rangeSplit 410
            (Packed53.rangeSplit 409
              (Packed53.rangeOne case10Row_408_ok)
              (Packed53.rangeOne case10Row_409_ok))
            (Packed53.rangeSplit 411
              (Packed53.rangeOne case10Row_410_ok)
              (Packed53.rangeOne case10Row_411_ok))))
        (Packed53.rangeSplit 416
          (Packed53.rangeSplit 414
            (Packed53.rangeSplit 413
              (Packed53.rangeOne case10Row_412_ok)
              (Packed53.rangeOne case10Row_413_ok))
            (Packed53.rangeSplit 415
              (Packed53.rangeOne case10Row_414_ok)
              (Packed53.rangeOne case10Row_415_ok)))
          (Packed53.rangeSplit 418
            (Packed53.rangeSplit 417
              (Packed53.rangeOne case10Row_416_ok)
              (Packed53.rangeOne case10Row_417_ok))
            (Packed53.rangeSplit 419
              (Packed53.rangeOne case10Row_418_ok)
              (Packed53.rangeOne case10Row_419_ok)))))))

private theorem case10NBound_c7 (i : ℕ) (h1 : 420 ≤ i) (h2 : i < 480) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 450
    (Packed53.rangeSplit 435
      (Packed53.rangeSplit 427
        (Packed53.rangeSplit 423
          (Packed53.rangeSplit 421
            (Packed53.rangeOne case10NBound_420_ok)
            (Packed53.rangeSplit 422
              (Packed53.rangeOne case10NBound_421_ok)
              (Packed53.rangeOne case10NBound_422_ok)))
          (Packed53.rangeSplit 425
            (Packed53.rangeSplit 424
              (Packed53.rangeOne case10NBound_423_ok)
              (Packed53.rangeOne case10NBound_424_ok))
            (Packed53.rangeSplit 426
              (Packed53.rangeOne case10NBound_425_ok)
              (Packed53.rangeOne case10NBound_426_ok))))
        (Packed53.rangeSplit 431
          (Packed53.rangeSplit 429
            (Packed53.rangeSplit 428
              (Packed53.rangeOne case10NBound_427_ok)
              (Packed53.rangeOne case10NBound_428_ok))
            (Packed53.rangeSplit 430
              (Packed53.rangeOne case10NBound_429_ok)
              (Packed53.rangeOne case10NBound_430_ok)))
          (Packed53.rangeSplit 433
            (Packed53.rangeSplit 432
              (Packed53.rangeOne case10NBound_431_ok)
              (Packed53.rangeOne case10NBound_432_ok))
            (Packed53.rangeSplit 434
              (Packed53.rangeOne case10NBound_433_ok)
              (Packed53.rangeOne case10NBound_434_ok)))))
      (Packed53.rangeSplit 442
        (Packed53.rangeSplit 438
          (Packed53.rangeSplit 436
            (Packed53.rangeOne case10NBound_435_ok)
            (Packed53.rangeSplit 437
              (Packed53.rangeOne case10NBound_436_ok)
              (Packed53.rangeOne case10NBound_437_ok)))
          (Packed53.rangeSplit 440
            (Packed53.rangeSplit 439
              (Packed53.rangeOne case10NBound_438_ok)
              (Packed53.rangeOne case10NBound_439_ok))
            (Packed53.rangeSplit 441
              (Packed53.rangeOne case10NBound_440_ok)
              (Packed53.rangeOne case10NBound_441_ok))))
        (Packed53.rangeSplit 446
          (Packed53.rangeSplit 444
            (Packed53.rangeSplit 443
              (Packed53.rangeOne case10NBound_442_ok)
              (Packed53.rangeOne case10NBound_443_ok))
            (Packed53.rangeSplit 445
              (Packed53.rangeOne case10NBound_444_ok)
              (Packed53.rangeOne case10NBound_445_ok)))
          (Packed53.rangeSplit 448
            (Packed53.rangeSplit 447
              (Packed53.rangeOne case10NBound_446_ok)
              (Packed53.rangeOne case10NBound_447_ok))
            (Packed53.rangeSplit 449
              (Packed53.rangeOne case10NBound_448_ok)
              (Packed53.rangeOne case10NBound_449_ok))))))
    (Packed53.rangeSplit 465
      (Packed53.rangeSplit 457
        (Packed53.rangeSplit 453
          (Packed53.rangeSplit 451
            (Packed53.rangeOne case10NBound_450_ok)
            (Packed53.rangeSplit 452
              (Packed53.rangeOne case10NBound_451_ok)
              (Packed53.rangeOne case10NBound_452_ok)))
          (Packed53.rangeSplit 455
            (Packed53.rangeSplit 454
              (Packed53.rangeOne case10NBound_453_ok)
              (Packed53.rangeOne case10NBound_454_ok))
            (Packed53.rangeSplit 456
              (Packed53.rangeOne case10NBound_455_ok)
              (Packed53.rangeOne case10NBound_456_ok))))
        (Packed53.rangeSplit 461
          (Packed53.rangeSplit 459
            (Packed53.rangeSplit 458
              (Packed53.rangeOne case10NBound_457_ok)
              (Packed53.rangeOne case10NBound_458_ok))
            (Packed53.rangeSplit 460
              (Packed53.rangeOne case10NBound_459_ok)
              (Packed53.rangeOne case10NBound_460_ok)))
          (Packed53.rangeSplit 463
            (Packed53.rangeSplit 462
              (Packed53.rangeOne case10NBound_461_ok)
              (Packed53.rangeOne case10NBound_462_ok))
            (Packed53.rangeSplit 464
              (Packed53.rangeOne case10NBound_463_ok)
              (Packed53.rangeOne case10NBound_464_ok)))))
      (Packed53.rangeSplit 472
        (Packed53.rangeSplit 468
          (Packed53.rangeSplit 466
            (Packed53.rangeOne case10NBound_465_ok)
            (Packed53.rangeSplit 467
              (Packed53.rangeOne case10NBound_466_ok)
              (Packed53.rangeOne case10NBound_467_ok)))
          (Packed53.rangeSplit 470
            (Packed53.rangeSplit 469
              (Packed53.rangeOne case10NBound_468_ok)
              (Packed53.rangeOne case10NBound_469_ok))
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case10NBound_470_ok)
              (Packed53.rangeOne case10NBound_471_ok))))
        (Packed53.rangeSplit 476
          (Packed53.rangeSplit 474
            (Packed53.rangeSplit 473
              (Packed53.rangeOne case10NBound_472_ok)
              (Packed53.rangeOne case10NBound_473_ok))
            (Packed53.rangeSplit 475
              (Packed53.rangeOne case10NBound_474_ok)
              (Packed53.rangeOne case10NBound_475_ok)))
          (Packed53.rangeSplit 478
            (Packed53.rangeSplit 477
              (Packed53.rangeOne case10NBound_476_ok)
              (Packed53.rangeOne case10NBound_477_ok))
            (Packed53.rangeSplit 479
              (Packed53.rangeOne case10NBound_478_ok)
              (Packed53.rangeOne case10NBound_479_ok)))))))

private theorem case10MRow_bind_c7 (i : ℕ) (h1 : 420 ≤ i) (h2 : i < 480) :
    case10MRows_7.getD (i - 420) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 450
    (Packed53.rangeSplit 435
      (Packed53.rangeSplit 427
        (Packed53.rangeSplit 423
          (Packed53.rangeSplit 421
            (Packed53.rangeOne case10MRow_420_bind)
            (Packed53.rangeSplit 422
              (Packed53.rangeOne case10MRow_421_bind)
              (Packed53.rangeOne case10MRow_422_bind)))
          (Packed53.rangeSplit 425
            (Packed53.rangeSplit 424
              (Packed53.rangeOne case10MRow_423_bind)
              (Packed53.rangeOne case10MRow_424_bind))
            (Packed53.rangeSplit 426
              (Packed53.rangeOne case10MRow_425_bind)
              (Packed53.rangeOne case10MRow_426_bind))))
        (Packed53.rangeSplit 431
          (Packed53.rangeSplit 429
            (Packed53.rangeSplit 428
              (Packed53.rangeOne case10MRow_427_bind)
              (Packed53.rangeOne case10MRow_428_bind))
            (Packed53.rangeSplit 430
              (Packed53.rangeOne case10MRow_429_bind)
              (Packed53.rangeOne case10MRow_430_bind)))
          (Packed53.rangeSplit 433
            (Packed53.rangeSplit 432
              (Packed53.rangeOne case10MRow_431_bind)
              (Packed53.rangeOne case10MRow_432_bind))
            (Packed53.rangeSplit 434
              (Packed53.rangeOne case10MRow_433_bind)
              (Packed53.rangeOne case10MRow_434_bind)))))
      (Packed53.rangeSplit 442
        (Packed53.rangeSplit 438
          (Packed53.rangeSplit 436
            (Packed53.rangeOne case10MRow_435_bind)
            (Packed53.rangeSplit 437
              (Packed53.rangeOne case10MRow_436_bind)
              (Packed53.rangeOne case10MRow_437_bind)))
          (Packed53.rangeSplit 440
            (Packed53.rangeSplit 439
              (Packed53.rangeOne case10MRow_438_bind)
              (Packed53.rangeOne case10MRow_439_bind))
            (Packed53.rangeSplit 441
              (Packed53.rangeOne case10MRow_440_bind)
              (Packed53.rangeOne case10MRow_441_bind))))
        (Packed53.rangeSplit 446
          (Packed53.rangeSplit 444
            (Packed53.rangeSplit 443
              (Packed53.rangeOne case10MRow_442_bind)
              (Packed53.rangeOne case10MRow_443_bind))
            (Packed53.rangeSplit 445
              (Packed53.rangeOne case10MRow_444_bind)
              (Packed53.rangeOne case10MRow_445_bind)))
          (Packed53.rangeSplit 448
            (Packed53.rangeSplit 447
              (Packed53.rangeOne case10MRow_446_bind)
              (Packed53.rangeOne case10MRow_447_bind))
            (Packed53.rangeSplit 449
              (Packed53.rangeOne case10MRow_448_bind)
              (Packed53.rangeOne case10MRow_449_bind))))))
    (Packed53.rangeSplit 465
      (Packed53.rangeSplit 457
        (Packed53.rangeSplit 453
          (Packed53.rangeSplit 451
            (Packed53.rangeOne case10MRow_450_bind)
            (Packed53.rangeSplit 452
              (Packed53.rangeOne case10MRow_451_bind)
              (Packed53.rangeOne case10MRow_452_bind)))
          (Packed53.rangeSplit 455
            (Packed53.rangeSplit 454
              (Packed53.rangeOne case10MRow_453_bind)
              (Packed53.rangeOne case10MRow_454_bind))
            (Packed53.rangeSplit 456
              (Packed53.rangeOne case10MRow_455_bind)
              (Packed53.rangeOne case10MRow_456_bind))))
        (Packed53.rangeSplit 461
          (Packed53.rangeSplit 459
            (Packed53.rangeSplit 458
              (Packed53.rangeOne case10MRow_457_bind)
              (Packed53.rangeOne case10MRow_458_bind))
            (Packed53.rangeSplit 460
              (Packed53.rangeOne case10MRow_459_bind)
              (Packed53.rangeOne case10MRow_460_bind)))
          (Packed53.rangeSplit 463
            (Packed53.rangeSplit 462
              (Packed53.rangeOne case10MRow_461_bind)
              (Packed53.rangeOne case10MRow_462_bind))
            (Packed53.rangeSplit 464
              (Packed53.rangeOne case10MRow_463_bind)
              (Packed53.rangeOne case10MRow_464_bind)))))
      (Packed53.rangeSplit 472
        (Packed53.rangeSplit 468
          (Packed53.rangeSplit 466
            (Packed53.rangeOne case10MRow_465_bind)
            (Packed53.rangeSplit 467
              (Packed53.rangeOne case10MRow_466_bind)
              (Packed53.rangeOne case10MRow_467_bind)))
          (Packed53.rangeSplit 470
            (Packed53.rangeSplit 469
              (Packed53.rangeOne case10MRow_468_bind)
              (Packed53.rangeOne case10MRow_469_bind))
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case10MRow_470_bind)
              (Packed53.rangeOne case10MRow_471_bind))))
        (Packed53.rangeSplit 476
          (Packed53.rangeSplit 474
            (Packed53.rangeSplit 473
              (Packed53.rangeOne case10MRow_472_bind)
              (Packed53.rangeOne case10MRow_473_bind))
            (Packed53.rangeSplit 475
              (Packed53.rangeOne case10MRow_474_bind)
              (Packed53.rangeOne case10MRow_475_bind)))
          (Packed53.rangeSplit 478
            (Packed53.rangeSplit 477
              (Packed53.rangeOne case10MRow_476_bind)
              (Packed53.rangeOne case10MRow_477_bind))
            (Packed53.rangeSplit 479
              (Packed53.rangeOne case10MRow_478_bind)
              (Packed53.rangeOne case10MRow_479_bind)))))))

private theorem case10Row_ok_c7 (i : ℕ) (h1 : 420 ≤ i) (h2 : i < 480) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_7.getD (i - 420) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 450
    (Packed53.rangeSplit 435
      (Packed53.rangeSplit 427
        (Packed53.rangeSplit 423
          (Packed53.rangeSplit 421
            (Packed53.rangeOne case10Row_420_ok)
            (Packed53.rangeSplit 422
              (Packed53.rangeOne case10Row_421_ok)
              (Packed53.rangeOne case10Row_422_ok)))
          (Packed53.rangeSplit 425
            (Packed53.rangeSplit 424
              (Packed53.rangeOne case10Row_423_ok)
              (Packed53.rangeOne case10Row_424_ok))
            (Packed53.rangeSplit 426
              (Packed53.rangeOne case10Row_425_ok)
              (Packed53.rangeOne case10Row_426_ok))))
        (Packed53.rangeSplit 431
          (Packed53.rangeSplit 429
            (Packed53.rangeSplit 428
              (Packed53.rangeOne case10Row_427_ok)
              (Packed53.rangeOne case10Row_428_ok))
            (Packed53.rangeSplit 430
              (Packed53.rangeOne case10Row_429_ok)
              (Packed53.rangeOne case10Row_430_ok)))
          (Packed53.rangeSplit 433
            (Packed53.rangeSplit 432
              (Packed53.rangeOne case10Row_431_ok)
              (Packed53.rangeOne case10Row_432_ok))
            (Packed53.rangeSplit 434
              (Packed53.rangeOne case10Row_433_ok)
              (Packed53.rangeOne case10Row_434_ok)))))
      (Packed53.rangeSplit 442
        (Packed53.rangeSplit 438
          (Packed53.rangeSplit 436
            (Packed53.rangeOne case10Row_435_ok)
            (Packed53.rangeSplit 437
              (Packed53.rangeOne case10Row_436_ok)
              (Packed53.rangeOne case10Row_437_ok)))
          (Packed53.rangeSplit 440
            (Packed53.rangeSplit 439
              (Packed53.rangeOne case10Row_438_ok)
              (Packed53.rangeOne case10Row_439_ok))
            (Packed53.rangeSplit 441
              (Packed53.rangeOne case10Row_440_ok)
              (Packed53.rangeOne case10Row_441_ok))))
        (Packed53.rangeSplit 446
          (Packed53.rangeSplit 444
            (Packed53.rangeSplit 443
              (Packed53.rangeOne case10Row_442_ok)
              (Packed53.rangeOne case10Row_443_ok))
            (Packed53.rangeSplit 445
              (Packed53.rangeOne case10Row_444_ok)
              (Packed53.rangeOne case10Row_445_ok)))
          (Packed53.rangeSplit 448
            (Packed53.rangeSplit 447
              (Packed53.rangeOne case10Row_446_ok)
              (Packed53.rangeOne case10Row_447_ok))
            (Packed53.rangeSplit 449
              (Packed53.rangeOne case10Row_448_ok)
              (Packed53.rangeOne case10Row_449_ok))))))
    (Packed53.rangeSplit 465
      (Packed53.rangeSplit 457
        (Packed53.rangeSplit 453
          (Packed53.rangeSplit 451
            (Packed53.rangeOne case10Row_450_ok)
            (Packed53.rangeSplit 452
              (Packed53.rangeOne case10Row_451_ok)
              (Packed53.rangeOne case10Row_452_ok)))
          (Packed53.rangeSplit 455
            (Packed53.rangeSplit 454
              (Packed53.rangeOne case10Row_453_ok)
              (Packed53.rangeOne case10Row_454_ok))
            (Packed53.rangeSplit 456
              (Packed53.rangeOne case10Row_455_ok)
              (Packed53.rangeOne case10Row_456_ok))))
        (Packed53.rangeSplit 461
          (Packed53.rangeSplit 459
            (Packed53.rangeSplit 458
              (Packed53.rangeOne case10Row_457_ok)
              (Packed53.rangeOne case10Row_458_ok))
            (Packed53.rangeSplit 460
              (Packed53.rangeOne case10Row_459_ok)
              (Packed53.rangeOne case10Row_460_ok)))
          (Packed53.rangeSplit 463
            (Packed53.rangeSplit 462
              (Packed53.rangeOne case10Row_461_ok)
              (Packed53.rangeOne case10Row_462_ok))
            (Packed53.rangeSplit 464
              (Packed53.rangeOne case10Row_463_ok)
              (Packed53.rangeOne case10Row_464_ok)))))
      (Packed53.rangeSplit 472
        (Packed53.rangeSplit 468
          (Packed53.rangeSplit 466
            (Packed53.rangeOne case10Row_465_ok)
            (Packed53.rangeSplit 467
              (Packed53.rangeOne case10Row_466_ok)
              (Packed53.rangeOne case10Row_467_ok)))
          (Packed53.rangeSplit 470
            (Packed53.rangeSplit 469
              (Packed53.rangeOne case10Row_468_ok)
              (Packed53.rangeOne case10Row_469_ok))
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case10Row_470_ok)
              (Packed53.rangeOne case10Row_471_ok))))
        (Packed53.rangeSplit 476
          (Packed53.rangeSplit 474
            (Packed53.rangeSplit 473
              (Packed53.rangeOne case10Row_472_ok)
              (Packed53.rangeOne case10Row_473_ok))
            (Packed53.rangeSplit 475
              (Packed53.rangeOne case10Row_474_ok)
              (Packed53.rangeOne case10Row_475_ok)))
          (Packed53.rangeSplit 478
            (Packed53.rangeSplit 477
              (Packed53.rangeOne case10Row_476_ok)
              (Packed53.rangeOne case10Row_477_ok))
            (Packed53.rangeSplit 479
              (Packed53.rangeOne case10Row_478_ok)
              (Packed53.rangeOne case10Row_479_ok)))))))

private theorem case10NBound_c8 (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 540) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 510
    (Packed53.rangeSplit 495
      (Packed53.rangeSplit 487
        (Packed53.rangeSplit 483
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case10NBound_480_ok)
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case10NBound_481_ok)
              (Packed53.rangeOne case10NBound_482_ok)))
          (Packed53.rangeSplit 485
            (Packed53.rangeSplit 484
              (Packed53.rangeOne case10NBound_483_ok)
              (Packed53.rangeOne case10NBound_484_ok))
            (Packed53.rangeSplit 486
              (Packed53.rangeOne case10NBound_485_ok)
              (Packed53.rangeOne case10NBound_486_ok))))
        (Packed53.rangeSplit 491
          (Packed53.rangeSplit 489
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case10NBound_487_ok)
              (Packed53.rangeOne case10NBound_488_ok))
            (Packed53.rangeSplit 490
              (Packed53.rangeOne case10NBound_489_ok)
              (Packed53.rangeOne case10NBound_490_ok)))
          (Packed53.rangeSplit 493
            (Packed53.rangeSplit 492
              (Packed53.rangeOne case10NBound_491_ok)
              (Packed53.rangeOne case10NBound_492_ok))
            (Packed53.rangeSplit 494
              (Packed53.rangeOne case10NBound_493_ok)
              (Packed53.rangeOne case10NBound_494_ok)))))
      (Packed53.rangeSplit 502
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case10NBound_495_ok)
            (Packed53.rangeSplit 497
              (Packed53.rangeOne case10NBound_496_ok)
              (Packed53.rangeOne case10NBound_497_ok)))
          (Packed53.rangeSplit 500
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case10NBound_498_ok)
              (Packed53.rangeOne case10NBound_499_ok))
            (Packed53.rangeSplit 501
              (Packed53.rangeOne case10NBound_500_ok)
              (Packed53.rangeOne case10NBound_501_ok))))
        (Packed53.rangeSplit 506
          (Packed53.rangeSplit 504
            (Packed53.rangeSplit 503
              (Packed53.rangeOne case10NBound_502_ok)
              (Packed53.rangeOne case10NBound_503_ok))
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case10NBound_504_ok)
              (Packed53.rangeOne case10NBound_505_ok)))
          (Packed53.rangeSplit 508
            (Packed53.rangeSplit 507
              (Packed53.rangeOne case10NBound_506_ok)
              (Packed53.rangeOne case10NBound_507_ok))
            (Packed53.rangeSplit 509
              (Packed53.rangeOne case10NBound_508_ok)
              (Packed53.rangeOne case10NBound_509_ok))))))
    (Packed53.rangeSplit 525
      (Packed53.rangeSplit 517
        (Packed53.rangeSplit 513
          (Packed53.rangeSplit 511
            (Packed53.rangeOne case10NBound_510_ok)
            (Packed53.rangeSplit 512
              (Packed53.rangeOne case10NBound_511_ok)
              (Packed53.rangeOne case10NBound_512_ok)))
          (Packed53.rangeSplit 515
            (Packed53.rangeSplit 514
              (Packed53.rangeOne case10NBound_513_ok)
              (Packed53.rangeOne case10NBound_514_ok))
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case10NBound_515_ok)
              (Packed53.rangeOne case10NBound_516_ok))))
        (Packed53.rangeSplit 521
          (Packed53.rangeSplit 519
            (Packed53.rangeSplit 518
              (Packed53.rangeOne case10NBound_517_ok)
              (Packed53.rangeOne case10NBound_518_ok))
            (Packed53.rangeSplit 520
              (Packed53.rangeOne case10NBound_519_ok)
              (Packed53.rangeOne case10NBound_520_ok)))
          (Packed53.rangeSplit 523
            (Packed53.rangeSplit 522
              (Packed53.rangeOne case10NBound_521_ok)
              (Packed53.rangeOne case10NBound_522_ok))
            (Packed53.rangeSplit 524
              (Packed53.rangeOne case10NBound_523_ok)
              (Packed53.rangeOne case10NBound_524_ok)))))
      (Packed53.rangeSplit 532
        (Packed53.rangeSplit 528
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case10NBound_525_ok)
            (Packed53.rangeSplit 527
              (Packed53.rangeOne case10NBound_526_ok)
              (Packed53.rangeOne case10NBound_527_ok)))
          (Packed53.rangeSplit 530
            (Packed53.rangeSplit 529
              (Packed53.rangeOne case10NBound_528_ok)
              (Packed53.rangeOne case10NBound_529_ok))
            (Packed53.rangeSplit 531
              (Packed53.rangeOne case10NBound_530_ok)
              (Packed53.rangeOne case10NBound_531_ok))))
        (Packed53.rangeSplit 536
          (Packed53.rangeSplit 534
            (Packed53.rangeSplit 533
              (Packed53.rangeOne case10NBound_532_ok)
              (Packed53.rangeOne case10NBound_533_ok))
            (Packed53.rangeSplit 535
              (Packed53.rangeOne case10NBound_534_ok)
              (Packed53.rangeOne case10NBound_535_ok)))
          (Packed53.rangeSplit 538
            (Packed53.rangeSplit 537
              (Packed53.rangeOne case10NBound_536_ok)
              (Packed53.rangeOne case10NBound_537_ok))
            (Packed53.rangeSplit 539
              (Packed53.rangeOne case10NBound_538_ok)
              (Packed53.rangeOne case10NBound_539_ok)))))))

private theorem case10MRow_bind_c8 (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 540) :
    case10MRows_8.getD (i - 480) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 510
    (Packed53.rangeSplit 495
      (Packed53.rangeSplit 487
        (Packed53.rangeSplit 483
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case10MRow_480_bind)
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case10MRow_481_bind)
              (Packed53.rangeOne case10MRow_482_bind)))
          (Packed53.rangeSplit 485
            (Packed53.rangeSplit 484
              (Packed53.rangeOne case10MRow_483_bind)
              (Packed53.rangeOne case10MRow_484_bind))
            (Packed53.rangeSplit 486
              (Packed53.rangeOne case10MRow_485_bind)
              (Packed53.rangeOne case10MRow_486_bind))))
        (Packed53.rangeSplit 491
          (Packed53.rangeSplit 489
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case10MRow_487_bind)
              (Packed53.rangeOne case10MRow_488_bind))
            (Packed53.rangeSplit 490
              (Packed53.rangeOne case10MRow_489_bind)
              (Packed53.rangeOne case10MRow_490_bind)))
          (Packed53.rangeSplit 493
            (Packed53.rangeSplit 492
              (Packed53.rangeOne case10MRow_491_bind)
              (Packed53.rangeOne case10MRow_492_bind))
            (Packed53.rangeSplit 494
              (Packed53.rangeOne case10MRow_493_bind)
              (Packed53.rangeOne case10MRow_494_bind)))))
      (Packed53.rangeSplit 502
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case10MRow_495_bind)
            (Packed53.rangeSplit 497
              (Packed53.rangeOne case10MRow_496_bind)
              (Packed53.rangeOne case10MRow_497_bind)))
          (Packed53.rangeSplit 500
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case10MRow_498_bind)
              (Packed53.rangeOne case10MRow_499_bind))
            (Packed53.rangeSplit 501
              (Packed53.rangeOne case10MRow_500_bind)
              (Packed53.rangeOne case10MRow_501_bind))))
        (Packed53.rangeSplit 506
          (Packed53.rangeSplit 504
            (Packed53.rangeSplit 503
              (Packed53.rangeOne case10MRow_502_bind)
              (Packed53.rangeOne case10MRow_503_bind))
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case10MRow_504_bind)
              (Packed53.rangeOne case10MRow_505_bind)))
          (Packed53.rangeSplit 508
            (Packed53.rangeSplit 507
              (Packed53.rangeOne case10MRow_506_bind)
              (Packed53.rangeOne case10MRow_507_bind))
            (Packed53.rangeSplit 509
              (Packed53.rangeOne case10MRow_508_bind)
              (Packed53.rangeOne case10MRow_509_bind))))))
    (Packed53.rangeSplit 525
      (Packed53.rangeSplit 517
        (Packed53.rangeSplit 513
          (Packed53.rangeSplit 511
            (Packed53.rangeOne case10MRow_510_bind)
            (Packed53.rangeSplit 512
              (Packed53.rangeOne case10MRow_511_bind)
              (Packed53.rangeOne case10MRow_512_bind)))
          (Packed53.rangeSplit 515
            (Packed53.rangeSplit 514
              (Packed53.rangeOne case10MRow_513_bind)
              (Packed53.rangeOne case10MRow_514_bind))
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case10MRow_515_bind)
              (Packed53.rangeOne case10MRow_516_bind))))
        (Packed53.rangeSplit 521
          (Packed53.rangeSplit 519
            (Packed53.rangeSplit 518
              (Packed53.rangeOne case10MRow_517_bind)
              (Packed53.rangeOne case10MRow_518_bind))
            (Packed53.rangeSplit 520
              (Packed53.rangeOne case10MRow_519_bind)
              (Packed53.rangeOne case10MRow_520_bind)))
          (Packed53.rangeSplit 523
            (Packed53.rangeSplit 522
              (Packed53.rangeOne case10MRow_521_bind)
              (Packed53.rangeOne case10MRow_522_bind))
            (Packed53.rangeSplit 524
              (Packed53.rangeOne case10MRow_523_bind)
              (Packed53.rangeOne case10MRow_524_bind)))))
      (Packed53.rangeSplit 532
        (Packed53.rangeSplit 528
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case10MRow_525_bind)
            (Packed53.rangeSplit 527
              (Packed53.rangeOne case10MRow_526_bind)
              (Packed53.rangeOne case10MRow_527_bind)))
          (Packed53.rangeSplit 530
            (Packed53.rangeSplit 529
              (Packed53.rangeOne case10MRow_528_bind)
              (Packed53.rangeOne case10MRow_529_bind))
            (Packed53.rangeSplit 531
              (Packed53.rangeOne case10MRow_530_bind)
              (Packed53.rangeOne case10MRow_531_bind))))
        (Packed53.rangeSplit 536
          (Packed53.rangeSplit 534
            (Packed53.rangeSplit 533
              (Packed53.rangeOne case10MRow_532_bind)
              (Packed53.rangeOne case10MRow_533_bind))
            (Packed53.rangeSplit 535
              (Packed53.rangeOne case10MRow_534_bind)
              (Packed53.rangeOne case10MRow_535_bind)))
          (Packed53.rangeSplit 538
            (Packed53.rangeSplit 537
              (Packed53.rangeOne case10MRow_536_bind)
              (Packed53.rangeOne case10MRow_537_bind))
            (Packed53.rangeSplit 539
              (Packed53.rangeOne case10MRow_538_bind)
              (Packed53.rangeOne case10MRow_539_bind)))))))

private theorem case10Row_ok_c8 (i : ℕ) (h1 : 480 ≤ i) (h2 : i < 540) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_8.getD (i - 480) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 510
    (Packed53.rangeSplit 495
      (Packed53.rangeSplit 487
        (Packed53.rangeSplit 483
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case10Row_480_ok)
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case10Row_481_ok)
              (Packed53.rangeOne case10Row_482_ok)))
          (Packed53.rangeSplit 485
            (Packed53.rangeSplit 484
              (Packed53.rangeOne case10Row_483_ok)
              (Packed53.rangeOne case10Row_484_ok))
            (Packed53.rangeSplit 486
              (Packed53.rangeOne case10Row_485_ok)
              (Packed53.rangeOne case10Row_486_ok))))
        (Packed53.rangeSplit 491
          (Packed53.rangeSplit 489
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case10Row_487_ok)
              (Packed53.rangeOne case10Row_488_ok))
            (Packed53.rangeSplit 490
              (Packed53.rangeOne case10Row_489_ok)
              (Packed53.rangeOne case10Row_490_ok)))
          (Packed53.rangeSplit 493
            (Packed53.rangeSplit 492
              (Packed53.rangeOne case10Row_491_ok)
              (Packed53.rangeOne case10Row_492_ok))
            (Packed53.rangeSplit 494
              (Packed53.rangeOne case10Row_493_ok)
              (Packed53.rangeOne case10Row_494_ok)))))
      (Packed53.rangeSplit 502
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case10Row_495_ok)
            (Packed53.rangeSplit 497
              (Packed53.rangeOne case10Row_496_ok)
              (Packed53.rangeOne case10Row_497_ok)))
          (Packed53.rangeSplit 500
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case10Row_498_ok)
              (Packed53.rangeOne case10Row_499_ok))
            (Packed53.rangeSplit 501
              (Packed53.rangeOne case10Row_500_ok)
              (Packed53.rangeOne case10Row_501_ok))))
        (Packed53.rangeSplit 506
          (Packed53.rangeSplit 504
            (Packed53.rangeSplit 503
              (Packed53.rangeOne case10Row_502_ok)
              (Packed53.rangeOne case10Row_503_ok))
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case10Row_504_ok)
              (Packed53.rangeOne case10Row_505_ok)))
          (Packed53.rangeSplit 508
            (Packed53.rangeSplit 507
              (Packed53.rangeOne case10Row_506_ok)
              (Packed53.rangeOne case10Row_507_ok))
            (Packed53.rangeSplit 509
              (Packed53.rangeOne case10Row_508_ok)
              (Packed53.rangeOne case10Row_509_ok))))))
    (Packed53.rangeSplit 525
      (Packed53.rangeSplit 517
        (Packed53.rangeSplit 513
          (Packed53.rangeSplit 511
            (Packed53.rangeOne case10Row_510_ok)
            (Packed53.rangeSplit 512
              (Packed53.rangeOne case10Row_511_ok)
              (Packed53.rangeOne case10Row_512_ok)))
          (Packed53.rangeSplit 515
            (Packed53.rangeSplit 514
              (Packed53.rangeOne case10Row_513_ok)
              (Packed53.rangeOne case10Row_514_ok))
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case10Row_515_ok)
              (Packed53.rangeOne case10Row_516_ok))))
        (Packed53.rangeSplit 521
          (Packed53.rangeSplit 519
            (Packed53.rangeSplit 518
              (Packed53.rangeOne case10Row_517_ok)
              (Packed53.rangeOne case10Row_518_ok))
            (Packed53.rangeSplit 520
              (Packed53.rangeOne case10Row_519_ok)
              (Packed53.rangeOne case10Row_520_ok)))
          (Packed53.rangeSplit 523
            (Packed53.rangeSplit 522
              (Packed53.rangeOne case10Row_521_ok)
              (Packed53.rangeOne case10Row_522_ok))
            (Packed53.rangeSplit 524
              (Packed53.rangeOne case10Row_523_ok)
              (Packed53.rangeOne case10Row_524_ok)))))
      (Packed53.rangeSplit 532
        (Packed53.rangeSplit 528
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case10Row_525_ok)
            (Packed53.rangeSplit 527
              (Packed53.rangeOne case10Row_526_ok)
              (Packed53.rangeOne case10Row_527_ok)))
          (Packed53.rangeSplit 530
            (Packed53.rangeSplit 529
              (Packed53.rangeOne case10Row_528_ok)
              (Packed53.rangeOne case10Row_529_ok))
            (Packed53.rangeSplit 531
              (Packed53.rangeOne case10Row_530_ok)
              (Packed53.rangeOne case10Row_531_ok))))
        (Packed53.rangeSplit 536
          (Packed53.rangeSplit 534
            (Packed53.rangeSplit 533
              (Packed53.rangeOne case10Row_532_ok)
              (Packed53.rangeOne case10Row_533_ok))
            (Packed53.rangeSplit 535
              (Packed53.rangeOne case10Row_534_ok)
              (Packed53.rangeOne case10Row_535_ok)))
          (Packed53.rangeSplit 538
            (Packed53.rangeSplit 537
              (Packed53.rangeOne case10Row_536_ok)
              (Packed53.rangeOne case10Row_537_ok))
            (Packed53.rangeSplit 539
              (Packed53.rangeOne case10Row_538_ok)
              (Packed53.rangeOne case10Row_539_ok)))))))

private theorem case10NBound_c9 (i : ℕ) (h1 : 540 ≤ i) (h2 : i < 600) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 570
    (Packed53.rangeSplit 555
      (Packed53.rangeSplit 547
        (Packed53.rangeSplit 543
          (Packed53.rangeSplit 541
            (Packed53.rangeOne case10NBound_540_ok)
            (Packed53.rangeSplit 542
              (Packed53.rangeOne case10NBound_541_ok)
              (Packed53.rangeOne case10NBound_542_ok)))
          (Packed53.rangeSplit 545
            (Packed53.rangeSplit 544
              (Packed53.rangeOne case10NBound_543_ok)
              (Packed53.rangeOne case10NBound_544_ok))
            (Packed53.rangeSplit 546
              (Packed53.rangeOne case10NBound_545_ok)
              (Packed53.rangeOne case10NBound_546_ok))))
        (Packed53.rangeSplit 551
          (Packed53.rangeSplit 549
            (Packed53.rangeSplit 548
              (Packed53.rangeOne case10NBound_547_ok)
              (Packed53.rangeOne case10NBound_548_ok))
            (Packed53.rangeSplit 550
              (Packed53.rangeOne case10NBound_549_ok)
              (Packed53.rangeOne case10NBound_550_ok)))
          (Packed53.rangeSplit 553
            (Packed53.rangeSplit 552
              (Packed53.rangeOne case10NBound_551_ok)
              (Packed53.rangeOne case10NBound_552_ok))
            (Packed53.rangeSplit 554
              (Packed53.rangeOne case10NBound_553_ok)
              (Packed53.rangeOne case10NBound_554_ok)))))
      (Packed53.rangeSplit 562
        (Packed53.rangeSplit 558
          (Packed53.rangeSplit 556
            (Packed53.rangeOne case10NBound_555_ok)
            (Packed53.rangeSplit 557
              (Packed53.rangeOne case10NBound_556_ok)
              (Packed53.rangeOne case10NBound_557_ok)))
          (Packed53.rangeSplit 560
            (Packed53.rangeSplit 559
              (Packed53.rangeOne case10NBound_558_ok)
              (Packed53.rangeOne case10NBound_559_ok))
            (Packed53.rangeSplit 561
              (Packed53.rangeOne case10NBound_560_ok)
              (Packed53.rangeOne case10NBound_561_ok))))
        (Packed53.rangeSplit 566
          (Packed53.rangeSplit 564
            (Packed53.rangeSplit 563
              (Packed53.rangeOne case10NBound_562_ok)
              (Packed53.rangeOne case10NBound_563_ok))
            (Packed53.rangeSplit 565
              (Packed53.rangeOne case10NBound_564_ok)
              (Packed53.rangeOne case10NBound_565_ok)))
          (Packed53.rangeSplit 568
            (Packed53.rangeSplit 567
              (Packed53.rangeOne case10NBound_566_ok)
              (Packed53.rangeOne case10NBound_567_ok))
            (Packed53.rangeSplit 569
              (Packed53.rangeOne case10NBound_568_ok)
              (Packed53.rangeOne case10NBound_569_ok))))))
    (Packed53.rangeSplit 585
      (Packed53.rangeSplit 577
        (Packed53.rangeSplit 573
          (Packed53.rangeSplit 571
            (Packed53.rangeOne case10NBound_570_ok)
            (Packed53.rangeSplit 572
              (Packed53.rangeOne case10NBound_571_ok)
              (Packed53.rangeOne case10NBound_572_ok)))
          (Packed53.rangeSplit 575
            (Packed53.rangeSplit 574
              (Packed53.rangeOne case10NBound_573_ok)
              (Packed53.rangeOne case10NBound_574_ok))
            (Packed53.rangeSplit 576
              (Packed53.rangeOne case10NBound_575_ok)
              (Packed53.rangeOne case10NBound_576_ok))))
        (Packed53.rangeSplit 581
          (Packed53.rangeSplit 579
            (Packed53.rangeSplit 578
              (Packed53.rangeOne case10NBound_577_ok)
              (Packed53.rangeOne case10NBound_578_ok))
            (Packed53.rangeSplit 580
              (Packed53.rangeOne case10NBound_579_ok)
              (Packed53.rangeOne case10NBound_580_ok)))
          (Packed53.rangeSplit 583
            (Packed53.rangeSplit 582
              (Packed53.rangeOne case10NBound_581_ok)
              (Packed53.rangeOne case10NBound_582_ok))
            (Packed53.rangeSplit 584
              (Packed53.rangeOne case10NBound_583_ok)
              (Packed53.rangeOne case10NBound_584_ok)))))
      (Packed53.rangeSplit 592
        (Packed53.rangeSplit 588
          (Packed53.rangeSplit 586
            (Packed53.rangeOne case10NBound_585_ok)
            (Packed53.rangeSplit 587
              (Packed53.rangeOne case10NBound_586_ok)
              (Packed53.rangeOne case10NBound_587_ok)))
          (Packed53.rangeSplit 590
            (Packed53.rangeSplit 589
              (Packed53.rangeOne case10NBound_588_ok)
              (Packed53.rangeOne case10NBound_589_ok))
            (Packed53.rangeSplit 591
              (Packed53.rangeOne case10NBound_590_ok)
              (Packed53.rangeOne case10NBound_591_ok))))
        (Packed53.rangeSplit 596
          (Packed53.rangeSplit 594
            (Packed53.rangeSplit 593
              (Packed53.rangeOne case10NBound_592_ok)
              (Packed53.rangeOne case10NBound_593_ok))
            (Packed53.rangeSplit 595
              (Packed53.rangeOne case10NBound_594_ok)
              (Packed53.rangeOne case10NBound_595_ok)))
          (Packed53.rangeSplit 598
            (Packed53.rangeSplit 597
              (Packed53.rangeOne case10NBound_596_ok)
              (Packed53.rangeOne case10NBound_597_ok))
            (Packed53.rangeSplit 599
              (Packed53.rangeOne case10NBound_598_ok)
              (Packed53.rangeOne case10NBound_599_ok)))))))

private theorem case10MRow_bind_c9 (i : ℕ) (h1 : 540 ≤ i) (h2 : i < 600) :
    case10MRows_9.getD (i - 540) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 570
    (Packed53.rangeSplit 555
      (Packed53.rangeSplit 547
        (Packed53.rangeSplit 543
          (Packed53.rangeSplit 541
            (Packed53.rangeOne case10MRow_540_bind)
            (Packed53.rangeSplit 542
              (Packed53.rangeOne case10MRow_541_bind)
              (Packed53.rangeOne case10MRow_542_bind)))
          (Packed53.rangeSplit 545
            (Packed53.rangeSplit 544
              (Packed53.rangeOne case10MRow_543_bind)
              (Packed53.rangeOne case10MRow_544_bind))
            (Packed53.rangeSplit 546
              (Packed53.rangeOne case10MRow_545_bind)
              (Packed53.rangeOne case10MRow_546_bind))))
        (Packed53.rangeSplit 551
          (Packed53.rangeSplit 549
            (Packed53.rangeSplit 548
              (Packed53.rangeOne case10MRow_547_bind)
              (Packed53.rangeOne case10MRow_548_bind))
            (Packed53.rangeSplit 550
              (Packed53.rangeOne case10MRow_549_bind)
              (Packed53.rangeOne case10MRow_550_bind)))
          (Packed53.rangeSplit 553
            (Packed53.rangeSplit 552
              (Packed53.rangeOne case10MRow_551_bind)
              (Packed53.rangeOne case10MRow_552_bind))
            (Packed53.rangeSplit 554
              (Packed53.rangeOne case10MRow_553_bind)
              (Packed53.rangeOne case10MRow_554_bind)))))
      (Packed53.rangeSplit 562
        (Packed53.rangeSplit 558
          (Packed53.rangeSplit 556
            (Packed53.rangeOne case10MRow_555_bind)
            (Packed53.rangeSplit 557
              (Packed53.rangeOne case10MRow_556_bind)
              (Packed53.rangeOne case10MRow_557_bind)))
          (Packed53.rangeSplit 560
            (Packed53.rangeSplit 559
              (Packed53.rangeOne case10MRow_558_bind)
              (Packed53.rangeOne case10MRow_559_bind))
            (Packed53.rangeSplit 561
              (Packed53.rangeOne case10MRow_560_bind)
              (Packed53.rangeOne case10MRow_561_bind))))
        (Packed53.rangeSplit 566
          (Packed53.rangeSplit 564
            (Packed53.rangeSplit 563
              (Packed53.rangeOne case10MRow_562_bind)
              (Packed53.rangeOne case10MRow_563_bind))
            (Packed53.rangeSplit 565
              (Packed53.rangeOne case10MRow_564_bind)
              (Packed53.rangeOne case10MRow_565_bind)))
          (Packed53.rangeSplit 568
            (Packed53.rangeSplit 567
              (Packed53.rangeOne case10MRow_566_bind)
              (Packed53.rangeOne case10MRow_567_bind))
            (Packed53.rangeSplit 569
              (Packed53.rangeOne case10MRow_568_bind)
              (Packed53.rangeOne case10MRow_569_bind))))))
    (Packed53.rangeSplit 585
      (Packed53.rangeSplit 577
        (Packed53.rangeSplit 573
          (Packed53.rangeSplit 571
            (Packed53.rangeOne case10MRow_570_bind)
            (Packed53.rangeSplit 572
              (Packed53.rangeOne case10MRow_571_bind)
              (Packed53.rangeOne case10MRow_572_bind)))
          (Packed53.rangeSplit 575
            (Packed53.rangeSplit 574
              (Packed53.rangeOne case10MRow_573_bind)
              (Packed53.rangeOne case10MRow_574_bind))
            (Packed53.rangeSplit 576
              (Packed53.rangeOne case10MRow_575_bind)
              (Packed53.rangeOne case10MRow_576_bind))))
        (Packed53.rangeSplit 581
          (Packed53.rangeSplit 579
            (Packed53.rangeSplit 578
              (Packed53.rangeOne case10MRow_577_bind)
              (Packed53.rangeOne case10MRow_578_bind))
            (Packed53.rangeSplit 580
              (Packed53.rangeOne case10MRow_579_bind)
              (Packed53.rangeOne case10MRow_580_bind)))
          (Packed53.rangeSplit 583
            (Packed53.rangeSplit 582
              (Packed53.rangeOne case10MRow_581_bind)
              (Packed53.rangeOne case10MRow_582_bind))
            (Packed53.rangeSplit 584
              (Packed53.rangeOne case10MRow_583_bind)
              (Packed53.rangeOne case10MRow_584_bind)))))
      (Packed53.rangeSplit 592
        (Packed53.rangeSplit 588
          (Packed53.rangeSplit 586
            (Packed53.rangeOne case10MRow_585_bind)
            (Packed53.rangeSplit 587
              (Packed53.rangeOne case10MRow_586_bind)
              (Packed53.rangeOne case10MRow_587_bind)))
          (Packed53.rangeSplit 590
            (Packed53.rangeSplit 589
              (Packed53.rangeOne case10MRow_588_bind)
              (Packed53.rangeOne case10MRow_589_bind))
            (Packed53.rangeSplit 591
              (Packed53.rangeOne case10MRow_590_bind)
              (Packed53.rangeOne case10MRow_591_bind))))
        (Packed53.rangeSplit 596
          (Packed53.rangeSplit 594
            (Packed53.rangeSplit 593
              (Packed53.rangeOne case10MRow_592_bind)
              (Packed53.rangeOne case10MRow_593_bind))
            (Packed53.rangeSplit 595
              (Packed53.rangeOne case10MRow_594_bind)
              (Packed53.rangeOne case10MRow_595_bind)))
          (Packed53.rangeSplit 598
            (Packed53.rangeSplit 597
              (Packed53.rangeOne case10MRow_596_bind)
              (Packed53.rangeOne case10MRow_597_bind))
            (Packed53.rangeSplit 599
              (Packed53.rangeOne case10MRow_598_bind)
              (Packed53.rangeOne case10MRow_599_bind)))))))

private theorem case10Row_ok_c9 (i : ℕ) (h1 : 540 ≤ i) (h2 : i < 600) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_9.getD (i - 540) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 570
    (Packed53.rangeSplit 555
      (Packed53.rangeSplit 547
        (Packed53.rangeSplit 543
          (Packed53.rangeSplit 541
            (Packed53.rangeOne case10Row_540_ok)
            (Packed53.rangeSplit 542
              (Packed53.rangeOne case10Row_541_ok)
              (Packed53.rangeOne case10Row_542_ok)))
          (Packed53.rangeSplit 545
            (Packed53.rangeSplit 544
              (Packed53.rangeOne case10Row_543_ok)
              (Packed53.rangeOne case10Row_544_ok))
            (Packed53.rangeSplit 546
              (Packed53.rangeOne case10Row_545_ok)
              (Packed53.rangeOne case10Row_546_ok))))
        (Packed53.rangeSplit 551
          (Packed53.rangeSplit 549
            (Packed53.rangeSplit 548
              (Packed53.rangeOne case10Row_547_ok)
              (Packed53.rangeOne case10Row_548_ok))
            (Packed53.rangeSplit 550
              (Packed53.rangeOne case10Row_549_ok)
              (Packed53.rangeOne case10Row_550_ok)))
          (Packed53.rangeSplit 553
            (Packed53.rangeSplit 552
              (Packed53.rangeOne case10Row_551_ok)
              (Packed53.rangeOne case10Row_552_ok))
            (Packed53.rangeSplit 554
              (Packed53.rangeOne case10Row_553_ok)
              (Packed53.rangeOne case10Row_554_ok)))))
      (Packed53.rangeSplit 562
        (Packed53.rangeSplit 558
          (Packed53.rangeSplit 556
            (Packed53.rangeOne case10Row_555_ok)
            (Packed53.rangeSplit 557
              (Packed53.rangeOne case10Row_556_ok)
              (Packed53.rangeOne case10Row_557_ok)))
          (Packed53.rangeSplit 560
            (Packed53.rangeSplit 559
              (Packed53.rangeOne case10Row_558_ok)
              (Packed53.rangeOne case10Row_559_ok))
            (Packed53.rangeSplit 561
              (Packed53.rangeOne case10Row_560_ok)
              (Packed53.rangeOne case10Row_561_ok))))
        (Packed53.rangeSplit 566
          (Packed53.rangeSplit 564
            (Packed53.rangeSplit 563
              (Packed53.rangeOne case10Row_562_ok)
              (Packed53.rangeOne case10Row_563_ok))
            (Packed53.rangeSplit 565
              (Packed53.rangeOne case10Row_564_ok)
              (Packed53.rangeOne case10Row_565_ok)))
          (Packed53.rangeSplit 568
            (Packed53.rangeSplit 567
              (Packed53.rangeOne case10Row_566_ok)
              (Packed53.rangeOne case10Row_567_ok))
            (Packed53.rangeSplit 569
              (Packed53.rangeOne case10Row_568_ok)
              (Packed53.rangeOne case10Row_569_ok))))))
    (Packed53.rangeSplit 585
      (Packed53.rangeSplit 577
        (Packed53.rangeSplit 573
          (Packed53.rangeSplit 571
            (Packed53.rangeOne case10Row_570_ok)
            (Packed53.rangeSplit 572
              (Packed53.rangeOne case10Row_571_ok)
              (Packed53.rangeOne case10Row_572_ok)))
          (Packed53.rangeSplit 575
            (Packed53.rangeSplit 574
              (Packed53.rangeOne case10Row_573_ok)
              (Packed53.rangeOne case10Row_574_ok))
            (Packed53.rangeSplit 576
              (Packed53.rangeOne case10Row_575_ok)
              (Packed53.rangeOne case10Row_576_ok))))
        (Packed53.rangeSplit 581
          (Packed53.rangeSplit 579
            (Packed53.rangeSplit 578
              (Packed53.rangeOne case10Row_577_ok)
              (Packed53.rangeOne case10Row_578_ok))
            (Packed53.rangeSplit 580
              (Packed53.rangeOne case10Row_579_ok)
              (Packed53.rangeOne case10Row_580_ok)))
          (Packed53.rangeSplit 583
            (Packed53.rangeSplit 582
              (Packed53.rangeOne case10Row_581_ok)
              (Packed53.rangeOne case10Row_582_ok))
            (Packed53.rangeSplit 584
              (Packed53.rangeOne case10Row_583_ok)
              (Packed53.rangeOne case10Row_584_ok)))))
      (Packed53.rangeSplit 592
        (Packed53.rangeSplit 588
          (Packed53.rangeSplit 586
            (Packed53.rangeOne case10Row_585_ok)
            (Packed53.rangeSplit 587
              (Packed53.rangeOne case10Row_586_ok)
              (Packed53.rangeOne case10Row_587_ok)))
          (Packed53.rangeSplit 590
            (Packed53.rangeSplit 589
              (Packed53.rangeOne case10Row_588_ok)
              (Packed53.rangeOne case10Row_589_ok))
            (Packed53.rangeSplit 591
              (Packed53.rangeOne case10Row_590_ok)
              (Packed53.rangeOne case10Row_591_ok))))
        (Packed53.rangeSplit 596
          (Packed53.rangeSplit 594
            (Packed53.rangeSplit 593
              (Packed53.rangeOne case10Row_592_ok)
              (Packed53.rangeOne case10Row_593_ok))
            (Packed53.rangeSplit 595
              (Packed53.rangeOne case10Row_594_ok)
              (Packed53.rangeOne case10Row_595_ok)))
          (Packed53.rangeSplit 598
            (Packed53.rangeSplit 597
              (Packed53.rangeOne case10Row_596_ok)
              (Packed53.rangeOne case10Row_597_ok))
            (Packed53.rangeSplit 599
              (Packed53.rangeOne case10Row_598_ok)
              (Packed53.rangeOne case10Row_599_ok)))))))

private theorem case10NBound_c10 (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 660) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 630
    (Packed53.rangeSplit 615
      (Packed53.rangeSplit 607
        (Packed53.rangeSplit 603
          (Packed53.rangeSplit 601
            (Packed53.rangeOne case10NBound_600_ok)
            (Packed53.rangeSplit 602
              (Packed53.rangeOne case10NBound_601_ok)
              (Packed53.rangeOne case10NBound_602_ok)))
          (Packed53.rangeSplit 605
            (Packed53.rangeSplit 604
              (Packed53.rangeOne case10NBound_603_ok)
              (Packed53.rangeOne case10NBound_604_ok))
            (Packed53.rangeSplit 606
              (Packed53.rangeOne case10NBound_605_ok)
              (Packed53.rangeOne case10NBound_606_ok))))
        (Packed53.rangeSplit 611
          (Packed53.rangeSplit 609
            (Packed53.rangeSplit 608
              (Packed53.rangeOne case10NBound_607_ok)
              (Packed53.rangeOne case10NBound_608_ok))
            (Packed53.rangeSplit 610
              (Packed53.rangeOne case10NBound_609_ok)
              (Packed53.rangeOne case10NBound_610_ok)))
          (Packed53.rangeSplit 613
            (Packed53.rangeSplit 612
              (Packed53.rangeOne case10NBound_611_ok)
              (Packed53.rangeOne case10NBound_612_ok))
            (Packed53.rangeSplit 614
              (Packed53.rangeOne case10NBound_613_ok)
              (Packed53.rangeOne case10NBound_614_ok)))))
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 618
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case10NBound_615_ok)
            (Packed53.rangeSplit 617
              (Packed53.rangeOne case10NBound_616_ok)
              (Packed53.rangeOne case10NBound_617_ok)))
          (Packed53.rangeSplit 620
            (Packed53.rangeSplit 619
              (Packed53.rangeOne case10NBound_618_ok)
              (Packed53.rangeOne case10NBound_619_ok))
            (Packed53.rangeSplit 621
              (Packed53.rangeOne case10NBound_620_ok)
              (Packed53.rangeOne case10NBound_621_ok))))
        (Packed53.rangeSplit 626
          (Packed53.rangeSplit 624
            (Packed53.rangeSplit 623
              (Packed53.rangeOne case10NBound_622_ok)
              (Packed53.rangeOne case10NBound_623_ok))
            (Packed53.rangeSplit 625
              (Packed53.rangeOne case10NBound_624_ok)
              (Packed53.rangeOne case10NBound_625_ok)))
          (Packed53.rangeSplit 628
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case10NBound_626_ok)
              (Packed53.rangeOne case10NBound_627_ok))
            (Packed53.rangeSplit 629
              (Packed53.rangeOne case10NBound_628_ok)
              (Packed53.rangeOne case10NBound_629_ok))))))
    (Packed53.rangeSplit 645
      (Packed53.rangeSplit 637
        (Packed53.rangeSplit 633
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case10NBound_630_ok)
            (Packed53.rangeSplit 632
              (Packed53.rangeOne case10NBound_631_ok)
              (Packed53.rangeOne case10NBound_632_ok)))
          (Packed53.rangeSplit 635
            (Packed53.rangeSplit 634
              (Packed53.rangeOne case10NBound_633_ok)
              (Packed53.rangeOne case10NBound_634_ok))
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case10NBound_635_ok)
              (Packed53.rangeOne case10NBound_636_ok))))
        (Packed53.rangeSplit 641
          (Packed53.rangeSplit 639
            (Packed53.rangeSplit 638
              (Packed53.rangeOne case10NBound_637_ok)
              (Packed53.rangeOne case10NBound_638_ok))
            (Packed53.rangeSplit 640
              (Packed53.rangeOne case10NBound_639_ok)
              (Packed53.rangeOne case10NBound_640_ok)))
          (Packed53.rangeSplit 643
            (Packed53.rangeSplit 642
              (Packed53.rangeOne case10NBound_641_ok)
              (Packed53.rangeOne case10NBound_642_ok))
            (Packed53.rangeSplit 644
              (Packed53.rangeOne case10NBound_643_ok)
              (Packed53.rangeOne case10NBound_644_ok)))))
      (Packed53.rangeSplit 652
        (Packed53.rangeSplit 648
          (Packed53.rangeSplit 646
            (Packed53.rangeOne case10NBound_645_ok)
            (Packed53.rangeSplit 647
              (Packed53.rangeOne case10NBound_646_ok)
              (Packed53.rangeOne case10NBound_647_ok)))
          (Packed53.rangeSplit 650
            (Packed53.rangeSplit 649
              (Packed53.rangeOne case10NBound_648_ok)
              (Packed53.rangeOne case10NBound_649_ok))
            (Packed53.rangeSplit 651
              (Packed53.rangeOne case10NBound_650_ok)
              (Packed53.rangeOne case10NBound_651_ok))))
        (Packed53.rangeSplit 656
          (Packed53.rangeSplit 654
            (Packed53.rangeSplit 653
              (Packed53.rangeOne case10NBound_652_ok)
              (Packed53.rangeOne case10NBound_653_ok))
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case10NBound_654_ok)
              (Packed53.rangeOne case10NBound_655_ok)))
          (Packed53.rangeSplit 658
            (Packed53.rangeSplit 657
              (Packed53.rangeOne case10NBound_656_ok)
              (Packed53.rangeOne case10NBound_657_ok))
            (Packed53.rangeSplit 659
              (Packed53.rangeOne case10NBound_658_ok)
              (Packed53.rangeOne case10NBound_659_ok)))))))

private theorem case10MRow_bind_c10 (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 660) :
    case10MRows_10.getD (i - 600) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 630
    (Packed53.rangeSplit 615
      (Packed53.rangeSplit 607
        (Packed53.rangeSplit 603
          (Packed53.rangeSplit 601
            (Packed53.rangeOne case10MRow_600_bind)
            (Packed53.rangeSplit 602
              (Packed53.rangeOne case10MRow_601_bind)
              (Packed53.rangeOne case10MRow_602_bind)))
          (Packed53.rangeSplit 605
            (Packed53.rangeSplit 604
              (Packed53.rangeOne case10MRow_603_bind)
              (Packed53.rangeOne case10MRow_604_bind))
            (Packed53.rangeSplit 606
              (Packed53.rangeOne case10MRow_605_bind)
              (Packed53.rangeOne case10MRow_606_bind))))
        (Packed53.rangeSplit 611
          (Packed53.rangeSplit 609
            (Packed53.rangeSplit 608
              (Packed53.rangeOne case10MRow_607_bind)
              (Packed53.rangeOne case10MRow_608_bind))
            (Packed53.rangeSplit 610
              (Packed53.rangeOne case10MRow_609_bind)
              (Packed53.rangeOne case10MRow_610_bind)))
          (Packed53.rangeSplit 613
            (Packed53.rangeSplit 612
              (Packed53.rangeOne case10MRow_611_bind)
              (Packed53.rangeOne case10MRow_612_bind))
            (Packed53.rangeSplit 614
              (Packed53.rangeOne case10MRow_613_bind)
              (Packed53.rangeOne case10MRow_614_bind)))))
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 618
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case10MRow_615_bind)
            (Packed53.rangeSplit 617
              (Packed53.rangeOne case10MRow_616_bind)
              (Packed53.rangeOne case10MRow_617_bind)))
          (Packed53.rangeSplit 620
            (Packed53.rangeSplit 619
              (Packed53.rangeOne case10MRow_618_bind)
              (Packed53.rangeOne case10MRow_619_bind))
            (Packed53.rangeSplit 621
              (Packed53.rangeOne case10MRow_620_bind)
              (Packed53.rangeOne case10MRow_621_bind))))
        (Packed53.rangeSplit 626
          (Packed53.rangeSplit 624
            (Packed53.rangeSplit 623
              (Packed53.rangeOne case10MRow_622_bind)
              (Packed53.rangeOne case10MRow_623_bind))
            (Packed53.rangeSplit 625
              (Packed53.rangeOne case10MRow_624_bind)
              (Packed53.rangeOne case10MRow_625_bind)))
          (Packed53.rangeSplit 628
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case10MRow_626_bind)
              (Packed53.rangeOne case10MRow_627_bind))
            (Packed53.rangeSplit 629
              (Packed53.rangeOne case10MRow_628_bind)
              (Packed53.rangeOne case10MRow_629_bind))))))
    (Packed53.rangeSplit 645
      (Packed53.rangeSplit 637
        (Packed53.rangeSplit 633
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case10MRow_630_bind)
            (Packed53.rangeSplit 632
              (Packed53.rangeOne case10MRow_631_bind)
              (Packed53.rangeOne case10MRow_632_bind)))
          (Packed53.rangeSplit 635
            (Packed53.rangeSplit 634
              (Packed53.rangeOne case10MRow_633_bind)
              (Packed53.rangeOne case10MRow_634_bind))
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case10MRow_635_bind)
              (Packed53.rangeOne case10MRow_636_bind))))
        (Packed53.rangeSplit 641
          (Packed53.rangeSplit 639
            (Packed53.rangeSplit 638
              (Packed53.rangeOne case10MRow_637_bind)
              (Packed53.rangeOne case10MRow_638_bind))
            (Packed53.rangeSplit 640
              (Packed53.rangeOne case10MRow_639_bind)
              (Packed53.rangeOne case10MRow_640_bind)))
          (Packed53.rangeSplit 643
            (Packed53.rangeSplit 642
              (Packed53.rangeOne case10MRow_641_bind)
              (Packed53.rangeOne case10MRow_642_bind))
            (Packed53.rangeSplit 644
              (Packed53.rangeOne case10MRow_643_bind)
              (Packed53.rangeOne case10MRow_644_bind)))))
      (Packed53.rangeSplit 652
        (Packed53.rangeSplit 648
          (Packed53.rangeSplit 646
            (Packed53.rangeOne case10MRow_645_bind)
            (Packed53.rangeSplit 647
              (Packed53.rangeOne case10MRow_646_bind)
              (Packed53.rangeOne case10MRow_647_bind)))
          (Packed53.rangeSplit 650
            (Packed53.rangeSplit 649
              (Packed53.rangeOne case10MRow_648_bind)
              (Packed53.rangeOne case10MRow_649_bind))
            (Packed53.rangeSplit 651
              (Packed53.rangeOne case10MRow_650_bind)
              (Packed53.rangeOne case10MRow_651_bind))))
        (Packed53.rangeSplit 656
          (Packed53.rangeSplit 654
            (Packed53.rangeSplit 653
              (Packed53.rangeOne case10MRow_652_bind)
              (Packed53.rangeOne case10MRow_653_bind))
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case10MRow_654_bind)
              (Packed53.rangeOne case10MRow_655_bind)))
          (Packed53.rangeSplit 658
            (Packed53.rangeSplit 657
              (Packed53.rangeOne case10MRow_656_bind)
              (Packed53.rangeOne case10MRow_657_bind))
            (Packed53.rangeSplit 659
              (Packed53.rangeOne case10MRow_658_bind)
              (Packed53.rangeOne case10MRow_659_bind)))))))

private theorem case10Row_ok_c10 (i : ℕ) (h1 : 600 ≤ i) (h2 : i < 660) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_10.getD (i - 600) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 630
    (Packed53.rangeSplit 615
      (Packed53.rangeSplit 607
        (Packed53.rangeSplit 603
          (Packed53.rangeSplit 601
            (Packed53.rangeOne case10Row_600_ok)
            (Packed53.rangeSplit 602
              (Packed53.rangeOne case10Row_601_ok)
              (Packed53.rangeOne case10Row_602_ok)))
          (Packed53.rangeSplit 605
            (Packed53.rangeSplit 604
              (Packed53.rangeOne case10Row_603_ok)
              (Packed53.rangeOne case10Row_604_ok))
            (Packed53.rangeSplit 606
              (Packed53.rangeOne case10Row_605_ok)
              (Packed53.rangeOne case10Row_606_ok))))
        (Packed53.rangeSplit 611
          (Packed53.rangeSplit 609
            (Packed53.rangeSplit 608
              (Packed53.rangeOne case10Row_607_ok)
              (Packed53.rangeOne case10Row_608_ok))
            (Packed53.rangeSplit 610
              (Packed53.rangeOne case10Row_609_ok)
              (Packed53.rangeOne case10Row_610_ok)))
          (Packed53.rangeSplit 613
            (Packed53.rangeSplit 612
              (Packed53.rangeOne case10Row_611_ok)
              (Packed53.rangeOne case10Row_612_ok))
            (Packed53.rangeSplit 614
              (Packed53.rangeOne case10Row_613_ok)
              (Packed53.rangeOne case10Row_614_ok)))))
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 618
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case10Row_615_ok)
            (Packed53.rangeSplit 617
              (Packed53.rangeOne case10Row_616_ok)
              (Packed53.rangeOne case10Row_617_ok)))
          (Packed53.rangeSplit 620
            (Packed53.rangeSplit 619
              (Packed53.rangeOne case10Row_618_ok)
              (Packed53.rangeOne case10Row_619_ok))
            (Packed53.rangeSplit 621
              (Packed53.rangeOne case10Row_620_ok)
              (Packed53.rangeOne case10Row_621_ok))))
        (Packed53.rangeSplit 626
          (Packed53.rangeSplit 624
            (Packed53.rangeSplit 623
              (Packed53.rangeOne case10Row_622_ok)
              (Packed53.rangeOne case10Row_623_ok))
            (Packed53.rangeSplit 625
              (Packed53.rangeOne case10Row_624_ok)
              (Packed53.rangeOne case10Row_625_ok)))
          (Packed53.rangeSplit 628
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case10Row_626_ok)
              (Packed53.rangeOne case10Row_627_ok))
            (Packed53.rangeSplit 629
              (Packed53.rangeOne case10Row_628_ok)
              (Packed53.rangeOne case10Row_629_ok))))))
    (Packed53.rangeSplit 645
      (Packed53.rangeSplit 637
        (Packed53.rangeSplit 633
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case10Row_630_ok)
            (Packed53.rangeSplit 632
              (Packed53.rangeOne case10Row_631_ok)
              (Packed53.rangeOne case10Row_632_ok)))
          (Packed53.rangeSplit 635
            (Packed53.rangeSplit 634
              (Packed53.rangeOne case10Row_633_ok)
              (Packed53.rangeOne case10Row_634_ok))
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case10Row_635_ok)
              (Packed53.rangeOne case10Row_636_ok))))
        (Packed53.rangeSplit 641
          (Packed53.rangeSplit 639
            (Packed53.rangeSplit 638
              (Packed53.rangeOne case10Row_637_ok)
              (Packed53.rangeOne case10Row_638_ok))
            (Packed53.rangeSplit 640
              (Packed53.rangeOne case10Row_639_ok)
              (Packed53.rangeOne case10Row_640_ok)))
          (Packed53.rangeSplit 643
            (Packed53.rangeSplit 642
              (Packed53.rangeOne case10Row_641_ok)
              (Packed53.rangeOne case10Row_642_ok))
            (Packed53.rangeSplit 644
              (Packed53.rangeOne case10Row_643_ok)
              (Packed53.rangeOne case10Row_644_ok)))))
      (Packed53.rangeSplit 652
        (Packed53.rangeSplit 648
          (Packed53.rangeSplit 646
            (Packed53.rangeOne case10Row_645_ok)
            (Packed53.rangeSplit 647
              (Packed53.rangeOne case10Row_646_ok)
              (Packed53.rangeOne case10Row_647_ok)))
          (Packed53.rangeSplit 650
            (Packed53.rangeSplit 649
              (Packed53.rangeOne case10Row_648_ok)
              (Packed53.rangeOne case10Row_649_ok))
            (Packed53.rangeSplit 651
              (Packed53.rangeOne case10Row_650_ok)
              (Packed53.rangeOne case10Row_651_ok))))
        (Packed53.rangeSplit 656
          (Packed53.rangeSplit 654
            (Packed53.rangeSplit 653
              (Packed53.rangeOne case10Row_652_ok)
              (Packed53.rangeOne case10Row_653_ok))
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case10Row_654_ok)
              (Packed53.rangeOne case10Row_655_ok)))
          (Packed53.rangeSplit 658
            (Packed53.rangeSplit 657
              (Packed53.rangeOne case10Row_656_ok)
              (Packed53.rangeOne case10Row_657_ok))
            (Packed53.rangeSplit 659
              (Packed53.rangeOne case10Row_658_ok)
              (Packed53.rangeOne case10Row_659_ok)))))))

private theorem case10NBound_c11 (i : ℕ) (h1 : 660 ≤ i) (h2 : i < 720) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 690
    (Packed53.rangeSplit 675
      (Packed53.rangeSplit 667
        (Packed53.rangeSplit 663
          (Packed53.rangeSplit 661
            (Packed53.rangeOne case10NBound_660_ok)
            (Packed53.rangeSplit 662
              (Packed53.rangeOne case10NBound_661_ok)
              (Packed53.rangeOne case10NBound_662_ok)))
          (Packed53.rangeSplit 665
            (Packed53.rangeSplit 664
              (Packed53.rangeOne case10NBound_663_ok)
              (Packed53.rangeOne case10NBound_664_ok))
            (Packed53.rangeSplit 666
              (Packed53.rangeOne case10NBound_665_ok)
              (Packed53.rangeOne case10NBound_666_ok))))
        (Packed53.rangeSplit 671
          (Packed53.rangeSplit 669
            (Packed53.rangeSplit 668
              (Packed53.rangeOne case10NBound_667_ok)
              (Packed53.rangeOne case10NBound_668_ok))
            (Packed53.rangeSplit 670
              (Packed53.rangeOne case10NBound_669_ok)
              (Packed53.rangeOne case10NBound_670_ok)))
          (Packed53.rangeSplit 673
            (Packed53.rangeSplit 672
              (Packed53.rangeOne case10NBound_671_ok)
              (Packed53.rangeOne case10NBound_672_ok))
            (Packed53.rangeSplit 674
              (Packed53.rangeOne case10NBound_673_ok)
              (Packed53.rangeOne case10NBound_674_ok)))))
      (Packed53.rangeSplit 682
        (Packed53.rangeSplit 678
          (Packed53.rangeSplit 676
            (Packed53.rangeOne case10NBound_675_ok)
            (Packed53.rangeSplit 677
              (Packed53.rangeOne case10NBound_676_ok)
              (Packed53.rangeOne case10NBound_677_ok)))
          (Packed53.rangeSplit 680
            (Packed53.rangeSplit 679
              (Packed53.rangeOne case10NBound_678_ok)
              (Packed53.rangeOne case10NBound_679_ok))
            (Packed53.rangeSplit 681
              (Packed53.rangeOne case10NBound_680_ok)
              (Packed53.rangeOne case10NBound_681_ok))))
        (Packed53.rangeSplit 686
          (Packed53.rangeSplit 684
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case10NBound_682_ok)
              (Packed53.rangeOne case10NBound_683_ok))
            (Packed53.rangeSplit 685
              (Packed53.rangeOne case10NBound_684_ok)
              (Packed53.rangeOne case10NBound_685_ok)))
          (Packed53.rangeSplit 688
            (Packed53.rangeSplit 687
              (Packed53.rangeOne case10NBound_686_ok)
              (Packed53.rangeOne case10NBound_687_ok))
            (Packed53.rangeSplit 689
              (Packed53.rangeOne case10NBound_688_ok)
              (Packed53.rangeOne case10NBound_689_ok))))))
    (Packed53.rangeSplit 705
      (Packed53.rangeSplit 697
        (Packed53.rangeSplit 693
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case10NBound_690_ok)
            (Packed53.rangeSplit 692
              (Packed53.rangeOne case10NBound_691_ok)
              (Packed53.rangeOne case10NBound_692_ok)))
          (Packed53.rangeSplit 695
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case10NBound_693_ok)
              (Packed53.rangeOne case10NBound_694_ok))
            (Packed53.rangeSplit 696
              (Packed53.rangeOne case10NBound_695_ok)
              (Packed53.rangeOne case10NBound_696_ok))))
        (Packed53.rangeSplit 701
          (Packed53.rangeSplit 699
            (Packed53.rangeSplit 698
              (Packed53.rangeOne case10NBound_697_ok)
              (Packed53.rangeOne case10NBound_698_ok))
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case10NBound_699_ok)
              (Packed53.rangeOne case10NBound_700_ok)))
          (Packed53.rangeSplit 703
            (Packed53.rangeSplit 702
              (Packed53.rangeOne case10NBound_701_ok)
              (Packed53.rangeOne case10NBound_702_ok))
            (Packed53.rangeSplit 704
              (Packed53.rangeOne case10NBound_703_ok)
              (Packed53.rangeOne case10NBound_704_ok)))))
      (Packed53.rangeSplit 712
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case10NBound_705_ok)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case10NBound_706_ok)
              (Packed53.rangeOne case10NBound_707_ok)))
          (Packed53.rangeSplit 710
            (Packed53.rangeSplit 709
              (Packed53.rangeOne case10NBound_708_ok)
              (Packed53.rangeOne case10NBound_709_ok))
            (Packed53.rangeSplit 711
              (Packed53.rangeOne case10NBound_710_ok)
              (Packed53.rangeOne case10NBound_711_ok))))
        (Packed53.rangeSplit 716
          (Packed53.rangeSplit 714
            (Packed53.rangeSplit 713
              (Packed53.rangeOne case10NBound_712_ok)
              (Packed53.rangeOne case10NBound_713_ok))
            (Packed53.rangeSplit 715
              (Packed53.rangeOne case10NBound_714_ok)
              (Packed53.rangeOne case10NBound_715_ok)))
          (Packed53.rangeSplit 718
            (Packed53.rangeSplit 717
              (Packed53.rangeOne case10NBound_716_ok)
              (Packed53.rangeOne case10NBound_717_ok))
            (Packed53.rangeSplit 719
              (Packed53.rangeOne case10NBound_718_ok)
              (Packed53.rangeOne case10NBound_719_ok)))))))

private theorem case10MRow_bind_c11 (i : ℕ) (h1 : 660 ≤ i) (h2 : i < 720) :
    case10MRows_11.getD (i - 660) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 690
    (Packed53.rangeSplit 675
      (Packed53.rangeSplit 667
        (Packed53.rangeSplit 663
          (Packed53.rangeSplit 661
            (Packed53.rangeOne case10MRow_660_bind)
            (Packed53.rangeSplit 662
              (Packed53.rangeOne case10MRow_661_bind)
              (Packed53.rangeOne case10MRow_662_bind)))
          (Packed53.rangeSplit 665
            (Packed53.rangeSplit 664
              (Packed53.rangeOne case10MRow_663_bind)
              (Packed53.rangeOne case10MRow_664_bind))
            (Packed53.rangeSplit 666
              (Packed53.rangeOne case10MRow_665_bind)
              (Packed53.rangeOne case10MRow_666_bind))))
        (Packed53.rangeSplit 671
          (Packed53.rangeSplit 669
            (Packed53.rangeSplit 668
              (Packed53.rangeOne case10MRow_667_bind)
              (Packed53.rangeOne case10MRow_668_bind))
            (Packed53.rangeSplit 670
              (Packed53.rangeOne case10MRow_669_bind)
              (Packed53.rangeOne case10MRow_670_bind)))
          (Packed53.rangeSplit 673
            (Packed53.rangeSplit 672
              (Packed53.rangeOne case10MRow_671_bind)
              (Packed53.rangeOne case10MRow_672_bind))
            (Packed53.rangeSplit 674
              (Packed53.rangeOne case10MRow_673_bind)
              (Packed53.rangeOne case10MRow_674_bind)))))
      (Packed53.rangeSplit 682
        (Packed53.rangeSplit 678
          (Packed53.rangeSplit 676
            (Packed53.rangeOne case10MRow_675_bind)
            (Packed53.rangeSplit 677
              (Packed53.rangeOne case10MRow_676_bind)
              (Packed53.rangeOne case10MRow_677_bind)))
          (Packed53.rangeSplit 680
            (Packed53.rangeSplit 679
              (Packed53.rangeOne case10MRow_678_bind)
              (Packed53.rangeOne case10MRow_679_bind))
            (Packed53.rangeSplit 681
              (Packed53.rangeOne case10MRow_680_bind)
              (Packed53.rangeOne case10MRow_681_bind))))
        (Packed53.rangeSplit 686
          (Packed53.rangeSplit 684
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case10MRow_682_bind)
              (Packed53.rangeOne case10MRow_683_bind))
            (Packed53.rangeSplit 685
              (Packed53.rangeOne case10MRow_684_bind)
              (Packed53.rangeOne case10MRow_685_bind)))
          (Packed53.rangeSplit 688
            (Packed53.rangeSplit 687
              (Packed53.rangeOne case10MRow_686_bind)
              (Packed53.rangeOne case10MRow_687_bind))
            (Packed53.rangeSplit 689
              (Packed53.rangeOne case10MRow_688_bind)
              (Packed53.rangeOne case10MRow_689_bind))))))
    (Packed53.rangeSplit 705
      (Packed53.rangeSplit 697
        (Packed53.rangeSplit 693
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case10MRow_690_bind)
            (Packed53.rangeSplit 692
              (Packed53.rangeOne case10MRow_691_bind)
              (Packed53.rangeOne case10MRow_692_bind)))
          (Packed53.rangeSplit 695
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case10MRow_693_bind)
              (Packed53.rangeOne case10MRow_694_bind))
            (Packed53.rangeSplit 696
              (Packed53.rangeOne case10MRow_695_bind)
              (Packed53.rangeOne case10MRow_696_bind))))
        (Packed53.rangeSplit 701
          (Packed53.rangeSplit 699
            (Packed53.rangeSplit 698
              (Packed53.rangeOne case10MRow_697_bind)
              (Packed53.rangeOne case10MRow_698_bind))
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case10MRow_699_bind)
              (Packed53.rangeOne case10MRow_700_bind)))
          (Packed53.rangeSplit 703
            (Packed53.rangeSplit 702
              (Packed53.rangeOne case10MRow_701_bind)
              (Packed53.rangeOne case10MRow_702_bind))
            (Packed53.rangeSplit 704
              (Packed53.rangeOne case10MRow_703_bind)
              (Packed53.rangeOne case10MRow_704_bind)))))
      (Packed53.rangeSplit 712
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case10MRow_705_bind)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case10MRow_706_bind)
              (Packed53.rangeOne case10MRow_707_bind)))
          (Packed53.rangeSplit 710
            (Packed53.rangeSplit 709
              (Packed53.rangeOne case10MRow_708_bind)
              (Packed53.rangeOne case10MRow_709_bind))
            (Packed53.rangeSplit 711
              (Packed53.rangeOne case10MRow_710_bind)
              (Packed53.rangeOne case10MRow_711_bind))))
        (Packed53.rangeSplit 716
          (Packed53.rangeSplit 714
            (Packed53.rangeSplit 713
              (Packed53.rangeOne case10MRow_712_bind)
              (Packed53.rangeOne case10MRow_713_bind))
            (Packed53.rangeSplit 715
              (Packed53.rangeOne case10MRow_714_bind)
              (Packed53.rangeOne case10MRow_715_bind)))
          (Packed53.rangeSplit 718
            (Packed53.rangeSplit 717
              (Packed53.rangeOne case10MRow_716_bind)
              (Packed53.rangeOne case10MRow_717_bind))
            (Packed53.rangeSplit 719
              (Packed53.rangeOne case10MRow_718_bind)
              (Packed53.rangeOne case10MRow_719_bind)))))))

private theorem case10Row_ok_c11 (i : ℕ) (h1 : 660 ≤ i) (h2 : i < 720) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_11.getD (i - 660) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 690
    (Packed53.rangeSplit 675
      (Packed53.rangeSplit 667
        (Packed53.rangeSplit 663
          (Packed53.rangeSplit 661
            (Packed53.rangeOne case10Row_660_ok)
            (Packed53.rangeSplit 662
              (Packed53.rangeOne case10Row_661_ok)
              (Packed53.rangeOne case10Row_662_ok)))
          (Packed53.rangeSplit 665
            (Packed53.rangeSplit 664
              (Packed53.rangeOne case10Row_663_ok)
              (Packed53.rangeOne case10Row_664_ok))
            (Packed53.rangeSplit 666
              (Packed53.rangeOne case10Row_665_ok)
              (Packed53.rangeOne case10Row_666_ok))))
        (Packed53.rangeSplit 671
          (Packed53.rangeSplit 669
            (Packed53.rangeSplit 668
              (Packed53.rangeOne case10Row_667_ok)
              (Packed53.rangeOne case10Row_668_ok))
            (Packed53.rangeSplit 670
              (Packed53.rangeOne case10Row_669_ok)
              (Packed53.rangeOne case10Row_670_ok)))
          (Packed53.rangeSplit 673
            (Packed53.rangeSplit 672
              (Packed53.rangeOne case10Row_671_ok)
              (Packed53.rangeOne case10Row_672_ok))
            (Packed53.rangeSplit 674
              (Packed53.rangeOne case10Row_673_ok)
              (Packed53.rangeOne case10Row_674_ok)))))
      (Packed53.rangeSplit 682
        (Packed53.rangeSplit 678
          (Packed53.rangeSplit 676
            (Packed53.rangeOne case10Row_675_ok)
            (Packed53.rangeSplit 677
              (Packed53.rangeOne case10Row_676_ok)
              (Packed53.rangeOne case10Row_677_ok)))
          (Packed53.rangeSplit 680
            (Packed53.rangeSplit 679
              (Packed53.rangeOne case10Row_678_ok)
              (Packed53.rangeOne case10Row_679_ok))
            (Packed53.rangeSplit 681
              (Packed53.rangeOne case10Row_680_ok)
              (Packed53.rangeOne case10Row_681_ok))))
        (Packed53.rangeSplit 686
          (Packed53.rangeSplit 684
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case10Row_682_ok)
              (Packed53.rangeOne case10Row_683_ok))
            (Packed53.rangeSplit 685
              (Packed53.rangeOne case10Row_684_ok)
              (Packed53.rangeOne case10Row_685_ok)))
          (Packed53.rangeSplit 688
            (Packed53.rangeSplit 687
              (Packed53.rangeOne case10Row_686_ok)
              (Packed53.rangeOne case10Row_687_ok))
            (Packed53.rangeSplit 689
              (Packed53.rangeOne case10Row_688_ok)
              (Packed53.rangeOne case10Row_689_ok))))))
    (Packed53.rangeSplit 705
      (Packed53.rangeSplit 697
        (Packed53.rangeSplit 693
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case10Row_690_ok)
            (Packed53.rangeSplit 692
              (Packed53.rangeOne case10Row_691_ok)
              (Packed53.rangeOne case10Row_692_ok)))
          (Packed53.rangeSplit 695
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case10Row_693_ok)
              (Packed53.rangeOne case10Row_694_ok))
            (Packed53.rangeSplit 696
              (Packed53.rangeOne case10Row_695_ok)
              (Packed53.rangeOne case10Row_696_ok))))
        (Packed53.rangeSplit 701
          (Packed53.rangeSplit 699
            (Packed53.rangeSplit 698
              (Packed53.rangeOne case10Row_697_ok)
              (Packed53.rangeOne case10Row_698_ok))
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case10Row_699_ok)
              (Packed53.rangeOne case10Row_700_ok)))
          (Packed53.rangeSplit 703
            (Packed53.rangeSplit 702
              (Packed53.rangeOne case10Row_701_ok)
              (Packed53.rangeOne case10Row_702_ok))
            (Packed53.rangeSplit 704
              (Packed53.rangeOne case10Row_703_ok)
              (Packed53.rangeOne case10Row_704_ok)))))
      (Packed53.rangeSplit 712
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case10Row_705_ok)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case10Row_706_ok)
              (Packed53.rangeOne case10Row_707_ok)))
          (Packed53.rangeSplit 710
            (Packed53.rangeSplit 709
              (Packed53.rangeOne case10Row_708_ok)
              (Packed53.rangeOne case10Row_709_ok))
            (Packed53.rangeSplit 711
              (Packed53.rangeOne case10Row_710_ok)
              (Packed53.rangeOne case10Row_711_ok))))
        (Packed53.rangeSplit 716
          (Packed53.rangeSplit 714
            (Packed53.rangeSplit 713
              (Packed53.rangeOne case10Row_712_ok)
              (Packed53.rangeOne case10Row_713_ok))
            (Packed53.rangeSplit 715
              (Packed53.rangeOne case10Row_714_ok)
              (Packed53.rangeOne case10Row_715_ok)))
          (Packed53.rangeSplit 718
            (Packed53.rangeSplit 717
              (Packed53.rangeOne case10Row_716_ok)
              (Packed53.rangeOne case10Row_717_ok))
            (Packed53.rangeSplit 719
              (Packed53.rangeOne case10Row_718_ok)
              (Packed53.rangeOne case10Row_719_ok)))))))

private theorem case10NBound_c12 (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 780) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 750
    (Packed53.rangeSplit 735
      (Packed53.rangeSplit 727
        (Packed53.rangeSplit 723
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case10NBound_720_ok)
            (Packed53.rangeSplit 722
              (Packed53.rangeOne case10NBound_721_ok)
              (Packed53.rangeOne case10NBound_722_ok)))
          (Packed53.rangeSplit 725
            (Packed53.rangeSplit 724
              (Packed53.rangeOne case10NBound_723_ok)
              (Packed53.rangeOne case10NBound_724_ok))
            (Packed53.rangeSplit 726
              (Packed53.rangeOne case10NBound_725_ok)
              (Packed53.rangeOne case10NBound_726_ok))))
        (Packed53.rangeSplit 731
          (Packed53.rangeSplit 729
            (Packed53.rangeSplit 728
              (Packed53.rangeOne case10NBound_727_ok)
              (Packed53.rangeOne case10NBound_728_ok))
            (Packed53.rangeSplit 730
              (Packed53.rangeOne case10NBound_729_ok)
              (Packed53.rangeOne case10NBound_730_ok)))
          (Packed53.rangeSplit 733
            (Packed53.rangeSplit 732
              (Packed53.rangeOne case10NBound_731_ok)
              (Packed53.rangeOne case10NBound_732_ok))
            (Packed53.rangeSplit 734
              (Packed53.rangeOne case10NBound_733_ok)
              (Packed53.rangeOne case10NBound_734_ok)))))
      (Packed53.rangeSplit 742
        (Packed53.rangeSplit 738
          (Packed53.rangeSplit 736
            (Packed53.rangeOne case10NBound_735_ok)
            (Packed53.rangeSplit 737
              (Packed53.rangeOne case10NBound_736_ok)
              (Packed53.rangeOne case10NBound_737_ok)))
          (Packed53.rangeSplit 740
            (Packed53.rangeSplit 739
              (Packed53.rangeOne case10NBound_738_ok)
              (Packed53.rangeOne case10NBound_739_ok))
            (Packed53.rangeSplit 741
              (Packed53.rangeOne case10NBound_740_ok)
              (Packed53.rangeOne case10NBound_741_ok))))
        (Packed53.rangeSplit 746
          (Packed53.rangeSplit 744
            (Packed53.rangeSplit 743
              (Packed53.rangeOne case10NBound_742_ok)
              (Packed53.rangeOne case10NBound_743_ok))
            (Packed53.rangeSplit 745
              (Packed53.rangeOne case10NBound_744_ok)
              (Packed53.rangeOne case10NBound_745_ok)))
          (Packed53.rangeSplit 748
            (Packed53.rangeSplit 747
              (Packed53.rangeOne case10NBound_746_ok)
              (Packed53.rangeOne case10NBound_747_ok))
            (Packed53.rangeSplit 749
              (Packed53.rangeOne case10NBound_748_ok)
              (Packed53.rangeOne case10NBound_749_ok))))))
    (Packed53.rangeSplit 765
      (Packed53.rangeSplit 757
        (Packed53.rangeSplit 753
          (Packed53.rangeSplit 751
            (Packed53.rangeOne case10NBound_750_ok)
            (Packed53.rangeSplit 752
              (Packed53.rangeOne case10NBound_751_ok)
              (Packed53.rangeOne case10NBound_752_ok)))
          (Packed53.rangeSplit 755
            (Packed53.rangeSplit 754
              (Packed53.rangeOne case10NBound_753_ok)
              (Packed53.rangeOne case10NBound_754_ok))
            (Packed53.rangeSplit 756
              (Packed53.rangeOne case10NBound_755_ok)
              (Packed53.rangeOne case10NBound_756_ok))))
        (Packed53.rangeSplit 761
          (Packed53.rangeSplit 759
            (Packed53.rangeSplit 758
              (Packed53.rangeOne case10NBound_757_ok)
              (Packed53.rangeOne case10NBound_758_ok))
            (Packed53.rangeSplit 760
              (Packed53.rangeOne case10NBound_759_ok)
              (Packed53.rangeOne case10NBound_760_ok)))
          (Packed53.rangeSplit 763
            (Packed53.rangeSplit 762
              (Packed53.rangeOne case10NBound_761_ok)
              (Packed53.rangeOne case10NBound_762_ok))
            (Packed53.rangeSplit 764
              (Packed53.rangeOne case10NBound_763_ok)
              (Packed53.rangeOne case10NBound_764_ok)))))
      (Packed53.rangeSplit 772
        (Packed53.rangeSplit 768
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case10NBound_765_ok)
            (Packed53.rangeSplit 767
              (Packed53.rangeOne case10NBound_766_ok)
              (Packed53.rangeOne case10NBound_767_ok)))
          (Packed53.rangeSplit 770
            (Packed53.rangeSplit 769
              (Packed53.rangeOne case10NBound_768_ok)
              (Packed53.rangeOne case10NBound_769_ok))
            (Packed53.rangeSplit 771
              (Packed53.rangeOne case10NBound_770_ok)
              (Packed53.rangeOne case10NBound_771_ok))))
        (Packed53.rangeSplit 776
          (Packed53.rangeSplit 774
            (Packed53.rangeSplit 773
              (Packed53.rangeOne case10NBound_772_ok)
              (Packed53.rangeOne case10NBound_773_ok))
            (Packed53.rangeSplit 775
              (Packed53.rangeOne case10NBound_774_ok)
              (Packed53.rangeOne case10NBound_775_ok)))
          (Packed53.rangeSplit 778
            (Packed53.rangeSplit 777
              (Packed53.rangeOne case10NBound_776_ok)
              (Packed53.rangeOne case10NBound_777_ok))
            (Packed53.rangeSplit 779
              (Packed53.rangeOne case10NBound_778_ok)
              (Packed53.rangeOne case10NBound_779_ok)))))))

private theorem case10MRow_bind_c12 (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 780) :
    case10MRows_12.getD (i - 720) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 750
    (Packed53.rangeSplit 735
      (Packed53.rangeSplit 727
        (Packed53.rangeSplit 723
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case10MRow_720_bind)
            (Packed53.rangeSplit 722
              (Packed53.rangeOne case10MRow_721_bind)
              (Packed53.rangeOne case10MRow_722_bind)))
          (Packed53.rangeSplit 725
            (Packed53.rangeSplit 724
              (Packed53.rangeOne case10MRow_723_bind)
              (Packed53.rangeOne case10MRow_724_bind))
            (Packed53.rangeSplit 726
              (Packed53.rangeOne case10MRow_725_bind)
              (Packed53.rangeOne case10MRow_726_bind))))
        (Packed53.rangeSplit 731
          (Packed53.rangeSplit 729
            (Packed53.rangeSplit 728
              (Packed53.rangeOne case10MRow_727_bind)
              (Packed53.rangeOne case10MRow_728_bind))
            (Packed53.rangeSplit 730
              (Packed53.rangeOne case10MRow_729_bind)
              (Packed53.rangeOne case10MRow_730_bind)))
          (Packed53.rangeSplit 733
            (Packed53.rangeSplit 732
              (Packed53.rangeOne case10MRow_731_bind)
              (Packed53.rangeOne case10MRow_732_bind))
            (Packed53.rangeSplit 734
              (Packed53.rangeOne case10MRow_733_bind)
              (Packed53.rangeOne case10MRow_734_bind)))))
      (Packed53.rangeSplit 742
        (Packed53.rangeSplit 738
          (Packed53.rangeSplit 736
            (Packed53.rangeOne case10MRow_735_bind)
            (Packed53.rangeSplit 737
              (Packed53.rangeOne case10MRow_736_bind)
              (Packed53.rangeOne case10MRow_737_bind)))
          (Packed53.rangeSplit 740
            (Packed53.rangeSplit 739
              (Packed53.rangeOne case10MRow_738_bind)
              (Packed53.rangeOne case10MRow_739_bind))
            (Packed53.rangeSplit 741
              (Packed53.rangeOne case10MRow_740_bind)
              (Packed53.rangeOne case10MRow_741_bind))))
        (Packed53.rangeSplit 746
          (Packed53.rangeSplit 744
            (Packed53.rangeSplit 743
              (Packed53.rangeOne case10MRow_742_bind)
              (Packed53.rangeOne case10MRow_743_bind))
            (Packed53.rangeSplit 745
              (Packed53.rangeOne case10MRow_744_bind)
              (Packed53.rangeOne case10MRow_745_bind)))
          (Packed53.rangeSplit 748
            (Packed53.rangeSplit 747
              (Packed53.rangeOne case10MRow_746_bind)
              (Packed53.rangeOne case10MRow_747_bind))
            (Packed53.rangeSplit 749
              (Packed53.rangeOne case10MRow_748_bind)
              (Packed53.rangeOne case10MRow_749_bind))))))
    (Packed53.rangeSplit 765
      (Packed53.rangeSplit 757
        (Packed53.rangeSplit 753
          (Packed53.rangeSplit 751
            (Packed53.rangeOne case10MRow_750_bind)
            (Packed53.rangeSplit 752
              (Packed53.rangeOne case10MRow_751_bind)
              (Packed53.rangeOne case10MRow_752_bind)))
          (Packed53.rangeSplit 755
            (Packed53.rangeSplit 754
              (Packed53.rangeOne case10MRow_753_bind)
              (Packed53.rangeOne case10MRow_754_bind))
            (Packed53.rangeSplit 756
              (Packed53.rangeOne case10MRow_755_bind)
              (Packed53.rangeOne case10MRow_756_bind))))
        (Packed53.rangeSplit 761
          (Packed53.rangeSplit 759
            (Packed53.rangeSplit 758
              (Packed53.rangeOne case10MRow_757_bind)
              (Packed53.rangeOne case10MRow_758_bind))
            (Packed53.rangeSplit 760
              (Packed53.rangeOne case10MRow_759_bind)
              (Packed53.rangeOne case10MRow_760_bind)))
          (Packed53.rangeSplit 763
            (Packed53.rangeSplit 762
              (Packed53.rangeOne case10MRow_761_bind)
              (Packed53.rangeOne case10MRow_762_bind))
            (Packed53.rangeSplit 764
              (Packed53.rangeOne case10MRow_763_bind)
              (Packed53.rangeOne case10MRow_764_bind)))))
      (Packed53.rangeSplit 772
        (Packed53.rangeSplit 768
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case10MRow_765_bind)
            (Packed53.rangeSplit 767
              (Packed53.rangeOne case10MRow_766_bind)
              (Packed53.rangeOne case10MRow_767_bind)))
          (Packed53.rangeSplit 770
            (Packed53.rangeSplit 769
              (Packed53.rangeOne case10MRow_768_bind)
              (Packed53.rangeOne case10MRow_769_bind))
            (Packed53.rangeSplit 771
              (Packed53.rangeOne case10MRow_770_bind)
              (Packed53.rangeOne case10MRow_771_bind))))
        (Packed53.rangeSplit 776
          (Packed53.rangeSplit 774
            (Packed53.rangeSplit 773
              (Packed53.rangeOne case10MRow_772_bind)
              (Packed53.rangeOne case10MRow_773_bind))
            (Packed53.rangeSplit 775
              (Packed53.rangeOne case10MRow_774_bind)
              (Packed53.rangeOne case10MRow_775_bind)))
          (Packed53.rangeSplit 778
            (Packed53.rangeSplit 777
              (Packed53.rangeOne case10MRow_776_bind)
              (Packed53.rangeOne case10MRow_777_bind))
            (Packed53.rangeSplit 779
              (Packed53.rangeOne case10MRow_778_bind)
              (Packed53.rangeOne case10MRow_779_bind)))))))

private theorem case10Row_ok_c12 (i : ℕ) (h1 : 720 ≤ i) (h2 : i < 780) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_12.getD (i - 720) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 750
    (Packed53.rangeSplit 735
      (Packed53.rangeSplit 727
        (Packed53.rangeSplit 723
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case10Row_720_ok)
            (Packed53.rangeSplit 722
              (Packed53.rangeOne case10Row_721_ok)
              (Packed53.rangeOne case10Row_722_ok)))
          (Packed53.rangeSplit 725
            (Packed53.rangeSplit 724
              (Packed53.rangeOne case10Row_723_ok)
              (Packed53.rangeOne case10Row_724_ok))
            (Packed53.rangeSplit 726
              (Packed53.rangeOne case10Row_725_ok)
              (Packed53.rangeOne case10Row_726_ok))))
        (Packed53.rangeSplit 731
          (Packed53.rangeSplit 729
            (Packed53.rangeSplit 728
              (Packed53.rangeOne case10Row_727_ok)
              (Packed53.rangeOne case10Row_728_ok))
            (Packed53.rangeSplit 730
              (Packed53.rangeOne case10Row_729_ok)
              (Packed53.rangeOne case10Row_730_ok)))
          (Packed53.rangeSplit 733
            (Packed53.rangeSplit 732
              (Packed53.rangeOne case10Row_731_ok)
              (Packed53.rangeOne case10Row_732_ok))
            (Packed53.rangeSplit 734
              (Packed53.rangeOne case10Row_733_ok)
              (Packed53.rangeOne case10Row_734_ok)))))
      (Packed53.rangeSplit 742
        (Packed53.rangeSplit 738
          (Packed53.rangeSplit 736
            (Packed53.rangeOne case10Row_735_ok)
            (Packed53.rangeSplit 737
              (Packed53.rangeOne case10Row_736_ok)
              (Packed53.rangeOne case10Row_737_ok)))
          (Packed53.rangeSplit 740
            (Packed53.rangeSplit 739
              (Packed53.rangeOne case10Row_738_ok)
              (Packed53.rangeOne case10Row_739_ok))
            (Packed53.rangeSplit 741
              (Packed53.rangeOne case10Row_740_ok)
              (Packed53.rangeOne case10Row_741_ok))))
        (Packed53.rangeSplit 746
          (Packed53.rangeSplit 744
            (Packed53.rangeSplit 743
              (Packed53.rangeOne case10Row_742_ok)
              (Packed53.rangeOne case10Row_743_ok))
            (Packed53.rangeSplit 745
              (Packed53.rangeOne case10Row_744_ok)
              (Packed53.rangeOne case10Row_745_ok)))
          (Packed53.rangeSplit 748
            (Packed53.rangeSplit 747
              (Packed53.rangeOne case10Row_746_ok)
              (Packed53.rangeOne case10Row_747_ok))
            (Packed53.rangeSplit 749
              (Packed53.rangeOne case10Row_748_ok)
              (Packed53.rangeOne case10Row_749_ok))))))
    (Packed53.rangeSplit 765
      (Packed53.rangeSplit 757
        (Packed53.rangeSplit 753
          (Packed53.rangeSplit 751
            (Packed53.rangeOne case10Row_750_ok)
            (Packed53.rangeSplit 752
              (Packed53.rangeOne case10Row_751_ok)
              (Packed53.rangeOne case10Row_752_ok)))
          (Packed53.rangeSplit 755
            (Packed53.rangeSplit 754
              (Packed53.rangeOne case10Row_753_ok)
              (Packed53.rangeOne case10Row_754_ok))
            (Packed53.rangeSplit 756
              (Packed53.rangeOne case10Row_755_ok)
              (Packed53.rangeOne case10Row_756_ok))))
        (Packed53.rangeSplit 761
          (Packed53.rangeSplit 759
            (Packed53.rangeSplit 758
              (Packed53.rangeOne case10Row_757_ok)
              (Packed53.rangeOne case10Row_758_ok))
            (Packed53.rangeSplit 760
              (Packed53.rangeOne case10Row_759_ok)
              (Packed53.rangeOne case10Row_760_ok)))
          (Packed53.rangeSplit 763
            (Packed53.rangeSplit 762
              (Packed53.rangeOne case10Row_761_ok)
              (Packed53.rangeOne case10Row_762_ok))
            (Packed53.rangeSplit 764
              (Packed53.rangeOne case10Row_763_ok)
              (Packed53.rangeOne case10Row_764_ok)))))
      (Packed53.rangeSplit 772
        (Packed53.rangeSplit 768
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case10Row_765_ok)
            (Packed53.rangeSplit 767
              (Packed53.rangeOne case10Row_766_ok)
              (Packed53.rangeOne case10Row_767_ok)))
          (Packed53.rangeSplit 770
            (Packed53.rangeSplit 769
              (Packed53.rangeOne case10Row_768_ok)
              (Packed53.rangeOne case10Row_769_ok))
            (Packed53.rangeSplit 771
              (Packed53.rangeOne case10Row_770_ok)
              (Packed53.rangeOne case10Row_771_ok))))
        (Packed53.rangeSplit 776
          (Packed53.rangeSplit 774
            (Packed53.rangeSplit 773
              (Packed53.rangeOne case10Row_772_ok)
              (Packed53.rangeOne case10Row_773_ok))
            (Packed53.rangeSplit 775
              (Packed53.rangeOne case10Row_774_ok)
              (Packed53.rangeOne case10Row_775_ok)))
          (Packed53.rangeSplit 778
            (Packed53.rangeSplit 777
              (Packed53.rangeOne case10Row_776_ok)
              (Packed53.rangeOne case10Row_777_ok))
            (Packed53.rangeSplit 779
              (Packed53.rangeOne case10Row_778_ok)
              (Packed53.rangeOne case10Row_779_ok)))))))

private theorem case10NBound_c13 (i : ℕ) (h1 : 780 ≤ i) (h2 : i < 840) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 810
    (Packed53.rangeSplit 795
      (Packed53.rangeSplit 787
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 781
            (Packed53.rangeOne case10NBound_780_ok)
            (Packed53.rangeSplit 782
              (Packed53.rangeOne case10NBound_781_ok)
              (Packed53.rangeOne case10NBound_782_ok)))
          (Packed53.rangeSplit 785
            (Packed53.rangeSplit 784
              (Packed53.rangeOne case10NBound_783_ok)
              (Packed53.rangeOne case10NBound_784_ok))
            (Packed53.rangeSplit 786
              (Packed53.rangeOne case10NBound_785_ok)
              (Packed53.rangeOne case10NBound_786_ok))))
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 789
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case10NBound_787_ok)
              (Packed53.rangeOne case10NBound_788_ok))
            (Packed53.rangeSplit 790
              (Packed53.rangeOne case10NBound_789_ok)
              (Packed53.rangeOne case10NBound_790_ok)))
          (Packed53.rangeSplit 793
            (Packed53.rangeSplit 792
              (Packed53.rangeOne case10NBound_791_ok)
              (Packed53.rangeOne case10NBound_792_ok))
            (Packed53.rangeSplit 794
              (Packed53.rangeOne case10NBound_793_ok)
              (Packed53.rangeOne case10NBound_794_ok)))))
      (Packed53.rangeSplit 802
        (Packed53.rangeSplit 798
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case10NBound_795_ok)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case10NBound_796_ok)
              (Packed53.rangeOne case10NBound_797_ok)))
          (Packed53.rangeSplit 800
            (Packed53.rangeSplit 799
              (Packed53.rangeOne case10NBound_798_ok)
              (Packed53.rangeOne case10NBound_799_ok))
            (Packed53.rangeSplit 801
              (Packed53.rangeOne case10NBound_800_ok)
              (Packed53.rangeOne case10NBound_801_ok))))
        (Packed53.rangeSplit 806
          (Packed53.rangeSplit 804
            (Packed53.rangeSplit 803
              (Packed53.rangeOne case10NBound_802_ok)
              (Packed53.rangeOne case10NBound_803_ok))
            (Packed53.rangeSplit 805
              (Packed53.rangeOne case10NBound_804_ok)
              (Packed53.rangeOne case10NBound_805_ok)))
          (Packed53.rangeSplit 808
            (Packed53.rangeSplit 807
              (Packed53.rangeOne case10NBound_806_ok)
              (Packed53.rangeOne case10NBound_807_ok))
            (Packed53.rangeSplit 809
              (Packed53.rangeOne case10NBound_808_ok)
              (Packed53.rangeOne case10NBound_809_ok))))))
    (Packed53.rangeSplit 825
      (Packed53.rangeSplit 817
        (Packed53.rangeSplit 813
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case10NBound_810_ok)
            (Packed53.rangeSplit 812
              (Packed53.rangeOne case10NBound_811_ok)
              (Packed53.rangeOne case10NBound_812_ok)))
          (Packed53.rangeSplit 815
            (Packed53.rangeSplit 814
              (Packed53.rangeOne case10NBound_813_ok)
              (Packed53.rangeOne case10NBound_814_ok))
            (Packed53.rangeSplit 816
              (Packed53.rangeOne case10NBound_815_ok)
              (Packed53.rangeOne case10NBound_816_ok))))
        (Packed53.rangeSplit 821
          (Packed53.rangeSplit 819
            (Packed53.rangeSplit 818
              (Packed53.rangeOne case10NBound_817_ok)
              (Packed53.rangeOne case10NBound_818_ok))
            (Packed53.rangeSplit 820
              (Packed53.rangeOne case10NBound_819_ok)
              (Packed53.rangeOne case10NBound_820_ok)))
          (Packed53.rangeSplit 823
            (Packed53.rangeSplit 822
              (Packed53.rangeOne case10NBound_821_ok)
              (Packed53.rangeOne case10NBound_822_ok))
            (Packed53.rangeSplit 824
              (Packed53.rangeOne case10NBound_823_ok)
              (Packed53.rangeOne case10NBound_824_ok)))))
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 828
          (Packed53.rangeSplit 826
            (Packed53.rangeOne case10NBound_825_ok)
            (Packed53.rangeSplit 827
              (Packed53.rangeOne case10NBound_826_ok)
              (Packed53.rangeOne case10NBound_827_ok)))
          (Packed53.rangeSplit 830
            (Packed53.rangeSplit 829
              (Packed53.rangeOne case10NBound_828_ok)
              (Packed53.rangeOne case10NBound_829_ok))
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case10NBound_830_ok)
              (Packed53.rangeOne case10NBound_831_ok))))
        (Packed53.rangeSplit 836
          (Packed53.rangeSplit 834
            (Packed53.rangeSplit 833
              (Packed53.rangeOne case10NBound_832_ok)
              (Packed53.rangeOne case10NBound_833_ok))
            (Packed53.rangeSplit 835
              (Packed53.rangeOne case10NBound_834_ok)
              (Packed53.rangeOne case10NBound_835_ok)))
          (Packed53.rangeSplit 838
            (Packed53.rangeSplit 837
              (Packed53.rangeOne case10NBound_836_ok)
              (Packed53.rangeOne case10NBound_837_ok))
            (Packed53.rangeSplit 839
              (Packed53.rangeOne case10NBound_838_ok)
              (Packed53.rangeOne case10NBound_839_ok)))))))

private theorem case10MRow_bind_c13 (i : ℕ) (h1 : 780 ≤ i) (h2 : i < 840) :
    case10MRows_13.getD (i - 780) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 810
    (Packed53.rangeSplit 795
      (Packed53.rangeSplit 787
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 781
            (Packed53.rangeOne case10MRow_780_bind)
            (Packed53.rangeSplit 782
              (Packed53.rangeOne case10MRow_781_bind)
              (Packed53.rangeOne case10MRow_782_bind)))
          (Packed53.rangeSplit 785
            (Packed53.rangeSplit 784
              (Packed53.rangeOne case10MRow_783_bind)
              (Packed53.rangeOne case10MRow_784_bind))
            (Packed53.rangeSplit 786
              (Packed53.rangeOne case10MRow_785_bind)
              (Packed53.rangeOne case10MRow_786_bind))))
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 789
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case10MRow_787_bind)
              (Packed53.rangeOne case10MRow_788_bind))
            (Packed53.rangeSplit 790
              (Packed53.rangeOne case10MRow_789_bind)
              (Packed53.rangeOne case10MRow_790_bind)))
          (Packed53.rangeSplit 793
            (Packed53.rangeSplit 792
              (Packed53.rangeOne case10MRow_791_bind)
              (Packed53.rangeOne case10MRow_792_bind))
            (Packed53.rangeSplit 794
              (Packed53.rangeOne case10MRow_793_bind)
              (Packed53.rangeOne case10MRow_794_bind)))))
      (Packed53.rangeSplit 802
        (Packed53.rangeSplit 798
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case10MRow_795_bind)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case10MRow_796_bind)
              (Packed53.rangeOne case10MRow_797_bind)))
          (Packed53.rangeSplit 800
            (Packed53.rangeSplit 799
              (Packed53.rangeOne case10MRow_798_bind)
              (Packed53.rangeOne case10MRow_799_bind))
            (Packed53.rangeSplit 801
              (Packed53.rangeOne case10MRow_800_bind)
              (Packed53.rangeOne case10MRow_801_bind))))
        (Packed53.rangeSplit 806
          (Packed53.rangeSplit 804
            (Packed53.rangeSplit 803
              (Packed53.rangeOne case10MRow_802_bind)
              (Packed53.rangeOne case10MRow_803_bind))
            (Packed53.rangeSplit 805
              (Packed53.rangeOne case10MRow_804_bind)
              (Packed53.rangeOne case10MRow_805_bind)))
          (Packed53.rangeSplit 808
            (Packed53.rangeSplit 807
              (Packed53.rangeOne case10MRow_806_bind)
              (Packed53.rangeOne case10MRow_807_bind))
            (Packed53.rangeSplit 809
              (Packed53.rangeOne case10MRow_808_bind)
              (Packed53.rangeOne case10MRow_809_bind))))))
    (Packed53.rangeSplit 825
      (Packed53.rangeSplit 817
        (Packed53.rangeSplit 813
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case10MRow_810_bind)
            (Packed53.rangeSplit 812
              (Packed53.rangeOne case10MRow_811_bind)
              (Packed53.rangeOne case10MRow_812_bind)))
          (Packed53.rangeSplit 815
            (Packed53.rangeSplit 814
              (Packed53.rangeOne case10MRow_813_bind)
              (Packed53.rangeOne case10MRow_814_bind))
            (Packed53.rangeSplit 816
              (Packed53.rangeOne case10MRow_815_bind)
              (Packed53.rangeOne case10MRow_816_bind))))
        (Packed53.rangeSplit 821
          (Packed53.rangeSplit 819
            (Packed53.rangeSplit 818
              (Packed53.rangeOne case10MRow_817_bind)
              (Packed53.rangeOne case10MRow_818_bind))
            (Packed53.rangeSplit 820
              (Packed53.rangeOne case10MRow_819_bind)
              (Packed53.rangeOne case10MRow_820_bind)))
          (Packed53.rangeSplit 823
            (Packed53.rangeSplit 822
              (Packed53.rangeOne case10MRow_821_bind)
              (Packed53.rangeOne case10MRow_822_bind))
            (Packed53.rangeSplit 824
              (Packed53.rangeOne case10MRow_823_bind)
              (Packed53.rangeOne case10MRow_824_bind)))))
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 828
          (Packed53.rangeSplit 826
            (Packed53.rangeOne case10MRow_825_bind)
            (Packed53.rangeSplit 827
              (Packed53.rangeOne case10MRow_826_bind)
              (Packed53.rangeOne case10MRow_827_bind)))
          (Packed53.rangeSplit 830
            (Packed53.rangeSplit 829
              (Packed53.rangeOne case10MRow_828_bind)
              (Packed53.rangeOne case10MRow_829_bind))
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case10MRow_830_bind)
              (Packed53.rangeOne case10MRow_831_bind))))
        (Packed53.rangeSplit 836
          (Packed53.rangeSplit 834
            (Packed53.rangeSplit 833
              (Packed53.rangeOne case10MRow_832_bind)
              (Packed53.rangeOne case10MRow_833_bind))
            (Packed53.rangeSplit 835
              (Packed53.rangeOne case10MRow_834_bind)
              (Packed53.rangeOne case10MRow_835_bind)))
          (Packed53.rangeSplit 838
            (Packed53.rangeSplit 837
              (Packed53.rangeOne case10MRow_836_bind)
              (Packed53.rangeOne case10MRow_837_bind))
            (Packed53.rangeSplit 839
              (Packed53.rangeOne case10MRow_838_bind)
              (Packed53.rangeOne case10MRow_839_bind)))))))

private theorem case10Row_ok_c13 (i : ℕ) (h1 : 780 ≤ i) (h2 : i < 840) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_13.getD (i - 780) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 810
    (Packed53.rangeSplit 795
      (Packed53.rangeSplit 787
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 781
            (Packed53.rangeOne case10Row_780_ok)
            (Packed53.rangeSplit 782
              (Packed53.rangeOne case10Row_781_ok)
              (Packed53.rangeOne case10Row_782_ok)))
          (Packed53.rangeSplit 785
            (Packed53.rangeSplit 784
              (Packed53.rangeOne case10Row_783_ok)
              (Packed53.rangeOne case10Row_784_ok))
            (Packed53.rangeSplit 786
              (Packed53.rangeOne case10Row_785_ok)
              (Packed53.rangeOne case10Row_786_ok))))
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 789
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case10Row_787_ok)
              (Packed53.rangeOne case10Row_788_ok))
            (Packed53.rangeSplit 790
              (Packed53.rangeOne case10Row_789_ok)
              (Packed53.rangeOne case10Row_790_ok)))
          (Packed53.rangeSplit 793
            (Packed53.rangeSplit 792
              (Packed53.rangeOne case10Row_791_ok)
              (Packed53.rangeOne case10Row_792_ok))
            (Packed53.rangeSplit 794
              (Packed53.rangeOne case10Row_793_ok)
              (Packed53.rangeOne case10Row_794_ok)))))
      (Packed53.rangeSplit 802
        (Packed53.rangeSplit 798
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case10Row_795_ok)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case10Row_796_ok)
              (Packed53.rangeOne case10Row_797_ok)))
          (Packed53.rangeSplit 800
            (Packed53.rangeSplit 799
              (Packed53.rangeOne case10Row_798_ok)
              (Packed53.rangeOne case10Row_799_ok))
            (Packed53.rangeSplit 801
              (Packed53.rangeOne case10Row_800_ok)
              (Packed53.rangeOne case10Row_801_ok))))
        (Packed53.rangeSplit 806
          (Packed53.rangeSplit 804
            (Packed53.rangeSplit 803
              (Packed53.rangeOne case10Row_802_ok)
              (Packed53.rangeOne case10Row_803_ok))
            (Packed53.rangeSplit 805
              (Packed53.rangeOne case10Row_804_ok)
              (Packed53.rangeOne case10Row_805_ok)))
          (Packed53.rangeSplit 808
            (Packed53.rangeSplit 807
              (Packed53.rangeOne case10Row_806_ok)
              (Packed53.rangeOne case10Row_807_ok))
            (Packed53.rangeSplit 809
              (Packed53.rangeOne case10Row_808_ok)
              (Packed53.rangeOne case10Row_809_ok))))))
    (Packed53.rangeSplit 825
      (Packed53.rangeSplit 817
        (Packed53.rangeSplit 813
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case10Row_810_ok)
            (Packed53.rangeSplit 812
              (Packed53.rangeOne case10Row_811_ok)
              (Packed53.rangeOne case10Row_812_ok)))
          (Packed53.rangeSplit 815
            (Packed53.rangeSplit 814
              (Packed53.rangeOne case10Row_813_ok)
              (Packed53.rangeOne case10Row_814_ok))
            (Packed53.rangeSplit 816
              (Packed53.rangeOne case10Row_815_ok)
              (Packed53.rangeOne case10Row_816_ok))))
        (Packed53.rangeSplit 821
          (Packed53.rangeSplit 819
            (Packed53.rangeSplit 818
              (Packed53.rangeOne case10Row_817_ok)
              (Packed53.rangeOne case10Row_818_ok))
            (Packed53.rangeSplit 820
              (Packed53.rangeOne case10Row_819_ok)
              (Packed53.rangeOne case10Row_820_ok)))
          (Packed53.rangeSplit 823
            (Packed53.rangeSplit 822
              (Packed53.rangeOne case10Row_821_ok)
              (Packed53.rangeOne case10Row_822_ok))
            (Packed53.rangeSplit 824
              (Packed53.rangeOne case10Row_823_ok)
              (Packed53.rangeOne case10Row_824_ok)))))
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 828
          (Packed53.rangeSplit 826
            (Packed53.rangeOne case10Row_825_ok)
            (Packed53.rangeSplit 827
              (Packed53.rangeOne case10Row_826_ok)
              (Packed53.rangeOne case10Row_827_ok)))
          (Packed53.rangeSplit 830
            (Packed53.rangeSplit 829
              (Packed53.rangeOne case10Row_828_ok)
              (Packed53.rangeOne case10Row_829_ok))
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case10Row_830_ok)
              (Packed53.rangeOne case10Row_831_ok))))
        (Packed53.rangeSplit 836
          (Packed53.rangeSplit 834
            (Packed53.rangeSplit 833
              (Packed53.rangeOne case10Row_832_ok)
              (Packed53.rangeOne case10Row_833_ok))
            (Packed53.rangeSplit 835
              (Packed53.rangeOne case10Row_834_ok)
              (Packed53.rangeOne case10Row_835_ok)))
          (Packed53.rangeSplit 838
            (Packed53.rangeSplit 837
              (Packed53.rangeOne case10Row_836_ok)
              (Packed53.rangeOne case10Row_837_ok))
            (Packed53.rangeSplit 839
              (Packed53.rangeOne case10Row_838_ok)
              (Packed53.rangeOne case10Row_839_ok)))))))

private theorem case10NBound_c14 (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 900) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 870
    (Packed53.rangeSplit 855
      (Packed53.rangeSplit 847
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 841
            (Packed53.rangeOne case10NBound_840_ok)
            (Packed53.rangeSplit 842
              (Packed53.rangeOne case10NBound_841_ok)
              (Packed53.rangeOne case10NBound_842_ok)))
          (Packed53.rangeSplit 845
            (Packed53.rangeSplit 844
              (Packed53.rangeOne case10NBound_843_ok)
              (Packed53.rangeOne case10NBound_844_ok))
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case10NBound_845_ok)
              (Packed53.rangeOne case10NBound_846_ok))))
        (Packed53.rangeSplit 851
          (Packed53.rangeSplit 849
            (Packed53.rangeSplit 848
              (Packed53.rangeOne case10NBound_847_ok)
              (Packed53.rangeOne case10NBound_848_ok))
            (Packed53.rangeSplit 850
              (Packed53.rangeOne case10NBound_849_ok)
              (Packed53.rangeOne case10NBound_850_ok)))
          (Packed53.rangeSplit 853
            (Packed53.rangeSplit 852
              (Packed53.rangeOne case10NBound_851_ok)
              (Packed53.rangeOne case10NBound_852_ok))
            (Packed53.rangeSplit 854
              (Packed53.rangeOne case10NBound_853_ok)
              (Packed53.rangeOne case10NBound_854_ok)))))
      (Packed53.rangeSplit 862
        (Packed53.rangeSplit 858
          (Packed53.rangeSplit 856
            (Packed53.rangeOne case10NBound_855_ok)
            (Packed53.rangeSplit 857
              (Packed53.rangeOne case10NBound_856_ok)
              (Packed53.rangeOne case10NBound_857_ok)))
          (Packed53.rangeSplit 860
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case10NBound_858_ok)
              (Packed53.rangeOne case10NBound_859_ok))
            (Packed53.rangeSplit 861
              (Packed53.rangeOne case10NBound_860_ok)
              (Packed53.rangeOne case10NBound_861_ok))))
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 864
            (Packed53.rangeSplit 863
              (Packed53.rangeOne case10NBound_862_ok)
              (Packed53.rangeOne case10NBound_863_ok))
            (Packed53.rangeSplit 865
              (Packed53.rangeOne case10NBound_864_ok)
              (Packed53.rangeOne case10NBound_865_ok)))
          (Packed53.rangeSplit 868
            (Packed53.rangeSplit 867
              (Packed53.rangeOne case10NBound_866_ok)
              (Packed53.rangeOne case10NBound_867_ok))
            (Packed53.rangeSplit 869
              (Packed53.rangeOne case10NBound_868_ok)
              (Packed53.rangeOne case10NBound_869_ok))))))
    (Packed53.rangeSplit 885
      (Packed53.rangeSplit 877
        (Packed53.rangeSplit 873
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case10NBound_870_ok)
            (Packed53.rangeSplit 872
              (Packed53.rangeOne case10NBound_871_ok)
              (Packed53.rangeOne case10NBound_872_ok)))
          (Packed53.rangeSplit 875
            (Packed53.rangeSplit 874
              (Packed53.rangeOne case10NBound_873_ok)
              (Packed53.rangeOne case10NBound_874_ok))
            (Packed53.rangeSplit 876
              (Packed53.rangeOne case10NBound_875_ok)
              (Packed53.rangeOne case10NBound_876_ok))))
        (Packed53.rangeSplit 881
          (Packed53.rangeSplit 879
            (Packed53.rangeSplit 878
              (Packed53.rangeOne case10NBound_877_ok)
              (Packed53.rangeOne case10NBound_878_ok))
            (Packed53.rangeSplit 880
              (Packed53.rangeOne case10NBound_879_ok)
              (Packed53.rangeOne case10NBound_880_ok)))
          (Packed53.rangeSplit 883
            (Packed53.rangeSplit 882
              (Packed53.rangeOne case10NBound_881_ok)
              (Packed53.rangeOne case10NBound_882_ok))
            (Packed53.rangeSplit 884
              (Packed53.rangeOne case10NBound_883_ok)
              (Packed53.rangeOne case10NBound_884_ok)))))
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 888
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case10NBound_885_ok)
            (Packed53.rangeSplit 887
              (Packed53.rangeOne case10NBound_886_ok)
              (Packed53.rangeOne case10NBound_887_ok)))
          (Packed53.rangeSplit 890
            (Packed53.rangeSplit 889
              (Packed53.rangeOne case10NBound_888_ok)
              (Packed53.rangeOne case10NBound_889_ok))
            (Packed53.rangeSplit 891
              (Packed53.rangeOne case10NBound_890_ok)
              (Packed53.rangeOne case10NBound_891_ok))))
        (Packed53.rangeSplit 896
          (Packed53.rangeSplit 894
            (Packed53.rangeSplit 893
              (Packed53.rangeOne case10NBound_892_ok)
              (Packed53.rangeOne case10NBound_893_ok))
            (Packed53.rangeSplit 895
              (Packed53.rangeOne case10NBound_894_ok)
              (Packed53.rangeOne case10NBound_895_ok)))
          (Packed53.rangeSplit 898
            (Packed53.rangeSplit 897
              (Packed53.rangeOne case10NBound_896_ok)
              (Packed53.rangeOne case10NBound_897_ok))
            (Packed53.rangeSplit 899
              (Packed53.rangeOne case10NBound_898_ok)
              (Packed53.rangeOne case10NBound_899_ok)))))))

private theorem case10MRow_bind_c14 (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 900) :
    case10MRows_14.getD (i - 840) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 870
    (Packed53.rangeSplit 855
      (Packed53.rangeSplit 847
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 841
            (Packed53.rangeOne case10MRow_840_bind)
            (Packed53.rangeSplit 842
              (Packed53.rangeOne case10MRow_841_bind)
              (Packed53.rangeOne case10MRow_842_bind)))
          (Packed53.rangeSplit 845
            (Packed53.rangeSplit 844
              (Packed53.rangeOne case10MRow_843_bind)
              (Packed53.rangeOne case10MRow_844_bind))
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case10MRow_845_bind)
              (Packed53.rangeOne case10MRow_846_bind))))
        (Packed53.rangeSplit 851
          (Packed53.rangeSplit 849
            (Packed53.rangeSplit 848
              (Packed53.rangeOne case10MRow_847_bind)
              (Packed53.rangeOne case10MRow_848_bind))
            (Packed53.rangeSplit 850
              (Packed53.rangeOne case10MRow_849_bind)
              (Packed53.rangeOne case10MRow_850_bind)))
          (Packed53.rangeSplit 853
            (Packed53.rangeSplit 852
              (Packed53.rangeOne case10MRow_851_bind)
              (Packed53.rangeOne case10MRow_852_bind))
            (Packed53.rangeSplit 854
              (Packed53.rangeOne case10MRow_853_bind)
              (Packed53.rangeOne case10MRow_854_bind)))))
      (Packed53.rangeSplit 862
        (Packed53.rangeSplit 858
          (Packed53.rangeSplit 856
            (Packed53.rangeOne case10MRow_855_bind)
            (Packed53.rangeSplit 857
              (Packed53.rangeOne case10MRow_856_bind)
              (Packed53.rangeOne case10MRow_857_bind)))
          (Packed53.rangeSplit 860
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case10MRow_858_bind)
              (Packed53.rangeOne case10MRow_859_bind))
            (Packed53.rangeSplit 861
              (Packed53.rangeOne case10MRow_860_bind)
              (Packed53.rangeOne case10MRow_861_bind))))
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 864
            (Packed53.rangeSplit 863
              (Packed53.rangeOne case10MRow_862_bind)
              (Packed53.rangeOne case10MRow_863_bind))
            (Packed53.rangeSplit 865
              (Packed53.rangeOne case10MRow_864_bind)
              (Packed53.rangeOne case10MRow_865_bind)))
          (Packed53.rangeSplit 868
            (Packed53.rangeSplit 867
              (Packed53.rangeOne case10MRow_866_bind)
              (Packed53.rangeOne case10MRow_867_bind))
            (Packed53.rangeSplit 869
              (Packed53.rangeOne case10MRow_868_bind)
              (Packed53.rangeOne case10MRow_869_bind))))))
    (Packed53.rangeSplit 885
      (Packed53.rangeSplit 877
        (Packed53.rangeSplit 873
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case10MRow_870_bind)
            (Packed53.rangeSplit 872
              (Packed53.rangeOne case10MRow_871_bind)
              (Packed53.rangeOne case10MRow_872_bind)))
          (Packed53.rangeSplit 875
            (Packed53.rangeSplit 874
              (Packed53.rangeOne case10MRow_873_bind)
              (Packed53.rangeOne case10MRow_874_bind))
            (Packed53.rangeSplit 876
              (Packed53.rangeOne case10MRow_875_bind)
              (Packed53.rangeOne case10MRow_876_bind))))
        (Packed53.rangeSplit 881
          (Packed53.rangeSplit 879
            (Packed53.rangeSplit 878
              (Packed53.rangeOne case10MRow_877_bind)
              (Packed53.rangeOne case10MRow_878_bind))
            (Packed53.rangeSplit 880
              (Packed53.rangeOne case10MRow_879_bind)
              (Packed53.rangeOne case10MRow_880_bind)))
          (Packed53.rangeSplit 883
            (Packed53.rangeSplit 882
              (Packed53.rangeOne case10MRow_881_bind)
              (Packed53.rangeOne case10MRow_882_bind))
            (Packed53.rangeSplit 884
              (Packed53.rangeOne case10MRow_883_bind)
              (Packed53.rangeOne case10MRow_884_bind)))))
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 888
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case10MRow_885_bind)
            (Packed53.rangeSplit 887
              (Packed53.rangeOne case10MRow_886_bind)
              (Packed53.rangeOne case10MRow_887_bind)))
          (Packed53.rangeSplit 890
            (Packed53.rangeSplit 889
              (Packed53.rangeOne case10MRow_888_bind)
              (Packed53.rangeOne case10MRow_889_bind))
            (Packed53.rangeSplit 891
              (Packed53.rangeOne case10MRow_890_bind)
              (Packed53.rangeOne case10MRow_891_bind))))
        (Packed53.rangeSplit 896
          (Packed53.rangeSplit 894
            (Packed53.rangeSplit 893
              (Packed53.rangeOne case10MRow_892_bind)
              (Packed53.rangeOne case10MRow_893_bind))
            (Packed53.rangeSplit 895
              (Packed53.rangeOne case10MRow_894_bind)
              (Packed53.rangeOne case10MRow_895_bind)))
          (Packed53.rangeSplit 898
            (Packed53.rangeSplit 897
              (Packed53.rangeOne case10MRow_896_bind)
              (Packed53.rangeOne case10MRow_897_bind))
            (Packed53.rangeSplit 899
              (Packed53.rangeOne case10MRow_898_bind)
              (Packed53.rangeOne case10MRow_899_bind)))))))

private theorem case10Row_ok_c14 (i : ℕ) (h1 : 840 ≤ i) (h2 : i < 900) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_14.getD (i - 840) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 870
    (Packed53.rangeSplit 855
      (Packed53.rangeSplit 847
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 841
            (Packed53.rangeOne case10Row_840_ok)
            (Packed53.rangeSplit 842
              (Packed53.rangeOne case10Row_841_ok)
              (Packed53.rangeOne case10Row_842_ok)))
          (Packed53.rangeSplit 845
            (Packed53.rangeSplit 844
              (Packed53.rangeOne case10Row_843_ok)
              (Packed53.rangeOne case10Row_844_ok))
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case10Row_845_ok)
              (Packed53.rangeOne case10Row_846_ok))))
        (Packed53.rangeSplit 851
          (Packed53.rangeSplit 849
            (Packed53.rangeSplit 848
              (Packed53.rangeOne case10Row_847_ok)
              (Packed53.rangeOne case10Row_848_ok))
            (Packed53.rangeSplit 850
              (Packed53.rangeOne case10Row_849_ok)
              (Packed53.rangeOne case10Row_850_ok)))
          (Packed53.rangeSplit 853
            (Packed53.rangeSplit 852
              (Packed53.rangeOne case10Row_851_ok)
              (Packed53.rangeOne case10Row_852_ok))
            (Packed53.rangeSplit 854
              (Packed53.rangeOne case10Row_853_ok)
              (Packed53.rangeOne case10Row_854_ok)))))
      (Packed53.rangeSplit 862
        (Packed53.rangeSplit 858
          (Packed53.rangeSplit 856
            (Packed53.rangeOne case10Row_855_ok)
            (Packed53.rangeSplit 857
              (Packed53.rangeOne case10Row_856_ok)
              (Packed53.rangeOne case10Row_857_ok)))
          (Packed53.rangeSplit 860
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case10Row_858_ok)
              (Packed53.rangeOne case10Row_859_ok))
            (Packed53.rangeSplit 861
              (Packed53.rangeOne case10Row_860_ok)
              (Packed53.rangeOne case10Row_861_ok))))
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 864
            (Packed53.rangeSplit 863
              (Packed53.rangeOne case10Row_862_ok)
              (Packed53.rangeOne case10Row_863_ok))
            (Packed53.rangeSplit 865
              (Packed53.rangeOne case10Row_864_ok)
              (Packed53.rangeOne case10Row_865_ok)))
          (Packed53.rangeSplit 868
            (Packed53.rangeSplit 867
              (Packed53.rangeOne case10Row_866_ok)
              (Packed53.rangeOne case10Row_867_ok))
            (Packed53.rangeSplit 869
              (Packed53.rangeOne case10Row_868_ok)
              (Packed53.rangeOne case10Row_869_ok))))))
    (Packed53.rangeSplit 885
      (Packed53.rangeSplit 877
        (Packed53.rangeSplit 873
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case10Row_870_ok)
            (Packed53.rangeSplit 872
              (Packed53.rangeOne case10Row_871_ok)
              (Packed53.rangeOne case10Row_872_ok)))
          (Packed53.rangeSplit 875
            (Packed53.rangeSplit 874
              (Packed53.rangeOne case10Row_873_ok)
              (Packed53.rangeOne case10Row_874_ok))
            (Packed53.rangeSplit 876
              (Packed53.rangeOne case10Row_875_ok)
              (Packed53.rangeOne case10Row_876_ok))))
        (Packed53.rangeSplit 881
          (Packed53.rangeSplit 879
            (Packed53.rangeSplit 878
              (Packed53.rangeOne case10Row_877_ok)
              (Packed53.rangeOne case10Row_878_ok))
            (Packed53.rangeSplit 880
              (Packed53.rangeOne case10Row_879_ok)
              (Packed53.rangeOne case10Row_880_ok)))
          (Packed53.rangeSplit 883
            (Packed53.rangeSplit 882
              (Packed53.rangeOne case10Row_881_ok)
              (Packed53.rangeOne case10Row_882_ok))
            (Packed53.rangeSplit 884
              (Packed53.rangeOne case10Row_883_ok)
              (Packed53.rangeOne case10Row_884_ok)))))
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 888
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case10Row_885_ok)
            (Packed53.rangeSplit 887
              (Packed53.rangeOne case10Row_886_ok)
              (Packed53.rangeOne case10Row_887_ok)))
          (Packed53.rangeSplit 890
            (Packed53.rangeSplit 889
              (Packed53.rangeOne case10Row_888_ok)
              (Packed53.rangeOne case10Row_889_ok))
            (Packed53.rangeSplit 891
              (Packed53.rangeOne case10Row_890_ok)
              (Packed53.rangeOne case10Row_891_ok))))
        (Packed53.rangeSplit 896
          (Packed53.rangeSplit 894
            (Packed53.rangeSplit 893
              (Packed53.rangeOne case10Row_892_ok)
              (Packed53.rangeOne case10Row_893_ok))
            (Packed53.rangeSplit 895
              (Packed53.rangeOne case10Row_894_ok)
              (Packed53.rangeOne case10Row_895_ok)))
          (Packed53.rangeSplit 898
            (Packed53.rangeSplit 897
              (Packed53.rangeOne case10Row_896_ok)
              (Packed53.rangeOne case10Row_897_ok))
            (Packed53.rangeSplit 899
              (Packed53.rangeOne case10Row_898_ok)
              (Packed53.rangeOne case10Row_899_ok)))))))

private theorem case10NBound_c15 (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 960) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 930
    (Packed53.rangeSplit 915
      (Packed53.rangeSplit 907
        (Packed53.rangeSplit 903
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case10NBound_900_ok)
            (Packed53.rangeSplit 902
              (Packed53.rangeOne case10NBound_901_ok)
              (Packed53.rangeOne case10NBound_902_ok)))
          (Packed53.rangeSplit 905
            (Packed53.rangeSplit 904
              (Packed53.rangeOne case10NBound_903_ok)
              (Packed53.rangeOne case10NBound_904_ok))
            (Packed53.rangeSplit 906
              (Packed53.rangeOne case10NBound_905_ok)
              (Packed53.rangeOne case10NBound_906_ok))))
        (Packed53.rangeSplit 911
          (Packed53.rangeSplit 909
            (Packed53.rangeSplit 908
              (Packed53.rangeOne case10NBound_907_ok)
              (Packed53.rangeOne case10NBound_908_ok))
            (Packed53.rangeSplit 910
              (Packed53.rangeOne case10NBound_909_ok)
              (Packed53.rangeOne case10NBound_910_ok)))
          (Packed53.rangeSplit 913
            (Packed53.rangeSplit 912
              (Packed53.rangeOne case10NBound_911_ok)
              (Packed53.rangeOne case10NBound_912_ok))
            (Packed53.rangeSplit 914
              (Packed53.rangeOne case10NBound_913_ok)
              (Packed53.rangeOne case10NBound_914_ok)))))
      (Packed53.rangeSplit 922
        (Packed53.rangeSplit 918
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case10NBound_915_ok)
            (Packed53.rangeSplit 917
              (Packed53.rangeOne case10NBound_916_ok)
              (Packed53.rangeOne case10NBound_917_ok)))
          (Packed53.rangeSplit 920
            (Packed53.rangeSplit 919
              (Packed53.rangeOne case10NBound_918_ok)
              (Packed53.rangeOne case10NBound_919_ok))
            (Packed53.rangeSplit 921
              (Packed53.rangeOne case10NBound_920_ok)
              (Packed53.rangeOne case10NBound_921_ok))))
        (Packed53.rangeSplit 926
          (Packed53.rangeSplit 924
            (Packed53.rangeSplit 923
              (Packed53.rangeOne case10NBound_922_ok)
              (Packed53.rangeOne case10NBound_923_ok))
            (Packed53.rangeSplit 925
              (Packed53.rangeOne case10NBound_924_ok)
              (Packed53.rangeOne case10NBound_925_ok)))
          (Packed53.rangeSplit 928
            (Packed53.rangeSplit 927
              (Packed53.rangeOne case10NBound_926_ok)
              (Packed53.rangeOne case10NBound_927_ok))
            (Packed53.rangeSplit 929
              (Packed53.rangeOne case10NBound_928_ok)
              (Packed53.rangeOne case10NBound_929_ok))))))
    (Packed53.rangeSplit 945
      (Packed53.rangeSplit 937
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case10NBound_930_ok)
            (Packed53.rangeSplit 932
              (Packed53.rangeOne case10NBound_931_ok)
              (Packed53.rangeOne case10NBound_932_ok)))
          (Packed53.rangeSplit 935
            (Packed53.rangeSplit 934
              (Packed53.rangeOne case10NBound_933_ok)
              (Packed53.rangeOne case10NBound_934_ok))
            (Packed53.rangeSplit 936
              (Packed53.rangeOne case10NBound_935_ok)
              (Packed53.rangeOne case10NBound_936_ok))))
        (Packed53.rangeSplit 941
          (Packed53.rangeSplit 939
            (Packed53.rangeSplit 938
              (Packed53.rangeOne case10NBound_937_ok)
              (Packed53.rangeOne case10NBound_938_ok))
            (Packed53.rangeSplit 940
              (Packed53.rangeOne case10NBound_939_ok)
              (Packed53.rangeOne case10NBound_940_ok)))
          (Packed53.rangeSplit 943
            (Packed53.rangeSplit 942
              (Packed53.rangeOne case10NBound_941_ok)
              (Packed53.rangeOne case10NBound_942_ok))
            (Packed53.rangeSplit 944
              (Packed53.rangeOne case10NBound_943_ok)
              (Packed53.rangeOne case10NBound_944_ok)))))
      (Packed53.rangeSplit 952
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 946
            (Packed53.rangeOne case10NBound_945_ok)
            (Packed53.rangeSplit 947
              (Packed53.rangeOne case10NBound_946_ok)
              (Packed53.rangeOne case10NBound_947_ok)))
          (Packed53.rangeSplit 950
            (Packed53.rangeSplit 949
              (Packed53.rangeOne case10NBound_948_ok)
              (Packed53.rangeOne case10NBound_949_ok))
            (Packed53.rangeSplit 951
              (Packed53.rangeOne case10NBound_950_ok)
              (Packed53.rangeOne case10NBound_951_ok))))
        (Packed53.rangeSplit 956
          (Packed53.rangeSplit 954
            (Packed53.rangeSplit 953
              (Packed53.rangeOne case10NBound_952_ok)
              (Packed53.rangeOne case10NBound_953_ok))
            (Packed53.rangeSplit 955
              (Packed53.rangeOne case10NBound_954_ok)
              (Packed53.rangeOne case10NBound_955_ok)))
          (Packed53.rangeSplit 958
            (Packed53.rangeSplit 957
              (Packed53.rangeOne case10NBound_956_ok)
              (Packed53.rangeOne case10NBound_957_ok))
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case10NBound_958_ok)
              (Packed53.rangeOne case10NBound_959_ok)))))))

private theorem case10MRow_bind_c15 (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 960) :
    case10MRows_15.getD (i - 900) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 930
    (Packed53.rangeSplit 915
      (Packed53.rangeSplit 907
        (Packed53.rangeSplit 903
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case10MRow_900_bind)
            (Packed53.rangeSplit 902
              (Packed53.rangeOne case10MRow_901_bind)
              (Packed53.rangeOne case10MRow_902_bind)))
          (Packed53.rangeSplit 905
            (Packed53.rangeSplit 904
              (Packed53.rangeOne case10MRow_903_bind)
              (Packed53.rangeOne case10MRow_904_bind))
            (Packed53.rangeSplit 906
              (Packed53.rangeOne case10MRow_905_bind)
              (Packed53.rangeOne case10MRow_906_bind))))
        (Packed53.rangeSplit 911
          (Packed53.rangeSplit 909
            (Packed53.rangeSplit 908
              (Packed53.rangeOne case10MRow_907_bind)
              (Packed53.rangeOne case10MRow_908_bind))
            (Packed53.rangeSplit 910
              (Packed53.rangeOne case10MRow_909_bind)
              (Packed53.rangeOne case10MRow_910_bind)))
          (Packed53.rangeSplit 913
            (Packed53.rangeSplit 912
              (Packed53.rangeOne case10MRow_911_bind)
              (Packed53.rangeOne case10MRow_912_bind))
            (Packed53.rangeSplit 914
              (Packed53.rangeOne case10MRow_913_bind)
              (Packed53.rangeOne case10MRow_914_bind)))))
      (Packed53.rangeSplit 922
        (Packed53.rangeSplit 918
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case10MRow_915_bind)
            (Packed53.rangeSplit 917
              (Packed53.rangeOne case10MRow_916_bind)
              (Packed53.rangeOne case10MRow_917_bind)))
          (Packed53.rangeSplit 920
            (Packed53.rangeSplit 919
              (Packed53.rangeOne case10MRow_918_bind)
              (Packed53.rangeOne case10MRow_919_bind))
            (Packed53.rangeSplit 921
              (Packed53.rangeOne case10MRow_920_bind)
              (Packed53.rangeOne case10MRow_921_bind))))
        (Packed53.rangeSplit 926
          (Packed53.rangeSplit 924
            (Packed53.rangeSplit 923
              (Packed53.rangeOne case10MRow_922_bind)
              (Packed53.rangeOne case10MRow_923_bind))
            (Packed53.rangeSplit 925
              (Packed53.rangeOne case10MRow_924_bind)
              (Packed53.rangeOne case10MRow_925_bind)))
          (Packed53.rangeSplit 928
            (Packed53.rangeSplit 927
              (Packed53.rangeOne case10MRow_926_bind)
              (Packed53.rangeOne case10MRow_927_bind))
            (Packed53.rangeSplit 929
              (Packed53.rangeOne case10MRow_928_bind)
              (Packed53.rangeOne case10MRow_929_bind))))))
    (Packed53.rangeSplit 945
      (Packed53.rangeSplit 937
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case10MRow_930_bind)
            (Packed53.rangeSplit 932
              (Packed53.rangeOne case10MRow_931_bind)
              (Packed53.rangeOne case10MRow_932_bind)))
          (Packed53.rangeSplit 935
            (Packed53.rangeSplit 934
              (Packed53.rangeOne case10MRow_933_bind)
              (Packed53.rangeOne case10MRow_934_bind))
            (Packed53.rangeSplit 936
              (Packed53.rangeOne case10MRow_935_bind)
              (Packed53.rangeOne case10MRow_936_bind))))
        (Packed53.rangeSplit 941
          (Packed53.rangeSplit 939
            (Packed53.rangeSplit 938
              (Packed53.rangeOne case10MRow_937_bind)
              (Packed53.rangeOne case10MRow_938_bind))
            (Packed53.rangeSplit 940
              (Packed53.rangeOne case10MRow_939_bind)
              (Packed53.rangeOne case10MRow_940_bind)))
          (Packed53.rangeSplit 943
            (Packed53.rangeSplit 942
              (Packed53.rangeOne case10MRow_941_bind)
              (Packed53.rangeOne case10MRow_942_bind))
            (Packed53.rangeSplit 944
              (Packed53.rangeOne case10MRow_943_bind)
              (Packed53.rangeOne case10MRow_944_bind)))))
      (Packed53.rangeSplit 952
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 946
            (Packed53.rangeOne case10MRow_945_bind)
            (Packed53.rangeSplit 947
              (Packed53.rangeOne case10MRow_946_bind)
              (Packed53.rangeOne case10MRow_947_bind)))
          (Packed53.rangeSplit 950
            (Packed53.rangeSplit 949
              (Packed53.rangeOne case10MRow_948_bind)
              (Packed53.rangeOne case10MRow_949_bind))
            (Packed53.rangeSplit 951
              (Packed53.rangeOne case10MRow_950_bind)
              (Packed53.rangeOne case10MRow_951_bind))))
        (Packed53.rangeSplit 956
          (Packed53.rangeSplit 954
            (Packed53.rangeSplit 953
              (Packed53.rangeOne case10MRow_952_bind)
              (Packed53.rangeOne case10MRow_953_bind))
            (Packed53.rangeSplit 955
              (Packed53.rangeOne case10MRow_954_bind)
              (Packed53.rangeOne case10MRow_955_bind)))
          (Packed53.rangeSplit 958
            (Packed53.rangeSplit 957
              (Packed53.rangeOne case10MRow_956_bind)
              (Packed53.rangeOne case10MRow_957_bind))
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case10MRow_958_bind)
              (Packed53.rangeOne case10MRow_959_bind)))))))

private theorem case10Row_ok_c15 (i : ℕ) (h1 : 900 ≤ i) (h2 : i < 960) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_15.getD (i - 900) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 930
    (Packed53.rangeSplit 915
      (Packed53.rangeSplit 907
        (Packed53.rangeSplit 903
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case10Row_900_ok)
            (Packed53.rangeSplit 902
              (Packed53.rangeOne case10Row_901_ok)
              (Packed53.rangeOne case10Row_902_ok)))
          (Packed53.rangeSplit 905
            (Packed53.rangeSplit 904
              (Packed53.rangeOne case10Row_903_ok)
              (Packed53.rangeOne case10Row_904_ok))
            (Packed53.rangeSplit 906
              (Packed53.rangeOne case10Row_905_ok)
              (Packed53.rangeOne case10Row_906_ok))))
        (Packed53.rangeSplit 911
          (Packed53.rangeSplit 909
            (Packed53.rangeSplit 908
              (Packed53.rangeOne case10Row_907_ok)
              (Packed53.rangeOne case10Row_908_ok))
            (Packed53.rangeSplit 910
              (Packed53.rangeOne case10Row_909_ok)
              (Packed53.rangeOne case10Row_910_ok)))
          (Packed53.rangeSplit 913
            (Packed53.rangeSplit 912
              (Packed53.rangeOne case10Row_911_ok)
              (Packed53.rangeOne case10Row_912_ok))
            (Packed53.rangeSplit 914
              (Packed53.rangeOne case10Row_913_ok)
              (Packed53.rangeOne case10Row_914_ok)))))
      (Packed53.rangeSplit 922
        (Packed53.rangeSplit 918
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case10Row_915_ok)
            (Packed53.rangeSplit 917
              (Packed53.rangeOne case10Row_916_ok)
              (Packed53.rangeOne case10Row_917_ok)))
          (Packed53.rangeSplit 920
            (Packed53.rangeSplit 919
              (Packed53.rangeOne case10Row_918_ok)
              (Packed53.rangeOne case10Row_919_ok))
            (Packed53.rangeSplit 921
              (Packed53.rangeOne case10Row_920_ok)
              (Packed53.rangeOne case10Row_921_ok))))
        (Packed53.rangeSplit 926
          (Packed53.rangeSplit 924
            (Packed53.rangeSplit 923
              (Packed53.rangeOne case10Row_922_ok)
              (Packed53.rangeOne case10Row_923_ok))
            (Packed53.rangeSplit 925
              (Packed53.rangeOne case10Row_924_ok)
              (Packed53.rangeOne case10Row_925_ok)))
          (Packed53.rangeSplit 928
            (Packed53.rangeSplit 927
              (Packed53.rangeOne case10Row_926_ok)
              (Packed53.rangeOne case10Row_927_ok))
            (Packed53.rangeSplit 929
              (Packed53.rangeOne case10Row_928_ok)
              (Packed53.rangeOne case10Row_929_ok))))))
    (Packed53.rangeSplit 945
      (Packed53.rangeSplit 937
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case10Row_930_ok)
            (Packed53.rangeSplit 932
              (Packed53.rangeOne case10Row_931_ok)
              (Packed53.rangeOne case10Row_932_ok)))
          (Packed53.rangeSplit 935
            (Packed53.rangeSplit 934
              (Packed53.rangeOne case10Row_933_ok)
              (Packed53.rangeOne case10Row_934_ok))
            (Packed53.rangeSplit 936
              (Packed53.rangeOne case10Row_935_ok)
              (Packed53.rangeOne case10Row_936_ok))))
        (Packed53.rangeSplit 941
          (Packed53.rangeSplit 939
            (Packed53.rangeSplit 938
              (Packed53.rangeOne case10Row_937_ok)
              (Packed53.rangeOne case10Row_938_ok))
            (Packed53.rangeSplit 940
              (Packed53.rangeOne case10Row_939_ok)
              (Packed53.rangeOne case10Row_940_ok)))
          (Packed53.rangeSplit 943
            (Packed53.rangeSplit 942
              (Packed53.rangeOne case10Row_941_ok)
              (Packed53.rangeOne case10Row_942_ok))
            (Packed53.rangeSplit 944
              (Packed53.rangeOne case10Row_943_ok)
              (Packed53.rangeOne case10Row_944_ok)))))
      (Packed53.rangeSplit 952
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 946
            (Packed53.rangeOne case10Row_945_ok)
            (Packed53.rangeSplit 947
              (Packed53.rangeOne case10Row_946_ok)
              (Packed53.rangeOne case10Row_947_ok)))
          (Packed53.rangeSplit 950
            (Packed53.rangeSplit 949
              (Packed53.rangeOne case10Row_948_ok)
              (Packed53.rangeOne case10Row_949_ok))
            (Packed53.rangeSplit 951
              (Packed53.rangeOne case10Row_950_ok)
              (Packed53.rangeOne case10Row_951_ok))))
        (Packed53.rangeSplit 956
          (Packed53.rangeSplit 954
            (Packed53.rangeSplit 953
              (Packed53.rangeOne case10Row_952_ok)
              (Packed53.rangeOne case10Row_953_ok))
            (Packed53.rangeSplit 955
              (Packed53.rangeOne case10Row_954_ok)
              (Packed53.rangeOne case10Row_955_ok)))
          (Packed53.rangeSplit 958
            (Packed53.rangeSplit 957
              (Packed53.rangeOne case10Row_956_ok)
              (Packed53.rangeOne case10Row_957_ok))
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case10Row_958_ok)
              (Packed53.rangeOne case10Row_959_ok)))))))

private theorem case10NBound_c16 (i : ℕ) (h1 : 960 ≤ i) (h2 : i < 1017) :
    checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 988
    (Packed53.rangeSplit 974
      (Packed53.rangeSplit 967
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case10NBound_960_ok)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case10NBound_961_ok)
              (Packed53.rangeOne case10NBound_962_ok)))
          (Packed53.rangeSplit 965
            (Packed53.rangeSplit 964
              (Packed53.rangeOne case10NBound_963_ok)
              (Packed53.rangeOne case10NBound_964_ok))
            (Packed53.rangeSplit 966
              (Packed53.rangeOne case10NBound_965_ok)
              (Packed53.rangeOne case10NBound_966_ok))))
        (Packed53.rangeSplit 970
          (Packed53.rangeSplit 968
            (Packed53.rangeOne case10NBound_967_ok)
            (Packed53.rangeSplit 969
              (Packed53.rangeOne case10NBound_968_ok)
              (Packed53.rangeOne case10NBound_969_ok)))
          (Packed53.rangeSplit 972
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case10NBound_970_ok)
              (Packed53.rangeOne case10NBound_971_ok))
            (Packed53.rangeSplit 973
              (Packed53.rangeOne case10NBound_972_ok)
              (Packed53.rangeOne case10NBound_973_ok)))))
      (Packed53.rangeSplit 981
        (Packed53.rangeSplit 977
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case10NBound_974_ok)
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case10NBound_975_ok)
              (Packed53.rangeOne case10NBound_976_ok)))
          (Packed53.rangeSplit 979
            (Packed53.rangeSplit 978
              (Packed53.rangeOne case10NBound_977_ok)
              (Packed53.rangeOne case10NBound_978_ok))
            (Packed53.rangeSplit 980
              (Packed53.rangeOne case10NBound_979_ok)
              (Packed53.rangeOne case10NBound_980_ok))))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 982
            (Packed53.rangeOne case10NBound_981_ok)
            (Packed53.rangeSplit 983
              (Packed53.rangeOne case10NBound_982_ok)
              (Packed53.rangeOne case10NBound_983_ok)))
          (Packed53.rangeSplit 986
            (Packed53.rangeSplit 985
              (Packed53.rangeOne case10NBound_984_ok)
              (Packed53.rangeOne case10NBound_985_ok))
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case10NBound_986_ok)
              (Packed53.rangeOne case10NBound_987_ok))))))
    (Packed53.rangeSplit 1002
      (Packed53.rangeSplit 995
        (Packed53.rangeSplit 991
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case10NBound_988_ok)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case10NBound_989_ok)
              (Packed53.rangeOne case10NBound_990_ok)))
          (Packed53.rangeSplit 993
            (Packed53.rangeSplit 992
              (Packed53.rangeOne case10NBound_991_ok)
              (Packed53.rangeOne case10NBound_992_ok))
            (Packed53.rangeSplit 994
              (Packed53.rangeOne case10NBound_993_ok)
              (Packed53.rangeOne case10NBound_994_ok))))
        (Packed53.rangeSplit 998
          (Packed53.rangeSplit 996
            (Packed53.rangeOne case10NBound_995_ok)
            (Packed53.rangeSplit 997
              (Packed53.rangeOne case10NBound_996_ok)
              (Packed53.rangeOne case10NBound_997_ok)))
          (Packed53.rangeSplit 1000
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case10NBound_998_ok)
              (Packed53.rangeOne case10NBound_999_ok))
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case10NBound_1000_ok)
              (Packed53.rangeOne case10NBound_1001_ok)))))
      (Packed53.rangeSplit 1009
        (Packed53.rangeSplit 1005
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case10NBound_1002_ok)
            (Packed53.rangeSplit 1004
              (Packed53.rangeOne case10NBound_1003_ok)
              (Packed53.rangeOne case10NBound_1004_ok)))
          (Packed53.rangeSplit 1007
            (Packed53.rangeSplit 1006
              (Packed53.rangeOne case10NBound_1005_ok)
              (Packed53.rangeOne case10NBound_1006_ok))
            (Packed53.rangeSplit 1008
              (Packed53.rangeOne case10NBound_1007_ok)
              (Packed53.rangeOne case10NBound_1008_ok))))
        (Packed53.rangeSplit 1013
          (Packed53.rangeSplit 1011
            (Packed53.rangeSplit 1010
              (Packed53.rangeOne case10NBound_1009_ok)
              (Packed53.rangeOne case10NBound_1010_ok))
            (Packed53.rangeSplit 1012
              (Packed53.rangeOne case10NBound_1011_ok)
              (Packed53.rangeOne case10NBound_1012_ok)))
          (Packed53.rangeSplit 1015
            (Packed53.rangeSplit 1014
              (Packed53.rangeOne case10NBound_1013_ok)
              (Packed53.rangeOne case10NBound_1014_ok))
            (Packed53.rangeSplit 1016
              (Packed53.rangeOne case10NBound_1015_ok)
              (Packed53.rangeOne case10NBound_1016_ok)))))))

private theorem case10MRow_bind_c16 (i : ℕ) (h1 : 960 ≤ i) (h2 : i < 1017) :
    case10MRows_16.getD (i - 960) [] =
      case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 988
    (Packed53.rangeSplit 974
      (Packed53.rangeSplit 967
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case10MRow_960_bind)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case10MRow_961_bind)
              (Packed53.rangeOne case10MRow_962_bind)))
          (Packed53.rangeSplit 965
            (Packed53.rangeSplit 964
              (Packed53.rangeOne case10MRow_963_bind)
              (Packed53.rangeOne case10MRow_964_bind))
            (Packed53.rangeSplit 966
              (Packed53.rangeOne case10MRow_965_bind)
              (Packed53.rangeOne case10MRow_966_bind))))
        (Packed53.rangeSplit 970
          (Packed53.rangeSplit 968
            (Packed53.rangeOne case10MRow_967_bind)
            (Packed53.rangeSplit 969
              (Packed53.rangeOne case10MRow_968_bind)
              (Packed53.rangeOne case10MRow_969_bind)))
          (Packed53.rangeSplit 972
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case10MRow_970_bind)
              (Packed53.rangeOne case10MRow_971_bind))
            (Packed53.rangeSplit 973
              (Packed53.rangeOne case10MRow_972_bind)
              (Packed53.rangeOne case10MRow_973_bind)))))
      (Packed53.rangeSplit 981
        (Packed53.rangeSplit 977
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case10MRow_974_bind)
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case10MRow_975_bind)
              (Packed53.rangeOne case10MRow_976_bind)))
          (Packed53.rangeSplit 979
            (Packed53.rangeSplit 978
              (Packed53.rangeOne case10MRow_977_bind)
              (Packed53.rangeOne case10MRow_978_bind))
            (Packed53.rangeSplit 980
              (Packed53.rangeOne case10MRow_979_bind)
              (Packed53.rangeOne case10MRow_980_bind))))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 982
            (Packed53.rangeOne case10MRow_981_bind)
            (Packed53.rangeSplit 983
              (Packed53.rangeOne case10MRow_982_bind)
              (Packed53.rangeOne case10MRow_983_bind)))
          (Packed53.rangeSplit 986
            (Packed53.rangeSplit 985
              (Packed53.rangeOne case10MRow_984_bind)
              (Packed53.rangeOne case10MRow_985_bind))
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case10MRow_986_bind)
              (Packed53.rangeOne case10MRow_987_bind))))))
    (Packed53.rangeSplit 1002
      (Packed53.rangeSplit 995
        (Packed53.rangeSplit 991
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case10MRow_988_bind)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case10MRow_989_bind)
              (Packed53.rangeOne case10MRow_990_bind)))
          (Packed53.rangeSplit 993
            (Packed53.rangeSplit 992
              (Packed53.rangeOne case10MRow_991_bind)
              (Packed53.rangeOne case10MRow_992_bind))
            (Packed53.rangeSplit 994
              (Packed53.rangeOne case10MRow_993_bind)
              (Packed53.rangeOne case10MRow_994_bind))))
        (Packed53.rangeSplit 998
          (Packed53.rangeSplit 996
            (Packed53.rangeOne case10MRow_995_bind)
            (Packed53.rangeSplit 997
              (Packed53.rangeOne case10MRow_996_bind)
              (Packed53.rangeOne case10MRow_997_bind)))
          (Packed53.rangeSplit 1000
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case10MRow_998_bind)
              (Packed53.rangeOne case10MRow_999_bind))
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case10MRow_1000_bind)
              (Packed53.rangeOne case10MRow_1001_bind)))))
      (Packed53.rangeSplit 1009
        (Packed53.rangeSplit 1005
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case10MRow_1002_bind)
            (Packed53.rangeSplit 1004
              (Packed53.rangeOne case10MRow_1003_bind)
              (Packed53.rangeOne case10MRow_1004_bind)))
          (Packed53.rangeSplit 1007
            (Packed53.rangeSplit 1006
              (Packed53.rangeOne case10MRow_1005_bind)
              (Packed53.rangeOne case10MRow_1006_bind))
            (Packed53.rangeSplit 1008
              (Packed53.rangeOne case10MRow_1007_bind)
              (Packed53.rangeOne case10MRow_1008_bind))))
        (Packed53.rangeSplit 1013
          (Packed53.rangeSplit 1011
            (Packed53.rangeSplit 1010
              (Packed53.rangeOne case10MRow_1009_bind)
              (Packed53.rangeOne case10MRow_1010_bind))
            (Packed53.rangeSplit 1012
              (Packed53.rangeOne case10MRow_1011_bind)
              (Packed53.rangeOne case10MRow_1012_bind)))
          (Packed53.rangeSplit 1015
            (Packed53.rangeSplit 1014
              (Packed53.rangeOne case10MRow_1013_bind)
              (Packed53.rangeOne case10MRow_1014_bind))
            (Packed53.rangeSplit 1016
              (Packed53.rangeOne case10MRow_1015_bind)
              (Packed53.rangeOne case10MRow_1016_bind)))))))

private theorem case10Row_ok_c16 (i : ℕ) (h1 : 960 ≤ i) (h2 : i < 1017) :
    checkLimbsB 32 4294967296 1009 1017 i 0 (spComb 0 (case10MRows_16.getD (i - 960) []) case10NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 988
    (Packed53.rangeSplit 974
      (Packed53.rangeSplit 967
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case10Row_960_ok)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case10Row_961_ok)
              (Packed53.rangeOne case10Row_962_ok)))
          (Packed53.rangeSplit 965
            (Packed53.rangeSplit 964
              (Packed53.rangeOne case10Row_963_ok)
              (Packed53.rangeOne case10Row_964_ok))
            (Packed53.rangeSplit 966
              (Packed53.rangeOne case10Row_965_ok)
              (Packed53.rangeOne case10Row_966_ok))))
        (Packed53.rangeSplit 970
          (Packed53.rangeSplit 968
            (Packed53.rangeOne case10Row_967_ok)
            (Packed53.rangeSplit 969
              (Packed53.rangeOne case10Row_968_ok)
              (Packed53.rangeOne case10Row_969_ok)))
          (Packed53.rangeSplit 972
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case10Row_970_ok)
              (Packed53.rangeOne case10Row_971_ok))
            (Packed53.rangeSplit 973
              (Packed53.rangeOne case10Row_972_ok)
              (Packed53.rangeOne case10Row_973_ok)))))
      (Packed53.rangeSplit 981
        (Packed53.rangeSplit 977
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case10Row_974_ok)
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case10Row_975_ok)
              (Packed53.rangeOne case10Row_976_ok)))
          (Packed53.rangeSplit 979
            (Packed53.rangeSplit 978
              (Packed53.rangeOne case10Row_977_ok)
              (Packed53.rangeOne case10Row_978_ok))
            (Packed53.rangeSplit 980
              (Packed53.rangeOne case10Row_979_ok)
              (Packed53.rangeOne case10Row_980_ok))))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 982
            (Packed53.rangeOne case10Row_981_ok)
            (Packed53.rangeSplit 983
              (Packed53.rangeOne case10Row_982_ok)
              (Packed53.rangeOne case10Row_983_ok)))
          (Packed53.rangeSplit 986
            (Packed53.rangeSplit 985
              (Packed53.rangeOne case10Row_984_ok)
              (Packed53.rangeOne case10Row_985_ok))
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case10Row_986_ok)
              (Packed53.rangeOne case10Row_987_ok))))))
    (Packed53.rangeSplit 1002
      (Packed53.rangeSplit 995
        (Packed53.rangeSplit 991
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case10Row_988_ok)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case10Row_989_ok)
              (Packed53.rangeOne case10Row_990_ok)))
          (Packed53.rangeSplit 993
            (Packed53.rangeSplit 992
              (Packed53.rangeOne case10Row_991_ok)
              (Packed53.rangeOne case10Row_992_ok))
            (Packed53.rangeSplit 994
              (Packed53.rangeOne case10Row_993_ok)
              (Packed53.rangeOne case10Row_994_ok))))
        (Packed53.rangeSplit 998
          (Packed53.rangeSplit 996
            (Packed53.rangeOne case10Row_995_ok)
            (Packed53.rangeSplit 997
              (Packed53.rangeOne case10Row_996_ok)
              (Packed53.rangeOne case10Row_997_ok)))
          (Packed53.rangeSplit 1000
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case10Row_998_ok)
              (Packed53.rangeOne case10Row_999_ok))
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case10Row_1000_ok)
              (Packed53.rangeOne case10Row_1001_ok)))))
      (Packed53.rangeSplit 1009
        (Packed53.rangeSplit 1005
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case10Row_1002_ok)
            (Packed53.rangeSplit 1004
              (Packed53.rangeOne case10Row_1003_ok)
              (Packed53.rangeOne case10Row_1004_ok)))
          (Packed53.rangeSplit 1007
            (Packed53.rangeSplit 1006
              (Packed53.rangeOne case10Row_1005_ok)
              (Packed53.rangeOne case10Row_1006_ok))
            (Packed53.rangeSplit 1008
              (Packed53.rangeOne case10Row_1007_ok)
              (Packed53.rangeOne case10Row_1008_ok))))
        (Packed53.rangeSplit 1013
          (Packed53.rangeSplit 1011
            (Packed53.rangeSplit 1010
              (Packed53.rangeOne case10Row_1009_ok)
              (Packed53.rangeOne case10Row_1010_ok))
            (Packed53.rangeSplit 1012
              (Packed53.rangeOne case10Row_1011_ok)
              (Packed53.rangeOne case10Row_1012_ok)))
          (Packed53.rangeSplit 1015
            (Packed53.rangeSplit 1014
              (Packed53.rangeOne case10Row_1013_ok)
              (Packed53.rangeOne case10Row_1014_ok))
            (Packed53.rangeSplit 1016
              (Packed53.rangeOne case10Row_1015_ok)
              (Packed53.rangeOne case10Row_1016_ok)))))))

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
