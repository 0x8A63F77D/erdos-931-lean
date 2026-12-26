module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BBatchLength3 : (case5BBatch 3).length = 28 := by decide

theorem case5BRange3Part0 :
    case5RangeCheck (case5BBatchEntryOK 3) 0 4 = true := by decide +kernel

theorem case5BRange3Part1 :
    case5RangeCheck (case5BBatchEntryOK 3) 4 4 = true := by decide +kernel

theorem case5BRange3Part2 :
    case5RangeCheck (case5BBatchEntryOK 3) 8 4 = true := by decide +kernel

theorem case5BRange3Part3 :
    case5RangeCheck (case5BBatchEntryOK 3) 12 4 = true := by decide +kernel

theorem case5BRange3Part4 :
    case5RangeCheck (case5BBatchEntryOK 3) 16 4 = true := by decide +kernel

theorem case5BRange3Part5 :
    case5RangeCheck (case5BBatchEntryOK 3) 20 4 = true := by decide +kernel

theorem case5BRange3Part6 :
    case5RangeCheck (case5BBatchEntryOK 3) 24 4 = true := by decide +kernel

theorem case5BRangeAll3Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 3) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 3) 0 4 4 case5BRange3Part0 case5BRange3Part1

theorem case5BRangeAll3Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 3) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 3) 0 8 4 case5BRangeAll3Prefix8 case5BRange3Part2

theorem case5BRangeAll3Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 3) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 3) 0 12 4 case5BRangeAll3Prefix12 case5BRange3Part3

theorem case5BRangeAll3Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 3) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 3) 0 16 4 case5BRangeAll3Prefix16 case5BRange3Part4

theorem case5BRangeAll3Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 3) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 3) 0 20 4 case5BRangeAll3Prefix20 case5BRange3Part5

theorem case5BRangeAll3 :
    case5RangeCheck (case5BBatchEntryOK 3) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 3) 0 24 4 case5BRangeAll3Prefix24 case5BRange3Part6

theorem case5BBatchValid3 : (case5BBatch 3).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 3 28 case5BBatchLength3 case5BRangeAll3

theorem case5BEntryMem84 : case5BEntry84 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem85 : case5BEntry85 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem86 : case5BEntry86 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem87 : case5BEntry87 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem88 : case5BEntry88 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem89 : case5BEntry89 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem90 : case5BEntry90 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem91 : case5BEntry91 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem92 : case5BEntry92 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem93 : case5BEntry93 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem94 : case5BEntry94 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem95 : case5BEntry95 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem96 : case5BEntry96 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem97 : case5BEntry97 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem98 : case5BEntry98 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem99 : case5BEntry99 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem100 : case5BEntry100 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem101 : case5BEntry101 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem102 : case5BEntry102 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem103 : case5BEntry103 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem104 : case5BEntry104 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem105 : case5BEntry105 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem106 : case5BEntry106 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem107 : case5BEntry107 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem108 : case5BEntry108 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem109 : case5BEntry109 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem110 : case5BEntry110 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BEntryMem111 : case5BEntry111 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case5BBatchLength4 : (case5BBatch 4).length = 28 := by decide

theorem case5BRange4Part0 :
    case5RangeCheck (case5BBatchEntryOK 4) 0 4 = true := by decide +kernel

theorem case5BRange4Part1 :
    case5RangeCheck (case5BBatchEntryOK 4) 4 4 = true := by decide +kernel

theorem case5BRange4Part2 :
    case5RangeCheck (case5BBatchEntryOK 4) 8 4 = true := by decide +kernel

theorem case5BRange4Part3 :
    case5RangeCheck (case5BBatchEntryOK 4) 12 4 = true := by decide +kernel

theorem case5BRange4Part4 :
    case5RangeCheck (case5BBatchEntryOK 4) 16 4 = true := by decide +kernel

theorem case5BRange4Part5 :
    case5RangeCheck (case5BBatchEntryOK 4) 20 4 = true := by decide +kernel

theorem case5BRange4Part6 :
    case5RangeCheck (case5BBatchEntryOK 4) 24 4 = true := by decide +kernel

theorem case5BRangeAll4Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 4) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 4) 0 4 4 case5BRange4Part0 case5BRange4Part1

theorem case5BRangeAll4Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 4) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 4) 0 8 4 case5BRangeAll4Prefix8 case5BRange4Part2

theorem case5BRangeAll4Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 4) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 4) 0 12 4 case5BRangeAll4Prefix12 case5BRange4Part3

theorem case5BRangeAll4Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 4) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 4) 0 16 4 case5BRangeAll4Prefix16 case5BRange4Part4

theorem case5BRangeAll4Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 4) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 4) 0 20 4 case5BRangeAll4Prefix20 case5BRange4Part5

theorem case5BRangeAll4 :
    case5RangeCheck (case5BBatchEntryOK 4) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 4) 0 24 4 case5BRangeAll4Prefix24 case5BRange4Part6

theorem case5BBatchValid4 : (case5BBatch 4).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 4 28 case5BBatchLength4 case5BRangeAll4

theorem case5BEntryMem112 : case5BEntry112 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem113 : case5BEntry113 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem114 : case5BEntry114 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem115 : case5BEntry115 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem116 : case5BEntry116 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem117 : case5BEntry117 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem118 : case5BEntry118 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem119 : case5BEntry119 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem120 : case5BEntry120 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem121 : case5BEntry121 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem122 : case5BEntry122 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem123 : case5BEntry123 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem124 : case5BEntry124 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem125 : case5BEntry125 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem126 : case5BEntry126 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem127 : case5BEntry127 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem128 : case5BEntry128 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem129 : case5BEntry129 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem130 : case5BEntry130 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem131 : case5BEntry131 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem132 : case5BEntry132 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem133 : case5BEntry133 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem134 : case5BEntry134 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem135 : case5BEntry135 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem136 : case5BEntry136 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem137 : case5BEntry137 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem138 : case5BEntry138 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BEntryMem139 : case5BEntry139 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case5BBatchLength5 : (case5BBatch 5).length = 28 := by decide

theorem case5BRange5Part0 :
    case5RangeCheck (case5BBatchEntryOK 5) 0 4 = true := by decide +kernel

theorem case5BRange5Part1 :
    case5RangeCheck (case5BBatchEntryOK 5) 4 4 = true := by decide +kernel

theorem case5BRange5Part2 :
    case5RangeCheck (case5BBatchEntryOK 5) 8 4 = true := by decide +kernel

theorem case5BRange5Part3 :
    case5RangeCheck (case5BBatchEntryOK 5) 12 4 = true := by decide +kernel

theorem case5BRange5Part4 :
    case5RangeCheck (case5BBatchEntryOK 5) 16 4 = true := by decide +kernel

theorem case5BRange5Part5 :
    case5RangeCheck (case5BBatchEntryOK 5) 20 4 = true := by decide +kernel

theorem case5BRange5Part6 :
    case5RangeCheck (case5BBatchEntryOK 5) 24 4 = true := by decide +kernel

theorem case5BRangeAll5Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 5) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 5) 0 4 4 case5BRange5Part0 case5BRange5Part1

theorem case5BRangeAll5Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 5) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 5) 0 8 4 case5BRangeAll5Prefix8 case5BRange5Part2

theorem case5BRangeAll5Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 5) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 5) 0 12 4 case5BRangeAll5Prefix12 case5BRange5Part3

theorem case5BRangeAll5Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 5) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 5) 0 16 4 case5BRangeAll5Prefix16 case5BRange5Part4

theorem case5BRangeAll5Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 5) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 5) 0 20 4 case5BRangeAll5Prefix20 case5BRange5Part5

theorem case5BRangeAll5 :
    case5RangeCheck (case5BBatchEntryOK 5) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 5) 0 24 4 case5BRangeAll5Prefix24 case5BRange5Part6

theorem case5BBatchValid5 : (case5BBatch 5).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 5 28 case5BBatchLength5 case5BRangeAll5

theorem case5BEntryMem140 : case5BEntry140 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem141 : case5BEntry141 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem142 : case5BEntry142 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem143 : case5BEntry143 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem144 : case5BEntry144 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem145 : case5BEntry145 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem146 : case5BEntry146 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem147 : case5BEntry147 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem148 : case5BEntry148 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem149 : case5BEntry149 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem150 : case5BEntry150 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem151 : case5BEntry151 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem152 : case5BEntry152 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem153 : case5BEntry153 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem154 : case5BEntry154 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem155 : case5BEntry155 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem156 : case5BEntry156 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem157 : case5BEntry157 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem158 : case5BEntry158 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem159 : case5BEntry159 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem160 : case5BEntry160 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem161 : case5BEntry161 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem162 : case5BEntry162 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem163 : case5BEntry163 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem164 : case5BEntry164 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem165 : case5BEntry165 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem166 : case5BEntry166 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case5BEntryMem167 : case5BEntry167 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
