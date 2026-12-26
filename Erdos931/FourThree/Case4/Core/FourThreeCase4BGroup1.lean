module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BBatchLength3 : (case4BBatch 3).length = 28 := by decide

theorem case4BRange3Part0 :
    case4RangeCheck (case4BBatchEntryOK 3) 0 4 = true := by decide +kernel

theorem case4BRange3Part1 :
    case4RangeCheck (case4BBatchEntryOK 3) 4 4 = true := by decide +kernel

theorem case4BRange3Part2 :
    case4RangeCheck (case4BBatchEntryOK 3) 8 4 = true := by decide +kernel

theorem case4BRange3Part3 :
    case4RangeCheck (case4BBatchEntryOK 3) 12 4 = true := by decide +kernel

theorem case4BRange3Part4 :
    case4RangeCheck (case4BBatchEntryOK 3) 16 4 = true := by decide +kernel

theorem case4BRange3Part5 :
    case4RangeCheck (case4BBatchEntryOK 3) 20 4 = true := by decide +kernel

theorem case4BRange3Part6 :
    case4RangeCheck (case4BBatchEntryOK 3) 24 4 = true := by decide +kernel

theorem case4BRangeAll3Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 3) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 3) 0 4 4 case4BRange3Part0 case4BRange3Part1

theorem case4BRangeAll3Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 3) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 3) 0 8 4 case4BRangeAll3Prefix8 case4BRange3Part2

theorem case4BRangeAll3Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 3) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 3) 0 12 4 case4BRangeAll3Prefix12 case4BRange3Part3

theorem case4BRangeAll3Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 3) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 3) 0 16 4 case4BRangeAll3Prefix16 case4BRange3Part4

theorem case4BRangeAll3Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 3) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 3) 0 20 4 case4BRangeAll3Prefix20 case4BRange3Part5

theorem case4BRangeAll3 :
    case4RangeCheck (case4BBatchEntryOK 3) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 3) 0 24 4 case4BRangeAll3Prefix24 case4BRange3Part6

theorem case4BBatchValid3 : (case4BBatch 3).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 3 28 case4BBatchLength3 case4BRangeAll3

theorem case4BEntryMem84 : case4BEntry84 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem85 : case4BEntry85 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem86 : case4BEntry86 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem87 : case4BEntry87 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem88 : case4BEntry88 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem89 : case4BEntry89 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem90 : case4BEntry90 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem91 : case4BEntry91 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem92 : case4BEntry92 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem93 : case4BEntry93 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem94 : case4BEntry94 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem95 : case4BEntry95 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem96 : case4BEntry96 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem97 : case4BEntry97 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem98 : case4BEntry98 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem99 : case4BEntry99 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem100 : case4BEntry100 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem101 : case4BEntry101 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem102 : case4BEntry102 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem103 : case4BEntry103 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem104 : case4BEntry104 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem105 : case4BEntry105 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem106 : case4BEntry106 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem107 : case4BEntry107 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem108 : case4BEntry108 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem109 : case4BEntry109 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem110 : case4BEntry110 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BEntryMem111 : case4BEntry111 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case4BBatchLength4 : (case4BBatch 4).length = 28 := by decide

theorem case4BRange4Part0 :
    case4RangeCheck (case4BBatchEntryOK 4) 0 4 = true := by decide +kernel

theorem case4BRange4Part1 :
    case4RangeCheck (case4BBatchEntryOK 4) 4 4 = true := by decide +kernel

theorem case4BRange4Part2 :
    case4RangeCheck (case4BBatchEntryOK 4) 8 4 = true := by decide +kernel

theorem case4BRange4Part3 :
    case4RangeCheck (case4BBatchEntryOK 4) 12 4 = true := by decide +kernel

theorem case4BRange4Part4 :
    case4RangeCheck (case4BBatchEntryOK 4) 16 4 = true := by decide +kernel

theorem case4BRange4Part5 :
    case4RangeCheck (case4BBatchEntryOK 4) 20 4 = true := by decide +kernel

theorem case4BRange4Part6 :
    case4RangeCheck (case4BBatchEntryOK 4) 24 4 = true := by decide +kernel

theorem case4BRangeAll4Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 4) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 4) 0 4 4 case4BRange4Part0 case4BRange4Part1

theorem case4BRangeAll4Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 4) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 4) 0 8 4 case4BRangeAll4Prefix8 case4BRange4Part2

theorem case4BRangeAll4Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 4) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 4) 0 12 4 case4BRangeAll4Prefix12 case4BRange4Part3

theorem case4BRangeAll4Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 4) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 4) 0 16 4 case4BRangeAll4Prefix16 case4BRange4Part4

theorem case4BRangeAll4Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 4) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 4) 0 20 4 case4BRangeAll4Prefix20 case4BRange4Part5

theorem case4BRangeAll4 :
    case4RangeCheck (case4BBatchEntryOK 4) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 4) 0 24 4 case4BRangeAll4Prefix24 case4BRange4Part6

theorem case4BBatchValid4 : (case4BBatch 4).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 4 28 case4BBatchLength4 case4BRangeAll4

theorem case4BEntryMem112 : case4BEntry112 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem113 : case4BEntry113 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem114 : case4BEntry114 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem115 : case4BEntry115 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem116 : case4BEntry116 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem117 : case4BEntry117 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem118 : case4BEntry118 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem119 : case4BEntry119 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem120 : case4BEntry120 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem121 : case4BEntry121 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem122 : case4BEntry122 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem123 : case4BEntry123 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem124 : case4BEntry124 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem125 : case4BEntry125 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem126 : case4BEntry126 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem127 : case4BEntry127 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem128 : case4BEntry128 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem129 : case4BEntry129 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem130 : case4BEntry130 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem131 : case4BEntry131 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem132 : case4BEntry132 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem133 : case4BEntry133 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem134 : case4BEntry134 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem135 : case4BEntry135 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem136 : case4BEntry136 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem137 : case4BEntry137 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem138 : case4BEntry138 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BEntryMem139 : case4BEntry139 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case4BBatchLength5 : (case4BBatch 5).length = 28 := by decide

theorem case4BRange5Part0 :
    case4RangeCheck (case4BBatchEntryOK 5) 0 4 = true := by decide +kernel

theorem case4BRange5Part1 :
    case4RangeCheck (case4BBatchEntryOK 5) 4 4 = true := by decide +kernel

theorem case4BRange5Part2 :
    case4RangeCheck (case4BBatchEntryOK 5) 8 4 = true := by decide +kernel

theorem case4BRange5Part3 :
    case4RangeCheck (case4BBatchEntryOK 5) 12 4 = true := by decide +kernel

theorem case4BRange5Part4 :
    case4RangeCheck (case4BBatchEntryOK 5) 16 4 = true := by decide +kernel

theorem case4BRange5Part5 :
    case4RangeCheck (case4BBatchEntryOK 5) 20 4 = true := by decide +kernel

theorem case4BRange5Part6 :
    case4RangeCheck (case4BBatchEntryOK 5) 24 4 = true := by decide +kernel

theorem case4BRangeAll5Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 5) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 5) 0 4 4 case4BRange5Part0 case4BRange5Part1

theorem case4BRangeAll5Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 5) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 5) 0 8 4 case4BRangeAll5Prefix8 case4BRange5Part2

theorem case4BRangeAll5Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 5) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 5) 0 12 4 case4BRangeAll5Prefix12 case4BRange5Part3

theorem case4BRangeAll5Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 5) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 5) 0 16 4 case4BRangeAll5Prefix16 case4BRange5Part4

theorem case4BRangeAll5Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 5) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 5) 0 20 4 case4BRangeAll5Prefix20 case4BRange5Part5

theorem case4BRangeAll5 :
    case4RangeCheck (case4BBatchEntryOK 5) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 5) 0 24 4 case4BRangeAll5Prefix24 case4BRange5Part6

theorem case4BBatchValid5 : (case4BBatch 5).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 5 28 case4BBatchLength5 case4BRangeAll5

theorem case4BEntryMem140 : case4BEntry140 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem141 : case4BEntry141 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem142 : case4BEntry142 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem143 : case4BEntry143 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem144 : case4BEntry144 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem145 : case4BEntry145 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem146 : case4BEntry146 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem147 : case4BEntry147 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem148 : case4BEntry148 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem149 : case4BEntry149 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem150 : case4BEntry150 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem151 : case4BEntry151 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem152 : case4BEntry152 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem153 : case4BEntry153 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem154 : case4BEntry154 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem155 : case4BEntry155 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem156 : case4BEntry156 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem157 : case4BEntry157 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem158 : case4BEntry158 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem159 : case4BEntry159 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem160 : case4BEntry160 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem161 : case4BEntry161 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem162 : case4BEntry162 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem163 : case4BEntry163 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem164 : case4BEntry164 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem165 : case4BEntry165 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem166 : case4BEntry166 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case4BEntryMem167 : case4BEntry167 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
