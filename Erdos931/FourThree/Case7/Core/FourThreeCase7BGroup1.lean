module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BBatchLength3 : (case7BBatch 3).length = 28 := by decide

theorem case7BRange3Part0 :
    case7RangeCheck (case7BBatchEntryOK 3) 0 4 = true := by decide +kernel

theorem case7BRange3Part1 :
    case7RangeCheck (case7BBatchEntryOK 3) 4 4 = true := by decide +kernel

theorem case7BRange3Part2 :
    case7RangeCheck (case7BBatchEntryOK 3) 8 4 = true := by decide +kernel

theorem case7BRange3Part3 :
    case7RangeCheck (case7BBatchEntryOK 3) 12 4 = true := by decide +kernel

theorem case7BRange3Part4 :
    case7RangeCheck (case7BBatchEntryOK 3) 16 4 = true := by decide +kernel

theorem case7BRange3Part5 :
    case7RangeCheck (case7BBatchEntryOK 3) 20 4 = true := by decide +kernel

theorem case7BRange3Part6 :
    case7RangeCheck (case7BBatchEntryOK 3) 24 4 = true := by decide +kernel

theorem case7BRangeAll3Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 3) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 3) 0 4 4 case7BRange3Part0 case7BRange3Part1

theorem case7BRangeAll3Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 3) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 3) 0 8 4 case7BRangeAll3Prefix8 case7BRange3Part2

theorem case7BRangeAll3Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 3) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 3) 0 12 4 case7BRangeAll3Prefix12 case7BRange3Part3

theorem case7BRangeAll3Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 3) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 3) 0 16 4 case7BRangeAll3Prefix16 case7BRange3Part4

theorem case7BRangeAll3Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 3) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 3) 0 20 4 case7BRangeAll3Prefix20 case7BRange3Part5

theorem case7BRangeAll3 :
    case7RangeCheck (case7BBatchEntryOK 3) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 3) 0 24 4 case7BRangeAll3Prefix24 case7BRange3Part6

theorem case7BBatchValid3 : (case7BBatch 3).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 3 28 case7BBatchLength3 case7BRangeAll3

theorem case7BEntryMem84 : case7BEntry84 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem85 : case7BEntry85 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem86 : case7BEntry86 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem87 : case7BEntry87 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem88 : case7BEntry88 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem89 : case7BEntry89 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem90 : case7BEntry90 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem91 : case7BEntry91 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem92 : case7BEntry92 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem93 : case7BEntry93 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem94 : case7BEntry94 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem95 : case7BEntry95 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem96 : case7BEntry96 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem97 : case7BEntry97 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem98 : case7BEntry98 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem99 : case7BEntry99 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem100 : case7BEntry100 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem101 : case7BEntry101 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem102 : case7BEntry102 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem103 : case7BEntry103 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem104 : case7BEntry104 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem105 : case7BEntry105 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem106 : case7BEntry106 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem107 : case7BEntry107 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem108 : case7BEntry108 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem109 : case7BEntry109 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem110 : case7BEntry110 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BEntryMem111 : case7BEntry111 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨3, by decide, by decide +kernel⟩

theorem case7BBatchLength4 : (case7BBatch 4).length = 28 := by decide

theorem case7BRange4Part0 :
    case7RangeCheck (case7BBatchEntryOK 4) 0 4 = true := by decide +kernel

theorem case7BRange4Part1 :
    case7RangeCheck (case7BBatchEntryOK 4) 4 4 = true := by decide +kernel

theorem case7BRange4Part2 :
    case7RangeCheck (case7BBatchEntryOK 4) 8 4 = true := by decide +kernel

theorem case7BRange4Part3 :
    case7RangeCheck (case7BBatchEntryOK 4) 12 4 = true := by decide +kernel

theorem case7BRange4Part4 :
    case7RangeCheck (case7BBatchEntryOK 4) 16 4 = true := by decide +kernel

theorem case7BRange4Part5 :
    case7RangeCheck (case7BBatchEntryOK 4) 20 4 = true := by decide +kernel

theorem case7BRange4Part6 :
    case7RangeCheck (case7BBatchEntryOK 4) 24 4 = true := by decide +kernel

theorem case7BRangeAll4Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 4) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 4) 0 4 4 case7BRange4Part0 case7BRange4Part1

theorem case7BRangeAll4Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 4) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 4) 0 8 4 case7BRangeAll4Prefix8 case7BRange4Part2

theorem case7BRangeAll4Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 4) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 4) 0 12 4 case7BRangeAll4Prefix12 case7BRange4Part3

theorem case7BRangeAll4Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 4) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 4) 0 16 4 case7BRangeAll4Prefix16 case7BRange4Part4

theorem case7BRangeAll4Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 4) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 4) 0 20 4 case7BRangeAll4Prefix20 case7BRange4Part5

theorem case7BRangeAll4 :
    case7RangeCheck (case7BBatchEntryOK 4) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 4) 0 24 4 case7BRangeAll4Prefix24 case7BRange4Part6

theorem case7BBatchValid4 : (case7BBatch 4).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 4 28 case7BBatchLength4 case7BRangeAll4

theorem case7BEntryMem112 : case7BEntry112 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem113 : case7BEntry113 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem114 : case7BEntry114 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem115 : case7BEntry115 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem116 : case7BEntry116 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem117 : case7BEntry117 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem118 : case7BEntry118 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem119 : case7BEntry119 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem120 : case7BEntry120 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem121 : case7BEntry121 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem122 : case7BEntry122 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem123 : case7BEntry123 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem124 : case7BEntry124 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem125 : case7BEntry125 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem126 : case7BEntry126 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem127 : case7BEntry127 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem128 : case7BEntry128 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem129 : case7BEntry129 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem130 : case7BEntry130 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem131 : case7BEntry131 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem132 : case7BEntry132 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem133 : case7BEntry133 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem134 : case7BEntry134 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem135 : case7BEntry135 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem136 : case7BEntry136 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem137 : case7BEntry137 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem138 : case7BEntry138 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BEntryMem139 : case7BEntry139 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨4, by decide, by decide +kernel⟩

theorem case7BBatchLength5 : (case7BBatch 5).length = 28 := by decide

theorem case7BRange5Part0 :
    case7RangeCheck (case7BBatchEntryOK 5) 0 4 = true := by decide +kernel

theorem case7BRange5Part1 :
    case7RangeCheck (case7BBatchEntryOK 5) 4 4 = true := by decide +kernel

theorem case7BRange5Part2 :
    case7RangeCheck (case7BBatchEntryOK 5) 8 4 = true := by decide +kernel

theorem case7BRange5Part3 :
    case7RangeCheck (case7BBatchEntryOK 5) 12 4 = true := by decide +kernel

theorem case7BRange5Part4 :
    case7RangeCheck (case7BBatchEntryOK 5) 16 4 = true := by decide +kernel

theorem case7BRange5Part5 :
    case7RangeCheck (case7BBatchEntryOK 5) 20 4 = true := by decide +kernel

theorem case7BRange5Part6 :
    case7RangeCheck (case7BBatchEntryOK 5) 24 4 = true := by decide +kernel

theorem case7BRangeAll5Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 5) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 5) 0 4 4 case7BRange5Part0 case7BRange5Part1

theorem case7BRangeAll5Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 5) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 5) 0 8 4 case7BRangeAll5Prefix8 case7BRange5Part2

theorem case7BRangeAll5Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 5) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 5) 0 12 4 case7BRangeAll5Prefix12 case7BRange5Part3

theorem case7BRangeAll5Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 5) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 5) 0 16 4 case7BRangeAll5Prefix16 case7BRange5Part4

theorem case7BRangeAll5Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 5) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 5) 0 20 4 case7BRangeAll5Prefix20 case7BRange5Part5

theorem case7BRangeAll5 :
    case7RangeCheck (case7BBatchEntryOK 5) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 5) 0 24 4 case7BRangeAll5Prefix24 case7BRange5Part6

theorem case7BBatchValid5 : (case7BBatch 5).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 5 28 case7BBatchLength5 case7BRangeAll5

theorem case7BEntryMem140 : case7BEntry140 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem141 : case7BEntry141 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem142 : case7BEntry142 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem143 : case7BEntry143 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem144 : case7BEntry144 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem145 : case7BEntry145 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem146 : case7BEntry146 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem147 : case7BEntry147 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem148 : case7BEntry148 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem149 : case7BEntry149 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem150 : case7BEntry150 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem151 : case7BEntry151 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem152 : case7BEntry152 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem153 : case7BEntry153 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem154 : case7BEntry154 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem155 : case7BEntry155 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem156 : case7BEntry156 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem157 : case7BEntry157 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem158 : case7BEntry158 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem159 : case7BEntry159 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem160 : case7BEntry160 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem161 : case7BEntry161 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem162 : case7BEntry162 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem163 : case7BEntry163 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem164 : case7BEntry164 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem165 : case7BEntry165 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem166 : case7BEntry166 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

theorem case7BEntryMem167 : case7BEntry167 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨5, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
