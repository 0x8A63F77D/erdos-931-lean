module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BBatchLength0 : (case5BBatch 0).length = 28 := by decide

theorem case5BRange0Part0 :
    case5RangeCheck (case5BBatchEntryOK 0) 0 4 = true := by decide +kernel

theorem case5BRange0Part1 :
    case5RangeCheck (case5BBatchEntryOK 0) 4 4 = true := by decide +kernel

theorem case5BRange0Part2 :
    case5RangeCheck (case5BBatchEntryOK 0) 8 4 = true := by decide +kernel

theorem case5BRange0Part3 :
    case5RangeCheck (case5BBatchEntryOK 0) 12 4 = true := by decide +kernel

theorem case5BRange0Part4 :
    case5RangeCheck (case5BBatchEntryOK 0) 16 4 = true := by decide +kernel

theorem case5BRange0Part5 :
    case5RangeCheck (case5BBatchEntryOK 0) 20 4 = true := by decide +kernel

theorem case5BRange0Part6 :
    case5RangeCheck (case5BBatchEntryOK 0) 24 4 = true := by decide +kernel

theorem case5BRangeAll0Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 0) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 0) 0 4 4 case5BRange0Part0 case5BRange0Part1

theorem case5BRangeAll0Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 0) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 0) 0 8 4 case5BRangeAll0Prefix8 case5BRange0Part2

theorem case5BRangeAll0Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 0) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 0) 0 12 4 case5BRangeAll0Prefix12 case5BRange0Part3

theorem case5BRangeAll0Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 0) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 0) 0 16 4 case5BRangeAll0Prefix16 case5BRange0Part4

theorem case5BRangeAll0Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 0) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 0) 0 20 4 case5BRangeAll0Prefix20 case5BRange0Part5

theorem case5BRangeAll0 :
    case5RangeCheck (case5BBatchEntryOK 0) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 0) 0 24 4 case5BRangeAll0Prefix24 case5BRange0Part6

theorem case5BBatchValid0 : (case5BBatch 0).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 0 28 case5BBatchLength0 case5BRangeAll0

theorem case5BEntryMem0 : case5BEntry0 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem1 : case5BEntry1 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem2 : case5BEntry2 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem3 : case5BEntry3 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem4 : case5BEntry4 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem5 : case5BEntry5 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem6 : case5BEntry6 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem7 : case5BEntry7 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem8 : case5BEntry8 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem9 : case5BEntry9 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem10 : case5BEntry10 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem11 : case5BEntry11 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem12 : case5BEntry12 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem13 : case5BEntry13 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem14 : case5BEntry14 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem15 : case5BEntry15 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem16 : case5BEntry16 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem17 : case5BEntry17 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem18 : case5BEntry18 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem19 : case5BEntry19 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem20 : case5BEntry20 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem21 : case5BEntry21 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem22 : case5BEntry22 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem23 : case5BEntry23 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem24 : case5BEntry24 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem25 : case5BEntry25 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem26 : case5BEntry26 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BEntryMem27 : case5BEntry27 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case5BBatchLength1 : (case5BBatch 1).length = 28 := by decide

theorem case5BRange1Part0 :
    case5RangeCheck (case5BBatchEntryOK 1) 0 4 = true := by decide +kernel

theorem case5BRange1Part1 :
    case5RangeCheck (case5BBatchEntryOK 1) 4 4 = true := by decide +kernel

theorem case5BRange1Part2 :
    case5RangeCheck (case5BBatchEntryOK 1) 8 4 = true := by decide +kernel

theorem case5BRange1Part3 :
    case5RangeCheck (case5BBatchEntryOK 1) 12 4 = true := by decide +kernel

theorem case5BRange1Part4 :
    case5RangeCheck (case5BBatchEntryOK 1) 16 4 = true := by decide +kernel

theorem case5BRange1Part5 :
    case5RangeCheck (case5BBatchEntryOK 1) 20 4 = true := by decide +kernel

theorem case5BRange1Part6 :
    case5RangeCheck (case5BBatchEntryOK 1) 24 4 = true := by decide +kernel

theorem case5BRangeAll1Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 1) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 1) 0 4 4 case5BRange1Part0 case5BRange1Part1

theorem case5BRangeAll1Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 1) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 1) 0 8 4 case5BRangeAll1Prefix8 case5BRange1Part2

theorem case5BRangeAll1Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 1) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 1) 0 12 4 case5BRangeAll1Prefix12 case5BRange1Part3

theorem case5BRangeAll1Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 1) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 1) 0 16 4 case5BRangeAll1Prefix16 case5BRange1Part4

theorem case5BRangeAll1Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 1) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 1) 0 20 4 case5BRangeAll1Prefix20 case5BRange1Part5

theorem case5BRangeAll1 :
    case5RangeCheck (case5BBatchEntryOK 1) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 1) 0 24 4 case5BRangeAll1Prefix24 case5BRange1Part6

theorem case5BBatchValid1 : (case5BBatch 1).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 1 28 case5BBatchLength1 case5BRangeAll1

theorem case5BEntryMem28 : case5BEntry28 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem29 : case5BEntry29 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem30 : case5BEntry30 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem31 : case5BEntry31 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem32 : case5BEntry32 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem33 : case5BEntry33 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem34 : case5BEntry34 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem35 : case5BEntry35 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem36 : case5BEntry36 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem37 : case5BEntry37 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem38 : case5BEntry38 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem39 : case5BEntry39 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem40 : case5BEntry40 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem41 : case5BEntry41 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem42 : case5BEntry42 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem43 : case5BEntry43 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem44 : case5BEntry44 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem45 : case5BEntry45 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem46 : case5BEntry46 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem47 : case5BEntry47 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem48 : case5BEntry48 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem49 : case5BEntry49 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem50 : case5BEntry50 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem51 : case5BEntry51 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem52 : case5BEntry52 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem53 : case5BEntry53 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem54 : case5BEntry54 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BEntryMem55 : case5BEntry55 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case5BBatchLength2 : (case5BBatch 2).length = 28 := by decide

theorem case5BRange2Part0 :
    case5RangeCheck (case5BBatchEntryOK 2) 0 4 = true := by decide +kernel

theorem case5BRange2Part1 :
    case5RangeCheck (case5BBatchEntryOK 2) 4 4 = true := by decide +kernel

theorem case5BRange2Part2 :
    case5RangeCheck (case5BBatchEntryOK 2) 8 4 = true := by decide +kernel

theorem case5BRange2Part3 :
    case5RangeCheck (case5BBatchEntryOK 2) 12 4 = true := by decide +kernel

theorem case5BRange2Part4 :
    case5RangeCheck (case5BBatchEntryOK 2) 16 4 = true := by decide +kernel

theorem case5BRange2Part5 :
    case5RangeCheck (case5BBatchEntryOK 2) 20 4 = true := by decide +kernel

theorem case5BRange2Part6 :
    case5RangeCheck (case5BBatchEntryOK 2) 24 4 = true := by decide +kernel

theorem case5BRangeAll2Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 2) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 2) 0 4 4 case5BRange2Part0 case5BRange2Part1

theorem case5BRangeAll2Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 2) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 2) 0 8 4 case5BRangeAll2Prefix8 case5BRange2Part2

theorem case5BRangeAll2Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 2) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 2) 0 12 4 case5BRangeAll2Prefix12 case5BRange2Part3

theorem case5BRangeAll2Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 2) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 2) 0 16 4 case5BRangeAll2Prefix16 case5BRange2Part4

theorem case5BRangeAll2Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 2) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 2) 0 20 4 case5BRangeAll2Prefix20 case5BRange2Part5

theorem case5BRangeAll2 :
    case5RangeCheck (case5BBatchEntryOK 2) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 2) 0 24 4 case5BRangeAll2Prefix24 case5BRange2Part6

theorem case5BBatchValid2 : (case5BBatch 2).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 2 28 case5BBatchLength2 case5BRangeAll2

theorem case5BEntryMem56 : case5BEntry56 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem57 : case5BEntry57 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem58 : case5BEntry58 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem59 : case5BEntry59 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem60 : case5BEntry60 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem61 : case5BEntry61 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem62 : case5BEntry62 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem63 : case5BEntry63 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem64 : case5BEntry64 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem65 : case5BEntry65 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem66 : case5BEntry66 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem67 : case5BEntry67 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem68 : case5BEntry68 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem69 : case5BEntry69 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem70 : case5BEntry70 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem71 : case5BEntry71 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem72 : case5BEntry72 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem73 : case5BEntry73 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem74 : case5BEntry74 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem75 : case5BEntry75 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem76 : case5BEntry76 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem77 : case5BEntry77 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem78 : case5BEntry78 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem79 : case5BEntry79 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem80 : case5BEntry80 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem81 : case5BEntry81 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem82 : case5BEntry82 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case5BEntryMem83 : case5BEntry83 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
