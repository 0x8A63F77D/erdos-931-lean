module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BBatchLength0 : (case4BBatch 0).length = 28 := by decide

theorem case4BRange0Part0 :
    case4RangeCheck (case4BBatchEntryOK 0) 0 4 = true := by decide +kernel

theorem case4BRange0Part1 :
    case4RangeCheck (case4BBatchEntryOK 0) 4 4 = true := by decide +kernel

theorem case4BRange0Part2 :
    case4RangeCheck (case4BBatchEntryOK 0) 8 4 = true := by decide +kernel

theorem case4BRange0Part3 :
    case4RangeCheck (case4BBatchEntryOK 0) 12 4 = true := by decide +kernel

theorem case4BRange0Part4 :
    case4RangeCheck (case4BBatchEntryOK 0) 16 4 = true := by decide +kernel

theorem case4BRange0Part5 :
    case4RangeCheck (case4BBatchEntryOK 0) 20 4 = true := by decide +kernel

theorem case4BRange0Part6 :
    case4RangeCheck (case4BBatchEntryOK 0) 24 4 = true := by decide +kernel

theorem case4BRangeAll0Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 0) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 0) 0 4 4 case4BRange0Part0 case4BRange0Part1

theorem case4BRangeAll0Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 0) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 0) 0 8 4 case4BRangeAll0Prefix8 case4BRange0Part2

theorem case4BRangeAll0Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 0) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 0) 0 12 4 case4BRangeAll0Prefix12 case4BRange0Part3

theorem case4BRangeAll0Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 0) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 0) 0 16 4 case4BRangeAll0Prefix16 case4BRange0Part4

theorem case4BRangeAll0Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 0) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 0) 0 20 4 case4BRangeAll0Prefix20 case4BRange0Part5

theorem case4BRangeAll0 :
    case4RangeCheck (case4BBatchEntryOK 0) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 0) 0 24 4 case4BRangeAll0Prefix24 case4BRange0Part6

theorem case4BBatchValid0 : (case4BBatch 0).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 0 28 case4BBatchLength0 case4BRangeAll0

theorem case4BEntryMem0 : case4BEntry0 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem1 : case4BEntry1 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem2 : case4BEntry2 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem3 : case4BEntry3 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem4 : case4BEntry4 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem5 : case4BEntry5 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem6 : case4BEntry6 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem7 : case4BEntry7 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem8 : case4BEntry8 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem9 : case4BEntry9 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem10 : case4BEntry10 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem11 : case4BEntry11 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem12 : case4BEntry12 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem13 : case4BEntry13 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem14 : case4BEntry14 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem15 : case4BEntry15 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem16 : case4BEntry16 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem17 : case4BEntry17 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem18 : case4BEntry18 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem19 : case4BEntry19 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem20 : case4BEntry20 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem21 : case4BEntry21 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem22 : case4BEntry22 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem23 : case4BEntry23 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem24 : case4BEntry24 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem25 : case4BEntry25 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem26 : case4BEntry26 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BEntryMem27 : case4BEntry27 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case4BBatchLength1 : (case4BBatch 1).length = 28 := by decide

theorem case4BRange1Part0 :
    case4RangeCheck (case4BBatchEntryOK 1) 0 4 = true := by decide +kernel

theorem case4BRange1Part1 :
    case4RangeCheck (case4BBatchEntryOK 1) 4 4 = true := by decide +kernel

theorem case4BRange1Part2 :
    case4RangeCheck (case4BBatchEntryOK 1) 8 4 = true := by decide +kernel

theorem case4BRange1Part3 :
    case4RangeCheck (case4BBatchEntryOK 1) 12 4 = true := by decide +kernel

theorem case4BRange1Part4 :
    case4RangeCheck (case4BBatchEntryOK 1) 16 4 = true := by decide +kernel

theorem case4BRange1Part5 :
    case4RangeCheck (case4BBatchEntryOK 1) 20 4 = true := by decide +kernel

theorem case4BRange1Part6 :
    case4RangeCheck (case4BBatchEntryOK 1) 24 4 = true := by decide +kernel

theorem case4BRangeAll1Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 1) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 1) 0 4 4 case4BRange1Part0 case4BRange1Part1

theorem case4BRangeAll1Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 1) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 1) 0 8 4 case4BRangeAll1Prefix8 case4BRange1Part2

theorem case4BRangeAll1Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 1) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 1) 0 12 4 case4BRangeAll1Prefix12 case4BRange1Part3

theorem case4BRangeAll1Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 1) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 1) 0 16 4 case4BRangeAll1Prefix16 case4BRange1Part4

theorem case4BRangeAll1Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 1) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 1) 0 20 4 case4BRangeAll1Prefix20 case4BRange1Part5

theorem case4BRangeAll1 :
    case4RangeCheck (case4BBatchEntryOK 1) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 1) 0 24 4 case4BRangeAll1Prefix24 case4BRange1Part6

theorem case4BBatchValid1 : (case4BBatch 1).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 1 28 case4BBatchLength1 case4BRangeAll1

theorem case4BEntryMem28 : case4BEntry28 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem29 : case4BEntry29 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem30 : case4BEntry30 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem31 : case4BEntry31 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem32 : case4BEntry32 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem33 : case4BEntry33 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem34 : case4BEntry34 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem35 : case4BEntry35 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem36 : case4BEntry36 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem37 : case4BEntry37 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem38 : case4BEntry38 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem39 : case4BEntry39 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem40 : case4BEntry40 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem41 : case4BEntry41 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem42 : case4BEntry42 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem43 : case4BEntry43 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem44 : case4BEntry44 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem45 : case4BEntry45 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem46 : case4BEntry46 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem47 : case4BEntry47 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem48 : case4BEntry48 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem49 : case4BEntry49 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem50 : case4BEntry50 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem51 : case4BEntry51 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem52 : case4BEntry52 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem53 : case4BEntry53 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem54 : case4BEntry54 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BEntryMem55 : case4BEntry55 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case4BBatchLength2 : (case4BBatch 2).length = 28 := by decide

theorem case4BRange2Part0 :
    case4RangeCheck (case4BBatchEntryOK 2) 0 4 = true := by decide +kernel

theorem case4BRange2Part1 :
    case4RangeCheck (case4BBatchEntryOK 2) 4 4 = true := by decide +kernel

theorem case4BRange2Part2 :
    case4RangeCheck (case4BBatchEntryOK 2) 8 4 = true := by decide +kernel

theorem case4BRange2Part3 :
    case4RangeCheck (case4BBatchEntryOK 2) 12 4 = true := by decide +kernel

theorem case4BRange2Part4 :
    case4RangeCheck (case4BBatchEntryOK 2) 16 4 = true := by decide +kernel

theorem case4BRange2Part5 :
    case4RangeCheck (case4BBatchEntryOK 2) 20 4 = true := by decide +kernel

theorem case4BRange2Part6 :
    case4RangeCheck (case4BBatchEntryOK 2) 24 4 = true := by decide +kernel

theorem case4BRangeAll2Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 2) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 2) 0 4 4 case4BRange2Part0 case4BRange2Part1

theorem case4BRangeAll2Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 2) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 2) 0 8 4 case4BRangeAll2Prefix8 case4BRange2Part2

theorem case4BRangeAll2Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 2) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 2) 0 12 4 case4BRangeAll2Prefix12 case4BRange2Part3

theorem case4BRangeAll2Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 2) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 2) 0 16 4 case4BRangeAll2Prefix16 case4BRange2Part4

theorem case4BRangeAll2Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 2) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 2) 0 20 4 case4BRangeAll2Prefix20 case4BRange2Part5

theorem case4BRangeAll2 :
    case4RangeCheck (case4BBatchEntryOK 2) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 2) 0 24 4 case4BRangeAll2Prefix24 case4BRange2Part6

theorem case4BBatchValid2 : (case4BBatch 2).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 2 28 case4BBatchLength2 case4BRangeAll2

theorem case4BEntryMem56 : case4BEntry56 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem57 : case4BEntry57 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem58 : case4BEntry58 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem59 : case4BEntry59 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem60 : case4BEntry60 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem61 : case4BEntry61 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem62 : case4BEntry62 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem63 : case4BEntry63 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem64 : case4BEntry64 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem65 : case4BEntry65 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem66 : case4BEntry66 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem67 : case4BEntry67 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem68 : case4BEntry68 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem69 : case4BEntry69 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem70 : case4BEntry70 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem71 : case4BEntry71 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem72 : case4BEntry72 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem73 : case4BEntry73 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem74 : case4BEntry74 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem75 : case4BEntry75 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem76 : case4BEntry76 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem77 : case4BEntry77 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem78 : case4BEntry78 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem79 : case4BEntry79 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem80 : case4BEntry80 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem81 : case4BEntry81 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem82 : case4BEntry82 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case4BEntryMem83 : case4BEntry83 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
