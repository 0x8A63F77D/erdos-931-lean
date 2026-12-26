module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BBatchLength0 : (case7BBatch 0).length = 28 := by decide

theorem case7BRange0Part0 :
    case7RangeCheck (case7BBatchEntryOK 0) 0 4 = true := by decide +kernel

theorem case7BRange0Part1 :
    case7RangeCheck (case7BBatchEntryOK 0) 4 4 = true := by decide +kernel

theorem case7BRange0Part2 :
    case7RangeCheck (case7BBatchEntryOK 0) 8 4 = true := by decide +kernel

theorem case7BRange0Part3 :
    case7RangeCheck (case7BBatchEntryOK 0) 12 4 = true := by decide +kernel

theorem case7BRange0Part4 :
    case7RangeCheck (case7BBatchEntryOK 0) 16 4 = true := by decide +kernel

theorem case7BRange0Part5 :
    case7RangeCheck (case7BBatchEntryOK 0) 20 4 = true := by decide +kernel

theorem case7BRange0Part6 :
    case7RangeCheck (case7BBatchEntryOK 0) 24 4 = true := by decide +kernel

theorem case7BRangeAll0Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 0) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 0) 0 4 4 case7BRange0Part0 case7BRange0Part1

theorem case7BRangeAll0Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 0) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 0) 0 8 4 case7BRangeAll0Prefix8 case7BRange0Part2

theorem case7BRangeAll0Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 0) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 0) 0 12 4 case7BRangeAll0Prefix12 case7BRange0Part3

theorem case7BRangeAll0Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 0) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 0) 0 16 4 case7BRangeAll0Prefix16 case7BRange0Part4

theorem case7BRangeAll0Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 0) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 0) 0 20 4 case7BRangeAll0Prefix20 case7BRange0Part5

theorem case7BRangeAll0 :
    case7RangeCheck (case7BBatchEntryOK 0) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 0) 0 24 4 case7BRangeAll0Prefix24 case7BRange0Part6

theorem case7BBatchValid0 : (case7BBatch 0).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 0 28 case7BBatchLength0 case7BRangeAll0

theorem case7BEntryMem0 : case7BEntry0 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem1 : case7BEntry1 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem2 : case7BEntry2 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem3 : case7BEntry3 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem4 : case7BEntry4 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem5 : case7BEntry5 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem6 : case7BEntry6 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem7 : case7BEntry7 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem8 : case7BEntry8 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem9 : case7BEntry9 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem10 : case7BEntry10 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem11 : case7BEntry11 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem12 : case7BEntry12 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem13 : case7BEntry13 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem14 : case7BEntry14 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem15 : case7BEntry15 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem16 : case7BEntry16 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem17 : case7BEntry17 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem18 : case7BEntry18 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem19 : case7BEntry19 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem20 : case7BEntry20 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem21 : case7BEntry21 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem22 : case7BEntry22 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem23 : case7BEntry23 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem24 : case7BEntry24 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem25 : case7BEntry25 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem26 : case7BEntry26 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BEntryMem27 : case7BEntry27 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨0, by decide, by decide +kernel⟩

theorem case7BBatchLength1 : (case7BBatch 1).length = 28 := by decide

theorem case7BRange1Part0 :
    case7RangeCheck (case7BBatchEntryOK 1) 0 4 = true := by decide +kernel

theorem case7BRange1Part1 :
    case7RangeCheck (case7BBatchEntryOK 1) 4 4 = true := by decide +kernel

theorem case7BRange1Part2 :
    case7RangeCheck (case7BBatchEntryOK 1) 8 4 = true := by decide +kernel

theorem case7BRange1Part3 :
    case7RangeCheck (case7BBatchEntryOK 1) 12 4 = true := by decide +kernel

theorem case7BRange1Part4 :
    case7RangeCheck (case7BBatchEntryOK 1) 16 4 = true := by decide +kernel

theorem case7BRange1Part5 :
    case7RangeCheck (case7BBatchEntryOK 1) 20 4 = true := by decide +kernel

theorem case7BRange1Part6 :
    case7RangeCheck (case7BBatchEntryOK 1) 24 4 = true := by decide +kernel

theorem case7BRangeAll1Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 1) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 1) 0 4 4 case7BRange1Part0 case7BRange1Part1

theorem case7BRangeAll1Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 1) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 1) 0 8 4 case7BRangeAll1Prefix8 case7BRange1Part2

theorem case7BRangeAll1Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 1) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 1) 0 12 4 case7BRangeAll1Prefix12 case7BRange1Part3

theorem case7BRangeAll1Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 1) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 1) 0 16 4 case7BRangeAll1Prefix16 case7BRange1Part4

theorem case7BRangeAll1Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 1) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 1) 0 20 4 case7BRangeAll1Prefix20 case7BRange1Part5

theorem case7BRangeAll1 :
    case7RangeCheck (case7BBatchEntryOK 1) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 1) 0 24 4 case7BRangeAll1Prefix24 case7BRange1Part6

theorem case7BBatchValid1 : (case7BBatch 1).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 1 28 case7BBatchLength1 case7BRangeAll1

theorem case7BEntryMem28 : case7BEntry28 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem29 : case7BEntry29 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem30 : case7BEntry30 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem31 : case7BEntry31 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem32 : case7BEntry32 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem33 : case7BEntry33 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem34 : case7BEntry34 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem35 : case7BEntry35 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem36 : case7BEntry36 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem37 : case7BEntry37 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem38 : case7BEntry38 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem39 : case7BEntry39 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem40 : case7BEntry40 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem41 : case7BEntry41 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem42 : case7BEntry42 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem43 : case7BEntry43 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem44 : case7BEntry44 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem45 : case7BEntry45 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem46 : case7BEntry46 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem47 : case7BEntry47 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem48 : case7BEntry48 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem49 : case7BEntry49 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem50 : case7BEntry50 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem51 : case7BEntry51 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem52 : case7BEntry52 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem53 : case7BEntry53 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem54 : case7BEntry54 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BEntryMem55 : case7BEntry55 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨1, by decide, by decide +kernel⟩

theorem case7BBatchLength2 : (case7BBatch 2).length = 28 := by decide

theorem case7BRange2Part0 :
    case7RangeCheck (case7BBatchEntryOK 2) 0 4 = true := by decide +kernel

theorem case7BRange2Part1 :
    case7RangeCheck (case7BBatchEntryOK 2) 4 4 = true := by decide +kernel

theorem case7BRange2Part2 :
    case7RangeCheck (case7BBatchEntryOK 2) 8 4 = true := by decide +kernel

theorem case7BRange2Part3 :
    case7RangeCheck (case7BBatchEntryOK 2) 12 4 = true := by decide +kernel

theorem case7BRange2Part4 :
    case7RangeCheck (case7BBatchEntryOK 2) 16 4 = true := by decide +kernel

theorem case7BRange2Part5 :
    case7RangeCheck (case7BBatchEntryOK 2) 20 4 = true := by decide +kernel

theorem case7BRange2Part6 :
    case7RangeCheck (case7BBatchEntryOK 2) 24 4 = true := by decide +kernel

theorem case7BRangeAll2Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 2) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 2) 0 4 4 case7BRange2Part0 case7BRange2Part1

theorem case7BRangeAll2Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 2) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 2) 0 8 4 case7BRangeAll2Prefix8 case7BRange2Part2

theorem case7BRangeAll2Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 2) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 2) 0 12 4 case7BRangeAll2Prefix12 case7BRange2Part3

theorem case7BRangeAll2Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 2) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 2) 0 16 4 case7BRangeAll2Prefix16 case7BRange2Part4

theorem case7BRangeAll2Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 2) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 2) 0 20 4 case7BRangeAll2Prefix20 case7BRange2Part5

theorem case7BRangeAll2 :
    case7RangeCheck (case7BBatchEntryOK 2) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 2) 0 24 4 case7BRangeAll2Prefix24 case7BRange2Part6

theorem case7BBatchValid2 : (case7BBatch 2).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 2 28 case7BBatchLength2 case7BRangeAll2

theorem case7BEntryMem56 : case7BEntry56 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem57 : case7BEntry57 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem58 : case7BEntry58 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem59 : case7BEntry59 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem60 : case7BEntry60 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem61 : case7BEntry61 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem62 : case7BEntry62 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem63 : case7BEntry63 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem64 : case7BEntry64 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem65 : case7BEntry65 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem66 : case7BEntry66 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem67 : case7BEntry67 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem68 : case7BEntry68 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem69 : case7BEntry69 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem70 : case7BEntry70 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem71 : case7BEntry71 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem72 : case7BEntry72 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem73 : case7BEntry73 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem74 : case7BEntry74 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem75 : case7BEntry75 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem76 : case7BEntry76 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem77 : case7BEntry77 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem78 : case7BEntry78 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem79 : case7BEntry79 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem80 : case7BEntry80 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem81 : case7BEntry81 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem82 : case7BEntry82 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

theorem case7BEntryMem83 : case7BEntry83 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨2, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
