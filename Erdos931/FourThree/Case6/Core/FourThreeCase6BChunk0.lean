module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength0 : (case6BBatch 0).length = 28 := by decide

theorem case6BRange0Part0 :
    case6RangeCheck (case6BBatchEntryOK 0) 0 4 = true := by decide +kernel

theorem case6BRange0Part1 :
    case6RangeCheck (case6BBatchEntryOK 0) 4 4 = true := by decide +kernel

theorem case6BRange0Part2 :
    case6RangeCheck (case6BBatchEntryOK 0) 8 4 = true := by decide +kernel

theorem case6BRange0Part3 :
    case6RangeCheck (case6BBatchEntryOK 0) 12 4 = true := by decide +kernel

theorem case6BRange0Part4 :
    case6RangeCheck (case6BBatchEntryOK 0) 16 4 = true := by decide +kernel

theorem case6BRange0Part5 :
    case6RangeCheck (case6BBatchEntryOK 0) 20 4 = true := by decide +kernel

theorem case6BRange0Part6 :
    case6RangeCheck (case6BBatchEntryOK 0) 24 4 = true := by decide +kernel

theorem case6BRangeAll0Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 0) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 0) 0 4 4 case6BRange0Part0 case6BRange0Part1

theorem case6BRangeAll0Prefix12 :
    case6RangeCheck (case6BBatchEntryOK 0) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 0) 0 8 4 case6BRangeAll0Prefix8 case6BRange0Part2

theorem case6BRangeAll0Prefix16 :
    case6RangeCheck (case6BBatchEntryOK 0) 0 16 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 0) 0 12 4 case6BRangeAll0Prefix12 case6BRange0Part3

theorem case6BRangeAll0Prefix20 :
    case6RangeCheck (case6BBatchEntryOK 0) 0 20 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 0) 0 16 4 case6BRangeAll0Prefix16 case6BRange0Part4

theorem case6BRangeAll0Prefix24 :
    case6RangeCheck (case6BBatchEntryOK 0) 0 24 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 0) 0 20 4 case6BRangeAll0Prefix20 case6BRange0Part5

theorem case6BRangeAll0 :
    case6RangeCheck (case6BBatchEntryOK 0) 0 28 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 0) 0 24 4 case6BRangeAll0Prefix24 case6BRange0Part6

theorem case6BBatchValid0 : (case6BBatch 0).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 0 28 case6BBatchLength0 case6BRangeAll0

theorem case6BEntryMem0 : case6BEntry0 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem1 : case6BEntry1 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem2 : case6BEntry2 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem3 : case6BEntry3 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem4 : case6BEntry4 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem5 : case6BEntry5 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem6 : case6BEntry6 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem7 : case6BEntry7 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem8 : case6BEntry8 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem9 : case6BEntry9 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem10 : case6BEntry10 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem11 : case6BEntry11 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem12 : case6BEntry12 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem13 : case6BEntry13 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem14 : case6BEntry14 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem15 : case6BEntry15 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem16 : case6BEntry16 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem17 : case6BEntry17 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem18 : case6BEntry18 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem19 : case6BEntry19 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem20 : case6BEntry20 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem21 : case6BEntry21 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem22 : case6BEntry22 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem23 : case6BEntry23 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem24 : case6BEntry24 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem25 : case6BEntry25 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem26 : case6BEntry26 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

theorem case6BEntryMem27 : case6BEntry27 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨0,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
