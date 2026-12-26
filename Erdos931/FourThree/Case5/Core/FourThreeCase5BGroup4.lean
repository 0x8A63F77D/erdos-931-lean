module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BBatchLength12 : (case5BBatch 12).length = 16 := by decide

theorem case5BRange12Part0 :
    case5RangeCheck (case5BBatchEntryOK 12) 0 4 = true := by decide +kernel

theorem case5BRange12Part1 :
    case5RangeCheck (case5BBatchEntryOK 12) 4 4 = true := by decide +kernel

theorem case5BRange12Part2 :
    case5RangeCheck (case5BBatchEntryOK 12) 8 4 = true := by decide +kernel

theorem case5BRange12Part3 :
    case5RangeCheck (case5BBatchEntryOK 12) 12 4 = true := by decide +kernel

theorem case5BRangeAll12Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 12) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 12) 0 4 4 case5BRange12Part0 case5BRange12Part1

theorem case5BRangeAll12Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 12) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 12) 0 8 4 case5BRangeAll12Prefix8 case5BRange12Part2

theorem case5BRangeAll12 :
    case5RangeCheck (case5BBatchEntryOK 12) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 12) 0 12 4 case5BRangeAll12Prefix12 case5BRange12Part3

theorem case5BBatchValid12 : (case5BBatch 12).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 12 16 case5BBatchLength12 case5BRangeAll12

theorem case5BEntryMem336 : case5BEntry336 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem337 : case5BEntry337 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem338 : case5BEntry338 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem339 : case5BEntry339 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem340 : case5BEntry340 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem341 : case5BEntry341 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem342 : case5BEntry342 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem343 : case5BEntry343 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem344 : case5BEntry344 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem345 : case5BEntry345 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem346 : case5BEntry346 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem347 : case5BEntry347 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem348 : case5BEntry348 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem349 : case5BEntry349 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem350 : case5BEntry350 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

theorem case5BEntryMem351 : case5BEntry351 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨12, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
