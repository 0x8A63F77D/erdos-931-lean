module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength1 : (case6BBatch 1).length = 28 := by decide

theorem case6BRange1Part0 :
    case6RangeCheck (case6BBatchEntryOK 1) 0 4 = true := by decide +kernel

theorem case6BRange1Part1 :
    case6RangeCheck (case6BBatchEntryOK 1) 4 4 = true := by decide +kernel

theorem case6BRange1Part2 :
    case6RangeCheck (case6BBatchEntryOK 1) 8 4 = true := by decide +kernel

theorem case6BRange1Part3 :
    case6RangeCheck (case6BBatchEntryOK 1) 12 4 = true := by decide +kernel

theorem case6BRange1Part4 :
    case6RangeCheck (case6BBatchEntryOK 1) 16 4 = true := by decide +kernel

theorem case6BRange1Part5 :
    case6RangeCheck (case6BBatchEntryOK 1) 20 4 = true := by decide +kernel

theorem case6BRange1Part6 :
    case6RangeCheck (case6BBatchEntryOK 1) 24 4 = true := by decide +kernel

theorem case6BRangeAll1Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 1) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 1) 0 4 4 case6BRange1Part0 case6BRange1Part1

theorem case6BRangeAll1Prefix12 :
    case6RangeCheck (case6BBatchEntryOK 1) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 1) 0 8 4 case6BRangeAll1Prefix8 case6BRange1Part2

theorem case6BRangeAll1Prefix16 :
    case6RangeCheck (case6BBatchEntryOK 1) 0 16 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 1) 0 12 4 case6BRangeAll1Prefix12 case6BRange1Part3

theorem case6BRangeAll1Prefix20 :
    case6RangeCheck (case6BBatchEntryOK 1) 0 20 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 1) 0 16 4 case6BRangeAll1Prefix16 case6BRange1Part4

theorem case6BRangeAll1Prefix24 :
    case6RangeCheck (case6BBatchEntryOK 1) 0 24 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 1) 0 20 4 case6BRangeAll1Prefix20 case6BRange1Part5

theorem case6BRangeAll1 :
    case6RangeCheck (case6BBatchEntryOK 1) 0 28 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 1) 0 24 4 case6BRangeAll1Prefix24 case6BRange1Part6

theorem case6BBatchValid1 : (case6BBatch 1).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 1 28 case6BBatchLength1 case6BRangeAll1

theorem case6BEntryMem28 : case6BEntry28 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem29 : case6BEntry29 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem30 : case6BEntry30 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem31 : case6BEntry31 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem32 : case6BEntry32 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem33 : case6BEntry33 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem34 : case6BEntry34 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem35 : case6BEntry35 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem36 : case6BEntry36 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem37 : case6BEntry37 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem38 : case6BEntry38 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem39 : case6BEntry39 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem40 : case6BEntry40 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem41 : case6BEntry41 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem42 : case6BEntry42 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem43 : case6BEntry43 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem44 : case6BEntry44 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem45 : case6BEntry45 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem46 : case6BEntry46 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem47 : case6BEntry47 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem48 : case6BEntry48 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem49 : case6BEntry49 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem50 : case6BEntry50 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem51 : case6BEntry51 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem52 : case6BEntry52 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem53 : case6BEntry53 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem54 : case6BEntry54 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

theorem case6BEntryMem55 : case6BEntry55 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨1,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
