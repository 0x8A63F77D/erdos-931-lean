module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength3 : (case6BBatch 3).length = 28 := by decide

theorem case6BRange3Part0 :
    case6RangeCheck (case6BBatchEntryOK 3) 0 4 = true := by decide +kernel

theorem case6BRange3Part1 :
    case6RangeCheck (case6BBatchEntryOK 3) 4 4 = true := by decide +kernel

theorem case6BRange3Part2 :
    case6RangeCheck (case6BBatchEntryOK 3) 8 4 = true := by decide +kernel

theorem case6BRange3Part3 :
    case6RangeCheck (case6BBatchEntryOK 3) 12 4 = true := by decide +kernel

theorem case6BRange3Part4 :
    case6RangeCheck (case6BBatchEntryOK 3) 16 4 = true := by decide +kernel

theorem case6BRange3Part5 :
    case6RangeCheck (case6BBatchEntryOK 3) 20 4 = true := by decide +kernel

theorem case6BRange3Part6 :
    case6RangeCheck (case6BBatchEntryOK 3) 24 4 = true := by decide +kernel

theorem case6BRangeAll3Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 3) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 3) 0 4 4 case6BRange3Part0 case6BRange3Part1

theorem case6BRangeAll3Prefix12 :
    case6RangeCheck (case6BBatchEntryOK 3) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 3) 0 8 4 case6BRangeAll3Prefix8 case6BRange3Part2

theorem case6BRangeAll3Prefix16 :
    case6RangeCheck (case6BBatchEntryOK 3) 0 16 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 3) 0 12 4 case6BRangeAll3Prefix12 case6BRange3Part3

theorem case6BRangeAll3Prefix20 :
    case6RangeCheck (case6BBatchEntryOK 3) 0 20 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 3) 0 16 4 case6BRangeAll3Prefix16 case6BRange3Part4

theorem case6BRangeAll3Prefix24 :
    case6RangeCheck (case6BBatchEntryOK 3) 0 24 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 3) 0 20 4 case6BRangeAll3Prefix20 case6BRange3Part5

theorem case6BRangeAll3 :
    case6RangeCheck (case6BBatchEntryOK 3) 0 28 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 3) 0 24 4 case6BRangeAll3Prefix24 case6BRange3Part6

theorem case6BBatchValid3 : (case6BBatch 3).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 3 28 case6BBatchLength3 case6BRangeAll3

theorem case6BEntryMem84 : case6BEntry84 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem85 : case6BEntry85 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem86 : case6BEntry86 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem87 : case6BEntry87 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem88 : case6BEntry88 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem89 : case6BEntry89 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem90 : case6BEntry90 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem91 : case6BEntry91 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem92 : case6BEntry92 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem93 : case6BEntry93 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem94 : case6BEntry94 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem95 : case6BEntry95 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem96 : case6BEntry96 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem97 : case6BEntry97 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem98 : case6BEntry98 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem99 : case6BEntry99 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem100 : case6BEntry100 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem101 : case6BEntry101 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem102 : case6BEntry102 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem103 : case6BEntry103 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem104 : case6BEntry104 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem105 : case6BEntry105 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem106 : case6BEntry106 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem107 : case6BEntry107 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem108 : case6BEntry108 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem109 : case6BEntry109 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem110 : case6BEntry110 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

theorem case6BEntryMem111 : case6BEntry111 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨3,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
