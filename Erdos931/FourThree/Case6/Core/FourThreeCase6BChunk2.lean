module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength2 : (case6BBatch 2).length = 28 := by decide

theorem case6BRange2Part0 :
    case6RangeCheck (case6BBatchEntryOK 2) 0 4 = true := by decide +kernel

theorem case6BRange2Part1 :
    case6RangeCheck (case6BBatchEntryOK 2) 4 4 = true := by decide +kernel

theorem case6BRange2Part2 :
    case6RangeCheck (case6BBatchEntryOK 2) 8 4 = true := by decide +kernel

theorem case6BRange2Part3 :
    case6RangeCheck (case6BBatchEntryOK 2) 12 4 = true := by decide +kernel

theorem case6BRange2Part4 :
    case6RangeCheck (case6BBatchEntryOK 2) 16 4 = true := by decide +kernel

theorem case6BRange2Part5 :
    case6RangeCheck (case6BBatchEntryOK 2) 20 4 = true := by decide +kernel

theorem case6BRange2Part6 :
    case6RangeCheck (case6BBatchEntryOK 2) 24 4 = true := by decide +kernel

theorem case6BRangeAll2Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 2) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 2) 0 4 4 case6BRange2Part0 case6BRange2Part1

theorem case6BRangeAll2Prefix12 :
    case6RangeCheck (case6BBatchEntryOK 2) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 2) 0 8 4 case6BRangeAll2Prefix8 case6BRange2Part2

theorem case6BRangeAll2Prefix16 :
    case6RangeCheck (case6BBatchEntryOK 2) 0 16 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 2) 0 12 4 case6BRangeAll2Prefix12 case6BRange2Part3

theorem case6BRangeAll2Prefix20 :
    case6RangeCheck (case6BBatchEntryOK 2) 0 20 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 2) 0 16 4 case6BRangeAll2Prefix16 case6BRange2Part4

theorem case6BRangeAll2Prefix24 :
    case6RangeCheck (case6BBatchEntryOK 2) 0 24 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 2) 0 20 4 case6BRangeAll2Prefix20 case6BRange2Part5

theorem case6BRangeAll2 :
    case6RangeCheck (case6BBatchEntryOK 2) 0 28 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 2) 0 24 4 case6BRangeAll2Prefix24 case6BRange2Part6

theorem case6BBatchValid2 : (case6BBatch 2).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 2 28 case6BBatchLength2 case6BRangeAll2

theorem case6BEntryMem56 : case6BEntry56 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem57 : case6BEntry57 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem58 : case6BEntry58 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem59 : case6BEntry59 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem60 : case6BEntry60 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem61 : case6BEntry61 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem62 : case6BEntry62 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem63 : case6BEntry63 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem64 : case6BEntry64 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem65 : case6BEntry65 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem66 : case6BEntry66 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem67 : case6BEntry67 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem68 : case6BEntry68 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem69 : case6BEntry69 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem70 : case6BEntry70 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem71 : case6BEntry71 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem72 : case6BEntry72 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem73 : case6BEntry73 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem74 : case6BEntry74 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem75 : case6BEntry75 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem76 : case6BEntry76 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem77 : case6BEntry77 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem78 : case6BEntry78 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem79 : case6BEntry79 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem80 : case6BEntry80 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem81 : case6BEntry81 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem82 : case6BEntry82 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

theorem case6BEntryMem83 : case6BEntry83 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨2,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
