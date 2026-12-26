module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength8 : (case6BBatch 8).length = 12 := by decide

theorem case6BRange8Part0 :
    case6RangeCheck (case6BBatchEntryOK 8) 0 4 = true := by decide +kernel

theorem case6BRange8Part1 :
    case6RangeCheck (case6BBatchEntryOK 8) 4 4 = true := by decide +kernel

theorem case6BRange8Part2 :
    case6RangeCheck (case6BBatchEntryOK 8) 8 4 = true := by decide +kernel

theorem case6BRangeAll8Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 8) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 8) 0 4 4 case6BRange8Part0 case6BRange8Part1

theorem case6BRangeAll8 :
    case6RangeCheck (case6BBatchEntryOK 8) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 8) 0 8 4 case6BRangeAll8Prefix8 case6BRange8Part2

theorem case6BBatchValid8 : (case6BBatch 8).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 8 12 case6BBatchLength8 case6BRangeAll8

theorem case6BEntryMem224 : case6BEntry224 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem225 : case6BEntry225 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem226 : case6BEntry226 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem227 : case6BEntry227 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem228 : case6BEntry228 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem229 : case6BEntry229 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem230 : case6BEntry230 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem231 : case6BEntry231 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem232 : case6BEntry232 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem233 : case6BEntry233 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem234 : case6BEntry234 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

theorem case6BEntryMem235 : case6BEntry235 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨8,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
