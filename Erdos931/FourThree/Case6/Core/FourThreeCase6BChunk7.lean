module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength7 : (case6BBatch 7).length = 28 := by decide

theorem case6BRange7Part0 :
    case6RangeCheck (case6BBatchEntryOK 7) 0 4 = true := by decide +kernel

theorem case6BRange7Part1 :
    case6RangeCheck (case6BBatchEntryOK 7) 4 4 = true := by decide +kernel

theorem case6BRange7Part2 :
    case6RangeCheck (case6BBatchEntryOK 7) 8 4 = true := by decide +kernel

theorem case6BRange7Part3 :
    case6RangeCheck (case6BBatchEntryOK 7) 12 4 = true := by decide +kernel

theorem case6BRange7Part4 :
    case6RangeCheck (case6BBatchEntryOK 7) 16 4 = true := by decide +kernel

theorem case6BRange7Part5 :
    case6RangeCheck (case6BBatchEntryOK 7) 20 4 = true := by decide +kernel

theorem case6BRange7Part6 :
    case6RangeCheck (case6BBatchEntryOK 7) 24 4 = true := by decide +kernel

theorem case6BRangeAll7Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 7) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 7) 0 4 4 case6BRange7Part0 case6BRange7Part1

theorem case6BRangeAll7Prefix12 :
    case6RangeCheck (case6BBatchEntryOK 7) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 7) 0 8 4 case6BRangeAll7Prefix8 case6BRange7Part2

theorem case6BRangeAll7Prefix16 :
    case6RangeCheck (case6BBatchEntryOK 7) 0 16 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 7) 0 12 4 case6BRangeAll7Prefix12 case6BRange7Part3

theorem case6BRangeAll7Prefix20 :
    case6RangeCheck (case6BBatchEntryOK 7) 0 20 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 7) 0 16 4 case6BRangeAll7Prefix16 case6BRange7Part4

theorem case6BRangeAll7Prefix24 :
    case6RangeCheck (case6BBatchEntryOK 7) 0 24 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 7) 0 20 4 case6BRangeAll7Prefix20 case6BRange7Part5

theorem case6BRangeAll7 :
    case6RangeCheck (case6BBatchEntryOK 7) 0 28 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 7) 0 24 4 case6BRangeAll7Prefix24 case6BRange7Part6

theorem case6BBatchValid7 : (case6BBatch 7).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 7 28 case6BBatchLength7 case6BRangeAll7

theorem case6BEntryMem196 : case6BEntry196 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem197 : case6BEntry197 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem198 : case6BEntry198 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem199 : case6BEntry199 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem200 : case6BEntry200 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem201 : case6BEntry201 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem202 : case6BEntry202 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem203 : case6BEntry203 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem204 : case6BEntry204 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem205 : case6BEntry205 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem206 : case6BEntry206 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem207 : case6BEntry207 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem208 : case6BEntry208 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem209 : case6BEntry209 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem210 : case6BEntry210 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem211 : case6BEntry211 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem212 : case6BEntry212 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem213 : case6BEntry213 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem214 : case6BEntry214 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem215 : case6BEntry215 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem216 : case6BEntry216 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem217 : case6BEntry217 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem218 : case6BEntry218 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem219 : case6BEntry219 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem220 : case6BEntry220 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem221 : case6BEntry221 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem222 : case6BEntry222 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

theorem case6BEntryMem223 : case6BEntry223 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨7,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
