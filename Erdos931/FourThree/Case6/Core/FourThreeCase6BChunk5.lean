module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength5 : (case6BBatch 5).length = 28 := by decide

theorem case6BRange5Part0 :
    case6RangeCheck (case6BBatchEntryOK 5) 0 4 = true := by decide +kernel

theorem case6BRange5Part1 :
    case6RangeCheck (case6BBatchEntryOK 5) 4 4 = true := by decide +kernel

theorem case6BRange5Part2 :
    case6RangeCheck (case6BBatchEntryOK 5) 8 4 = true := by decide +kernel

theorem case6BRange5Part3 :
    case6RangeCheck (case6BBatchEntryOK 5) 12 4 = true := by decide +kernel

theorem case6BRange5Part4 :
    case6RangeCheck (case6BBatchEntryOK 5) 16 4 = true := by decide +kernel

theorem case6BRange5Part5 :
    case6RangeCheck (case6BBatchEntryOK 5) 20 4 = true := by decide +kernel

theorem case6BRange5Part6 :
    case6RangeCheck (case6BBatchEntryOK 5) 24 4 = true := by decide +kernel

theorem case6BRangeAll5Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 5) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 5) 0 4 4 case6BRange5Part0 case6BRange5Part1

theorem case6BRangeAll5Prefix12 :
    case6RangeCheck (case6BBatchEntryOK 5) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 5) 0 8 4 case6BRangeAll5Prefix8 case6BRange5Part2

theorem case6BRangeAll5Prefix16 :
    case6RangeCheck (case6BBatchEntryOK 5) 0 16 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 5) 0 12 4 case6BRangeAll5Prefix12 case6BRange5Part3

theorem case6BRangeAll5Prefix20 :
    case6RangeCheck (case6BBatchEntryOK 5) 0 20 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 5) 0 16 4 case6BRangeAll5Prefix16 case6BRange5Part4

theorem case6BRangeAll5Prefix24 :
    case6RangeCheck (case6BBatchEntryOK 5) 0 24 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 5) 0 20 4 case6BRangeAll5Prefix20 case6BRange5Part5

theorem case6BRangeAll5 :
    case6RangeCheck (case6BBatchEntryOK 5) 0 28 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 5) 0 24 4 case6BRangeAll5Prefix24 case6BRange5Part6

theorem case6BBatchValid5 : (case6BBatch 5).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 5 28 case6BBatchLength5 case6BRangeAll5

theorem case6BEntryMem140 : case6BEntry140 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem141 : case6BEntry141 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem142 : case6BEntry142 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem143 : case6BEntry143 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem144 : case6BEntry144 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem145 : case6BEntry145 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem146 : case6BEntry146 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem147 : case6BEntry147 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem148 : case6BEntry148 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem149 : case6BEntry149 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem150 : case6BEntry150 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem151 : case6BEntry151 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem152 : case6BEntry152 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem153 : case6BEntry153 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem154 : case6BEntry154 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem155 : case6BEntry155 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem156 : case6BEntry156 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem157 : case6BEntry157 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem158 : case6BEntry158 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem159 : case6BEntry159 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem160 : case6BEntry160 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem161 : case6BEntry161 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem162 : case6BEntry162 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem163 : case6BEntry163 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem164 : case6BEntry164 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem165 : case6BEntry165 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem166 : case6BEntry166 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

theorem case6BEntryMem167 : case6BEntry167 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨5,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
