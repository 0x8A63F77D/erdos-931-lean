module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength6 : (case6BBatch 6).length = 28 := by decide

theorem case6BRange6Part0 :
    case6RangeCheck (case6BBatchEntryOK 6) 0 4 = true := by decide +kernel

theorem case6BRange6Part1 :
    case6RangeCheck (case6BBatchEntryOK 6) 4 4 = true := by decide +kernel

theorem case6BRange6Part2 :
    case6RangeCheck (case6BBatchEntryOK 6) 8 4 = true := by decide +kernel

theorem case6BRange6Part3 :
    case6RangeCheck (case6BBatchEntryOK 6) 12 4 = true := by decide +kernel

theorem case6BRange6Part4 :
    case6RangeCheck (case6BBatchEntryOK 6) 16 4 = true := by decide +kernel

theorem case6BRange6Part5 :
    case6RangeCheck (case6BBatchEntryOK 6) 20 4 = true := by decide +kernel

theorem case6BRange6Part6 :
    case6RangeCheck (case6BBatchEntryOK 6) 24 4 = true := by decide +kernel

theorem case6BRangeAll6Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 6) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 6) 0 4 4 case6BRange6Part0 case6BRange6Part1

theorem case6BRangeAll6Prefix12 :
    case6RangeCheck (case6BBatchEntryOK 6) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 6) 0 8 4 case6BRangeAll6Prefix8 case6BRange6Part2

theorem case6BRangeAll6Prefix16 :
    case6RangeCheck (case6BBatchEntryOK 6) 0 16 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 6) 0 12 4 case6BRangeAll6Prefix12 case6BRange6Part3

theorem case6BRangeAll6Prefix20 :
    case6RangeCheck (case6BBatchEntryOK 6) 0 20 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 6) 0 16 4 case6BRangeAll6Prefix16 case6BRange6Part4

theorem case6BRangeAll6Prefix24 :
    case6RangeCheck (case6BBatchEntryOK 6) 0 24 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 6) 0 20 4 case6BRangeAll6Prefix20 case6BRange6Part5

theorem case6BRangeAll6 :
    case6RangeCheck (case6BBatchEntryOK 6) 0 28 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 6) 0 24 4 case6BRangeAll6Prefix24 case6BRange6Part6

theorem case6BBatchValid6 : (case6BBatch 6).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 6 28 case6BBatchLength6 case6BRangeAll6

theorem case6BEntryMem168 : case6BEntry168 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem169 : case6BEntry169 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem170 : case6BEntry170 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem171 : case6BEntry171 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem172 : case6BEntry172 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem173 : case6BEntry173 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem174 : case6BEntry174 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem175 : case6BEntry175 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem176 : case6BEntry176 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem177 : case6BEntry177 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem178 : case6BEntry178 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem179 : case6BEntry179 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem180 : case6BEntry180 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem181 : case6BEntry181 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem182 : case6BEntry182 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem183 : case6BEntry183 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem184 : case6BEntry184 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem185 : case6BEntry185 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem186 : case6BEntry186 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem187 : case6BEntry187 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem188 : case6BEntry188 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem189 : case6BEntry189 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem190 : case6BEntry190 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem191 : case6BEntry191 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem192 : case6BEntry192 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem193 : case6BEntry193 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem194 : case6BEntry194 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

theorem case6BEntryMem195 : case6BEntry195 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨6,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
