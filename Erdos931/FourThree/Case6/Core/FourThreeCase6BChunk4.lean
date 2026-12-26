module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BBatchLength4 : (case6BBatch 4).length = 28 := by decide

theorem case6BRange4Part0 :
    case6RangeCheck (case6BBatchEntryOK 4) 0 4 = true := by decide +kernel

theorem case6BRange4Part1 :
    case6RangeCheck (case6BBatchEntryOK 4) 4 4 = true := by decide +kernel

theorem case6BRange4Part2 :
    case6RangeCheck (case6BBatchEntryOK 4) 8 4 = true := by decide +kernel

theorem case6BRange4Part3 :
    case6RangeCheck (case6BBatchEntryOK 4) 12 4 = true := by decide +kernel

theorem case6BRange4Part4 :
    case6RangeCheck (case6BBatchEntryOK 4) 16 4 = true := by decide +kernel

theorem case6BRange4Part5 :
    case6RangeCheck (case6BBatchEntryOK 4) 20 4 = true := by decide +kernel

theorem case6BRange4Part6 :
    case6RangeCheck (case6BBatchEntryOK 4) 24 4 = true := by decide +kernel

theorem case6BRangeAll4Prefix8 :
    case6RangeCheck (case6BBatchEntryOK 4) 0 8 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 4) 0 4 4 case6BRange4Part0 case6BRange4Part1

theorem case6BRangeAll4Prefix12 :
    case6RangeCheck (case6BBatchEntryOK 4) 0 12 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 4) 0 8 4 case6BRangeAll4Prefix8 case6BRange4Part2

theorem case6BRangeAll4Prefix16 :
    case6RangeCheck (case6BBatchEntryOK 4) 0 16 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 4) 0 12 4 case6BRangeAll4Prefix12 case6BRange4Part3

theorem case6BRangeAll4Prefix20 :
    case6RangeCheck (case6BBatchEntryOK 4) 0 20 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 4) 0 16 4 case6BRangeAll4Prefix16 case6BRange4Part4

theorem case6BRangeAll4Prefix24 :
    case6RangeCheck (case6BBatchEntryOK 4) 0 24 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 4) 0 20 4 case6BRangeAll4Prefix20 case6BRange4Part5

theorem case6BRangeAll4 :
    case6RangeCheck (case6BBatchEntryOK 4) 0 28 = true :=
  case6RangeCheck_join (case6BBatchEntryOK 4) 0 24 4 case6BRangeAll4Prefix24 case6BRange4Part6

theorem case6BBatchValid4 : (case6BBatch 4).all case6BEntryCheck = true :=
  case6BBatchValid_of_range 4 28 case6BBatchLength4 case6BRangeAll4

theorem case6BEntryMem112 : case6BEntry112 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem113 : case6BEntry113 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem114 : case6BEntry114 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem115 : case6BEntry115 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem116 : case6BEntry116 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem117 : case6BEntry117 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem118 : case6BEntry118 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem119 : case6BEntry119 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem120 : case6BEntry120 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem121 : case6BEntry121 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem122 : case6BEntry122 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem123 : case6BEntry123 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem124 : case6BEntry124 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem125 : case6BEntry125 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem126 : case6BEntry126 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem127 : case6BEntry127 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem128 : case6BEntry128 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem129 : case6BEntry129 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem130 : case6BEntry130 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem131 : case6BEntry131 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem132 : case6BEntry132 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem133 : case6BEntry133 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem134 : case6BEntry134 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem135 : case6BEntry135 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem136 : case6BEntry136 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem137 : case6BEntry137 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem138 : case6BEntry138 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

theorem case6BEntryMem139 : case6BEntry139 ∈ case6BTable := by
  rw [case6BTableCover]
  exact List.mem_flatMap.mpr ⟨4,by decide,by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
