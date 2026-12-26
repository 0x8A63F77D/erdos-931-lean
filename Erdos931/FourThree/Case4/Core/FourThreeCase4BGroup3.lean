module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BBatchLength9 : (case4BBatch 9).length = 28 := by decide

theorem case4BRange9Part0 :
    case4RangeCheck (case4BBatchEntryOK 9) 0 4 = true := by decide +kernel

theorem case4BRange9Part1 :
    case4RangeCheck (case4BBatchEntryOK 9) 4 4 = true := by decide +kernel

theorem case4BRange9Part2 :
    case4RangeCheck (case4BBatchEntryOK 9) 8 4 = true := by decide +kernel

theorem case4BRange9Part3 :
    case4RangeCheck (case4BBatchEntryOK 9) 12 4 = true := by decide +kernel

theorem case4BRange9Part4 :
    case4RangeCheck (case4BBatchEntryOK 9) 16 4 = true := by decide +kernel

theorem case4BRange9Part5 :
    case4RangeCheck (case4BBatchEntryOK 9) 20 4 = true := by decide +kernel

theorem case4BRange9Part6 :
    case4RangeCheck (case4BBatchEntryOK 9) 24 4 = true := by decide +kernel

theorem case4BRangeAll9Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 9) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 9) 0 4 4 case4BRange9Part0 case4BRange9Part1

theorem case4BRangeAll9Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 9) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 9) 0 8 4 case4BRangeAll9Prefix8 case4BRange9Part2

theorem case4BRangeAll9Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 9) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 9) 0 12 4 case4BRangeAll9Prefix12 case4BRange9Part3

theorem case4BRangeAll9Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 9) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 9) 0 16 4 case4BRangeAll9Prefix16 case4BRange9Part4

theorem case4BRangeAll9Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 9) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 9) 0 20 4 case4BRangeAll9Prefix20 case4BRange9Part5

theorem case4BRangeAll9 :
    case4RangeCheck (case4BBatchEntryOK 9) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 9) 0 24 4 case4BRangeAll9Prefix24 case4BRange9Part6

theorem case4BBatchValid9 : (case4BBatch 9).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 9 28 case4BBatchLength9 case4BRangeAll9

theorem case4BEntryMem252 : case4BEntry252 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem253 : case4BEntry253 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem254 : case4BEntry254 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem255 : case4BEntry255 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem256 : case4BEntry256 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem257 : case4BEntry257 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem258 : case4BEntry258 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem259 : case4BEntry259 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem260 : case4BEntry260 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem261 : case4BEntry261 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem262 : case4BEntry262 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem263 : case4BEntry263 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem264 : case4BEntry264 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem265 : case4BEntry265 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem266 : case4BEntry266 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem267 : case4BEntry267 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem268 : case4BEntry268 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem269 : case4BEntry269 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem270 : case4BEntry270 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem271 : case4BEntry271 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem272 : case4BEntry272 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem273 : case4BEntry273 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem274 : case4BEntry274 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem275 : case4BEntry275 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem276 : case4BEntry276 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem277 : case4BEntry277 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem278 : case4BEntry278 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BEntryMem279 : case4BEntry279 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case4BBatchLength10 : (case4BBatch 10).length = 16 := by decide

theorem case4BRange10Part0 :
    case4RangeCheck (case4BBatchEntryOK 10) 0 4 = true := by decide +kernel

theorem case4BRange10Part1 :
    case4RangeCheck (case4BBatchEntryOK 10) 4 4 = true := by decide +kernel

theorem case4BRange10Part2 :
    case4RangeCheck (case4BBatchEntryOK 10) 8 4 = true := by decide +kernel

theorem case4BRange10Part3 :
    case4RangeCheck (case4BBatchEntryOK 10) 12 4 = true := by decide +kernel

theorem case4BRangeAll10Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 10) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 10) 0 4 4 case4BRange10Part0 case4BRange10Part1

theorem case4BRangeAll10Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 10) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 10) 0 8 4 case4BRangeAll10Prefix8 case4BRange10Part2

theorem case4BRangeAll10 :
    case4RangeCheck (case4BBatchEntryOK 10) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 10) 0 12 4 case4BRangeAll10Prefix12 case4BRange10Part3

theorem case4BBatchValid10 : (case4BBatch 10).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 10 16 case4BBatchLength10 case4BRangeAll10

theorem case4BEntryMem280 : case4BEntry280 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem281 : case4BEntry281 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem282 : case4BEntry282 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem283 : case4BEntry283 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem284 : case4BEntry284 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem285 : case4BEntry285 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem286 : case4BEntry286 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem287 : case4BEntry287 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem288 : case4BEntry288 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem289 : case4BEntry289 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem290 : case4BEntry290 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem291 : case4BEntry291 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem292 : case4BEntry292 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem293 : case4BEntry293 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem294 : case4BEntry294 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case4BEntryMem295 : case4BEntry295 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
