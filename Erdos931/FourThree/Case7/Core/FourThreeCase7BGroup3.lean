module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BBatchLength9 : (case7BBatch 9).length = 28 := by decide

theorem case7BRange9Part0 :
    case7RangeCheck (case7BBatchEntryOK 9) 0 4 = true := by decide +kernel

theorem case7BRange9Part1 :
    case7RangeCheck (case7BBatchEntryOK 9) 4 4 = true := by decide +kernel

theorem case7BRange9Part2 :
    case7RangeCheck (case7BBatchEntryOK 9) 8 4 = true := by decide +kernel

theorem case7BRange9Part3 :
    case7RangeCheck (case7BBatchEntryOK 9) 12 4 = true := by decide +kernel

theorem case7BRange9Part4 :
    case7RangeCheck (case7BBatchEntryOK 9) 16 4 = true := by decide +kernel

theorem case7BRange9Part5 :
    case7RangeCheck (case7BBatchEntryOK 9) 20 4 = true := by decide +kernel

theorem case7BRange9Part6 :
    case7RangeCheck (case7BBatchEntryOK 9) 24 4 = true := by decide +kernel

theorem case7BRangeAll9Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 9) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 9) 0 4 4 case7BRange9Part0 case7BRange9Part1

theorem case7BRangeAll9Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 9) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 9) 0 8 4 case7BRangeAll9Prefix8 case7BRange9Part2

theorem case7BRangeAll9Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 9) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 9) 0 12 4 case7BRangeAll9Prefix12 case7BRange9Part3

theorem case7BRangeAll9Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 9) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 9) 0 16 4 case7BRangeAll9Prefix16 case7BRange9Part4

theorem case7BRangeAll9Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 9) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 9) 0 20 4 case7BRangeAll9Prefix20 case7BRange9Part5

theorem case7BRangeAll9 :
    case7RangeCheck (case7BBatchEntryOK 9) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 9) 0 24 4 case7BRangeAll9Prefix24 case7BRange9Part6

theorem case7BBatchValid9 : (case7BBatch 9).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 9 28 case7BBatchLength9 case7BRangeAll9

theorem case7BEntryMem252 : case7BEntry252 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem253 : case7BEntry253 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem254 : case7BEntry254 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem255 : case7BEntry255 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem256 : case7BEntry256 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem257 : case7BEntry257 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem258 : case7BEntry258 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem259 : case7BEntry259 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem260 : case7BEntry260 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem261 : case7BEntry261 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem262 : case7BEntry262 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem263 : case7BEntry263 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem264 : case7BEntry264 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem265 : case7BEntry265 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem266 : case7BEntry266 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem267 : case7BEntry267 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem268 : case7BEntry268 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem269 : case7BEntry269 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem270 : case7BEntry270 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem271 : case7BEntry271 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem272 : case7BEntry272 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem273 : case7BEntry273 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem274 : case7BEntry274 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem275 : case7BEntry275 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem276 : case7BEntry276 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem277 : case7BEntry277 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem278 : case7BEntry278 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BEntryMem279 : case7BEntry279 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case7BBatchLength10 : (case7BBatch 10).length = 28 := by decide

theorem case7BRange10Part0 :
    case7RangeCheck (case7BBatchEntryOK 10) 0 4 = true := by decide +kernel

theorem case7BRange10Part1 :
    case7RangeCheck (case7BBatchEntryOK 10) 4 4 = true := by decide +kernel

theorem case7BRange10Part2 :
    case7RangeCheck (case7BBatchEntryOK 10) 8 4 = true := by decide +kernel

theorem case7BRange10Part3 :
    case7RangeCheck (case7BBatchEntryOK 10) 12 4 = true := by decide +kernel

theorem case7BRange10Part4 :
    case7RangeCheck (case7BBatchEntryOK 10) 16 4 = true := by decide +kernel

theorem case7BRange10Part5 :
    case7RangeCheck (case7BBatchEntryOK 10) 20 4 = true := by decide +kernel

theorem case7BRange10Part6 :
    case7RangeCheck (case7BBatchEntryOK 10) 24 4 = true := by decide +kernel

theorem case7BRangeAll10Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 10) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 10) 0 4 4 case7BRange10Part0 case7BRange10Part1

theorem case7BRangeAll10Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 10) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 10) 0 8 4 case7BRangeAll10Prefix8 case7BRange10Part2

theorem case7BRangeAll10Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 10) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 10) 0 12 4 case7BRangeAll10Prefix12 case7BRange10Part3

theorem case7BRangeAll10Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 10) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 10) 0 16 4 case7BRangeAll10Prefix16 case7BRange10Part4

theorem case7BRangeAll10Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 10) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 10) 0 20 4 case7BRangeAll10Prefix20 case7BRange10Part5

theorem case7BRangeAll10 :
    case7RangeCheck (case7BBatchEntryOK 10) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 10) 0 24 4 case7BRangeAll10Prefix24 case7BRange10Part6

theorem case7BBatchValid10 : (case7BBatch 10).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 10 28 case7BBatchLength10 case7BRangeAll10

theorem case7BEntryMem280 : case7BEntry280 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem281 : case7BEntry281 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem282 : case7BEntry282 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem283 : case7BEntry283 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem284 : case7BEntry284 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem285 : case7BEntry285 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem286 : case7BEntry286 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem287 : case7BEntry287 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem288 : case7BEntry288 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem289 : case7BEntry289 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem290 : case7BEntry290 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem291 : case7BEntry291 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem292 : case7BEntry292 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem293 : case7BEntry293 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem294 : case7BEntry294 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem295 : case7BEntry295 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem296 : case7BEntry296 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem297 : case7BEntry297 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem298 : case7BEntry298 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem299 : case7BEntry299 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem300 : case7BEntry300 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem301 : case7BEntry301 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem302 : case7BEntry302 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem303 : case7BEntry303 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem304 : case7BEntry304 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem305 : case7BEntry305 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem306 : case7BEntry306 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BEntryMem307 : case7BEntry307 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case7BBatchLength11 : (case7BBatch 11).length = 12 := by decide

theorem case7BRange11Part0 :
    case7RangeCheck (case7BBatchEntryOK 11) 0 4 = true := by decide +kernel

theorem case7BRange11Part1 :
    case7RangeCheck (case7BBatchEntryOK 11) 4 4 = true := by decide +kernel

theorem case7BRange11Part2 :
    case7RangeCheck (case7BBatchEntryOK 11) 8 4 = true := by decide +kernel

theorem case7BRangeAll11Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 11) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 11) 0 4 4 case7BRange11Part0 case7BRange11Part1

theorem case7BRangeAll11 :
    case7RangeCheck (case7BBatchEntryOK 11) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 11) 0 8 4 case7BRangeAll11Prefix8 case7BRange11Part2

theorem case7BBatchValid11 : (case7BBatch 11).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 11 12 case7BBatchLength11 case7BRangeAll11

theorem case7BEntryMem308 : case7BEntry308 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem309 : case7BEntry309 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem310 : case7BEntry310 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem311 : case7BEntry311 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem312 : case7BEntry312 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem313 : case7BEntry313 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem314 : case7BEntry314 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem315 : case7BEntry315 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem316 : case7BEntry316 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem317 : case7BEntry317 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem318 : case7BEntry318 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case7BEntryMem319 : case7BEntry319 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
