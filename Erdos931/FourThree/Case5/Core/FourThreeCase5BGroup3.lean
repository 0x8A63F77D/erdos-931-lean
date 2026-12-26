module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BBatchLength9 : (case5BBatch 9).length = 28 := by decide

theorem case5BRange9Part0 :
    case5RangeCheck (case5BBatchEntryOK 9) 0 4 = true := by decide +kernel

theorem case5BRange9Part1 :
    case5RangeCheck (case5BBatchEntryOK 9) 4 4 = true := by decide +kernel

theorem case5BRange9Part2 :
    case5RangeCheck (case5BBatchEntryOK 9) 8 4 = true := by decide +kernel

theorem case5BRange9Part3 :
    case5RangeCheck (case5BBatchEntryOK 9) 12 4 = true := by decide +kernel

theorem case5BRange9Part4 :
    case5RangeCheck (case5BBatchEntryOK 9) 16 4 = true := by decide +kernel

theorem case5BRange9Part5 :
    case5RangeCheck (case5BBatchEntryOK 9) 20 4 = true := by decide +kernel

theorem case5BRange9Part6 :
    case5RangeCheck (case5BBatchEntryOK 9) 24 4 = true := by decide +kernel

theorem case5BRangeAll9Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 9) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 9) 0 4 4 case5BRange9Part0 case5BRange9Part1

theorem case5BRangeAll9Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 9) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 9) 0 8 4 case5BRangeAll9Prefix8 case5BRange9Part2

theorem case5BRangeAll9Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 9) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 9) 0 12 4 case5BRangeAll9Prefix12 case5BRange9Part3

theorem case5BRangeAll9Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 9) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 9) 0 16 4 case5BRangeAll9Prefix16 case5BRange9Part4

theorem case5BRangeAll9Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 9) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 9) 0 20 4 case5BRangeAll9Prefix20 case5BRange9Part5

theorem case5BRangeAll9 :
    case5RangeCheck (case5BBatchEntryOK 9) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 9) 0 24 4 case5BRangeAll9Prefix24 case5BRange9Part6

theorem case5BBatchValid9 : (case5BBatch 9).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 9 28 case5BBatchLength9 case5BRangeAll9

theorem case5BEntryMem252 : case5BEntry252 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem253 : case5BEntry253 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem254 : case5BEntry254 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem255 : case5BEntry255 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem256 : case5BEntry256 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem257 : case5BEntry257 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem258 : case5BEntry258 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem259 : case5BEntry259 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem260 : case5BEntry260 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem261 : case5BEntry261 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem262 : case5BEntry262 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem263 : case5BEntry263 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem264 : case5BEntry264 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem265 : case5BEntry265 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem266 : case5BEntry266 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem267 : case5BEntry267 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem268 : case5BEntry268 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem269 : case5BEntry269 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem270 : case5BEntry270 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem271 : case5BEntry271 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem272 : case5BEntry272 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem273 : case5BEntry273 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem274 : case5BEntry274 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem275 : case5BEntry275 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem276 : case5BEntry276 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem277 : case5BEntry277 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem278 : case5BEntry278 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BEntryMem279 : case5BEntry279 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨9, by decide, by decide +kernel⟩

theorem case5BBatchLength10 : (case5BBatch 10).length = 28 := by decide

theorem case5BRange10Part0 :
    case5RangeCheck (case5BBatchEntryOK 10) 0 4 = true := by decide +kernel

theorem case5BRange10Part1 :
    case5RangeCheck (case5BBatchEntryOK 10) 4 4 = true := by decide +kernel

theorem case5BRange10Part2 :
    case5RangeCheck (case5BBatchEntryOK 10) 8 4 = true := by decide +kernel

theorem case5BRange10Part3 :
    case5RangeCheck (case5BBatchEntryOK 10) 12 4 = true := by decide +kernel

theorem case5BRange10Part4 :
    case5RangeCheck (case5BBatchEntryOK 10) 16 4 = true := by decide +kernel

theorem case5BRange10Part5 :
    case5RangeCheck (case5BBatchEntryOK 10) 20 4 = true := by decide +kernel

theorem case5BRange10Part6 :
    case5RangeCheck (case5BBatchEntryOK 10) 24 4 = true := by decide +kernel

theorem case5BRangeAll10Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 10) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 10) 0 4 4 case5BRange10Part0 case5BRange10Part1

theorem case5BRangeAll10Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 10) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 10) 0 8 4 case5BRangeAll10Prefix8 case5BRange10Part2

theorem case5BRangeAll10Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 10) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 10) 0 12 4 case5BRangeAll10Prefix12 case5BRange10Part3

theorem case5BRangeAll10Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 10) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 10) 0 16 4 case5BRangeAll10Prefix16 case5BRange10Part4

theorem case5BRangeAll10Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 10) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 10) 0 20 4 case5BRangeAll10Prefix20 case5BRange10Part5

theorem case5BRangeAll10 :
    case5RangeCheck (case5BBatchEntryOK 10) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 10) 0 24 4 case5BRangeAll10Prefix24 case5BRange10Part6

theorem case5BBatchValid10 : (case5BBatch 10).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 10 28 case5BBatchLength10 case5BRangeAll10

theorem case5BEntryMem280 : case5BEntry280 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem281 : case5BEntry281 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem282 : case5BEntry282 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem283 : case5BEntry283 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem284 : case5BEntry284 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem285 : case5BEntry285 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem286 : case5BEntry286 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem287 : case5BEntry287 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem288 : case5BEntry288 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem289 : case5BEntry289 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem290 : case5BEntry290 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem291 : case5BEntry291 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem292 : case5BEntry292 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem293 : case5BEntry293 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem294 : case5BEntry294 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem295 : case5BEntry295 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem296 : case5BEntry296 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem297 : case5BEntry297 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem298 : case5BEntry298 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem299 : case5BEntry299 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem300 : case5BEntry300 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem301 : case5BEntry301 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem302 : case5BEntry302 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem303 : case5BEntry303 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem304 : case5BEntry304 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem305 : case5BEntry305 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem306 : case5BEntry306 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BEntryMem307 : case5BEntry307 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨10, by decide, by decide +kernel⟩

theorem case5BBatchLength11 : (case5BBatch 11).length = 28 := by decide

theorem case5BRange11Part0 :
    case5RangeCheck (case5BBatchEntryOK 11) 0 4 = true := by decide +kernel

theorem case5BRange11Part1 :
    case5RangeCheck (case5BBatchEntryOK 11) 4 4 = true := by decide +kernel

theorem case5BRange11Part2 :
    case5RangeCheck (case5BBatchEntryOK 11) 8 4 = true := by decide +kernel

theorem case5BRange11Part3 :
    case5RangeCheck (case5BBatchEntryOK 11) 12 4 = true := by decide +kernel

theorem case5BRange11Part4 :
    case5RangeCheck (case5BBatchEntryOK 11) 16 4 = true := by decide +kernel

theorem case5BRange11Part5 :
    case5RangeCheck (case5BBatchEntryOK 11) 20 4 = true := by decide +kernel

theorem case5BRange11Part6 :
    case5RangeCheck (case5BBatchEntryOK 11) 24 4 = true := by decide +kernel

theorem case5BRangeAll11Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 11) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 11) 0 4 4 case5BRange11Part0 case5BRange11Part1

theorem case5BRangeAll11Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 11) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 11) 0 8 4 case5BRangeAll11Prefix8 case5BRange11Part2

theorem case5BRangeAll11Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 11) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 11) 0 12 4 case5BRangeAll11Prefix12 case5BRange11Part3

theorem case5BRangeAll11Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 11) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 11) 0 16 4 case5BRangeAll11Prefix16 case5BRange11Part4

theorem case5BRangeAll11Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 11) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 11) 0 20 4 case5BRangeAll11Prefix20 case5BRange11Part5

theorem case5BRangeAll11 :
    case5RangeCheck (case5BBatchEntryOK 11) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 11) 0 24 4 case5BRangeAll11Prefix24 case5BRange11Part6

theorem case5BBatchValid11 : (case5BBatch 11).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 11 28 case5BBatchLength11 case5BRangeAll11

theorem case5BEntryMem308 : case5BEntry308 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem309 : case5BEntry309 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem310 : case5BEntry310 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem311 : case5BEntry311 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem312 : case5BEntry312 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem313 : case5BEntry313 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem314 : case5BEntry314 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem315 : case5BEntry315 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem316 : case5BEntry316 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem317 : case5BEntry317 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem318 : case5BEntry318 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem319 : case5BEntry319 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem320 : case5BEntry320 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem321 : case5BEntry321 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem322 : case5BEntry322 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem323 : case5BEntry323 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem324 : case5BEntry324 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem325 : case5BEntry325 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem326 : case5BEntry326 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem327 : case5BEntry327 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem328 : case5BEntry328 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem329 : case5BEntry329 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem330 : case5BEntry330 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem331 : case5BEntry331 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem332 : case5BEntry332 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem333 : case5BEntry333 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem334 : case5BEntry334 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

theorem case5BEntryMem335 : case5BEntry335 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨11, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
