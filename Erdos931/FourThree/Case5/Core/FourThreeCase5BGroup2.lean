module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BBatchLength6 : (case5BBatch 6).length = 28 := by decide

theorem case5BRange6Part0 :
    case5RangeCheck (case5BBatchEntryOK 6) 0 4 = true := by decide +kernel

theorem case5BRange6Part1 :
    case5RangeCheck (case5BBatchEntryOK 6) 4 4 = true := by decide +kernel

theorem case5BRange6Part2 :
    case5RangeCheck (case5BBatchEntryOK 6) 8 4 = true := by decide +kernel

theorem case5BRange6Part3 :
    case5RangeCheck (case5BBatchEntryOK 6) 12 4 = true := by decide +kernel

theorem case5BRange6Part4 :
    case5RangeCheck (case5BBatchEntryOK 6) 16 4 = true := by decide +kernel

theorem case5BRange6Part5 :
    case5RangeCheck (case5BBatchEntryOK 6) 20 4 = true := by decide +kernel

theorem case5BRange6Part6 :
    case5RangeCheck (case5BBatchEntryOK 6) 24 4 = true := by decide +kernel

theorem case5BRangeAll6Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 6) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 6) 0 4 4 case5BRange6Part0 case5BRange6Part1

theorem case5BRangeAll6Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 6) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 6) 0 8 4 case5BRangeAll6Prefix8 case5BRange6Part2

theorem case5BRangeAll6Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 6) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 6) 0 12 4 case5BRangeAll6Prefix12 case5BRange6Part3

theorem case5BRangeAll6Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 6) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 6) 0 16 4 case5BRangeAll6Prefix16 case5BRange6Part4

theorem case5BRangeAll6Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 6) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 6) 0 20 4 case5BRangeAll6Prefix20 case5BRange6Part5

theorem case5BRangeAll6 :
    case5RangeCheck (case5BBatchEntryOK 6) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 6) 0 24 4 case5BRangeAll6Prefix24 case5BRange6Part6

theorem case5BBatchValid6 : (case5BBatch 6).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 6 28 case5BBatchLength6 case5BRangeAll6

theorem case5BEntryMem168 : case5BEntry168 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem169 : case5BEntry169 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem170 : case5BEntry170 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem171 : case5BEntry171 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem172 : case5BEntry172 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem173 : case5BEntry173 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem174 : case5BEntry174 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem175 : case5BEntry175 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem176 : case5BEntry176 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem177 : case5BEntry177 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem178 : case5BEntry178 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem179 : case5BEntry179 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem180 : case5BEntry180 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem181 : case5BEntry181 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem182 : case5BEntry182 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem183 : case5BEntry183 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem184 : case5BEntry184 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem185 : case5BEntry185 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem186 : case5BEntry186 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem187 : case5BEntry187 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem188 : case5BEntry188 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem189 : case5BEntry189 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem190 : case5BEntry190 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem191 : case5BEntry191 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem192 : case5BEntry192 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem193 : case5BEntry193 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem194 : case5BEntry194 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BEntryMem195 : case5BEntry195 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case5BBatchLength7 : (case5BBatch 7).length = 28 := by decide

theorem case5BRange7Part0 :
    case5RangeCheck (case5BBatchEntryOK 7) 0 4 = true := by decide +kernel

theorem case5BRange7Part1 :
    case5RangeCheck (case5BBatchEntryOK 7) 4 4 = true := by decide +kernel

theorem case5BRange7Part2 :
    case5RangeCheck (case5BBatchEntryOK 7) 8 4 = true := by decide +kernel

theorem case5BRange7Part3 :
    case5RangeCheck (case5BBatchEntryOK 7) 12 4 = true := by decide +kernel

theorem case5BRange7Part4 :
    case5RangeCheck (case5BBatchEntryOK 7) 16 4 = true := by decide +kernel

theorem case5BRange7Part5 :
    case5RangeCheck (case5BBatchEntryOK 7) 20 4 = true := by decide +kernel

theorem case5BRange7Part6 :
    case5RangeCheck (case5BBatchEntryOK 7) 24 4 = true := by decide +kernel

theorem case5BRangeAll7Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 7) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 7) 0 4 4 case5BRange7Part0 case5BRange7Part1

theorem case5BRangeAll7Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 7) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 7) 0 8 4 case5BRangeAll7Prefix8 case5BRange7Part2

theorem case5BRangeAll7Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 7) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 7) 0 12 4 case5BRangeAll7Prefix12 case5BRange7Part3

theorem case5BRangeAll7Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 7) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 7) 0 16 4 case5BRangeAll7Prefix16 case5BRange7Part4

theorem case5BRangeAll7Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 7) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 7) 0 20 4 case5BRangeAll7Prefix20 case5BRange7Part5

theorem case5BRangeAll7 :
    case5RangeCheck (case5BBatchEntryOK 7) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 7) 0 24 4 case5BRangeAll7Prefix24 case5BRange7Part6

theorem case5BBatchValid7 : (case5BBatch 7).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 7 28 case5BBatchLength7 case5BRangeAll7

theorem case5BEntryMem196 : case5BEntry196 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem197 : case5BEntry197 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem198 : case5BEntry198 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem199 : case5BEntry199 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem200 : case5BEntry200 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem201 : case5BEntry201 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem202 : case5BEntry202 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem203 : case5BEntry203 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem204 : case5BEntry204 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem205 : case5BEntry205 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem206 : case5BEntry206 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem207 : case5BEntry207 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem208 : case5BEntry208 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem209 : case5BEntry209 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem210 : case5BEntry210 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem211 : case5BEntry211 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem212 : case5BEntry212 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem213 : case5BEntry213 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem214 : case5BEntry214 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem215 : case5BEntry215 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem216 : case5BEntry216 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem217 : case5BEntry217 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem218 : case5BEntry218 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem219 : case5BEntry219 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem220 : case5BEntry220 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem221 : case5BEntry221 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem222 : case5BEntry222 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BEntryMem223 : case5BEntry223 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case5BBatchLength8 : (case5BBatch 8).length = 28 := by decide

theorem case5BRange8Part0 :
    case5RangeCheck (case5BBatchEntryOK 8) 0 4 = true := by decide +kernel

theorem case5BRange8Part1 :
    case5RangeCheck (case5BBatchEntryOK 8) 4 4 = true := by decide +kernel

theorem case5BRange8Part2 :
    case5RangeCheck (case5BBatchEntryOK 8) 8 4 = true := by decide +kernel

theorem case5BRange8Part3 :
    case5RangeCheck (case5BBatchEntryOK 8) 12 4 = true := by decide +kernel

theorem case5BRange8Part4 :
    case5RangeCheck (case5BBatchEntryOK 8) 16 4 = true := by decide +kernel

theorem case5BRange8Part5 :
    case5RangeCheck (case5BBatchEntryOK 8) 20 4 = true := by decide +kernel

theorem case5BRange8Part6 :
    case5RangeCheck (case5BBatchEntryOK 8) 24 4 = true := by decide +kernel

theorem case5BRangeAll8Prefix8 :
    case5RangeCheck (case5BBatchEntryOK 8) 0 8 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 8) 0 4 4 case5BRange8Part0 case5BRange8Part1

theorem case5BRangeAll8Prefix12 :
    case5RangeCheck (case5BBatchEntryOK 8) 0 12 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 8) 0 8 4 case5BRangeAll8Prefix8 case5BRange8Part2

theorem case5BRangeAll8Prefix16 :
    case5RangeCheck (case5BBatchEntryOK 8) 0 16 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 8) 0 12 4 case5BRangeAll8Prefix12 case5BRange8Part3

theorem case5BRangeAll8Prefix20 :
    case5RangeCheck (case5BBatchEntryOK 8) 0 20 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 8) 0 16 4 case5BRangeAll8Prefix16 case5BRange8Part4

theorem case5BRangeAll8Prefix24 :
    case5RangeCheck (case5BBatchEntryOK 8) 0 24 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 8) 0 20 4 case5BRangeAll8Prefix20 case5BRange8Part5

theorem case5BRangeAll8 :
    case5RangeCheck (case5BBatchEntryOK 8) 0 28 = true :=
  case5RangeCheck_join (case5BBatchEntryOK 8) 0 24 4 case5BRangeAll8Prefix24 case5BRange8Part6

theorem case5BBatchValid8 : (case5BBatch 8).all case5BEntryCheck = true :=
  case5BBatchValid_of_range 8 28 case5BBatchLength8 case5BRangeAll8

theorem case5BEntryMem224 : case5BEntry224 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem225 : case5BEntry225 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem226 : case5BEntry226 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem227 : case5BEntry227 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem228 : case5BEntry228 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem229 : case5BEntry229 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem230 : case5BEntry230 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem231 : case5BEntry231 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem232 : case5BEntry232 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem233 : case5BEntry233 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem234 : case5BEntry234 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem235 : case5BEntry235 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem236 : case5BEntry236 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem237 : case5BEntry237 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem238 : case5BEntry238 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem239 : case5BEntry239 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem240 : case5BEntry240 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem241 : case5BEntry241 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem242 : case5BEntry242 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem243 : case5BEntry243 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem244 : case5BEntry244 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem245 : case5BEntry245 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem246 : case5BEntry246 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem247 : case5BEntry247 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem248 : case5BEntry248 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem249 : case5BEntry249 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem250 : case5BEntry250 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case5BEntryMem251 : case5BEntry251 ∈ case5BTable := by
  rw [case5BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
