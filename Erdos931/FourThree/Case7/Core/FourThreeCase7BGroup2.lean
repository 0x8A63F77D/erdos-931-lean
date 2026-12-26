module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BBatchLength6 : (case7BBatch 6).length = 28 := by decide

theorem case7BRange6Part0 :
    case7RangeCheck (case7BBatchEntryOK 6) 0 4 = true := by decide +kernel

theorem case7BRange6Part1 :
    case7RangeCheck (case7BBatchEntryOK 6) 4 4 = true := by decide +kernel

theorem case7BRange6Part2 :
    case7RangeCheck (case7BBatchEntryOK 6) 8 4 = true := by decide +kernel

theorem case7BRange6Part3 :
    case7RangeCheck (case7BBatchEntryOK 6) 12 4 = true := by decide +kernel

theorem case7BRange6Part4 :
    case7RangeCheck (case7BBatchEntryOK 6) 16 4 = true := by decide +kernel

theorem case7BRange6Part5 :
    case7RangeCheck (case7BBatchEntryOK 6) 20 4 = true := by decide +kernel

theorem case7BRange6Part6 :
    case7RangeCheck (case7BBatchEntryOK 6) 24 4 = true := by decide +kernel

theorem case7BRangeAll6Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 6) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 6) 0 4 4 case7BRange6Part0 case7BRange6Part1

theorem case7BRangeAll6Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 6) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 6) 0 8 4 case7BRangeAll6Prefix8 case7BRange6Part2

theorem case7BRangeAll6Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 6) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 6) 0 12 4 case7BRangeAll6Prefix12 case7BRange6Part3

theorem case7BRangeAll6Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 6) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 6) 0 16 4 case7BRangeAll6Prefix16 case7BRange6Part4

theorem case7BRangeAll6Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 6) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 6) 0 20 4 case7BRangeAll6Prefix20 case7BRange6Part5

theorem case7BRangeAll6 :
    case7RangeCheck (case7BBatchEntryOK 6) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 6) 0 24 4 case7BRangeAll6Prefix24 case7BRange6Part6

theorem case7BBatchValid6 : (case7BBatch 6).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 6 28 case7BBatchLength6 case7BRangeAll6

theorem case7BEntryMem168 : case7BEntry168 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem169 : case7BEntry169 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem170 : case7BEntry170 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem171 : case7BEntry171 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem172 : case7BEntry172 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem173 : case7BEntry173 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem174 : case7BEntry174 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem175 : case7BEntry175 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem176 : case7BEntry176 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem177 : case7BEntry177 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem178 : case7BEntry178 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem179 : case7BEntry179 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem180 : case7BEntry180 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem181 : case7BEntry181 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem182 : case7BEntry182 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem183 : case7BEntry183 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem184 : case7BEntry184 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem185 : case7BEntry185 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem186 : case7BEntry186 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem187 : case7BEntry187 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem188 : case7BEntry188 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem189 : case7BEntry189 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem190 : case7BEntry190 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem191 : case7BEntry191 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem192 : case7BEntry192 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem193 : case7BEntry193 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem194 : case7BEntry194 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BEntryMem195 : case7BEntry195 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case7BBatchLength7 : (case7BBatch 7).length = 28 := by decide

theorem case7BRange7Part0 :
    case7RangeCheck (case7BBatchEntryOK 7) 0 4 = true := by decide +kernel

theorem case7BRange7Part1 :
    case7RangeCheck (case7BBatchEntryOK 7) 4 4 = true := by decide +kernel

theorem case7BRange7Part2 :
    case7RangeCheck (case7BBatchEntryOK 7) 8 4 = true := by decide +kernel

theorem case7BRange7Part3 :
    case7RangeCheck (case7BBatchEntryOK 7) 12 4 = true := by decide +kernel

theorem case7BRange7Part4 :
    case7RangeCheck (case7BBatchEntryOK 7) 16 4 = true := by decide +kernel

theorem case7BRange7Part5 :
    case7RangeCheck (case7BBatchEntryOK 7) 20 4 = true := by decide +kernel

theorem case7BRange7Part6 :
    case7RangeCheck (case7BBatchEntryOK 7) 24 4 = true := by decide +kernel

theorem case7BRangeAll7Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 7) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 7) 0 4 4 case7BRange7Part0 case7BRange7Part1

theorem case7BRangeAll7Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 7) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 7) 0 8 4 case7BRangeAll7Prefix8 case7BRange7Part2

theorem case7BRangeAll7Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 7) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 7) 0 12 4 case7BRangeAll7Prefix12 case7BRange7Part3

theorem case7BRangeAll7Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 7) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 7) 0 16 4 case7BRangeAll7Prefix16 case7BRange7Part4

theorem case7BRangeAll7Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 7) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 7) 0 20 4 case7BRangeAll7Prefix20 case7BRange7Part5

theorem case7BRangeAll7 :
    case7RangeCheck (case7BBatchEntryOK 7) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 7) 0 24 4 case7BRangeAll7Prefix24 case7BRange7Part6

theorem case7BBatchValid7 : (case7BBatch 7).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 7 28 case7BBatchLength7 case7BRangeAll7

theorem case7BEntryMem196 : case7BEntry196 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem197 : case7BEntry197 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem198 : case7BEntry198 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem199 : case7BEntry199 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem200 : case7BEntry200 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem201 : case7BEntry201 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem202 : case7BEntry202 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem203 : case7BEntry203 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem204 : case7BEntry204 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem205 : case7BEntry205 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem206 : case7BEntry206 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem207 : case7BEntry207 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem208 : case7BEntry208 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem209 : case7BEntry209 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem210 : case7BEntry210 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem211 : case7BEntry211 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem212 : case7BEntry212 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem213 : case7BEntry213 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem214 : case7BEntry214 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem215 : case7BEntry215 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem216 : case7BEntry216 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem217 : case7BEntry217 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem218 : case7BEntry218 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem219 : case7BEntry219 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem220 : case7BEntry220 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem221 : case7BEntry221 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem222 : case7BEntry222 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BEntryMem223 : case7BEntry223 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case7BBatchLength8 : (case7BBatch 8).length = 28 := by decide

theorem case7BRange8Part0 :
    case7RangeCheck (case7BBatchEntryOK 8) 0 4 = true := by decide +kernel

theorem case7BRange8Part1 :
    case7RangeCheck (case7BBatchEntryOK 8) 4 4 = true := by decide +kernel

theorem case7BRange8Part2 :
    case7RangeCheck (case7BBatchEntryOK 8) 8 4 = true := by decide +kernel

theorem case7BRange8Part3 :
    case7RangeCheck (case7BBatchEntryOK 8) 12 4 = true := by decide +kernel

theorem case7BRange8Part4 :
    case7RangeCheck (case7BBatchEntryOK 8) 16 4 = true := by decide +kernel

theorem case7BRange8Part5 :
    case7RangeCheck (case7BBatchEntryOK 8) 20 4 = true := by decide +kernel

theorem case7BRange8Part6 :
    case7RangeCheck (case7BBatchEntryOK 8) 24 4 = true := by decide +kernel

theorem case7BRangeAll8Prefix8 :
    case7RangeCheck (case7BBatchEntryOK 8) 0 8 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 8) 0 4 4 case7BRange8Part0 case7BRange8Part1

theorem case7BRangeAll8Prefix12 :
    case7RangeCheck (case7BBatchEntryOK 8) 0 12 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 8) 0 8 4 case7BRangeAll8Prefix8 case7BRange8Part2

theorem case7BRangeAll8Prefix16 :
    case7RangeCheck (case7BBatchEntryOK 8) 0 16 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 8) 0 12 4 case7BRangeAll8Prefix12 case7BRange8Part3

theorem case7BRangeAll8Prefix20 :
    case7RangeCheck (case7BBatchEntryOK 8) 0 20 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 8) 0 16 4 case7BRangeAll8Prefix16 case7BRange8Part4

theorem case7BRangeAll8Prefix24 :
    case7RangeCheck (case7BBatchEntryOK 8) 0 24 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 8) 0 20 4 case7BRangeAll8Prefix20 case7BRange8Part5

theorem case7BRangeAll8 :
    case7RangeCheck (case7BBatchEntryOK 8) 0 28 = true :=
  case7RangeCheck_join (case7BBatchEntryOK 8) 0 24 4 case7BRangeAll8Prefix24 case7BRange8Part6

theorem case7BBatchValid8 : (case7BBatch 8).all case7BEntryCheck = true :=
  case7BBatchValid_of_range 8 28 case7BBatchLength8 case7BRangeAll8

theorem case7BEntryMem224 : case7BEntry224 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem225 : case7BEntry225 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem226 : case7BEntry226 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem227 : case7BEntry227 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem228 : case7BEntry228 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem229 : case7BEntry229 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem230 : case7BEntry230 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem231 : case7BEntry231 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem232 : case7BEntry232 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem233 : case7BEntry233 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem234 : case7BEntry234 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem235 : case7BEntry235 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem236 : case7BEntry236 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem237 : case7BEntry237 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem238 : case7BEntry238 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem239 : case7BEntry239 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem240 : case7BEntry240 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem241 : case7BEntry241 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem242 : case7BEntry242 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem243 : case7BEntry243 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem244 : case7BEntry244 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem245 : case7BEntry245 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem246 : case7BEntry246 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem247 : case7BEntry247 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem248 : case7BEntry248 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem249 : case7BEntry249 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem250 : case7BEntry250 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case7BEntryMem251 : case7BEntry251 ∈ case7BTable := by
  rw [case7BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
