module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BBatchLength6 : (case4BBatch 6).length = 28 := by decide

theorem case4BRange6Part0 :
    case4RangeCheck (case4BBatchEntryOK 6) 0 4 = true := by decide +kernel

theorem case4BRange6Part1 :
    case4RangeCheck (case4BBatchEntryOK 6) 4 4 = true := by decide +kernel

theorem case4BRange6Part2 :
    case4RangeCheck (case4BBatchEntryOK 6) 8 4 = true := by decide +kernel

theorem case4BRange6Part3 :
    case4RangeCheck (case4BBatchEntryOK 6) 12 4 = true := by decide +kernel

theorem case4BRange6Part4 :
    case4RangeCheck (case4BBatchEntryOK 6) 16 4 = true := by decide +kernel

theorem case4BRange6Part5 :
    case4RangeCheck (case4BBatchEntryOK 6) 20 4 = true := by decide +kernel

theorem case4BRange6Part6 :
    case4RangeCheck (case4BBatchEntryOK 6) 24 4 = true := by decide +kernel

theorem case4BRangeAll6Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 6) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 6) 0 4 4 case4BRange6Part0 case4BRange6Part1

theorem case4BRangeAll6Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 6) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 6) 0 8 4 case4BRangeAll6Prefix8 case4BRange6Part2

theorem case4BRangeAll6Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 6) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 6) 0 12 4 case4BRangeAll6Prefix12 case4BRange6Part3

theorem case4BRangeAll6Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 6) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 6) 0 16 4 case4BRangeAll6Prefix16 case4BRange6Part4

theorem case4BRangeAll6Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 6) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 6) 0 20 4 case4BRangeAll6Prefix20 case4BRange6Part5

theorem case4BRangeAll6 :
    case4RangeCheck (case4BBatchEntryOK 6) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 6) 0 24 4 case4BRangeAll6Prefix24 case4BRange6Part6

theorem case4BBatchValid6 : (case4BBatch 6).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 6 28 case4BBatchLength6 case4BRangeAll6

theorem case4BEntryMem168 : case4BEntry168 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem169 : case4BEntry169 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem170 : case4BEntry170 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem171 : case4BEntry171 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem172 : case4BEntry172 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem173 : case4BEntry173 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem174 : case4BEntry174 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem175 : case4BEntry175 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem176 : case4BEntry176 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem177 : case4BEntry177 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem178 : case4BEntry178 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem179 : case4BEntry179 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem180 : case4BEntry180 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem181 : case4BEntry181 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem182 : case4BEntry182 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem183 : case4BEntry183 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem184 : case4BEntry184 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem185 : case4BEntry185 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem186 : case4BEntry186 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem187 : case4BEntry187 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem188 : case4BEntry188 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem189 : case4BEntry189 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem190 : case4BEntry190 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem191 : case4BEntry191 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem192 : case4BEntry192 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem193 : case4BEntry193 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem194 : case4BEntry194 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BEntryMem195 : case4BEntry195 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨6, by decide, by decide +kernel⟩

theorem case4BBatchLength7 : (case4BBatch 7).length = 28 := by decide

theorem case4BRange7Part0 :
    case4RangeCheck (case4BBatchEntryOK 7) 0 4 = true := by decide +kernel

theorem case4BRange7Part1 :
    case4RangeCheck (case4BBatchEntryOK 7) 4 4 = true := by decide +kernel

theorem case4BRange7Part2 :
    case4RangeCheck (case4BBatchEntryOK 7) 8 4 = true := by decide +kernel

theorem case4BRange7Part3 :
    case4RangeCheck (case4BBatchEntryOK 7) 12 4 = true := by decide +kernel

theorem case4BRange7Part4 :
    case4RangeCheck (case4BBatchEntryOK 7) 16 4 = true := by decide +kernel

theorem case4BRange7Part5 :
    case4RangeCheck (case4BBatchEntryOK 7) 20 4 = true := by decide +kernel

theorem case4BRange7Part6 :
    case4RangeCheck (case4BBatchEntryOK 7) 24 4 = true := by decide +kernel

theorem case4BRangeAll7Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 7) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 7) 0 4 4 case4BRange7Part0 case4BRange7Part1

theorem case4BRangeAll7Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 7) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 7) 0 8 4 case4BRangeAll7Prefix8 case4BRange7Part2

theorem case4BRangeAll7Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 7) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 7) 0 12 4 case4BRangeAll7Prefix12 case4BRange7Part3

theorem case4BRangeAll7Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 7) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 7) 0 16 4 case4BRangeAll7Prefix16 case4BRange7Part4

theorem case4BRangeAll7Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 7) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 7) 0 20 4 case4BRangeAll7Prefix20 case4BRange7Part5

theorem case4BRangeAll7 :
    case4RangeCheck (case4BBatchEntryOK 7) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 7) 0 24 4 case4BRangeAll7Prefix24 case4BRange7Part6

theorem case4BBatchValid7 : (case4BBatch 7).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 7 28 case4BBatchLength7 case4BRangeAll7

theorem case4BEntryMem196 : case4BEntry196 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem197 : case4BEntry197 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem198 : case4BEntry198 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem199 : case4BEntry199 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem200 : case4BEntry200 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem201 : case4BEntry201 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem202 : case4BEntry202 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem203 : case4BEntry203 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem204 : case4BEntry204 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem205 : case4BEntry205 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem206 : case4BEntry206 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem207 : case4BEntry207 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem208 : case4BEntry208 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem209 : case4BEntry209 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem210 : case4BEntry210 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem211 : case4BEntry211 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem212 : case4BEntry212 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem213 : case4BEntry213 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem214 : case4BEntry214 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem215 : case4BEntry215 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem216 : case4BEntry216 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem217 : case4BEntry217 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem218 : case4BEntry218 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem219 : case4BEntry219 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem220 : case4BEntry220 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem221 : case4BEntry221 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem222 : case4BEntry222 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BEntryMem223 : case4BEntry223 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨7, by decide, by decide +kernel⟩

theorem case4BBatchLength8 : (case4BBatch 8).length = 28 := by decide

theorem case4BRange8Part0 :
    case4RangeCheck (case4BBatchEntryOK 8) 0 4 = true := by decide +kernel

theorem case4BRange8Part1 :
    case4RangeCheck (case4BBatchEntryOK 8) 4 4 = true := by decide +kernel

theorem case4BRange8Part2 :
    case4RangeCheck (case4BBatchEntryOK 8) 8 4 = true := by decide +kernel

theorem case4BRange8Part3 :
    case4RangeCheck (case4BBatchEntryOK 8) 12 4 = true := by decide +kernel

theorem case4BRange8Part4 :
    case4RangeCheck (case4BBatchEntryOK 8) 16 4 = true := by decide +kernel

theorem case4BRange8Part5 :
    case4RangeCheck (case4BBatchEntryOK 8) 20 4 = true := by decide +kernel

theorem case4BRange8Part6 :
    case4RangeCheck (case4BBatchEntryOK 8) 24 4 = true := by decide +kernel

theorem case4BRangeAll8Prefix8 :
    case4RangeCheck (case4BBatchEntryOK 8) 0 8 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 8) 0 4 4 case4BRange8Part0 case4BRange8Part1

theorem case4BRangeAll8Prefix12 :
    case4RangeCheck (case4BBatchEntryOK 8) 0 12 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 8) 0 8 4 case4BRangeAll8Prefix8 case4BRange8Part2

theorem case4BRangeAll8Prefix16 :
    case4RangeCheck (case4BBatchEntryOK 8) 0 16 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 8) 0 12 4 case4BRangeAll8Prefix12 case4BRange8Part3

theorem case4BRangeAll8Prefix20 :
    case4RangeCheck (case4BBatchEntryOK 8) 0 20 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 8) 0 16 4 case4BRangeAll8Prefix16 case4BRange8Part4

theorem case4BRangeAll8Prefix24 :
    case4RangeCheck (case4BBatchEntryOK 8) 0 24 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 8) 0 20 4 case4BRangeAll8Prefix20 case4BRange8Part5

theorem case4BRangeAll8 :
    case4RangeCheck (case4BBatchEntryOK 8) 0 28 = true :=
  case4RangeCheck_join (case4BBatchEntryOK 8) 0 24 4 case4BRangeAll8Prefix24 case4BRange8Part6

theorem case4BBatchValid8 : (case4BBatch 8).all case4BEntryCheck = true :=
  case4BBatchValid_of_range 8 28 case4BBatchLength8 case4BRangeAll8

theorem case4BEntryMem224 : case4BEntry224 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem225 : case4BEntry225 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem226 : case4BEntry226 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem227 : case4BEntry227 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem228 : case4BEntry228 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem229 : case4BEntry229 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem230 : case4BEntry230 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem231 : case4BEntry231 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem232 : case4BEntry232 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem233 : case4BEntry233 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem234 : case4BEntry234 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem235 : case4BEntry235 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem236 : case4BEntry236 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem237 : case4BEntry237 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem238 : case4BEntry238 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem239 : case4BEntry239 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem240 : case4BEntry240 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem241 : case4BEntry241 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem242 : case4BEntry242 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem243 : case4BEntry243 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem244 : case4BEntry244 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem245 : case4BEntry245 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem246 : case4BEntry246 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem247 : case4BEntry247 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem248 : case4BEntry248 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem249 : case4BEntry249 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem250 : case4BEntry250 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

theorem case4BEntryMem251 : case4BEntry251 ∈ case4BTable := by
  rw [case4BTableCover]
  exact List.mem_flatMap.mpr ⟨8, by decide, by decide +kernel⟩

end Conjectures.Erdos.P931.FourThree
