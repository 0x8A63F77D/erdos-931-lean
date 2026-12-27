module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block120FastCheck : case5BlockOk 120 = true :=
  case5FastBlock_sound 120 (by decide +kernel)

theorem case5Block120CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 4 = true :=
  case5Coordinates_of_block 120 0 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 120) 4 4 = true :=
  case5Coordinates_of_block 120 4 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 120) 8 4 = true :=
  case5Coordinates_of_block 120 8 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 120) 12 4 = true :=
  case5Coordinates_of_block 120 12 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 120) 16 4 = true :=
  case5Coordinates_of_block 120 16 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 120) 20 4 = true :=
  case5Coordinates_of_block 120 20 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 120) 24 4 = true :=
  case5Coordinates_of_block 120 24 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 120) 28 4 = true :=
  case5Coordinates_of_block 120 28 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 120) 32 4 = true :=
  case5Coordinates_of_block 120 32 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 120) 36 4 = true :=
  case5Coordinates_of_block 120 36 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 120) 40 4 = true :=
  case5Coordinates_of_block 120 40 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 120) 44 4 = true :=
  case5Coordinates_of_block 120 44 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 120) 48 4 = true :=
  case5Coordinates_of_block 120 48 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 120) 52 4 = true :=
  case5Coordinates_of_block 120 52 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 120) 56 4 = true :=
  case5Coordinates_of_block 120 56 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 120) 60 4 = true :=
  case5Coordinates_of_block 120 60 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 120) 64 4 = true :=
  case5Coordinates_of_block 120 64 4 case5Block120FastCheck (by decide)

theorem case5Block120CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 120) 68 2 = true :=
  case5Coordinates_of_block 120 68 2 case5Block120FastCheck (by decide)

theorem case5Block120CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 4 4 case5Block120CoordChunk0 case5Block120CoordChunk1

theorem case5Block120CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 8 4 case5Block120CoordinatesPrefix8 case5Block120CoordChunk2

theorem case5Block120CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 12 4 case5Block120CoordinatesPrefix12 case5Block120CoordChunk3

theorem case5Block120CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 16 4 case5Block120CoordinatesPrefix16 case5Block120CoordChunk4

theorem case5Block120CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 20 4 case5Block120CoordinatesPrefix20 case5Block120CoordChunk5

theorem case5Block120CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 24 4 case5Block120CoordinatesPrefix24 case5Block120CoordChunk6

theorem case5Block120CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 28 4 case5Block120CoordinatesPrefix28 case5Block120CoordChunk7

theorem case5Block120CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 32 4 case5Block120CoordinatesPrefix32 case5Block120CoordChunk8

theorem case5Block120CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 36 4 case5Block120CoordinatesPrefix36 case5Block120CoordChunk9

theorem case5Block120CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 40 4 case5Block120CoordinatesPrefix40 case5Block120CoordChunk10

theorem case5Block120CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 44 4 case5Block120CoordinatesPrefix44 case5Block120CoordChunk11

theorem case5Block120CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 48 4 case5Block120CoordinatesPrefix48 case5Block120CoordChunk12

theorem case5Block120CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 52 4 case5Block120CoordinatesPrefix52 case5Block120CoordChunk13

theorem case5Block120CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 56 4 case5Block120CoordinatesPrefix56 case5Block120CoordChunk14

theorem case5Block120CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 60 4 case5Block120CoordinatesPrefix60 case5Block120CoordChunk15

theorem case5Block120CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 64 4 case5Block120CoordinatesPrefix64 case5Block120CoordChunk16

theorem case5Block120Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 120) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 120) 0 68 2 case5Block120CoordinatesPrefix68 case5Block120CoordChunk17

theorem case5Block120CacheLength :
    (case5LookupBlock case5BlockCache 120).length = 70 := by decide

theorem case5BlockChunk120 : case5RangeCheck case5BlockOk 120 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 120 case5Block120CacheLength case5Block120Coordinates)

private theorem case5Block121FastCheck : case5BlockOk 121 = true :=
  case5FastBlock_sound 121 (by decide +kernel)

theorem case5Block121CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 4 = true :=
  case5Coordinates_of_block 121 0 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 121) 4 4 = true :=
  case5Coordinates_of_block 121 4 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 121) 8 4 = true :=
  case5Coordinates_of_block 121 8 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 121) 12 4 = true :=
  case5Coordinates_of_block 121 12 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 121) 16 4 = true :=
  case5Coordinates_of_block 121 16 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 121) 20 4 = true :=
  case5Coordinates_of_block 121 20 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 121) 24 4 = true :=
  case5Coordinates_of_block 121 24 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 121) 28 4 = true :=
  case5Coordinates_of_block 121 28 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 121) 32 4 = true :=
  case5Coordinates_of_block 121 32 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 121) 36 4 = true :=
  case5Coordinates_of_block 121 36 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 121) 40 4 = true :=
  case5Coordinates_of_block 121 40 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 121) 44 4 = true :=
  case5Coordinates_of_block 121 44 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 121) 48 4 = true :=
  case5Coordinates_of_block 121 48 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 121) 52 4 = true :=
  case5Coordinates_of_block 121 52 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 121) 56 4 = true :=
  case5Coordinates_of_block 121 56 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 121) 60 4 = true :=
  case5Coordinates_of_block 121 60 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 121) 64 4 = true :=
  case5Coordinates_of_block 121 64 4 case5Block121FastCheck (by decide)

theorem case5Block121CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 121) 68 2 = true :=
  case5Coordinates_of_block 121 68 2 case5Block121FastCheck (by decide)

theorem case5Block121CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 4 4 case5Block121CoordChunk0 case5Block121CoordChunk1

theorem case5Block121CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 8 4 case5Block121CoordinatesPrefix8 case5Block121CoordChunk2

theorem case5Block121CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 12 4 case5Block121CoordinatesPrefix12 case5Block121CoordChunk3

theorem case5Block121CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 16 4 case5Block121CoordinatesPrefix16 case5Block121CoordChunk4

theorem case5Block121CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 20 4 case5Block121CoordinatesPrefix20 case5Block121CoordChunk5

theorem case5Block121CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 24 4 case5Block121CoordinatesPrefix24 case5Block121CoordChunk6

theorem case5Block121CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 28 4 case5Block121CoordinatesPrefix28 case5Block121CoordChunk7

theorem case5Block121CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 32 4 case5Block121CoordinatesPrefix32 case5Block121CoordChunk8

theorem case5Block121CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 36 4 case5Block121CoordinatesPrefix36 case5Block121CoordChunk9

theorem case5Block121CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 40 4 case5Block121CoordinatesPrefix40 case5Block121CoordChunk10

theorem case5Block121CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 44 4 case5Block121CoordinatesPrefix44 case5Block121CoordChunk11

theorem case5Block121CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 48 4 case5Block121CoordinatesPrefix48 case5Block121CoordChunk12

theorem case5Block121CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 52 4 case5Block121CoordinatesPrefix52 case5Block121CoordChunk13

theorem case5Block121CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 56 4 case5Block121CoordinatesPrefix56 case5Block121CoordChunk14

theorem case5Block121CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 60 4 case5Block121CoordinatesPrefix60 case5Block121CoordChunk15

theorem case5Block121CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 64 4 case5Block121CoordinatesPrefix64 case5Block121CoordChunk16

theorem case5Block121Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 121) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 121) 0 68 2 case5Block121CoordinatesPrefix68 case5Block121CoordChunk17

theorem case5Block121CacheLength :
    (case5LookupBlock case5BlockCache 121).length = 70 := by decide

theorem case5BlockChunk121 : case5RangeCheck case5BlockOk 121 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 121 case5Block121CacheLength case5Block121Coordinates)

private theorem case5Block122FastCheck : case5BlockOk 122 = true :=
  case5FastBlock_sound 122 (by decide +kernel)

theorem case5Block122CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 4 = true :=
  case5Coordinates_of_block 122 0 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 122) 4 4 = true :=
  case5Coordinates_of_block 122 4 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 122) 8 4 = true :=
  case5Coordinates_of_block 122 8 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 122) 12 4 = true :=
  case5Coordinates_of_block 122 12 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 122) 16 4 = true :=
  case5Coordinates_of_block 122 16 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 122) 20 4 = true :=
  case5Coordinates_of_block 122 20 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 122) 24 4 = true :=
  case5Coordinates_of_block 122 24 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 122) 28 4 = true :=
  case5Coordinates_of_block 122 28 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 122) 32 4 = true :=
  case5Coordinates_of_block 122 32 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 122) 36 4 = true :=
  case5Coordinates_of_block 122 36 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 122) 40 4 = true :=
  case5Coordinates_of_block 122 40 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 122) 44 4 = true :=
  case5Coordinates_of_block 122 44 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 122) 48 4 = true :=
  case5Coordinates_of_block 122 48 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 122) 52 4 = true :=
  case5Coordinates_of_block 122 52 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 122) 56 4 = true :=
  case5Coordinates_of_block 122 56 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 122) 60 4 = true :=
  case5Coordinates_of_block 122 60 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 122) 64 4 = true :=
  case5Coordinates_of_block 122 64 4 case5Block122FastCheck (by decide)

theorem case5Block122CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 122) 68 2 = true :=
  case5Coordinates_of_block 122 68 2 case5Block122FastCheck (by decide)

theorem case5Block122CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 4 4 case5Block122CoordChunk0 case5Block122CoordChunk1

theorem case5Block122CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 8 4 case5Block122CoordinatesPrefix8 case5Block122CoordChunk2

theorem case5Block122CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 12 4 case5Block122CoordinatesPrefix12 case5Block122CoordChunk3

theorem case5Block122CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 16 4 case5Block122CoordinatesPrefix16 case5Block122CoordChunk4

theorem case5Block122CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 20 4 case5Block122CoordinatesPrefix20 case5Block122CoordChunk5

theorem case5Block122CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 24 4 case5Block122CoordinatesPrefix24 case5Block122CoordChunk6

theorem case5Block122CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 28 4 case5Block122CoordinatesPrefix28 case5Block122CoordChunk7

theorem case5Block122CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 32 4 case5Block122CoordinatesPrefix32 case5Block122CoordChunk8

theorem case5Block122CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 36 4 case5Block122CoordinatesPrefix36 case5Block122CoordChunk9

theorem case5Block122CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 40 4 case5Block122CoordinatesPrefix40 case5Block122CoordChunk10

theorem case5Block122CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 44 4 case5Block122CoordinatesPrefix44 case5Block122CoordChunk11

theorem case5Block122CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 48 4 case5Block122CoordinatesPrefix48 case5Block122CoordChunk12

theorem case5Block122CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 52 4 case5Block122CoordinatesPrefix52 case5Block122CoordChunk13

theorem case5Block122CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 56 4 case5Block122CoordinatesPrefix56 case5Block122CoordChunk14

theorem case5Block122CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 60 4 case5Block122CoordinatesPrefix60 case5Block122CoordChunk15

theorem case5Block122CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 64 4 case5Block122CoordinatesPrefix64 case5Block122CoordChunk16

theorem case5Block122Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 122) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 122) 0 68 2 case5Block122CoordinatesPrefix68 case5Block122CoordChunk17

theorem case5Block122CacheLength :
    (case5LookupBlock case5BlockCache 122).length = 70 := by decide

theorem case5BlockChunk122 : case5RangeCheck case5BlockOk 122 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 122 case5Block122CacheLength case5Block122Coordinates)

private theorem case5Block123FastCheck : case5BlockOk 123 = true :=
  case5FastBlock_sound 123 (by decide +kernel)

theorem case5Block123CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 4 = true :=
  case5Coordinates_of_block 123 0 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 123) 4 4 = true :=
  case5Coordinates_of_block 123 4 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 123) 8 4 = true :=
  case5Coordinates_of_block 123 8 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 123) 12 4 = true :=
  case5Coordinates_of_block 123 12 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 123) 16 4 = true :=
  case5Coordinates_of_block 123 16 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 123) 20 4 = true :=
  case5Coordinates_of_block 123 20 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 123) 24 4 = true :=
  case5Coordinates_of_block 123 24 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 123) 28 4 = true :=
  case5Coordinates_of_block 123 28 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 123) 32 4 = true :=
  case5Coordinates_of_block 123 32 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 123) 36 4 = true :=
  case5Coordinates_of_block 123 36 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 123) 40 4 = true :=
  case5Coordinates_of_block 123 40 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 123) 44 4 = true :=
  case5Coordinates_of_block 123 44 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 123) 48 4 = true :=
  case5Coordinates_of_block 123 48 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 123) 52 4 = true :=
  case5Coordinates_of_block 123 52 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 123) 56 4 = true :=
  case5Coordinates_of_block 123 56 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 123) 60 4 = true :=
  case5Coordinates_of_block 123 60 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 123) 64 4 = true :=
  case5Coordinates_of_block 123 64 4 case5Block123FastCheck (by decide)

theorem case5Block123CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 123) 68 2 = true :=
  case5Coordinates_of_block 123 68 2 case5Block123FastCheck (by decide)

theorem case5Block123CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 4 4 case5Block123CoordChunk0 case5Block123CoordChunk1

theorem case5Block123CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 8 4 case5Block123CoordinatesPrefix8 case5Block123CoordChunk2

theorem case5Block123CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 12 4 case5Block123CoordinatesPrefix12 case5Block123CoordChunk3

theorem case5Block123CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 16 4 case5Block123CoordinatesPrefix16 case5Block123CoordChunk4

theorem case5Block123CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 20 4 case5Block123CoordinatesPrefix20 case5Block123CoordChunk5

theorem case5Block123CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 24 4 case5Block123CoordinatesPrefix24 case5Block123CoordChunk6

theorem case5Block123CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 28 4 case5Block123CoordinatesPrefix28 case5Block123CoordChunk7

theorem case5Block123CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 32 4 case5Block123CoordinatesPrefix32 case5Block123CoordChunk8

theorem case5Block123CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 36 4 case5Block123CoordinatesPrefix36 case5Block123CoordChunk9

theorem case5Block123CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 40 4 case5Block123CoordinatesPrefix40 case5Block123CoordChunk10

theorem case5Block123CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 44 4 case5Block123CoordinatesPrefix44 case5Block123CoordChunk11

theorem case5Block123CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 48 4 case5Block123CoordinatesPrefix48 case5Block123CoordChunk12

theorem case5Block123CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 52 4 case5Block123CoordinatesPrefix52 case5Block123CoordChunk13

theorem case5Block123CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 56 4 case5Block123CoordinatesPrefix56 case5Block123CoordChunk14

theorem case5Block123CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 60 4 case5Block123CoordinatesPrefix60 case5Block123CoordChunk15

theorem case5Block123CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 64 4 case5Block123CoordinatesPrefix64 case5Block123CoordChunk16

theorem case5Block123Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 123) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 123) 0 68 2 case5Block123CoordinatesPrefix68 case5Block123CoordChunk17

theorem case5Block123CacheLength :
    (case5LookupBlock case5BlockCache 123).length = 70 := by decide

theorem case5BlockChunk123 : case5RangeCheck case5BlockOk 123 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 123 case5Block123CacheLength case5Block123Coordinates)

private theorem case5Block124FastCheck : case5BlockOk 124 = true :=
  case5FastBlock_sound 124 (by decide +kernel)

theorem case5Block124CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 4 = true :=
  case5Coordinates_of_block 124 0 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 124) 4 4 = true :=
  case5Coordinates_of_block 124 4 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 124) 8 4 = true :=
  case5Coordinates_of_block 124 8 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 124) 12 4 = true :=
  case5Coordinates_of_block 124 12 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 124) 16 4 = true :=
  case5Coordinates_of_block 124 16 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 124) 20 4 = true :=
  case5Coordinates_of_block 124 20 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 124) 24 4 = true :=
  case5Coordinates_of_block 124 24 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 124) 28 4 = true :=
  case5Coordinates_of_block 124 28 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 124) 32 4 = true :=
  case5Coordinates_of_block 124 32 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 124) 36 4 = true :=
  case5Coordinates_of_block 124 36 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 124) 40 4 = true :=
  case5Coordinates_of_block 124 40 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 124) 44 4 = true :=
  case5Coordinates_of_block 124 44 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 124) 48 4 = true :=
  case5Coordinates_of_block 124 48 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 124) 52 4 = true :=
  case5Coordinates_of_block 124 52 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 124) 56 4 = true :=
  case5Coordinates_of_block 124 56 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 124) 60 4 = true :=
  case5Coordinates_of_block 124 60 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 124) 64 4 = true :=
  case5Coordinates_of_block 124 64 4 case5Block124FastCheck (by decide)

theorem case5Block124CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 124) 68 2 = true :=
  case5Coordinates_of_block 124 68 2 case5Block124FastCheck (by decide)

theorem case5Block124CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 4 4 case5Block124CoordChunk0 case5Block124CoordChunk1

theorem case5Block124CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 8 4 case5Block124CoordinatesPrefix8 case5Block124CoordChunk2

theorem case5Block124CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 12 4 case5Block124CoordinatesPrefix12 case5Block124CoordChunk3

theorem case5Block124CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 16 4 case5Block124CoordinatesPrefix16 case5Block124CoordChunk4

theorem case5Block124CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 20 4 case5Block124CoordinatesPrefix20 case5Block124CoordChunk5

theorem case5Block124CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 24 4 case5Block124CoordinatesPrefix24 case5Block124CoordChunk6

theorem case5Block124CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 28 4 case5Block124CoordinatesPrefix28 case5Block124CoordChunk7

theorem case5Block124CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 32 4 case5Block124CoordinatesPrefix32 case5Block124CoordChunk8

theorem case5Block124CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 36 4 case5Block124CoordinatesPrefix36 case5Block124CoordChunk9

theorem case5Block124CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 40 4 case5Block124CoordinatesPrefix40 case5Block124CoordChunk10

theorem case5Block124CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 44 4 case5Block124CoordinatesPrefix44 case5Block124CoordChunk11

theorem case5Block124CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 48 4 case5Block124CoordinatesPrefix48 case5Block124CoordChunk12

theorem case5Block124CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 52 4 case5Block124CoordinatesPrefix52 case5Block124CoordChunk13

theorem case5Block124CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 56 4 case5Block124CoordinatesPrefix56 case5Block124CoordChunk14

theorem case5Block124CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 60 4 case5Block124CoordinatesPrefix60 case5Block124CoordChunk15

theorem case5Block124CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 64 4 case5Block124CoordinatesPrefix64 case5Block124CoordChunk16

theorem case5Block124Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 124) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 124) 0 68 2 case5Block124CoordinatesPrefix68 case5Block124CoordChunk17

theorem case5Block124CacheLength :
    (case5LookupBlock case5BlockCache 124).length = 70 := by decide

theorem case5BlockChunk124 : case5RangeCheck case5BlockOk 124 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 124 case5Block124CacheLength case5Block124Coordinates)

private theorem case5Block125FastCheck : case5BlockOk 125 = true :=
  case5FastBlock_sound 125 (by decide +kernel)

theorem case5Block125CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 4 = true :=
  case5Coordinates_of_block 125 0 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 125) 4 4 = true :=
  case5Coordinates_of_block 125 4 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 125) 8 4 = true :=
  case5Coordinates_of_block 125 8 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 125) 12 4 = true :=
  case5Coordinates_of_block 125 12 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 125) 16 4 = true :=
  case5Coordinates_of_block 125 16 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 125) 20 4 = true :=
  case5Coordinates_of_block 125 20 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 125) 24 4 = true :=
  case5Coordinates_of_block 125 24 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 125) 28 4 = true :=
  case5Coordinates_of_block 125 28 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 125) 32 4 = true :=
  case5Coordinates_of_block 125 32 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 125) 36 4 = true :=
  case5Coordinates_of_block 125 36 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 125) 40 4 = true :=
  case5Coordinates_of_block 125 40 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 125) 44 4 = true :=
  case5Coordinates_of_block 125 44 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 125) 48 4 = true :=
  case5Coordinates_of_block 125 48 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 125) 52 4 = true :=
  case5Coordinates_of_block 125 52 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 125) 56 4 = true :=
  case5Coordinates_of_block 125 56 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 125) 60 4 = true :=
  case5Coordinates_of_block 125 60 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 125) 64 4 = true :=
  case5Coordinates_of_block 125 64 4 case5Block125FastCheck (by decide)

theorem case5Block125CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 125) 68 2 = true :=
  case5Coordinates_of_block 125 68 2 case5Block125FastCheck (by decide)

theorem case5Block125CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 4 4 case5Block125CoordChunk0 case5Block125CoordChunk1

theorem case5Block125CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 8 4 case5Block125CoordinatesPrefix8 case5Block125CoordChunk2

theorem case5Block125CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 12 4 case5Block125CoordinatesPrefix12 case5Block125CoordChunk3

theorem case5Block125CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 16 4 case5Block125CoordinatesPrefix16 case5Block125CoordChunk4

theorem case5Block125CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 20 4 case5Block125CoordinatesPrefix20 case5Block125CoordChunk5

theorem case5Block125CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 24 4 case5Block125CoordinatesPrefix24 case5Block125CoordChunk6

theorem case5Block125CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 28 4 case5Block125CoordinatesPrefix28 case5Block125CoordChunk7

theorem case5Block125CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 32 4 case5Block125CoordinatesPrefix32 case5Block125CoordChunk8

theorem case5Block125CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 36 4 case5Block125CoordinatesPrefix36 case5Block125CoordChunk9

theorem case5Block125CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 40 4 case5Block125CoordinatesPrefix40 case5Block125CoordChunk10

theorem case5Block125CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 44 4 case5Block125CoordinatesPrefix44 case5Block125CoordChunk11

theorem case5Block125CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 48 4 case5Block125CoordinatesPrefix48 case5Block125CoordChunk12

theorem case5Block125CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 52 4 case5Block125CoordinatesPrefix52 case5Block125CoordChunk13

theorem case5Block125CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 56 4 case5Block125CoordinatesPrefix56 case5Block125CoordChunk14

theorem case5Block125CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 60 4 case5Block125CoordinatesPrefix60 case5Block125CoordChunk15

theorem case5Block125CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 64 4 case5Block125CoordinatesPrefix64 case5Block125CoordChunk16

theorem case5Block125Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 125) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 125) 0 68 2 case5Block125CoordinatesPrefix68 case5Block125CoordChunk17

theorem case5Block125CacheLength :
    (case5LookupBlock case5BlockCache 125).length = 70 := by decide

theorem case5BlockChunk125 : case5RangeCheck case5BlockOk 125 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 125 case5Block125CacheLength case5Block125Coordinates)

private theorem case5Block126FastCheck : case5BlockOk 126 = true :=
  case5FastBlock_sound 126 (by decide +kernel)

theorem case5Block126CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 4 = true :=
  case5Coordinates_of_block 126 0 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 126) 4 4 = true :=
  case5Coordinates_of_block 126 4 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 126) 8 4 = true :=
  case5Coordinates_of_block 126 8 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 126) 12 4 = true :=
  case5Coordinates_of_block 126 12 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 126) 16 4 = true :=
  case5Coordinates_of_block 126 16 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 126) 20 4 = true :=
  case5Coordinates_of_block 126 20 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 126) 24 4 = true :=
  case5Coordinates_of_block 126 24 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 126) 28 4 = true :=
  case5Coordinates_of_block 126 28 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 126) 32 4 = true :=
  case5Coordinates_of_block 126 32 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 126) 36 4 = true :=
  case5Coordinates_of_block 126 36 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 126) 40 4 = true :=
  case5Coordinates_of_block 126 40 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 126) 44 4 = true :=
  case5Coordinates_of_block 126 44 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 126) 48 4 = true :=
  case5Coordinates_of_block 126 48 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 126) 52 4 = true :=
  case5Coordinates_of_block 126 52 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 126) 56 4 = true :=
  case5Coordinates_of_block 126 56 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 126) 60 4 = true :=
  case5Coordinates_of_block 126 60 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 126) 64 4 = true :=
  case5Coordinates_of_block 126 64 4 case5Block126FastCheck (by decide)

theorem case5Block126CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 126) 68 2 = true :=
  case5Coordinates_of_block 126 68 2 case5Block126FastCheck (by decide)

theorem case5Block126CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 4 4 case5Block126CoordChunk0 case5Block126CoordChunk1

theorem case5Block126CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 8 4 case5Block126CoordinatesPrefix8 case5Block126CoordChunk2

theorem case5Block126CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 12 4 case5Block126CoordinatesPrefix12 case5Block126CoordChunk3

theorem case5Block126CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 16 4 case5Block126CoordinatesPrefix16 case5Block126CoordChunk4

theorem case5Block126CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 20 4 case5Block126CoordinatesPrefix20 case5Block126CoordChunk5

theorem case5Block126CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 24 4 case5Block126CoordinatesPrefix24 case5Block126CoordChunk6

theorem case5Block126CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 28 4 case5Block126CoordinatesPrefix28 case5Block126CoordChunk7

theorem case5Block126CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 32 4 case5Block126CoordinatesPrefix32 case5Block126CoordChunk8

theorem case5Block126CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 36 4 case5Block126CoordinatesPrefix36 case5Block126CoordChunk9

theorem case5Block126CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 40 4 case5Block126CoordinatesPrefix40 case5Block126CoordChunk10

theorem case5Block126CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 44 4 case5Block126CoordinatesPrefix44 case5Block126CoordChunk11

theorem case5Block126CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 48 4 case5Block126CoordinatesPrefix48 case5Block126CoordChunk12

theorem case5Block126CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 52 4 case5Block126CoordinatesPrefix52 case5Block126CoordChunk13

theorem case5Block126CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 56 4 case5Block126CoordinatesPrefix56 case5Block126CoordChunk14

theorem case5Block126CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 60 4 case5Block126CoordinatesPrefix60 case5Block126CoordChunk15

theorem case5Block126CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 64 4 case5Block126CoordinatesPrefix64 case5Block126CoordChunk16

theorem case5Block126Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 126) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 126) 0 68 2 case5Block126CoordinatesPrefix68 case5Block126CoordChunk17

theorem case5Block126CacheLength :
    (case5LookupBlock case5BlockCache 126).length = 70 := by decide

theorem case5BlockChunk126 : case5RangeCheck case5BlockOk 126 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 126 case5Block126CacheLength case5Block126Coordinates)

private theorem case5Block127FastCheck : case5BlockOk 127 = true :=
  case5FastBlock_sound 127 (by decide +kernel)

theorem case5Block127CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 4 = true :=
  case5Coordinates_of_block 127 0 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 127) 4 4 = true :=
  case5Coordinates_of_block 127 4 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 127) 8 4 = true :=
  case5Coordinates_of_block 127 8 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 127) 12 4 = true :=
  case5Coordinates_of_block 127 12 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 127) 16 4 = true :=
  case5Coordinates_of_block 127 16 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 127) 20 4 = true :=
  case5Coordinates_of_block 127 20 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 127) 24 4 = true :=
  case5Coordinates_of_block 127 24 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 127) 28 4 = true :=
  case5Coordinates_of_block 127 28 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 127) 32 4 = true :=
  case5Coordinates_of_block 127 32 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 127) 36 4 = true :=
  case5Coordinates_of_block 127 36 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 127) 40 4 = true :=
  case5Coordinates_of_block 127 40 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 127) 44 4 = true :=
  case5Coordinates_of_block 127 44 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 127) 48 4 = true :=
  case5Coordinates_of_block 127 48 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 127) 52 4 = true :=
  case5Coordinates_of_block 127 52 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 127) 56 4 = true :=
  case5Coordinates_of_block 127 56 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 127) 60 4 = true :=
  case5Coordinates_of_block 127 60 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 127) 64 4 = true :=
  case5Coordinates_of_block 127 64 4 case5Block127FastCheck (by decide)

theorem case5Block127CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 127) 68 2 = true :=
  case5Coordinates_of_block 127 68 2 case5Block127FastCheck (by decide)

theorem case5Block127CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 4 4 case5Block127CoordChunk0 case5Block127CoordChunk1

theorem case5Block127CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 8 4 case5Block127CoordinatesPrefix8 case5Block127CoordChunk2

theorem case5Block127CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 12 4 case5Block127CoordinatesPrefix12 case5Block127CoordChunk3

theorem case5Block127CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 16 4 case5Block127CoordinatesPrefix16 case5Block127CoordChunk4

theorem case5Block127CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 20 4 case5Block127CoordinatesPrefix20 case5Block127CoordChunk5

theorem case5Block127CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 24 4 case5Block127CoordinatesPrefix24 case5Block127CoordChunk6

theorem case5Block127CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 28 4 case5Block127CoordinatesPrefix28 case5Block127CoordChunk7

theorem case5Block127CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 32 4 case5Block127CoordinatesPrefix32 case5Block127CoordChunk8

theorem case5Block127CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 36 4 case5Block127CoordinatesPrefix36 case5Block127CoordChunk9

theorem case5Block127CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 40 4 case5Block127CoordinatesPrefix40 case5Block127CoordChunk10

theorem case5Block127CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 44 4 case5Block127CoordinatesPrefix44 case5Block127CoordChunk11

theorem case5Block127CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 48 4 case5Block127CoordinatesPrefix48 case5Block127CoordChunk12

theorem case5Block127CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 52 4 case5Block127CoordinatesPrefix52 case5Block127CoordChunk13

theorem case5Block127CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 56 4 case5Block127CoordinatesPrefix56 case5Block127CoordChunk14

theorem case5Block127CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 60 4 case5Block127CoordinatesPrefix60 case5Block127CoordChunk15

theorem case5Block127CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 64 4 case5Block127CoordinatesPrefix64 case5Block127CoordChunk16

theorem case5Block127Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 127) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 127) 0 68 2 case5Block127CoordinatesPrefix68 case5Block127CoordChunk17

theorem case5Block127CacheLength :
    (case5LookupBlock case5BlockCache 127).length = 70 := by decide

theorem case5BlockChunk127 : case5RangeCheck case5BlockOk 127 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 127 case5Block127CacheLength case5Block127Coordinates)

private theorem case5Block128FastCheck : case5BlockOk 128 = true :=
  case5FastBlock_sound 128 (by decide +kernel)

theorem case5Block128CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 4 = true :=
  case5Coordinates_of_block 128 0 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 128) 4 4 = true :=
  case5Coordinates_of_block 128 4 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 128) 8 4 = true :=
  case5Coordinates_of_block 128 8 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 128) 12 4 = true :=
  case5Coordinates_of_block 128 12 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 128) 16 4 = true :=
  case5Coordinates_of_block 128 16 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 128) 20 4 = true :=
  case5Coordinates_of_block 128 20 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 128) 24 4 = true :=
  case5Coordinates_of_block 128 24 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 128) 28 4 = true :=
  case5Coordinates_of_block 128 28 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 128) 32 4 = true :=
  case5Coordinates_of_block 128 32 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 128) 36 4 = true :=
  case5Coordinates_of_block 128 36 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 128) 40 4 = true :=
  case5Coordinates_of_block 128 40 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 128) 44 4 = true :=
  case5Coordinates_of_block 128 44 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 128) 48 4 = true :=
  case5Coordinates_of_block 128 48 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 128) 52 4 = true :=
  case5Coordinates_of_block 128 52 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 128) 56 4 = true :=
  case5Coordinates_of_block 128 56 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 128) 60 4 = true :=
  case5Coordinates_of_block 128 60 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 128) 64 4 = true :=
  case5Coordinates_of_block 128 64 4 case5Block128FastCheck (by decide)

theorem case5Block128CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 128) 68 2 = true :=
  case5Coordinates_of_block 128 68 2 case5Block128FastCheck (by decide)

theorem case5Block128CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 4 4 case5Block128CoordChunk0 case5Block128CoordChunk1

theorem case5Block128CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 8 4 case5Block128CoordinatesPrefix8 case5Block128CoordChunk2

theorem case5Block128CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 12 4 case5Block128CoordinatesPrefix12 case5Block128CoordChunk3

theorem case5Block128CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 16 4 case5Block128CoordinatesPrefix16 case5Block128CoordChunk4

theorem case5Block128CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 20 4 case5Block128CoordinatesPrefix20 case5Block128CoordChunk5

theorem case5Block128CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 24 4 case5Block128CoordinatesPrefix24 case5Block128CoordChunk6

theorem case5Block128CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 28 4 case5Block128CoordinatesPrefix28 case5Block128CoordChunk7

theorem case5Block128CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 32 4 case5Block128CoordinatesPrefix32 case5Block128CoordChunk8

theorem case5Block128CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 36 4 case5Block128CoordinatesPrefix36 case5Block128CoordChunk9

theorem case5Block128CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 40 4 case5Block128CoordinatesPrefix40 case5Block128CoordChunk10

theorem case5Block128CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 44 4 case5Block128CoordinatesPrefix44 case5Block128CoordChunk11

theorem case5Block128CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 48 4 case5Block128CoordinatesPrefix48 case5Block128CoordChunk12

theorem case5Block128CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 52 4 case5Block128CoordinatesPrefix52 case5Block128CoordChunk13

theorem case5Block128CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 56 4 case5Block128CoordinatesPrefix56 case5Block128CoordChunk14

theorem case5Block128CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 60 4 case5Block128CoordinatesPrefix60 case5Block128CoordChunk15

theorem case5Block128CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 64 4 case5Block128CoordinatesPrefix64 case5Block128CoordChunk16

theorem case5Block128Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 128) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 128) 0 68 2 case5Block128CoordinatesPrefix68 case5Block128CoordChunk17

theorem case5Block128CacheLength :
    (case5LookupBlock case5BlockCache 128).length = 70 := by decide

theorem case5BlockChunk128 : case5RangeCheck case5BlockOk 128 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 128 case5Block128CacheLength case5Block128Coordinates)

private theorem case5Block129FastCheck : case5BlockOk 129 = true :=
  case5FastBlock_sound 129 (by decide +kernel)

theorem case5Block129CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 4 = true :=
  case5Coordinates_of_block 129 0 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 129) 4 4 = true :=
  case5Coordinates_of_block 129 4 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 129) 8 4 = true :=
  case5Coordinates_of_block 129 8 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 129) 12 4 = true :=
  case5Coordinates_of_block 129 12 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 129) 16 4 = true :=
  case5Coordinates_of_block 129 16 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 129) 20 4 = true :=
  case5Coordinates_of_block 129 20 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 129) 24 4 = true :=
  case5Coordinates_of_block 129 24 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 129) 28 4 = true :=
  case5Coordinates_of_block 129 28 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 129) 32 4 = true :=
  case5Coordinates_of_block 129 32 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 129) 36 4 = true :=
  case5Coordinates_of_block 129 36 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 129) 40 4 = true :=
  case5Coordinates_of_block 129 40 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 129) 44 4 = true :=
  case5Coordinates_of_block 129 44 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 129) 48 4 = true :=
  case5Coordinates_of_block 129 48 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 129) 52 4 = true :=
  case5Coordinates_of_block 129 52 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 129) 56 4 = true :=
  case5Coordinates_of_block 129 56 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 129) 60 4 = true :=
  case5Coordinates_of_block 129 60 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 129) 64 4 = true :=
  case5Coordinates_of_block 129 64 4 case5Block129FastCheck (by decide)

theorem case5Block129CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 129) 68 2 = true :=
  case5Coordinates_of_block 129 68 2 case5Block129FastCheck (by decide)

theorem case5Block129CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 4 4 case5Block129CoordChunk0 case5Block129CoordChunk1

theorem case5Block129CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 8 4 case5Block129CoordinatesPrefix8 case5Block129CoordChunk2

theorem case5Block129CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 12 4 case5Block129CoordinatesPrefix12 case5Block129CoordChunk3

theorem case5Block129CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 16 4 case5Block129CoordinatesPrefix16 case5Block129CoordChunk4

theorem case5Block129CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 20 4 case5Block129CoordinatesPrefix20 case5Block129CoordChunk5

theorem case5Block129CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 24 4 case5Block129CoordinatesPrefix24 case5Block129CoordChunk6

theorem case5Block129CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 28 4 case5Block129CoordinatesPrefix28 case5Block129CoordChunk7

theorem case5Block129CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 32 4 case5Block129CoordinatesPrefix32 case5Block129CoordChunk8

theorem case5Block129CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 36 4 case5Block129CoordinatesPrefix36 case5Block129CoordChunk9

theorem case5Block129CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 40 4 case5Block129CoordinatesPrefix40 case5Block129CoordChunk10

theorem case5Block129CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 44 4 case5Block129CoordinatesPrefix44 case5Block129CoordChunk11

theorem case5Block129CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 48 4 case5Block129CoordinatesPrefix48 case5Block129CoordChunk12

theorem case5Block129CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 52 4 case5Block129CoordinatesPrefix52 case5Block129CoordChunk13

theorem case5Block129CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 56 4 case5Block129CoordinatesPrefix56 case5Block129CoordChunk14

theorem case5Block129CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 60 4 case5Block129CoordinatesPrefix60 case5Block129CoordChunk15

theorem case5Block129CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 64 4 case5Block129CoordinatesPrefix64 case5Block129CoordChunk16

theorem case5Block129Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 129) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 129) 0 68 2 case5Block129CoordinatesPrefix68 case5Block129CoordChunk17

theorem case5Block129CacheLength :
    (case5LookupBlock case5BlockCache 129).length = 70 := by decide

theorem case5BlockChunk129 : case5RangeCheck case5BlockOk 129 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 129 case5Block129CacheLength case5Block129Coordinates)

private theorem case5Block130FastCheck : case5BlockOk 130 = true :=
  case5FastBlock_sound 130 (by decide +kernel)

theorem case5Block130CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 4 = true :=
  case5Coordinates_of_block 130 0 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 130) 4 4 = true :=
  case5Coordinates_of_block 130 4 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 130) 8 4 = true :=
  case5Coordinates_of_block 130 8 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 130) 12 4 = true :=
  case5Coordinates_of_block 130 12 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 130) 16 4 = true :=
  case5Coordinates_of_block 130 16 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 130) 20 4 = true :=
  case5Coordinates_of_block 130 20 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 130) 24 4 = true :=
  case5Coordinates_of_block 130 24 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 130) 28 4 = true :=
  case5Coordinates_of_block 130 28 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 130) 32 4 = true :=
  case5Coordinates_of_block 130 32 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 130) 36 4 = true :=
  case5Coordinates_of_block 130 36 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 130) 40 4 = true :=
  case5Coordinates_of_block 130 40 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 130) 44 4 = true :=
  case5Coordinates_of_block 130 44 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 130) 48 4 = true :=
  case5Coordinates_of_block 130 48 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 130) 52 4 = true :=
  case5Coordinates_of_block 130 52 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 130) 56 4 = true :=
  case5Coordinates_of_block 130 56 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 130) 60 4 = true :=
  case5Coordinates_of_block 130 60 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 130) 64 4 = true :=
  case5Coordinates_of_block 130 64 4 case5Block130FastCheck (by decide)

theorem case5Block130CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 130) 68 2 = true :=
  case5Coordinates_of_block 130 68 2 case5Block130FastCheck (by decide)

theorem case5Block130CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 4 4 case5Block130CoordChunk0 case5Block130CoordChunk1

theorem case5Block130CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 8 4 case5Block130CoordinatesPrefix8 case5Block130CoordChunk2

theorem case5Block130CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 12 4 case5Block130CoordinatesPrefix12 case5Block130CoordChunk3

theorem case5Block130CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 16 4 case5Block130CoordinatesPrefix16 case5Block130CoordChunk4

theorem case5Block130CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 20 4 case5Block130CoordinatesPrefix20 case5Block130CoordChunk5

theorem case5Block130CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 24 4 case5Block130CoordinatesPrefix24 case5Block130CoordChunk6

theorem case5Block130CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 28 4 case5Block130CoordinatesPrefix28 case5Block130CoordChunk7

theorem case5Block130CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 32 4 case5Block130CoordinatesPrefix32 case5Block130CoordChunk8

theorem case5Block130CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 36 4 case5Block130CoordinatesPrefix36 case5Block130CoordChunk9

theorem case5Block130CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 40 4 case5Block130CoordinatesPrefix40 case5Block130CoordChunk10

theorem case5Block130CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 44 4 case5Block130CoordinatesPrefix44 case5Block130CoordChunk11

theorem case5Block130CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 48 4 case5Block130CoordinatesPrefix48 case5Block130CoordChunk12

theorem case5Block130CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 52 4 case5Block130CoordinatesPrefix52 case5Block130CoordChunk13

theorem case5Block130CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 56 4 case5Block130CoordinatesPrefix56 case5Block130CoordChunk14

theorem case5Block130CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 60 4 case5Block130CoordinatesPrefix60 case5Block130CoordChunk15

theorem case5Block130CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 64 4 case5Block130CoordinatesPrefix64 case5Block130CoordChunk16

theorem case5Block130Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 130) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 130) 0 68 2 case5Block130CoordinatesPrefix68 case5Block130CoordChunk17

theorem case5Block130CacheLength :
    (case5LookupBlock case5BlockCache 130).length = 70 := by decide

theorem case5BlockChunk130 : case5RangeCheck case5BlockOk 130 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 130 case5Block130CacheLength case5Block130Coordinates)

private theorem case5Block131FastCheck : case5BlockOk 131 = true :=
  case5FastBlock_sound 131 (by decide +kernel)

theorem case5Block131CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 4 = true :=
  case5Coordinates_of_block 131 0 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 131) 4 4 = true :=
  case5Coordinates_of_block 131 4 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 131) 8 4 = true :=
  case5Coordinates_of_block 131 8 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 131) 12 4 = true :=
  case5Coordinates_of_block 131 12 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 131) 16 4 = true :=
  case5Coordinates_of_block 131 16 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 131) 20 4 = true :=
  case5Coordinates_of_block 131 20 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 131) 24 4 = true :=
  case5Coordinates_of_block 131 24 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 131) 28 4 = true :=
  case5Coordinates_of_block 131 28 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 131) 32 4 = true :=
  case5Coordinates_of_block 131 32 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 131) 36 4 = true :=
  case5Coordinates_of_block 131 36 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 131) 40 4 = true :=
  case5Coordinates_of_block 131 40 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 131) 44 4 = true :=
  case5Coordinates_of_block 131 44 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 131) 48 4 = true :=
  case5Coordinates_of_block 131 48 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 131) 52 4 = true :=
  case5Coordinates_of_block 131 52 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 131) 56 4 = true :=
  case5Coordinates_of_block 131 56 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 131) 60 4 = true :=
  case5Coordinates_of_block 131 60 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 131) 64 4 = true :=
  case5Coordinates_of_block 131 64 4 case5Block131FastCheck (by decide)

theorem case5Block131CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 131) 68 2 = true :=
  case5Coordinates_of_block 131 68 2 case5Block131FastCheck (by decide)

theorem case5Block131CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 4 4 case5Block131CoordChunk0 case5Block131CoordChunk1

theorem case5Block131CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 8 4 case5Block131CoordinatesPrefix8 case5Block131CoordChunk2

theorem case5Block131CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 12 4 case5Block131CoordinatesPrefix12 case5Block131CoordChunk3

theorem case5Block131CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 16 4 case5Block131CoordinatesPrefix16 case5Block131CoordChunk4

theorem case5Block131CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 20 4 case5Block131CoordinatesPrefix20 case5Block131CoordChunk5

theorem case5Block131CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 24 4 case5Block131CoordinatesPrefix24 case5Block131CoordChunk6

theorem case5Block131CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 28 4 case5Block131CoordinatesPrefix28 case5Block131CoordChunk7

theorem case5Block131CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 32 4 case5Block131CoordinatesPrefix32 case5Block131CoordChunk8

theorem case5Block131CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 36 4 case5Block131CoordinatesPrefix36 case5Block131CoordChunk9

theorem case5Block131CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 40 4 case5Block131CoordinatesPrefix40 case5Block131CoordChunk10

theorem case5Block131CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 44 4 case5Block131CoordinatesPrefix44 case5Block131CoordChunk11

theorem case5Block131CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 48 4 case5Block131CoordinatesPrefix48 case5Block131CoordChunk12

theorem case5Block131CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 52 4 case5Block131CoordinatesPrefix52 case5Block131CoordChunk13

theorem case5Block131CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 56 4 case5Block131CoordinatesPrefix56 case5Block131CoordChunk14

theorem case5Block131CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 60 4 case5Block131CoordinatesPrefix60 case5Block131CoordChunk15

theorem case5Block131CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 64 4 case5Block131CoordinatesPrefix64 case5Block131CoordChunk16

theorem case5Block131Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 131) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 131) 0 68 2 case5Block131CoordinatesPrefix68 case5Block131CoordChunk17

theorem case5Block131CacheLength :
    (case5LookupBlock case5BlockCache 131).length = 70 := by decide

theorem case5BlockChunk131 : case5RangeCheck case5BlockOk 131 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 131 case5Block131CacheLength case5Block131Coordinates)

end Conjectures.Erdos.P931.FourThree
