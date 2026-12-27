module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block120FastCheck : case7BlockOk 120 = true :=
  case7FastBlock_sound 120 (by decide +kernel)

theorem case7Block120CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 4 = true :=
  case7Coordinates_of_block 120 0 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 120) 4 4 = true :=
  case7Coordinates_of_block 120 4 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 120) 8 4 = true :=
  case7Coordinates_of_block 120 8 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 120) 12 4 = true :=
  case7Coordinates_of_block 120 12 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 120) 16 4 = true :=
  case7Coordinates_of_block 120 16 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 120) 20 4 = true :=
  case7Coordinates_of_block 120 20 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 120) 24 4 = true :=
  case7Coordinates_of_block 120 24 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 120) 28 4 = true :=
  case7Coordinates_of_block 120 28 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 120) 32 4 = true :=
  case7Coordinates_of_block 120 32 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 120) 36 4 = true :=
  case7Coordinates_of_block 120 36 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 120) 40 4 = true :=
  case7Coordinates_of_block 120 40 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 120) 44 4 = true :=
  case7Coordinates_of_block 120 44 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 120) 48 4 = true :=
  case7Coordinates_of_block 120 48 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 120) 52 4 = true :=
  case7Coordinates_of_block 120 52 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 120) 56 4 = true :=
  case7Coordinates_of_block 120 56 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 120) 60 4 = true :=
  case7Coordinates_of_block 120 60 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 120) 64 4 = true :=
  case7Coordinates_of_block 120 64 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 120) 68 4 = true :=
  case7Coordinates_of_block 120 68 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 120) 72 4 = true :=
  case7Coordinates_of_block 120 72 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 120) 76 4 = true :=
  case7Coordinates_of_block 120 76 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 120) 80 4 = true :=
  case7Coordinates_of_block 120 80 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 120) 84 4 = true :=
  case7Coordinates_of_block 120 84 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 120) 88 4 = true :=
  case7Coordinates_of_block 120 88 4 case7Block120FastCheck (by decide)

theorem case7Block120CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 4 4 case7Block120CoordChunk0 case7Block120CoordChunk1

theorem case7Block120CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 8 4 case7Block120CoordinatesPrefix8 case7Block120CoordChunk2

theorem case7Block120CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 12 4 case7Block120CoordinatesPrefix12 case7Block120CoordChunk3

theorem case7Block120CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 16 4 case7Block120CoordinatesPrefix16 case7Block120CoordChunk4

theorem case7Block120CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 20 4 case7Block120CoordinatesPrefix20 case7Block120CoordChunk5

theorem case7Block120CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 24 4 case7Block120CoordinatesPrefix24 case7Block120CoordChunk6

theorem case7Block120CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 28 4 case7Block120CoordinatesPrefix28 case7Block120CoordChunk7

theorem case7Block120CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 32 4 case7Block120CoordinatesPrefix32 case7Block120CoordChunk8

theorem case7Block120CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 36 4 case7Block120CoordinatesPrefix36 case7Block120CoordChunk9

theorem case7Block120CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 40 4 case7Block120CoordinatesPrefix40 case7Block120CoordChunk10

theorem case7Block120CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 44 4 case7Block120CoordinatesPrefix44 case7Block120CoordChunk11

theorem case7Block120CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 48 4 case7Block120CoordinatesPrefix48 case7Block120CoordChunk12

theorem case7Block120CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 52 4 case7Block120CoordinatesPrefix52 case7Block120CoordChunk13

theorem case7Block120CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 56 4 case7Block120CoordinatesPrefix56 case7Block120CoordChunk14

theorem case7Block120CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 60 4 case7Block120CoordinatesPrefix60 case7Block120CoordChunk15

theorem case7Block120CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 64 4 case7Block120CoordinatesPrefix64 case7Block120CoordChunk16

theorem case7Block120CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 68 4 case7Block120CoordinatesPrefix68 case7Block120CoordChunk17

theorem case7Block120CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 72 4 case7Block120CoordinatesPrefix72 case7Block120CoordChunk18

theorem case7Block120CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 76 4 case7Block120CoordinatesPrefix76 case7Block120CoordChunk19

theorem case7Block120CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 80 4 case7Block120CoordinatesPrefix80 case7Block120CoordChunk20

theorem case7Block120CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 84 4 case7Block120CoordinatesPrefix84 case7Block120CoordChunk21

theorem case7Block120Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 120) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 120) 0 88 4 case7Block120CoordinatesPrefix88 case7Block120CoordChunk22

theorem case7Block120CacheLength :
    (case7LookupBlock case7BlockCache 120).length = 92 := by decide

theorem case7BlockChunk120 : case7RangeCheck case7BlockOk 120 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 120 case7Block120CacheLength case7Block120Coordinates)

private theorem case7Block121FastCheck : case7BlockOk 121 = true :=
  case7FastBlock_sound 121 (by decide +kernel)

theorem case7Block121CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 4 = true :=
  case7Coordinates_of_block 121 0 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 121) 4 4 = true :=
  case7Coordinates_of_block 121 4 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 121) 8 4 = true :=
  case7Coordinates_of_block 121 8 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 121) 12 4 = true :=
  case7Coordinates_of_block 121 12 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 121) 16 4 = true :=
  case7Coordinates_of_block 121 16 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 121) 20 4 = true :=
  case7Coordinates_of_block 121 20 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 121) 24 4 = true :=
  case7Coordinates_of_block 121 24 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 121) 28 4 = true :=
  case7Coordinates_of_block 121 28 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 121) 32 4 = true :=
  case7Coordinates_of_block 121 32 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 121) 36 4 = true :=
  case7Coordinates_of_block 121 36 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 121) 40 4 = true :=
  case7Coordinates_of_block 121 40 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 121) 44 4 = true :=
  case7Coordinates_of_block 121 44 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 121) 48 4 = true :=
  case7Coordinates_of_block 121 48 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 121) 52 4 = true :=
  case7Coordinates_of_block 121 52 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 121) 56 4 = true :=
  case7Coordinates_of_block 121 56 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 121) 60 4 = true :=
  case7Coordinates_of_block 121 60 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 121) 64 4 = true :=
  case7Coordinates_of_block 121 64 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 121) 68 4 = true :=
  case7Coordinates_of_block 121 68 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 121) 72 4 = true :=
  case7Coordinates_of_block 121 72 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 121) 76 4 = true :=
  case7Coordinates_of_block 121 76 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 121) 80 4 = true :=
  case7Coordinates_of_block 121 80 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 121) 84 4 = true :=
  case7Coordinates_of_block 121 84 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 121) 88 4 = true :=
  case7Coordinates_of_block 121 88 4 case7Block121FastCheck (by decide)

theorem case7Block121CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 4 4 case7Block121CoordChunk0 case7Block121CoordChunk1

theorem case7Block121CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 8 4 case7Block121CoordinatesPrefix8 case7Block121CoordChunk2

theorem case7Block121CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 12 4 case7Block121CoordinatesPrefix12 case7Block121CoordChunk3

theorem case7Block121CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 16 4 case7Block121CoordinatesPrefix16 case7Block121CoordChunk4

theorem case7Block121CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 20 4 case7Block121CoordinatesPrefix20 case7Block121CoordChunk5

theorem case7Block121CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 24 4 case7Block121CoordinatesPrefix24 case7Block121CoordChunk6

theorem case7Block121CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 28 4 case7Block121CoordinatesPrefix28 case7Block121CoordChunk7

theorem case7Block121CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 32 4 case7Block121CoordinatesPrefix32 case7Block121CoordChunk8

theorem case7Block121CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 36 4 case7Block121CoordinatesPrefix36 case7Block121CoordChunk9

theorem case7Block121CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 40 4 case7Block121CoordinatesPrefix40 case7Block121CoordChunk10

theorem case7Block121CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 44 4 case7Block121CoordinatesPrefix44 case7Block121CoordChunk11

theorem case7Block121CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 48 4 case7Block121CoordinatesPrefix48 case7Block121CoordChunk12

theorem case7Block121CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 52 4 case7Block121CoordinatesPrefix52 case7Block121CoordChunk13

theorem case7Block121CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 56 4 case7Block121CoordinatesPrefix56 case7Block121CoordChunk14

theorem case7Block121CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 60 4 case7Block121CoordinatesPrefix60 case7Block121CoordChunk15

theorem case7Block121CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 64 4 case7Block121CoordinatesPrefix64 case7Block121CoordChunk16

theorem case7Block121CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 68 4 case7Block121CoordinatesPrefix68 case7Block121CoordChunk17

theorem case7Block121CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 72 4 case7Block121CoordinatesPrefix72 case7Block121CoordChunk18

theorem case7Block121CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 76 4 case7Block121CoordinatesPrefix76 case7Block121CoordChunk19

theorem case7Block121CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 80 4 case7Block121CoordinatesPrefix80 case7Block121CoordChunk20

theorem case7Block121CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 84 4 case7Block121CoordinatesPrefix84 case7Block121CoordChunk21

theorem case7Block121Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 121) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 121) 0 88 4 case7Block121CoordinatesPrefix88 case7Block121CoordChunk22

theorem case7Block121CacheLength :
    (case7LookupBlock case7BlockCache 121).length = 92 := by decide

theorem case7BlockChunk121 : case7RangeCheck case7BlockOk 121 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 121 case7Block121CacheLength case7Block121Coordinates)

private theorem case7Block122FastCheck : case7BlockOk 122 = true :=
  case7FastBlock_sound 122 (by decide +kernel)

theorem case7Block122CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 4 = true :=
  case7Coordinates_of_block 122 0 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 122) 4 4 = true :=
  case7Coordinates_of_block 122 4 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 122) 8 4 = true :=
  case7Coordinates_of_block 122 8 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 122) 12 4 = true :=
  case7Coordinates_of_block 122 12 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 122) 16 4 = true :=
  case7Coordinates_of_block 122 16 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 122) 20 4 = true :=
  case7Coordinates_of_block 122 20 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 122) 24 4 = true :=
  case7Coordinates_of_block 122 24 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 122) 28 4 = true :=
  case7Coordinates_of_block 122 28 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 122) 32 4 = true :=
  case7Coordinates_of_block 122 32 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 122) 36 4 = true :=
  case7Coordinates_of_block 122 36 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 122) 40 4 = true :=
  case7Coordinates_of_block 122 40 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 122) 44 4 = true :=
  case7Coordinates_of_block 122 44 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 122) 48 4 = true :=
  case7Coordinates_of_block 122 48 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 122) 52 4 = true :=
  case7Coordinates_of_block 122 52 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 122) 56 4 = true :=
  case7Coordinates_of_block 122 56 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 122) 60 4 = true :=
  case7Coordinates_of_block 122 60 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 122) 64 4 = true :=
  case7Coordinates_of_block 122 64 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 122) 68 4 = true :=
  case7Coordinates_of_block 122 68 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 122) 72 4 = true :=
  case7Coordinates_of_block 122 72 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 122) 76 4 = true :=
  case7Coordinates_of_block 122 76 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 122) 80 4 = true :=
  case7Coordinates_of_block 122 80 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 122) 84 4 = true :=
  case7Coordinates_of_block 122 84 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 122) 88 4 = true :=
  case7Coordinates_of_block 122 88 4 case7Block122FastCheck (by decide)

theorem case7Block122CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 4 4 case7Block122CoordChunk0 case7Block122CoordChunk1

theorem case7Block122CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 8 4 case7Block122CoordinatesPrefix8 case7Block122CoordChunk2

theorem case7Block122CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 12 4 case7Block122CoordinatesPrefix12 case7Block122CoordChunk3

theorem case7Block122CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 16 4 case7Block122CoordinatesPrefix16 case7Block122CoordChunk4

theorem case7Block122CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 20 4 case7Block122CoordinatesPrefix20 case7Block122CoordChunk5

theorem case7Block122CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 24 4 case7Block122CoordinatesPrefix24 case7Block122CoordChunk6

theorem case7Block122CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 28 4 case7Block122CoordinatesPrefix28 case7Block122CoordChunk7

theorem case7Block122CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 32 4 case7Block122CoordinatesPrefix32 case7Block122CoordChunk8

theorem case7Block122CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 36 4 case7Block122CoordinatesPrefix36 case7Block122CoordChunk9

theorem case7Block122CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 40 4 case7Block122CoordinatesPrefix40 case7Block122CoordChunk10

theorem case7Block122CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 44 4 case7Block122CoordinatesPrefix44 case7Block122CoordChunk11

theorem case7Block122CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 48 4 case7Block122CoordinatesPrefix48 case7Block122CoordChunk12

theorem case7Block122CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 52 4 case7Block122CoordinatesPrefix52 case7Block122CoordChunk13

theorem case7Block122CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 56 4 case7Block122CoordinatesPrefix56 case7Block122CoordChunk14

theorem case7Block122CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 60 4 case7Block122CoordinatesPrefix60 case7Block122CoordChunk15

theorem case7Block122CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 64 4 case7Block122CoordinatesPrefix64 case7Block122CoordChunk16

theorem case7Block122CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 68 4 case7Block122CoordinatesPrefix68 case7Block122CoordChunk17

theorem case7Block122CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 72 4 case7Block122CoordinatesPrefix72 case7Block122CoordChunk18

theorem case7Block122CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 76 4 case7Block122CoordinatesPrefix76 case7Block122CoordChunk19

theorem case7Block122CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 80 4 case7Block122CoordinatesPrefix80 case7Block122CoordChunk20

theorem case7Block122CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 84 4 case7Block122CoordinatesPrefix84 case7Block122CoordChunk21

theorem case7Block122Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 122) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 122) 0 88 4 case7Block122CoordinatesPrefix88 case7Block122CoordChunk22

theorem case7Block122CacheLength :
    (case7LookupBlock case7BlockCache 122).length = 92 := by decide

theorem case7BlockChunk122 : case7RangeCheck case7BlockOk 122 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 122 case7Block122CacheLength case7Block122Coordinates)

private theorem case7Block123FastCheck : case7BlockOk 123 = true :=
  case7FastBlock_sound 123 (by decide +kernel)

theorem case7Block123CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 4 = true :=
  case7Coordinates_of_block 123 0 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 123) 4 4 = true :=
  case7Coordinates_of_block 123 4 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 123) 8 4 = true :=
  case7Coordinates_of_block 123 8 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 123) 12 4 = true :=
  case7Coordinates_of_block 123 12 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 123) 16 4 = true :=
  case7Coordinates_of_block 123 16 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 123) 20 4 = true :=
  case7Coordinates_of_block 123 20 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 123) 24 4 = true :=
  case7Coordinates_of_block 123 24 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 123) 28 4 = true :=
  case7Coordinates_of_block 123 28 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 123) 32 4 = true :=
  case7Coordinates_of_block 123 32 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 123) 36 4 = true :=
  case7Coordinates_of_block 123 36 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 123) 40 4 = true :=
  case7Coordinates_of_block 123 40 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 123) 44 4 = true :=
  case7Coordinates_of_block 123 44 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 123) 48 4 = true :=
  case7Coordinates_of_block 123 48 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 123) 52 4 = true :=
  case7Coordinates_of_block 123 52 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 123) 56 4 = true :=
  case7Coordinates_of_block 123 56 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 123) 60 4 = true :=
  case7Coordinates_of_block 123 60 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 123) 64 4 = true :=
  case7Coordinates_of_block 123 64 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 123) 68 4 = true :=
  case7Coordinates_of_block 123 68 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 123) 72 4 = true :=
  case7Coordinates_of_block 123 72 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 123) 76 4 = true :=
  case7Coordinates_of_block 123 76 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 123) 80 4 = true :=
  case7Coordinates_of_block 123 80 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 123) 84 4 = true :=
  case7Coordinates_of_block 123 84 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 123) 88 4 = true :=
  case7Coordinates_of_block 123 88 4 case7Block123FastCheck (by decide)

theorem case7Block123CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 4 4 case7Block123CoordChunk0 case7Block123CoordChunk1

theorem case7Block123CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 8 4 case7Block123CoordinatesPrefix8 case7Block123CoordChunk2

theorem case7Block123CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 12 4 case7Block123CoordinatesPrefix12 case7Block123CoordChunk3

theorem case7Block123CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 16 4 case7Block123CoordinatesPrefix16 case7Block123CoordChunk4

theorem case7Block123CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 20 4 case7Block123CoordinatesPrefix20 case7Block123CoordChunk5

theorem case7Block123CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 24 4 case7Block123CoordinatesPrefix24 case7Block123CoordChunk6

theorem case7Block123CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 28 4 case7Block123CoordinatesPrefix28 case7Block123CoordChunk7

theorem case7Block123CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 32 4 case7Block123CoordinatesPrefix32 case7Block123CoordChunk8

theorem case7Block123CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 36 4 case7Block123CoordinatesPrefix36 case7Block123CoordChunk9

theorem case7Block123CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 40 4 case7Block123CoordinatesPrefix40 case7Block123CoordChunk10

theorem case7Block123CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 44 4 case7Block123CoordinatesPrefix44 case7Block123CoordChunk11

theorem case7Block123CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 48 4 case7Block123CoordinatesPrefix48 case7Block123CoordChunk12

theorem case7Block123CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 52 4 case7Block123CoordinatesPrefix52 case7Block123CoordChunk13

theorem case7Block123CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 56 4 case7Block123CoordinatesPrefix56 case7Block123CoordChunk14

theorem case7Block123CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 60 4 case7Block123CoordinatesPrefix60 case7Block123CoordChunk15

theorem case7Block123CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 64 4 case7Block123CoordinatesPrefix64 case7Block123CoordChunk16

theorem case7Block123CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 68 4 case7Block123CoordinatesPrefix68 case7Block123CoordChunk17

theorem case7Block123CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 72 4 case7Block123CoordinatesPrefix72 case7Block123CoordChunk18

theorem case7Block123CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 76 4 case7Block123CoordinatesPrefix76 case7Block123CoordChunk19

theorem case7Block123CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 80 4 case7Block123CoordinatesPrefix80 case7Block123CoordChunk20

theorem case7Block123CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 84 4 case7Block123CoordinatesPrefix84 case7Block123CoordChunk21

theorem case7Block123Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 123) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 123) 0 88 4 case7Block123CoordinatesPrefix88 case7Block123CoordChunk22

theorem case7Block123CacheLength :
    (case7LookupBlock case7BlockCache 123).length = 92 := by decide

theorem case7BlockChunk123 : case7RangeCheck case7BlockOk 123 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 123 case7Block123CacheLength case7Block123Coordinates)

private theorem case7Block124FastCheck : case7BlockOk 124 = true :=
  case7FastBlock_sound 124 (by decide +kernel)

theorem case7Block124CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 4 = true :=
  case7Coordinates_of_block 124 0 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 124) 4 4 = true :=
  case7Coordinates_of_block 124 4 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 124) 8 4 = true :=
  case7Coordinates_of_block 124 8 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 124) 12 4 = true :=
  case7Coordinates_of_block 124 12 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 124) 16 4 = true :=
  case7Coordinates_of_block 124 16 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 124) 20 4 = true :=
  case7Coordinates_of_block 124 20 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 124) 24 4 = true :=
  case7Coordinates_of_block 124 24 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 124) 28 4 = true :=
  case7Coordinates_of_block 124 28 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 124) 32 4 = true :=
  case7Coordinates_of_block 124 32 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 124) 36 4 = true :=
  case7Coordinates_of_block 124 36 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 124) 40 4 = true :=
  case7Coordinates_of_block 124 40 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 124) 44 4 = true :=
  case7Coordinates_of_block 124 44 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 124) 48 4 = true :=
  case7Coordinates_of_block 124 48 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 124) 52 4 = true :=
  case7Coordinates_of_block 124 52 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 124) 56 4 = true :=
  case7Coordinates_of_block 124 56 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 124) 60 4 = true :=
  case7Coordinates_of_block 124 60 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 124) 64 4 = true :=
  case7Coordinates_of_block 124 64 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 124) 68 4 = true :=
  case7Coordinates_of_block 124 68 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 124) 72 4 = true :=
  case7Coordinates_of_block 124 72 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 124) 76 4 = true :=
  case7Coordinates_of_block 124 76 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 124) 80 4 = true :=
  case7Coordinates_of_block 124 80 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 124) 84 4 = true :=
  case7Coordinates_of_block 124 84 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 124) 88 4 = true :=
  case7Coordinates_of_block 124 88 4 case7Block124FastCheck (by decide)

theorem case7Block124CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 4 4 case7Block124CoordChunk0 case7Block124CoordChunk1

theorem case7Block124CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 8 4 case7Block124CoordinatesPrefix8 case7Block124CoordChunk2

theorem case7Block124CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 12 4 case7Block124CoordinatesPrefix12 case7Block124CoordChunk3

theorem case7Block124CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 16 4 case7Block124CoordinatesPrefix16 case7Block124CoordChunk4

theorem case7Block124CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 20 4 case7Block124CoordinatesPrefix20 case7Block124CoordChunk5

theorem case7Block124CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 24 4 case7Block124CoordinatesPrefix24 case7Block124CoordChunk6

theorem case7Block124CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 28 4 case7Block124CoordinatesPrefix28 case7Block124CoordChunk7

theorem case7Block124CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 32 4 case7Block124CoordinatesPrefix32 case7Block124CoordChunk8

theorem case7Block124CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 36 4 case7Block124CoordinatesPrefix36 case7Block124CoordChunk9

theorem case7Block124CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 40 4 case7Block124CoordinatesPrefix40 case7Block124CoordChunk10

theorem case7Block124CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 44 4 case7Block124CoordinatesPrefix44 case7Block124CoordChunk11

theorem case7Block124CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 48 4 case7Block124CoordinatesPrefix48 case7Block124CoordChunk12

theorem case7Block124CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 52 4 case7Block124CoordinatesPrefix52 case7Block124CoordChunk13

theorem case7Block124CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 56 4 case7Block124CoordinatesPrefix56 case7Block124CoordChunk14

theorem case7Block124CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 60 4 case7Block124CoordinatesPrefix60 case7Block124CoordChunk15

theorem case7Block124CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 64 4 case7Block124CoordinatesPrefix64 case7Block124CoordChunk16

theorem case7Block124CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 68 4 case7Block124CoordinatesPrefix68 case7Block124CoordChunk17

theorem case7Block124CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 72 4 case7Block124CoordinatesPrefix72 case7Block124CoordChunk18

theorem case7Block124CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 76 4 case7Block124CoordinatesPrefix76 case7Block124CoordChunk19

theorem case7Block124CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 80 4 case7Block124CoordinatesPrefix80 case7Block124CoordChunk20

theorem case7Block124CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 84 4 case7Block124CoordinatesPrefix84 case7Block124CoordChunk21

theorem case7Block124Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 124) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 124) 0 88 4 case7Block124CoordinatesPrefix88 case7Block124CoordChunk22

theorem case7Block124CacheLength :
    (case7LookupBlock case7BlockCache 124).length = 92 := by decide

theorem case7BlockChunk124 : case7RangeCheck case7BlockOk 124 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 124 case7Block124CacheLength case7Block124Coordinates)

private theorem case7Block125FastCheck : case7BlockOk 125 = true :=
  case7FastBlock_sound 125 (by decide +kernel)

theorem case7Block125CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 4 = true :=
  case7Coordinates_of_block 125 0 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 125) 4 4 = true :=
  case7Coordinates_of_block 125 4 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 125) 8 4 = true :=
  case7Coordinates_of_block 125 8 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 125) 12 4 = true :=
  case7Coordinates_of_block 125 12 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 125) 16 4 = true :=
  case7Coordinates_of_block 125 16 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 125) 20 4 = true :=
  case7Coordinates_of_block 125 20 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 125) 24 4 = true :=
  case7Coordinates_of_block 125 24 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 125) 28 4 = true :=
  case7Coordinates_of_block 125 28 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 125) 32 4 = true :=
  case7Coordinates_of_block 125 32 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 125) 36 4 = true :=
  case7Coordinates_of_block 125 36 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 125) 40 4 = true :=
  case7Coordinates_of_block 125 40 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 125) 44 4 = true :=
  case7Coordinates_of_block 125 44 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 125) 48 4 = true :=
  case7Coordinates_of_block 125 48 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 125) 52 4 = true :=
  case7Coordinates_of_block 125 52 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 125) 56 4 = true :=
  case7Coordinates_of_block 125 56 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 125) 60 4 = true :=
  case7Coordinates_of_block 125 60 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 125) 64 4 = true :=
  case7Coordinates_of_block 125 64 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 125) 68 4 = true :=
  case7Coordinates_of_block 125 68 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 125) 72 4 = true :=
  case7Coordinates_of_block 125 72 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 125) 76 4 = true :=
  case7Coordinates_of_block 125 76 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 125) 80 4 = true :=
  case7Coordinates_of_block 125 80 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 125) 84 4 = true :=
  case7Coordinates_of_block 125 84 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 125) 88 4 = true :=
  case7Coordinates_of_block 125 88 4 case7Block125FastCheck (by decide)

theorem case7Block125CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 4 4 case7Block125CoordChunk0 case7Block125CoordChunk1

theorem case7Block125CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 8 4 case7Block125CoordinatesPrefix8 case7Block125CoordChunk2

theorem case7Block125CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 12 4 case7Block125CoordinatesPrefix12 case7Block125CoordChunk3

theorem case7Block125CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 16 4 case7Block125CoordinatesPrefix16 case7Block125CoordChunk4

theorem case7Block125CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 20 4 case7Block125CoordinatesPrefix20 case7Block125CoordChunk5

theorem case7Block125CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 24 4 case7Block125CoordinatesPrefix24 case7Block125CoordChunk6

theorem case7Block125CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 28 4 case7Block125CoordinatesPrefix28 case7Block125CoordChunk7

theorem case7Block125CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 32 4 case7Block125CoordinatesPrefix32 case7Block125CoordChunk8

theorem case7Block125CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 36 4 case7Block125CoordinatesPrefix36 case7Block125CoordChunk9

theorem case7Block125CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 40 4 case7Block125CoordinatesPrefix40 case7Block125CoordChunk10

theorem case7Block125CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 44 4 case7Block125CoordinatesPrefix44 case7Block125CoordChunk11

theorem case7Block125CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 48 4 case7Block125CoordinatesPrefix48 case7Block125CoordChunk12

theorem case7Block125CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 52 4 case7Block125CoordinatesPrefix52 case7Block125CoordChunk13

theorem case7Block125CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 56 4 case7Block125CoordinatesPrefix56 case7Block125CoordChunk14

theorem case7Block125CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 60 4 case7Block125CoordinatesPrefix60 case7Block125CoordChunk15

theorem case7Block125CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 64 4 case7Block125CoordinatesPrefix64 case7Block125CoordChunk16

theorem case7Block125CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 68 4 case7Block125CoordinatesPrefix68 case7Block125CoordChunk17

theorem case7Block125CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 72 4 case7Block125CoordinatesPrefix72 case7Block125CoordChunk18

theorem case7Block125CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 76 4 case7Block125CoordinatesPrefix76 case7Block125CoordChunk19

theorem case7Block125CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 80 4 case7Block125CoordinatesPrefix80 case7Block125CoordChunk20

theorem case7Block125CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 84 4 case7Block125CoordinatesPrefix84 case7Block125CoordChunk21

theorem case7Block125Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 125) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 125) 0 88 4 case7Block125CoordinatesPrefix88 case7Block125CoordChunk22

theorem case7Block125CacheLength :
    (case7LookupBlock case7BlockCache 125).length = 92 := by decide

theorem case7BlockChunk125 : case7RangeCheck case7BlockOk 125 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 125 case7Block125CacheLength case7Block125Coordinates)

private theorem case7Block126FastCheck : case7BlockOk 126 = true :=
  case7FastBlock_sound 126 (by decide +kernel)

theorem case7Block126CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 4 = true :=
  case7Coordinates_of_block 126 0 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 126) 4 4 = true :=
  case7Coordinates_of_block 126 4 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 126) 8 4 = true :=
  case7Coordinates_of_block 126 8 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 126) 12 4 = true :=
  case7Coordinates_of_block 126 12 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 126) 16 4 = true :=
  case7Coordinates_of_block 126 16 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 126) 20 4 = true :=
  case7Coordinates_of_block 126 20 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 126) 24 4 = true :=
  case7Coordinates_of_block 126 24 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 126) 28 4 = true :=
  case7Coordinates_of_block 126 28 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 126) 32 4 = true :=
  case7Coordinates_of_block 126 32 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 126) 36 4 = true :=
  case7Coordinates_of_block 126 36 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 126) 40 4 = true :=
  case7Coordinates_of_block 126 40 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 126) 44 4 = true :=
  case7Coordinates_of_block 126 44 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 126) 48 4 = true :=
  case7Coordinates_of_block 126 48 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 126) 52 4 = true :=
  case7Coordinates_of_block 126 52 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 126) 56 4 = true :=
  case7Coordinates_of_block 126 56 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 126) 60 4 = true :=
  case7Coordinates_of_block 126 60 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 126) 64 4 = true :=
  case7Coordinates_of_block 126 64 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 126) 68 4 = true :=
  case7Coordinates_of_block 126 68 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 126) 72 4 = true :=
  case7Coordinates_of_block 126 72 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 126) 76 4 = true :=
  case7Coordinates_of_block 126 76 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 126) 80 4 = true :=
  case7Coordinates_of_block 126 80 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 126) 84 4 = true :=
  case7Coordinates_of_block 126 84 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 126) 88 4 = true :=
  case7Coordinates_of_block 126 88 4 case7Block126FastCheck (by decide)

theorem case7Block126CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 4 4 case7Block126CoordChunk0 case7Block126CoordChunk1

theorem case7Block126CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 8 4 case7Block126CoordinatesPrefix8 case7Block126CoordChunk2

theorem case7Block126CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 12 4 case7Block126CoordinatesPrefix12 case7Block126CoordChunk3

theorem case7Block126CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 16 4 case7Block126CoordinatesPrefix16 case7Block126CoordChunk4

theorem case7Block126CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 20 4 case7Block126CoordinatesPrefix20 case7Block126CoordChunk5

theorem case7Block126CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 24 4 case7Block126CoordinatesPrefix24 case7Block126CoordChunk6

theorem case7Block126CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 28 4 case7Block126CoordinatesPrefix28 case7Block126CoordChunk7

theorem case7Block126CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 32 4 case7Block126CoordinatesPrefix32 case7Block126CoordChunk8

theorem case7Block126CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 36 4 case7Block126CoordinatesPrefix36 case7Block126CoordChunk9

theorem case7Block126CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 40 4 case7Block126CoordinatesPrefix40 case7Block126CoordChunk10

theorem case7Block126CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 44 4 case7Block126CoordinatesPrefix44 case7Block126CoordChunk11

theorem case7Block126CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 48 4 case7Block126CoordinatesPrefix48 case7Block126CoordChunk12

theorem case7Block126CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 52 4 case7Block126CoordinatesPrefix52 case7Block126CoordChunk13

theorem case7Block126CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 56 4 case7Block126CoordinatesPrefix56 case7Block126CoordChunk14

theorem case7Block126CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 60 4 case7Block126CoordinatesPrefix60 case7Block126CoordChunk15

theorem case7Block126CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 64 4 case7Block126CoordinatesPrefix64 case7Block126CoordChunk16

theorem case7Block126CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 68 4 case7Block126CoordinatesPrefix68 case7Block126CoordChunk17

theorem case7Block126CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 72 4 case7Block126CoordinatesPrefix72 case7Block126CoordChunk18

theorem case7Block126CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 76 4 case7Block126CoordinatesPrefix76 case7Block126CoordChunk19

theorem case7Block126CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 80 4 case7Block126CoordinatesPrefix80 case7Block126CoordChunk20

theorem case7Block126CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 84 4 case7Block126CoordinatesPrefix84 case7Block126CoordChunk21

theorem case7Block126Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 126) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 126) 0 88 4 case7Block126CoordinatesPrefix88 case7Block126CoordChunk22

theorem case7Block126CacheLength :
    (case7LookupBlock case7BlockCache 126).length = 92 := by decide

theorem case7BlockChunk126 : case7RangeCheck case7BlockOk 126 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 126 case7Block126CacheLength case7Block126Coordinates)

private theorem case7Block127FastCheck : case7BlockOk 127 = true :=
  case7FastBlock_sound 127 (by decide +kernel)

theorem case7Block127CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 4 = true :=
  case7Coordinates_of_block 127 0 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 127) 4 4 = true :=
  case7Coordinates_of_block 127 4 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 127) 8 4 = true :=
  case7Coordinates_of_block 127 8 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 127) 12 4 = true :=
  case7Coordinates_of_block 127 12 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 127) 16 4 = true :=
  case7Coordinates_of_block 127 16 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 127) 20 4 = true :=
  case7Coordinates_of_block 127 20 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 127) 24 4 = true :=
  case7Coordinates_of_block 127 24 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 127) 28 4 = true :=
  case7Coordinates_of_block 127 28 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 127) 32 4 = true :=
  case7Coordinates_of_block 127 32 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 127) 36 4 = true :=
  case7Coordinates_of_block 127 36 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 127) 40 4 = true :=
  case7Coordinates_of_block 127 40 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 127) 44 4 = true :=
  case7Coordinates_of_block 127 44 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 127) 48 4 = true :=
  case7Coordinates_of_block 127 48 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 127) 52 4 = true :=
  case7Coordinates_of_block 127 52 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 127) 56 4 = true :=
  case7Coordinates_of_block 127 56 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 127) 60 4 = true :=
  case7Coordinates_of_block 127 60 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 127) 64 4 = true :=
  case7Coordinates_of_block 127 64 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 127) 68 4 = true :=
  case7Coordinates_of_block 127 68 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 127) 72 4 = true :=
  case7Coordinates_of_block 127 72 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 127) 76 4 = true :=
  case7Coordinates_of_block 127 76 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 127) 80 4 = true :=
  case7Coordinates_of_block 127 80 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 127) 84 4 = true :=
  case7Coordinates_of_block 127 84 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 127) 88 4 = true :=
  case7Coordinates_of_block 127 88 4 case7Block127FastCheck (by decide)

theorem case7Block127CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 4 4 case7Block127CoordChunk0 case7Block127CoordChunk1

theorem case7Block127CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 8 4 case7Block127CoordinatesPrefix8 case7Block127CoordChunk2

theorem case7Block127CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 12 4 case7Block127CoordinatesPrefix12 case7Block127CoordChunk3

theorem case7Block127CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 16 4 case7Block127CoordinatesPrefix16 case7Block127CoordChunk4

theorem case7Block127CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 20 4 case7Block127CoordinatesPrefix20 case7Block127CoordChunk5

theorem case7Block127CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 24 4 case7Block127CoordinatesPrefix24 case7Block127CoordChunk6

theorem case7Block127CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 28 4 case7Block127CoordinatesPrefix28 case7Block127CoordChunk7

theorem case7Block127CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 32 4 case7Block127CoordinatesPrefix32 case7Block127CoordChunk8

theorem case7Block127CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 36 4 case7Block127CoordinatesPrefix36 case7Block127CoordChunk9

theorem case7Block127CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 40 4 case7Block127CoordinatesPrefix40 case7Block127CoordChunk10

theorem case7Block127CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 44 4 case7Block127CoordinatesPrefix44 case7Block127CoordChunk11

theorem case7Block127CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 48 4 case7Block127CoordinatesPrefix48 case7Block127CoordChunk12

theorem case7Block127CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 52 4 case7Block127CoordinatesPrefix52 case7Block127CoordChunk13

theorem case7Block127CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 56 4 case7Block127CoordinatesPrefix56 case7Block127CoordChunk14

theorem case7Block127CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 60 4 case7Block127CoordinatesPrefix60 case7Block127CoordChunk15

theorem case7Block127CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 64 4 case7Block127CoordinatesPrefix64 case7Block127CoordChunk16

theorem case7Block127CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 68 4 case7Block127CoordinatesPrefix68 case7Block127CoordChunk17

theorem case7Block127CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 72 4 case7Block127CoordinatesPrefix72 case7Block127CoordChunk18

theorem case7Block127CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 76 4 case7Block127CoordinatesPrefix76 case7Block127CoordChunk19

theorem case7Block127CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 80 4 case7Block127CoordinatesPrefix80 case7Block127CoordChunk20

theorem case7Block127CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 84 4 case7Block127CoordinatesPrefix84 case7Block127CoordChunk21

theorem case7Block127Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 127) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 127) 0 88 4 case7Block127CoordinatesPrefix88 case7Block127CoordChunk22

theorem case7Block127CacheLength :
    (case7LookupBlock case7BlockCache 127).length = 92 := by decide

theorem case7BlockChunk127 : case7RangeCheck case7BlockOk 127 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 127 case7Block127CacheLength case7Block127Coordinates)

private theorem case7Block128FastCheck : case7BlockOk 128 = true :=
  case7FastBlock_sound 128 (by decide +kernel)

theorem case7Block128CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 4 = true :=
  case7Coordinates_of_block 128 0 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 128) 4 4 = true :=
  case7Coordinates_of_block 128 4 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 128) 8 4 = true :=
  case7Coordinates_of_block 128 8 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 128) 12 4 = true :=
  case7Coordinates_of_block 128 12 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 128) 16 4 = true :=
  case7Coordinates_of_block 128 16 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 128) 20 4 = true :=
  case7Coordinates_of_block 128 20 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 128) 24 4 = true :=
  case7Coordinates_of_block 128 24 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 128) 28 4 = true :=
  case7Coordinates_of_block 128 28 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 128) 32 4 = true :=
  case7Coordinates_of_block 128 32 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 128) 36 4 = true :=
  case7Coordinates_of_block 128 36 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 128) 40 4 = true :=
  case7Coordinates_of_block 128 40 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 128) 44 4 = true :=
  case7Coordinates_of_block 128 44 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 128) 48 4 = true :=
  case7Coordinates_of_block 128 48 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 128) 52 4 = true :=
  case7Coordinates_of_block 128 52 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 128) 56 4 = true :=
  case7Coordinates_of_block 128 56 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 128) 60 4 = true :=
  case7Coordinates_of_block 128 60 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 128) 64 4 = true :=
  case7Coordinates_of_block 128 64 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 128) 68 4 = true :=
  case7Coordinates_of_block 128 68 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 128) 72 4 = true :=
  case7Coordinates_of_block 128 72 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 128) 76 4 = true :=
  case7Coordinates_of_block 128 76 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 128) 80 4 = true :=
  case7Coordinates_of_block 128 80 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 128) 84 4 = true :=
  case7Coordinates_of_block 128 84 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 128) 88 4 = true :=
  case7Coordinates_of_block 128 88 4 case7Block128FastCheck (by decide)

theorem case7Block128CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 4 4 case7Block128CoordChunk0 case7Block128CoordChunk1

theorem case7Block128CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 8 4 case7Block128CoordinatesPrefix8 case7Block128CoordChunk2

theorem case7Block128CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 12 4 case7Block128CoordinatesPrefix12 case7Block128CoordChunk3

theorem case7Block128CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 16 4 case7Block128CoordinatesPrefix16 case7Block128CoordChunk4

theorem case7Block128CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 20 4 case7Block128CoordinatesPrefix20 case7Block128CoordChunk5

theorem case7Block128CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 24 4 case7Block128CoordinatesPrefix24 case7Block128CoordChunk6

theorem case7Block128CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 28 4 case7Block128CoordinatesPrefix28 case7Block128CoordChunk7

theorem case7Block128CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 32 4 case7Block128CoordinatesPrefix32 case7Block128CoordChunk8

theorem case7Block128CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 36 4 case7Block128CoordinatesPrefix36 case7Block128CoordChunk9

theorem case7Block128CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 40 4 case7Block128CoordinatesPrefix40 case7Block128CoordChunk10

theorem case7Block128CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 44 4 case7Block128CoordinatesPrefix44 case7Block128CoordChunk11

theorem case7Block128CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 48 4 case7Block128CoordinatesPrefix48 case7Block128CoordChunk12

theorem case7Block128CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 52 4 case7Block128CoordinatesPrefix52 case7Block128CoordChunk13

theorem case7Block128CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 56 4 case7Block128CoordinatesPrefix56 case7Block128CoordChunk14

theorem case7Block128CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 60 4 case7Block128CoordinatesPrefix60 case7Block128CoordChunk15

theorem case7Block128CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 64 4 case7Block128CoordinatesPrefix64 case7Block128CoordChunk16

theorem case7Block128CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 68 4 case7Block128CoordinatesPrefix68 case7Block128CoordChunk17

theorem case7Block128CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 72 4 case7Block128CoordinatesPrefix72 case7Block128CoordChunk18

theorem case7Block128CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 76 4 case7Block128CoordinatesPrefix76 case7Block128CoordChunk19

theorem case7Block128CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 80 4 case7Block128CoordinatesPrefix80 case7Block128CoordChunk20

theorem case7Block128CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 84 4 case7Block128CoordinatesPrefix84 case7Block128CoordChunk21

theorem case7Block128Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 128) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 128) 0 88 4 case7Block128CoordinatesPrefix88 case7Block128CoordChunk22

theorem case7Block128CacheLength :
    (case7LookupBlock case7BlockCache 128).length = 92 := by decide

theorem case7BlockChunk128 : case7RangeCheck case7BlockOk 128 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 128 case7Block128CacheLength case7Block128Coordinates)

private theorem case7Block129FastCheck : case7BlockOk 129 = true :=
  case7FastBlock_sound 129 (by decide +kernel)

theorem case7Block129CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 4 = true :=
  case7Coordinates_of_block 129 0 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 129) 4 4 = true :=
  case7Coordinates_of_block 129 4 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 129) 8 4 = true :=
  case7Coordinates_of_block 129 8 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 129) 12 4 = true :=
  case7Coordinates_of_block 129 12 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 129) 16 4 = true :=
  case7Coordinates_of_block 129 16 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 129) 20 4 = true :=
  case7Coordinates_of_block 129 20 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 129) 24 4 = true :=
  case7Coordinates_of_block 129 24 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 129) 28 4 = true :=
  case7Coordinates_of_block 129 28 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 129) 32 4 = true :=
  case7Coordinates_of_block 129 32 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 129) 36 4 = true :=
  case7Coordinates_of_block 129 36 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 129) 40 4 = true :=
  case7Coordinates_of_block 129 40 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 129) 44 4 = true :=
  case7Coordinates_of_block 129 44 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 129) 48 4 = true :=
  case7Coordinates_of_block 129 48 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 129) 52 4 = true :=
  case7Coordinates_of_block 129 52 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 129) 56 4 = true :=
  case7Coordinates_of_block 129 56 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 129) 60 4 = true :=
  case7Coordinates_of_block 129 60 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 129) 64 4 = true :=
  case7Coordinates_of_block 129 64 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 129) 68 4 = true :=
  case7Coordinates_of_block 129 68 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 129) 72 4 = true :=
  case7Coordinates_of_block 129 72 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 129) 76 4 = true :=
  case7Coordinates_of_block 129 76 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 129) 80 4 = true :=
  case7Coordinates_of_block 129 80 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 129) 84 4 = true :=
  case7Coordinates_of_block 129 84 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 129) 88 4 = true :=
  case7Coordinates_of_block 129 88 4 case7Block129FastCheck (by decide)

theorem case7Block129CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 4 4 case7Block129CoordChunk0 case7Block129CoordChunk1

theorem case7Block129CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 8 4 case7Block129CoordinatesPrefix8 case7Block129CoordChunk2

theorem case7Block129CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 12 4 case7Block129CoordinatesPrefix12 case7Block129CoordChunk3

theorem case7Block129CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 16 4 case7Block129CoordinatesPrefix16 case7Block129CoordChunk4

theorem case7Block129CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 20 4 case7Block129CoordinatesPrefix20 case7Block129CoordChunk5

theorem case7Block129CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 24 4 case7Block129CoordinatesPrefix24 case7Block129CoordChunk6

theorem case7Block129CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 28 4 case7Block129CoordinatesPrefix28 case7Block129CoordChunk7

theorem case7Block129CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 32 4 case7Block129CoordinatesPrefix32 case7Block129CoordChunk8

theorem case7Block129CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 36 4 case7Block129CoordinatesPrefix36 case7Block129CoordChunk9

theorem case7Block129CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 40 4 case7Block129CoordinatesPrefix40 case7Block129CoordChunk10

theorem case7Block129CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 44 4 case7Block129CoordinatesPrefix44 case7Block129CoordChunk11

theorem case7Block129CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 48 4 case7Block129CoordinatesPrefix48 case7Block129CoordChunk12

theorem case7Block129CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 52 4 case7Block129CoordinatesPrefix52 case7Block129CoordChunk13

theorem case7Block129CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 56 4 case7Block129CoordinatesPrefix56 case7Block129CoordChunk14

theorem case7Block129CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 60 4 case7Block129CoordinatesPrefix60 case7Block129CoordChunk15

theorem case7Block129CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 64 4 case7Block129CoordinatesPrefix64 case7Block129CoordChunk16

theorem case7Block129CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 68 4 case7Block129CoordinatesPrefix68 case7Block129CoordChunk17

theorem case7Block129CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 72 4 case7Block129CoordinatesPrefix72 case7Block129CoordChunk18

theorem case7Block129CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 76 4 case7Block129CoordinatesPrefix76 case7Block129CoordChunk19

theorem case7Block129CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 80 4 case7Block129CoordinatesPrefix80 case7Block129CoordChunk20

theorem case7Block129CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 84 4 case7Block129CoordinatesPrefix84 case7Block129CoordChunk21

theorem case7Block129Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 129) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 129) 0 88 4 case7Block129CoordinatesPrefix88 case7Block129CoordChunk22

theorem case7Block129CacheLength :
    (case7LookupBlock case7BlockCache 129).length = 92 := by decide

theorem case7BlockChunk129 : case7RangeCheck case7BlockOk 129 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 129 case7Block129CacheLength case7Block129Coordinates)

end Conjectures.Erdos.P931.FourThree
