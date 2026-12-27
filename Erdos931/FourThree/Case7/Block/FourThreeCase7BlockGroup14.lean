module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block140FastCheck : case7BlockOk 140 = true :=
  case7FastBlock_sound 140 (by decide +kernel)

theorem case7Block140CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 4 = true :=
  case7Coordinates_of_block 140 0 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 140) 4 4 = true :=
  case7Coordinates_of_block 140 4 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 140) 8 4 = true :=
  case7Coordinates_of_block 140 8 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 140) 12 4 = true :=
  case7Coordinates_of_block 140 12 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 140) 16 4 = true :=
  case7Coordinates_of_block 140 16 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 140) 20 4 = true :=
  case7Coordinates_of_block 140 20 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 140) 24 4 = true :=
  case7Coordinates_of_block 140 24 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 140) 28 4 = true :=
  case7Coordinates_of_block 140 28 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 140) 32 4 = true :=
  case7Coordinates_of_block 140 32 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 140) 36 4 = true :=
  case7Coordinates_of_block 140 36 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 140) 40 4 = true :=
  case7Coordinates_of_block 140 40 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 140) 44 4 = true :=
  case7Coordinates_of_block 140 44 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 140) 48 4 = true :=
  case7Coordinates_of_block 140 48 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 140) 52 4 = true :=
  case7Coordinates_of_block 140 52 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 140) 56 4 = true :=
  case7Coordinates_of_block 140 56 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 140) 60 4 = true :=
  case7Coordinates_of_block 140 60 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 140) 64 4 = true :=
  case7Coordinates_of_block 140 64 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 140) 68 4 = true :=
  case7Coordinates_of_block 140 68 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 140) 72 4 = true :=
  case7Coordinates_of_block 140 72 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 140) 76 4 = true :=
  case7Coordinates_of_block 140 76 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 140) 80 4 = true :=
  case7Coordinates_of_block 140 80 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 140) 84 4 = true :=
  case7Coordinates_of_block 140 84 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 140) 88 4 = true :=
  case7Coordinates_of_block 140 88 4 case7Block140FastCheck (by decide)

theorem case7Block140CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 4 4 case7Block140CoordChunk0 case7Block140CoordChunk1

theorem case7Block140CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 8 4 case7Block140CoordinatesPrefix8 case7Block140CoordChunk2

theorem case7Block140CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 12 4 case7Block140CoordinatesPrefix12 case7Block140CoordChunk3

theorem case7Block140CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 16 4 case7Block140CoordinatesPrefix16 case7Block140CoordChunk4

theorem case7Block140CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 20 4 case7Block140CoordinatesPrefix20 case7Block140CoordChunk5

theorem case7Block140CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 24 4 case7Block140CoordinatesPrefix24 case7Block140CoordChunk6

theorem case7Block140CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 28 4 case7Block140CoordinatesPrefix28 case7Block140CoordChunk7

theorem case7Block140CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 32 4 case7Block140CoordinatesPrefix32 case7Block140CoordChunk8

theorem case7Block140CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 36 4 case7Block140CoordinatesPrefix36 case7Block140CoordChunk9

theorem case7Block140CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 40 4 case7Block140CoordinatesPrefix40 case7Block140CoordChunk10

theorem case7Block140CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 44 4 case7Block140CoordinatesPrefix44 case7Block140CoordChunk11

theorem case7Block140CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 48 4 case7Block140CoordinatesPrefix48 case7Block140CoordChunk12

theorem case7Block140CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 52 4 case7Block140CoordinatesPrefix52 case7Block140CoordChunk13

theorem case7Block140CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 56 4 case7Block140CoordinatesPrefix56 case7Block140CoordChunk14

theorem case7Block140CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 60 4 case7Block140CoordinatesPrefix60 case7Block140CoordChunk15

theorem case7Block140CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 64 4 case7Block140CoordinatesPrefix64 case7Block140CoordChunk16

theorem case7Block140CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 68 4 case7Block140CoordinatesPrefix68 case7Block140CoordChunk17

theorem case7Block140CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 72 4 case7Block140CoordinatesPrefix72 case7Block140CoordChunk18

theorem case7Block140CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 76 4 case7Block140CoordinatesPrefix76 case7Block140CoordChunk19

theorem case7Block140CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 80 4 case7Block140CoordinatesPrefix80 case7Block140CoordChunk20

theorem case7Block140CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 84 4 case7Block140CoordinatesPrefix84 case7Block140CoordChunk21

theorem case7Block140Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 140) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 140) 0 88 4 case7Block140CoordinatesPrefix88 case7Block140CoordChunk22

theorem case7Block140CacheLength :
    (case7LookupBlock case7BlockCache 140).length = 92 := by decide

theorem case7BlockChunk140 : case7RangeCheck case7BlockOk 140 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 140 case7Block140CacheLength case7Block140Coordinates)

private theorem case7Block141FastCheck : case7BlockOk 141 = true :=
  case7FastBlock_sound 141 (by decide +kernel)

theorem case7Block141CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 4 = true :=
  case7Coordinates_of_block 141 0 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 141) 4 4 = true :=
  case7Coordinates_of_block 141 4 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 141) 8 4 = true :=
  case7Coordinates_of_block 141 8 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 141) 12 4 = true :=
  case7Coordinates_of_block 141 12 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 141) 16 4 = true :=
  case7Coordinates_of_block 141 16 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 141) 20 4 = true :=
  case7Coordinates_of_block 141 20 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 141) 24 4 = true :=
  case7Coordinates_of_block 141 24 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 141) 28 4 = true :=
  case7Coordinates_of_block 141 28 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 141) 32 4 = true :=
  case7Coordinates_of_block 141 32 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 141) 36 4 = true :=
  case7Coordinates_of_block 141 36 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 141) 40 4 = true :=
  case7Coordinates_of_block 141 40 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 141) 44 4 = true :=
  case7Coordinates_of_block 141 44 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 141) 48 4 = true :=
  case7Coordinates_of_block 141 48 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 141) 52 4 = true :=
  case7Coordinates_of_block 141 52 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 141) 56 4 = true :=
  case7Coordinates_of_block 141 56 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 141) 60 4 = true :=
  case7Coordinates_of_block 141 60 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 141) 64 4 = true :=
  case7Coordinates_of_block 141 64 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 141) 68 4 = true :=
  case7Coordinates_of_block 141 68 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 141) 72 4 = true :=
  case7Coordinates_of_block 141 72 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 141) 76 4 = true :=
  case7Coordinates_of_block 141 76 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 141) 80 4 = true :=
  case7Coordinates_of_block 141 80 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 141) 84 4 = true :=
  case7Coordinates_of_block 141 84 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 141) 88 4 = true :=
  case7Coordinates_of_block 141 88 4 case7Block141FastCheck (by decide)

theorem case7Block141CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 4 4 case7Block141CoordChunk0 case7Block141CoordChunk1

theorem case7Block141CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 8 4 case7Block141CoordinatesPrefix8 case7Block141CoordChunk2

theorem case7Block141CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 12 4 case7Block141CoordinatesPrefix12 case7Block141CoordChunk3

theorem case7Block141CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 16 4 case7Block141CoordinatesPrefix16 case7Block141CoordChunk4

theorem case7Block141CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 20 4 case7Block141CoordinatesPrefix20 case7Block141CoordChunk5

theorem case7Block141CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 24 4 case7Block141CoordinatesPrefix24 case7Block141CoordChunk6

theorem case7Block141CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 28 4 case7Block141CoordinatesPrefix28 case7Block141CoordChunk7

theorem case7Block141CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 32 4 case7Block141CoordinatesPrefix32 case7Block141CoordChunk8

theorem case7Block141CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 36 4 case7Block141CoordinatesPrefix36 case7Block141CoordChunk9

theorem case7Block141CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 40 4 case7Block141CoordinatesPrefix40 case7Block141CoordChunk10

theorem case7Block141CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 44 4 case7Block141CoordinatesPrefix44 case7Block141CoordChunk11

theorem case7Block141CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 48 4 case7Block141CoordinatesPrefix48 case7Block141CoordChunk12

theorem case7Block141CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 52 4 case7Block141CoordinatesPrefix52 case7Block141CoordChunk13

theorem case7Block141CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 56 4 case7Block141CoordinatesPrefix56 case7Block141CoordChunk14

theorem case7Block141CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 60 4 case7Block141CoordinatesPrefix60 case7Block141CoordChunk15

theorem case7Block141CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 64 4 case7Block141CoordinatesPrefix64 case7Block141CoordChunk16

theorem case7Block141CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 68 4 case7Block141CoordinatesPrefix68 case7Block141CoordChunk17

theorem case7Block141CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 72 4 case7Block141CoordinatesPrefix72 case7Block141CoordChunk18

theorem case7Block141CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 76 4 case7Block141CoordinatesPrefix76 case7Block141CoordChunk19

theorem case7Block141CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 80 4 case7Block141CoordinatesPrefix80 case7Block141CoordChunk20

theorem case7Block141CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 84 4 case7Block141CoordinatesPrefix84 case7Block141CoordChunk21

theorem case7Block141Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 141) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 141) 0 88 4 case7Block141CoordinatesPrefix88 case7Block141CoordChunk22

theorem case7Block141CacheLength :
    (case7LookupBlock case7BlockCache 141).length = 92 := by decide

theorem case7BlockChunk141 : case7RangeCheck case7BlockOk 141 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 141 case7Block141CacheLength case7Block141Coordinates)

private theorem case7Block142FastCheck : case7BlockOk 142 = true :=
  case7FastBlock_sound 142 (by decide +kernel)

theorem case7Block142CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 4 = true :=
  case7Coordinates_of_block 142 0 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 142) 4 4 = true :=
  case7Coordinates_of_block 142 4 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 142) 8 4 = true :=
  case7Coordinates_of_block 142 8 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 142) 12 4 = true :=
  case7Coordinates_of_block 142 12 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 142) 16 4 = true :=
  case7Coordinates_of_block 142 16 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 142) 20 4 = true :=
  case7Coordinates_of_block 142 20 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 142) 24 4 = true :=
  case7Coordinates_of_block 142 24 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 142) 28 4 = true :=
  case7Coordinates_of_block 142 28 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 142) 32 4 = true :=
  case7Coordinates_of_block 142 32 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 142) 36 4 = true :=
  case7Coordinates_of_block 142 36 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 142) 40 4 = true :=
  case7Coordinates_of_block 142 40 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 142) 44 4 = true :=
  case7Coordinates_of_block 142 44 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 142) 48 4 = true :=
  case7Coordinates_of_block 142 48 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 142) 52 4 = true :=
  case7Coordinates_of_block 142 52 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 142) 56 4 = true :=
  case7Coordinates_of_block 142 56 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 142) 60 4 = true :=
  case7Coordinates_of_block 142 60 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 142) 64 4 = true :=
  case7Coordinates_of_block 142 64 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 142) 68 4 = true :=
  case7Coordinates_of_block 142 68 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 142) 72 4 = true :=
  case7Coordinates_of_block 142 72 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 142) 76 4 = true :=
  case7Coordinates_of_block 142 76 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 142) 80 4 = true :=
  case7Coordinates_of_block 142 80 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 142) 84 4 = true :=
  case7Coordinates_of_block 142 84 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 142) 88 4 = true :=
  case7Coordinates_of_block 142 88 4 case7Block142FastCheck (by decide)

theorem case7Block142CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 4 4 case7Block142CoordChunk0 case7Block142CoordChunk1

theorem case7Block142CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 8 4 case7Block142CoordinatesPrefix8 case7Block142CoordChunk2

theorem case7Block142CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 12 4 case7Block142CoordinatesPrefix12 case7Block142CoordChunk3

theorem case7Block142CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 16 4 case7Block142CoordinatesPrefix16 case7Block142CoordChunk4

theorem case7Block142CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 20 4 case7Block142CoordinatesPrefix20 case7Block142CoordChunk5

theorem case7Block142CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 24 4 case7Block142CoordinatesPrefix24 case7Block142CoordChunk6

theorem case7Block142CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 28 4 case7Block142CoordinatesPrefix28 case7Block142CoordChunk7

theorem case7Block142CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 32 4 case7Block142CoordinatesPrefix32 case7Block142CoordChunk8

theorem case7Block142CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 36 4 case7Block142CoordinatesPrefix36 case7Block142CoordChunk9

theorem case7Block142CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 40 4 case7Block142CoordinatesPrefix40 case7Block142CoordChunk10

theorem case7Block142CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 44 4 case7Block142CoordinatesPrefix44 case7Block142CoordChunk11

theorem case7Block142CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 48 4 case7Block142CoordinatesPrefix48 case7Block142CoordChunk12

theorem case7Block142CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 52 4 case7Block142CoordinatesPrefix52 case7Block142CoordChunk13

theorem case7Block142CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 56 4 case7Block142CoordinatesPrefix56 case7Block142CoordChunk14

theorem case7Block142CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 60 4 case7Block142CoordinatesPrefix60 case7Block142CoordChunk15

theorem case7Block142CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 64 4 case7Block142CoordinatesPrefix64 case7Block142CoordChunk16

theorem case7Block142CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 68 4 case7Block142CoordinatesPrefix68 case7Block142CoordChunk17

theorem case7Block142CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 72 4 case7Block142CoordinatesPrefix72 case7Block142CoordChunk18

theorem case7Block142CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 76 4 case7Block142CoordinatesPrefix76 case7Block142CoordChunk19

theorem case7Block142CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 80 4 case7Block142CoordinatesPrefix80 case7Block142CoordChunk20

theorem case7Block142CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 84 4 case7Block142CoordinatesPrefix84 case7Block142CoordChunk21

theorem case7Block142Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 142) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 142) 0 88 4 case7Block142CoordinatesPrefix88 case7Block142CoordChunk22

theorem case7Block142CacheLength :
    (case7LookupBlock case7BlockCache 142).length = 92 := by decide

theorem case7BlockChunk142 : case7RangeCheck case7BlockOk 142 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 142 case7Block142CacheLength case7Block142Coordinates)

private theorem case7Block143FastCheck : case7BlockOk 143 = true :=
  case7FastBlock_sound 143 (by decide +kernel)

theorem case7Block143CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 4 = true :=
  case7Coordinates_of_block 143 0 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 143) 4 4 = true :=
  case7Coordinates_of_block 143 4 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 143) 8 4 = true :=
  case7Coordinates_of_block 143 8 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 143) 12 4 = true :=
  case7Coordinates_of_block 143 12 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 143) 16 4 = true :=
  case7Coordinates_of_block 143 16 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 143) 20 4 = true :=
  case7Coordinates_of_block 143 20 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 143) 24 4 = true :=
  case7Coordinates_of_block 143 24 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 143) 28 4 = true :=
  case7Coordinates_of_block 143 28 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 143) 32 4 = true :=
  case7Coordinates_of_block 143 32 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 143) 36 4 = true :=
  case7Coordinates_of_block 143 36 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 143) 40 4 = true :=
  case7Coordinates_of_block 143 40 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 143) 44 4 = true :=
  case7Coordinates_of_block 143 44 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 143) 48 4 = true :=
  case7Coordinates_of_block 143 48 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 143) 52 4 = true :=
  case7Coordinates_of_block 143 52 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 143) 56 4 = true :=
  case7Coordinates_of_block 143 56 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 143) 60 4 = true :=
  case7Coordinates_of_block 143 60 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 143) 64 4 = true :=
  case7Coordinates_of_block 143 64 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 143) 68 4 = true :=
  case7Coordinates_of_block 143 68 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 143) 72 4 = true :=
  case7Coordinates_of_block 143 72 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 143) 76 4 = true :=
  case7Coordinates_of_block 143 76 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 143) 80 4 = true :=
  case7Coordinates_of_block 143 80 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 143) 84 4 = true :=
  case7Coordinates_of_block 143 84 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 143) 88 4 = true :=
  case7Coordinates_of_block 143 88 4 case7Block143FastCheck (by decide)

theorem case7Block143CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 4 4 case7Block143CoordChunk0 case7Block143CoordChunk1

theorem case7Block143CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 8 4 case7Block143CoordinatesPrefix8 case7Block143CoordChunk2

theorem case7Block143CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 12 4 case7Block143CoordinatesPrefix12 case7Block143CoordChunk3

theorem case7Block143CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 16 4 case7Block143CoordinatesPrefix16 case7Block143CoordChunk4

theorem case7Block143CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 20 4 case7Block143CoordinatesPrefix20 case7Block143CoordChunk5

theorem case7Block143CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 24 4 case7Block143CoordinatesPrefix24 case7Block143CoordChunk6

theorem case7Block143CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 28 4 case7Block143CoordinatesPrefix28 case7Block143CoordChunk7

theorem case7Block143CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 32 4 case7Block143CoordinatesPrefix32 case7Block143CoordChunk8

theorem case7Block143CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 36 4 case7Block143CoordinatesPrefix36 case7Block143CoordChunk9

theorem case7Block143CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 40 4 case7Block143CoordinatesPrefix40 case7Block143CoordChunk10

theorem case7Block143CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 44 4 case7Block143CoordinatesPrefix44 case7Block143CoordChunk11

theorem case7Block143CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 48 4 case7Block143CoordinatesPrefix48 case7Block143CoordChunk12

theorem case7Block143CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 52 4 case7Block143CoordinatesPrefix52 case7Block143CoordChunk13

theorem case7Block143CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 56 4 case7Block143CoordinatesPrefix56 case7Block143CoordChunk14

theorem case7Block143CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 60 4 case7Block143CoordinatesPrefix60 case7Block143CoordChunk15

theorem case7Block143CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 64 4 case7Block143CoordinatesPrefix64 case7Block143CoordChunk16

theorem case7Block143CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 68 4 case7Block143CoordinatesPrefix68 case7Block143CoordChunk17

theorem case7Block143CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 72 4 case7Block143CoordinatesPrefix72 case7Block143CoordChunk18

theorem case7Block143CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 76 4 case7Block143CoordinatesPrefix76 case7Block143CoordChunk19

theorem case7Block143CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 80 4 case7Block143CoordinatesPrefix80 case7Block143CoordChunk20

theorem case7Block143CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 84 4 case7Block143CoordinatesPrefix84 case7Block143CoordChunk21

theorem case7Block143Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 143) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 143) 0 88 4 case7Block143CoordinatesPrefix88 case7Block143CoordChunk22

theorem case7Block143CacheLength :
    (case7LookupBlock case7BlockCache 143).length = 92 := by decide

theorem case7BlockChunk143 : case7RangeCheck case7BlockOk 143 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 143 case7Block143CacheLength case7Block143Coordinates)

end Conjectures.Erdos.P931.FourThree
