module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block60FastCheck : case7BlockOk 60 = true :=
  case7FastBlock_sound 60 (by decide +kernel)

theorem case7Block60CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 4 = true :=
  case7Coordinates_of_block 60 0 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 60) 4 4 = true :=
  case7Coordinates_of_block 60 4 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 60) 8 4 = true :=
  case7Coordinates_of_block 60 8 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 60) 12 4 = true :=
  case7Coordinates_of_block 60 12 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 60) 16 4 = true :=
  case7Coordinates_of_block 60 16 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 60) 20 4 = true :=
  case7Coordinates_of_block 60 20 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 60) 24 4 = true :=
  case7Coordinates_of_block 60 24 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 60) 28 4 = true :=
  case7Coordinates_of_block 60 28 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 60) 32 4 = true :=
  case7Coordinates_of_block 60 32 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 60) 36 4 = true :=
  case7Coordinates_of_block 60 36 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 60) 40 4 = true :=
  case7Coordinates_of_block 60 40 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 60) 44 4 = true :=
  case7Coordinates_of_block 60 44 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 60) 48 4 = true :=
  case7Coordinates_of_block 60 48 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 60) 52 4 = true :=
  case7Coordinates_of_block 60 52 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 60) 56 4 = true :=
  case7Coordinates_of_block 60 56 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 60) 60 4 = true :=
  case7Coordinates_of_block 60 60 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 60) 64 4 = true :=
  case7Coordinates_of_block 60 64 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 60) 68 4 = true :=
  case7Coordinates_of_block 60 68 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 60) 72 4 = true :=
  case7Coordinates_of_block 60 72 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 60) 76 4 = true :=
  case7Coordinates_of_block 60 76 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 60) 80 4 = true :=
  case7Coordinates_of_block 60 80 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 60) 84 4 = true :=
  case7Coordinates_of_block 60 84 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 60) 88 4 = true :=
  case7Coordinates_of_block 60 88 4 case7Block60FastCheck (by decide)

theorem case7Block60CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 4 4 case7Block60CoordChunk0 case7Block60CoordChunk1

theorem case7Block60CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 8 4 case7Block60CoordinatesPrefix8 case7Block60CoordChunk2

theorem case7Block60CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 12 4 case7Block60CoordinatesPrefix12 case7Block60CoordChunk3

theorem case7Block60CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 16 4 case7Block60CoordinatesPrefix16 case7Block60CoordChunk4

theorem case7Block60CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 20 4 case7Block60CoordinatesPrefix20 case7Block60CoordChunk5

theorem case7Block60CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 24 4 case7Block60CoordinatesPrefix24 case7Block60CoordChunk6

theorem case7Block60CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 28 4 case7Block60CoordinatesPrefix28 case7Block60CoordChunk7

theorem case7Block60CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 32 4 case7Block60CoordinatesPrefix32 case7Block60CoordChunk8

theorem case7Block60CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 36 4 case7Block60CoordinatesPrefix36 case7Block60CoordChunk9

theorem case7Block60CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 40 4 case7Block60CoordinatesPrefix40 case7Block60CoordChunk10

theorem case7Block60CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 44 4 case7Block60CoordinatesPrefix44 case7Block60CoordChunk11

theorem case7Block60CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 48 4 case7Block60CoordinatesPrefix48 case7Block60CoordChunk12

theorem case7Block60CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 52 4 case7Block60CoordinatesPrefix52 case7Block60CoordChunk13

theorem case7Block60CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 56 4 case7Block60CoordinatesPrefix56 case7Block60CoordChunk14

theorem case7Block60CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 60 4 case7Block60CoordinatesPrefix60 case7Block60CoordChunk15

theorem case7Block60CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 64 4 case7Block60CoordinatesPrefix64 case7Block60CoordChunk16

theorem case7Block60CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 68 4 case7Block60CoordinatesPrefix68 case7Block60CoordChunk17

theorem case7Block60CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 72 4 case7Block60CoordinatesPrefix72 case7Block60CoordChunk18

theorem case7Block60CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 76 4 case7Block60CoordinatesPrefix76 case7Block60CoordChunk19

theorem case7Block60CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 80 4 case7Block60CoordinatesPrefix80 case7Block60CoordChunk20

theorem case7Block60CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 84 4 case7Block60CoordinatesPrefix84 case7Block60CoordChunk21

theorem case7Block60Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 60) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 60) 0 88 4 case7Block60CoordinatesPrefix88 case7Block60CoordChunk22

theorem case7Block60CacheLength :
    (case7LookupBlock case7BlockCache 60).length = 92 := by decide

theorem case7BlockChunk60 : case7RangeCheck case7BlockOk 60 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 60 case7Block60CacheLength case7Block60Coordinates)

private theorem case7Block61FastCheck : case7BlockOk 61 = true :=
  case7FastBlock_sound 61 (by decide +kernel)

theorem case7Block61CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 4 = true :=
  case7Coordinates_of_block 61 0 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 61) 4 4 = true :=
  case7Coordinates_of_block 61 4 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 61) 8 4 = true :=
  case7Coordinates_of_block 61 8 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 61) 12 4 = true :=
  case7Coordinates_of_block 61 12 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 61) 16 4 = true :=
  case7Coordinates_of_block 61 16 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 61) 20 4 = true :=
  case7Coordinates_of_block 61 20 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 61) 24 4 = true :=
  case7Coordinates_of_block 61 24 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 61) 28 4 = true :=
  case7Coordinates_of_block 61 28 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 61) 32 4 = true :=
  case7Coordinates_of_block 61 32 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 61) 36 4 = true :=
  case7Coordinates_of_block 61 36 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 61) 40 4 = true :=
  case7Coordinates_of_block 61 40 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 61) 44 4 = true :=
  case7Coordinates_of_block 61 44 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 61) 48 4 = true :=
  case7Coordinates_of_block 61 48 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 61) 52 4 = true :=
  case7Coordinates_of_block 61 52 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 61) 56 4 = true :=
  case7Coordinates_of_block 61 56 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 61) 60 4 = true :=
  case7Coordinates_of_block 61 60 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 61) 64 4 = true :=
  case7Coordinates_of_block 61 64 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 61) 68 4 = true :=
  case7Coordinates_of_block 61 68 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 61) 72 4 = true :=
  case7Coordinates_of_block 61 72 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 61) 76 4 = true :=
  case7Coordinates_of_block 61 76 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 61) 80 4 = true :=
  case7Coordinates_of_block 61 80 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 61) 84 4 = true :=
  case7Coordinates_of_block 61 84 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 61) 88 4 = true :=
  case7Coordinates_of_block 61 88 4 case7Block61FastCheck (by decide)

theorem case7Block61CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 4 4 case7Block61CoordChunk0 case7Block61CoordChunk1

theorem case7Block61CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 8 4 case7Block61CoordinatesPrefix8 case7Block61CoordChunk2

theorem case7Block61CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 12 4 case7Block61CoordinatesPrefix12 case7Block61CoordChunk3

theorem case7Block61CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 16 4 case7Block61CoordinatesPrefix16 case7Block61CoordChunk4

theorem case7Block61CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 20 4 case7Block61CoordinatesPrefix20 case7Block61CoordChunk5

theorem case7Block61CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 24 4 case7Block61CoordinatesPrefix24 case7Block61CoordChunk6

theorem case7Block61CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 28 4 case7Block61CoordinatesPrefix28 case7Block61CoordChunk7

theorem case7Block61CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 32 4 case7Block61CoordinatesPrefix32 case7Block61CoordChunk8

theorem case7Block61CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 36 4 case7Block61CoordinatesPrefix36 case7Block61CoordChunk9

theorem case7Block61CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 40 4 case7Block61CoordinatesPrefix40 case7Block61CoordChunk10

theorem case7Block61CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 44 4 case7Block61CoordinatesPrefix44 case7Block61CoordChunk11

theorem case7Block61CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 48 4 case7Block61CoordinatesPrefix48 case7Block61CoordChunk12

theorem case7Block61CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 52 4 case7Block61CoordinatesPrefix52 case7Block61CoordChunk13

theorem case7Block61CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 56 4 case7Block61CoordinatesPrefix56 case7Block61CoordChunk14

theorem case7Block61CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 60 4 case7Block61CoordinatesPrefix60 case7Block61CoordChunk15

theorem case7Block61CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 64 4 case7Block61CoordinatesPrefix64 case7Block61CoordChunk16

theorem case7Block61CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 68 4 case7Block61CoordinatesPrefix68 case7Block61CoordChunk17

theorem case7Block61CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 72 4 case7Block61CoordinatesPrefix72 case7Block61CoordChunk18

theorem case7Block61CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 76 4 case7Block61CoordinatesPrefix76 case7Block61CoordChunk19

theorem case7Block61CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 80 4 case7Block61CoordinatesPrefix80 case7Block61CoordChunk20

theorem case7Block61CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 84 4 case7Block61CoordinatesPrefix84 case7Block61CoordChunk21

theorem case7Block61Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 61) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 61) 0 88 4 case7Block61CoordinatesPrefix88 case7Block61CoordChunk22

theorem case7Block61CacheLength :
    (case7LookupBlock case7BlockCache 61).length = 92 := by decide

theorem case7BlockChunk61 : case7RangeCheck case7BlockOk 61 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 61 case7Block61CacheLength case7Block61Coordinates)

private theorem case7Block62FastCheck : case7BlockOk 62 = true :=
  case7FastBlock_sound 62 (by decide +kernel)

theorem case7Block62CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 4 = true :=
  case7Coordinates_of_block 62 0 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 62) 4 4 = true :=
  case7Coordinates_of_block 62 4 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 62) 8 4 = true :=
  case7Coordinates_of_block 62 8 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 62) 12 4 = true :=
  case7Coordinates_of_block 62 12 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 62) 16 4 = true :=
  case7Coordinates_of_block 62 16 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 62) 20 4 = true :=
  case7Coordinates_of_block 62 20 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 62) 24 4 = true :=
  case7Coordinates_of_block 62 24 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 62) 28 4 = true :=
  case7Coordinates_of_block 62 28 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 62) 32 4 = true :=
  case7Coordinates_of_block 62 32 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 62) 36 4 = true :=
  case7Coordinates_of_block 62 36 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 62) 40 4 = true :=
  case7Coordinates_of_block 62 40 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 62) 44 4 = true :=
  case7Coordinates_of_block 62 44 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 62) 48 4 = true :=
  case7Coordinates_of_block 62 48 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 62) 52 4 = true :=
  case7Coordinates_of_block 62 52 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 62) 56 4 = true :=
  case7Coordinates_of_block 62 56 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 62) 60 4 = true :=
  case7Coordinates_of_block 62 60 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 62) 64 4 = true :=
  case7Coordinates_of_block 62 64 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 62) 68 4 = true :=
  case7Coordinates_of_block 62 68 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 62) 72 4 = true :=
  case7Coordinates_of_block 62 72 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 62) 76 4 = true :=
  case7Coordinates_of_block 62 76 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 62) 80 4 = true :=
  case7Coordinates_of_block 62 80 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 62) 84 4 = true :=
  case7Coordinates_of_block 62 84 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 62) 88 4 = true :=
  case7Coordinates_of_block 62 88 4 case7Block62FastCheck (by decide)

theorem case7Block62CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 4 4 case7Block62CoordChunk0 case7Block62CoordChunk1

theorem case7Block62CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 8 4 case7Block62CoordinatesPrefix8 case7Block62CoordChunk2

theorem case7Block62CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 12 4 case7Block62CoordinatesPrefix12 case7Block62CoordChunk3

theorem case7Block62CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 16 4 case7Block62CoordinatesPrefix16 case7Block62CoordChunk4

theorem case7Block62CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 20 4 case7Block62CoordinatesPrefix20 case7Block62CoordChunk5

theorem case7Block62CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 24 4 case7Block62CoordinatesPrefix24 case7Block62CoordChunk6

theorem case7Block62CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 28 4 case7Block62CoordinatesPrefix28 case7Block62CoordChunk7

theorem case7Block62CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 32 4 case7Block62CoordinatesPrefix32 case7Block62CoordChunk8

theorem case7Block62CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 36 4 case7Block62CoordinatesPrefix36 case7Block62CoordChunk9

theorem case7Block62CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 40 4 case7Block62CoordinatesPrefix40 case7Block62CoordChunk10

theorem case7Block62CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 44 4 case7Block62CoordinatesPrefix44 case7Block62CoordChunk11

theorem case7Block62CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 48 4 case7Block62CoordinatesPrefix48 case7Block62CoordChunk12

theorem case7Block62CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 52 4 case7Block62CoordinatesPrefix52 case7Block62CoordChunk13

theorem case7Block62CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 56 4 case7Block62CoordinatesPrefix56 case7Block62CoordChunk14

theorem case7Block62CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 60 4 case7Block62CoordinatesPrefix60 case7Block62CoordChunk15

theorem case7Block62CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 64 4 case7Block62CoordinatesPrefix64 case7Block62CoordChunk16

theorem case7Block62CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 68 4 case7Block62CoordinatesPrefix68 case7Block62CoordChunk17

theorem case7Block62CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 72 4 case7Block62CoordinatesPrefix72 case7Block62CoordChunk18

theorem case7Block62CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 76 4 case7Block62CoordinatesPrefix76 case7Block62CoordChunk19

theorem case7Block62CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 80 4 case7Block62CoordinatesPrefix80 case7Block62CoordChunk20

theorem case7Block62CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 84 4 case7Block62CoordinatesPrefix84 case7Block62CoordChunk21

theorem case7Block62Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 62) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 62) 0 88 4 case7Block62CoordinatesPrefix88 case7Block62CoordChunk22

theorem case7Block62CacheLength :
    (case7LookupBlock case7BlockCache 62).length = 92 := by decide

theorem case7BlockChunk62 : case7RangeCheck case7BlockOk 62 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 62 case7Block62CacheLength case7Block62Coordinates)

private theorem case7Block63FastCheck : case7BlockOk 63 = true :=
  case7FastBlock_sound 63 (by decide +kernel)

theorem case7Block63CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 4 = true :=
  case7Coordinates_of_block 63 0 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 63) 4 4 = true :=
  case7Coordinates_of_block 63 4 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 63) 8 4 = true :=
  case7Coordinates_of_block 63 8 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 63) 12 4 = true :=
  case7Coordinates_of_block 63 12 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 63) 16 4 = true :=
  case7Coordinates_of_block 63 16 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 63) 20 4 = true :=
  case7Coordinates_of_block 63 20 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 63) 24 4 = true :=
  case7Coordinates_of_block 63 24 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 63) 28 4 = true :=
  case7Coordinates_of_block 63 28 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 63) 32 4 = true :=
  case7Coordinates_of_block 63 32 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 63) 36 4 = true :=
  case7Coordinates_of_block 63 36 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 63) 40 4 = true :=
  case7Coordinates_of_block 63 40 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 63) 44 4 = true :=
  case7Coordinates_of_block 63 44 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 63) 48 4 = true :=
  case7Coordinates_of_block 63 48 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 63) 52 4 = true :=
  case7Coordinates_of_block 63 52 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 63) 56 4 = true :=
  case7Coordinates_of_block 63 56 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 63) 60 4 = true :=
  case7Coordinates_of_block 63 60 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 63) 64 4 = true :=
  case7Coordinates_of_block 63 64 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 63) 68 4 = true :=
  case7Coordinates_of_block 63 68 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 63) 72 4 = true :=
  case7Coordinates_of_block 63 72 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 63) 76 4 = true :=
  case7Coordinates_of_block 63 76 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 63) 80 4 = true :=
  case7Coordinates_of_block 63 80 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 63) 84 4 = true :=
  case7Coordinates_of_block 63 84 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 63) 88 4 = true :=
  case7Coordinates_of_block 63 88 4 case7Block63FastCheck (by decide)

theorem case7Block63CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 4 4 case7Block63CoordChunk0 case7Block63CoordChunk1

theorem case7Block63CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 8 4 case7Block63CoordinatesPrefix8 case7Block63CoordChunk2

theorem case7Block63CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 12 4 case7Block63CoordinatesPrefix12 case7Block63CoordChunk3

theorem case7Block63CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 16 4 case7Block63CoordinatesPrefix16 case7Block63CoordChunk4

theorem case7Block63CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 20 4 case7Block63CoordinatesPrefix20 case7Block63CoordChunk5

theorem case7Block63CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 24 4 case7Block63CoordinatesPrefix24 case7Block63CoordChunk6

theorem case7Block63CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 28 4 case7Block63CoordinatesPrefix28 case7Block63CoordChunk7

theorem case7Block63CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 32 4 case7Block63CoordinatesPrefix32 case7Block63CoordChunk8

theorem case7Block63CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 36 4 case7Block63CoordinatesPrefix36 case7Block63CoordChunk9

theorem case7Block63CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 40 4 case7Block63CoordinatesPrefix40 case7Block63CoordChunk10

theorem case7Block63CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 44 4 case7Block63CoordinatesPrefix44 case7Block63CoordChunk11

theorem case7Block63CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 48 4 case7Block63CoordinatesPrefix48 case7Block63CoordChunk12

theorem case7Block63CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 52 4 case7Block63CoordinatesPrefix52 case7Block63CoordChunk13

theorem case7Block63CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 56 4 case7Block63CoordinatesPrefix56 case7Block63CoordChunk14

theorem case7Block63CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 60 4 case7Block63CoordinatesPrefix60 case7Block63CoordChunk15

theorem case7Block63CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 64 4 case7Block63CoordinatesPrefix64 case7Block63CoordChunk16

theorem case7Block63CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 68 4 case7Block63CoordinatesPrefix68 case7Block63CoordChunk17

theorem case7Block63CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 72 4 case7Block63CoordinatesPrefix72 case7Block63CoordChunk18

theorem case7Block63CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 76 4 case7Block63CoordinatesPrefix76 case7Block63CoordChunk19

theorem case7Block63CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 80 4 case7Block63CoordinatesPrefix80 case7Block63CoordChunk20

theorem case7Block63CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 84 4 case7Block63CoordinatesPrefix84 case7Block63CoordChunk21

theorem case7Block63Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 63) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 63) 0 88 4 case7Block63CoordinatesPrefix88 case7Block63CoordChunk22

theorem case7Block63CacheLength :
    (case7LookupBlock case7BlockCache 63).length = 92 := by decide

theorem case7BlockChunk63 : case7RangeCheck case7BlockOk 63 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 63 case7Block63CacheLength case7Block63Coordinates)

private theorem case7Block64FastCheck : case7BlockOk 64 = true :=
  case7FastBlock_sound 64 (by decide +kernel)

theorem case7Block64CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 4 = true :=
  case7Coordinates_of_block 64 0 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 64) 4 4 = true :=
  case7Coordinates_of_block 64 4 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 64) 8 4 = true :=
  case7Coordinates_of_block 64 8 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 64) 12 4 = true :=
  case7Coordinates_of_block 64 12 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 64) 16 4 = true :=
  case7Coordinates_of_block 64 16 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 64) 20 4 = true :=
  case7Coordinates_of_block 64 20 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 64) 24 4 = true :=
  case7Coordinates_of_block 64 24 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 64) 28 4 = true :=
  case7Coordinates_of_block 64 28 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 64) 32 4 = true :=
  case7Coordinates_of_block 64 32 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 64) 36 4 = true :=
  case7Coordinates_of_block 64 36 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 64) 40 4 = true :=
  case7Coordinates_of_block 64 40 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 64) 44 4 = true :=
  case7Coordinates_of_block 64 44 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 64) 48 4 = true :=
  case7Coordinates_of_block 64 48 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 64) 52 4 = true :=
  case7Coordinates_of_block 64 52 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 64) 56 4 = true :=
  case7Coordinates_of_block 64 56 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 64) 60 4 = true :=
  case7Coordinates_of_block 64 60 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 64) 64 4 = true :=
  case7Coordinates_of_block 64 64 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 64) 68 4 = true :=
  case7Coordinates_of_block 64 68 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 64) 72 4 = true :=
  case7Coordinates_of_block 64 72 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 64) 76 4 = true :=
  case7Coordinates_of_block 64 76 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 64) 80 4 = true :=
  case7Coordinates_of_block 64 80 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 64) 84 4 = true :=
  case7Coordinates_of_block 64 84 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 64) 88 4 = true :=
  case7Coordinates_of_block 64 88 4 case7Block64FastCheck (by decide)

theorem case7Block64CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 4 4 case7Block64CoordChunk0 case7Block64CoordChunk1

theorem case7Block64CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 8 4 case7Block64CoordinatesPrefix8 case7Block64CoordChunk2

theorem case7Block64CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 12 4 case7Block64CoordinatesPrefix12 case7Block64CoordChunk3

theorem case7Block64CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 16 4 case7Block64CoordinatesPrefix16 case7Block64CoordChunk4

theorem case7Block64CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 20 4 case7Block64CoordinatesPrefix20 case7Block64CoordChunk5

theorem case7Block64CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 24 4 case7Block64CoordinatesPrefix24 case7Block64CoordChunk6

theorem case7Block64CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 28 4 case7Block64CoordinatesPrefix28 case7Block64CoordChunk7

theorem case7Block64CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 32 4 case7Block64CoordinatesPrefix32 case7Block64CoordChunk8

theorem case7Block64CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 36 4 case7Block64CoordinatesPrefix36 case7Block64CoordChunk9

theorem case7Block64CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 40 4 case7Block64CoordinatesPrefix40 case7Block64CoordChunk10

theorem case7Block64CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 44 4 case7Block64CoordinatesPrefix44 case7Block64CoordChunk11

theorem case7Block64CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 48 4 case7Block64CoordinatesPrefix48 case7Block64CoordChunk12

theorem case7Block64CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 52 4 case7Block64CoordinatesPrefix52 case7Block64CoordChunk13

theorem case7Block64CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 56 4 case7Block64CoordinatesPrefix56 case7Block64CoordChunk14

theorem case7Block64CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 60 4 case7Block64CoordinatesPrefix60 case7Block64CoordChunk15

theorem case7Block64CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 64 4 case7Block64CoordinatesPrefix64 case7Block64CoordChunk16

theorem case7Block64CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 68 4 case7Block64CoordinatesPrefix68 case7Block64CoordChunk17

theorem case7Block64CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 72 4 case7Block64CoordinatesPrefix72 case7Block64CoordChunk18

theorem case7Block64CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 76 4 case7Block64CoordinatesPrefix76 case7Block64CoordChunk19

theorem case7Block64CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 80 4 case7Block64CoordinatesPrefix80 case7Block64CoordChunk20

theorem case7Block64CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 84 4 case7Block64CoordinatesPrefix84 case7Block64CoordChunk21

theorem case7Block64Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 64) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 64) 0 88 4 case7Block64CoordinatesPrefix88 case7Block64CoordChunk22

theorem case7Block64CacheLength :
    (case7LookupBlock case7BlockCache 64).length = 92 := by decide

theorem case7BlockChunk64 : case7RangeCheck case7BlockOk 64 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 64 case7Block64CacheLength case7Block64Coordinates)

private theorem case7Block65FastCheck : case7BlockOk 65 = true :=
  case7FastBlock_sound 65 (by decide +kernel)

theorem case7Block65CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 4 = true :=
  case7Coordinates_of_block 65 0 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 65) 4 4 = true :=
  case7Coordinates_of_block 65 4 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 65) 8 4 = true :=
  case7Coordinates_of_block 65 8 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 65) 12 4 = true :=
  case7Coordinates_of_block 65 12 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 65) 16 4 = true :=
  case7Coordinates_of_block 65 16 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 65) 20 4 = true :=
  case7Coordinates_of_block 65 20 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 65) 24 4 = true :=
  case7Coordinates_of_block 65 24 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 65) 28 4 = true :=
  case7Coordinates_of_block 65 28 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 65) 32 4 = true :=
  case7Coordinates_of_block 65 32 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 65) 36 4 = true :=
  case7Coordinates_of_block 65 36 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 65) 40 4 = true :=
  case7Coordinates_of_block 65 40 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 65) 44 4 = true :=
  case7Coordinates_of_block 65 44 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 65) 48 4 = true :=
  case7Coordinates_of_block 65 48 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 65) 52 4 = true :=
  case7Coordinates_of_block 65 52 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 65) 56 4 = true :=
  case7Coordinates_of_block 65 56 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 65) 60 4 = true :=
  case7Coordinates_of_block 65 60 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 65) 64 4 = true :=
  case7Coordinates_of_block 65 64 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 65) 68 4 = true :=
  case7Coordinates_of_block 65 68 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 65) 72 4 = true :=
  case7Coordinates_of_block 65 72 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 65) 76 4 = true :=
  case7Coordinates_of_block 65 76 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 65) 80 4 = true :=
  case7Coordinates_of_block 65 80 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 65) 84 4 = true :=
  case7Coordinates_of_block 65 84 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 65) 88 4 = true :=
  case7Coordinates_of_block 65 88 4 case7Block65FastCheck (by decide)

theorem case7Block65CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 4 4 case7Block65CoordChunk0 case7Block65CoordChunk1

theorem case7Block65CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 8 4 case7Block65CoordinatesPrefix8 case7Block65CoordChunk2

theorem case7Block65CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 12 4 case7Block65CoordinatesPrefix12 case7Block65CoordChunk3

theorem case7Block65CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 16 4 case7Block65CoordinatesPrefix16 case7Block65CoordChunk4

theorem case7Block65CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 20 4 case7Block65CoordinatesPrefix20 case7Block65CoordChunk5

theorem case7Block65CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 24 4 case7Block65CoordinatesPrefix24 case7Block65CoordChunk6

theorem case7Block65CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 28 4 case7Block65CoordinatesPrefix28 case7Block65CoordChunk7

theorem case7Block65CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 32 4 case7Block65CoordinatesPrefix32 case7Block65CoordChunk8

theorem case7Block65CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 36 4 case7Block65CoordinatesPrefix36 case7Block65CoordChunk9

theorem case7Block65CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 40 4 case7Block65CoordinatesPrefix40 case7Block65CoordChunk10

theorem case7Block65CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 44 4 case7Block65CoordinatesPrefix44 case7Block65CoordChunk11

theorem case7Block65CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 48 4 case7Block65CoordinatesPrefix48 case7Block65CoordChunk12

theorem case7Block65CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 52 4 case7Block65CoordinatesPrefix52 case7Block65CoordChunk13

theorem case7Block65CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 56 4 case7Block65CoordinatesPrefix56 case7Block65CoordChunk14

theorem case7Block65CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 60 4 case7Block65CoordinatesPrefix60 case7Block65CoordChunk15

theorem case7Block65CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 64 4 case7Block65CoordinatesPrefix64 case7Block65CoordChunk16

theorem case7Block65CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 68 4 case7Block65CoordinatesPrefix68 case7Block65CoordChunk17

theorem case7Block65CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 72 4 case7Block65CoordinatesPrefix72 case7Block65CoordChunk18

theorem case7Block65CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 76 4 case7Block65CoordinatesPrefix76 case7Block65CoordChunk19

theorem case7Block65CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 80 4 case7Block65CoordinatesPrefix80 case7Block65CoordChunk20

theorem case7Block65CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 84 4 case7Block65CoordinatesPrefix84 case7Block65CoordChunk21

theorem case7Block65Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 65) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 65) 0 88 4 case7Block65CoordinatesPrefix88 case7Block65CoordChunk22

theorem case7Block65CacheLength :
    (case7LookupBlock case7BlockCache 65).length = 92 := by decide

theorem case7BlockChunk65 : case7RangeCheck case7BlockOk 65 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 65 case7Block65CacheLength case7Block65Coordinates)

private theorem case7Block66FastCheck : case7BlockOk 66 = true :=
  case7FastBlock_sound 66 (by decide +kernel)

theorem case7Block66CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 4 = true :=
  case7Coordinates_of_block 66 0 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 66) 4 4 = true :=
  case7Coordinates_of_block 66 4 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 66) 8 4 = true :=
  case7Coordinates_of_block 66 8 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 66) 12 4 = true :=
  case7Coordinates_of_block 66 12 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 66) 16 4 = true :=
  case7Coordinates_of_block 66 16 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 66) 20 4 = true :=
  case7Coordinates_of_block 66 20 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 66) 24 4 = true :=
  case7Coordinates_of_block 66 24 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 66) 28 4 = true :=
  case7Coordinates_of_block 66 28 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 66) 32 4 = true :=
  case7Coordinates_of_block 66 32 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 66) 36 4 = true :=
  case7Coordinates_of_block 66 36 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 66) 40 4 = true :=
  case7Coordinates_of_block 66 40 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 66) 44 4 = true :=
  case7Coordinates_of_block 66 44 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 66) 48 4 = true :=
  case7Coordinates_of_block 66 48 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 66) 52 4 = true :=
  case7Coordinates_of_block 66 52 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 66) 56 4 = true :=
  case7Coordinates_of_block 66 56 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 66) 60 4 = true :=
  case7Coordinates_of_block 66 60 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 66) 64 4 = true :=
  case7Coordinates_of_block 66 64 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 66) 68 4 = true :=
  case7Coordinates_of_block 66 68 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 66) 72 4 = true :=
  case7Coordinates_of_block 66 72 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 66) 76 4 = true :=
  case7Coordinates_of_block 66 76 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 66) 80 4 = true :=
  case7Coordinates_of_block 66 80 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 66) 84 4 = true :=
  case7Coordinates_of_block 66 84 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 66) 88 4 = true :=
  case7Coordinates_of_block 66 88 4 case7Block66FastCheck (by decide)

theorem case7Block66CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 4 4 case7Block66CoordChunk0 case7Block66CoordChunk1

theorem case7Block66CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 8 4 case7Block66CoordinatesPrefix8 case7Block66CoordChunk2

theorem case7Block66CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 12 4 case7Block66CoordinatesPrefix12 case7Block66CoordChunk3

theorem case7Block66CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 16 4 case7Block66CoordinatesPrefix16 case7Block66CoordChunk4

theorem case7Block66CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 20 4 case7Block66CoordinatesPrefix20 case7Block66CoordChunk5

theorem case7Block66CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 24 4 case7Block66CoordinatesPrefix24 case7Block66CoordChunk6

theorem case7Block66CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 28 4 case7Block66CoordinatesPrefix28 case7Block66CoordChunk7

theorem case7Block66CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 32 4 case7Block66CoordinatesPrefix32 case7Block66CoordChunk8

theorem case7Block66CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 36 4 case7Block66CoordinatesPrefix36 case7Block66CoordChunk9

theorem case7Block66CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 40 4 case7Block66CoordinatesPrefix40 case7Block66CoordChunk10

theorem case7Block66CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 44 4 case7Block66CoordinatesPrefix44 case7Block66CoordChunk11

theorem case7Block66CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 48 4 case7Block66CoordinatesPrefix48 case7Block66CoordChunk12

theorem case7Block66CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 52 4 case7Block66CoordinatesPrefix52 case7Block66CoordChunk13

theorem case7Block66CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 56 4 case7Block66CoordinatesPrefix56 case7Block66CoordChunk14

theorem case7Block66CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 60 4 case7Block66CoordinatesPrefix60 case7Block66CoordChunk15

theorem case7Block66CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 64 4 case7Block66CoordinatesPrefix64 case7Block66CoordChunk16

theorem case7Block66CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 68 4 case7Block66CoordinatesPrefix68 case7Block66CoordChunk17

theorem case7Block66CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 72 4 case7Block66CoordinatesPrefix72 case7Block66CoordChunk18

theorem case7Block66CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 76 4 case7Block66CoordinatesPrefix76 case7Block66CoordChunk19

theorem case7Block66CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 80 4 case7Block66CoordinatesPrefix80 case7Block66CoordChunk20

theorem case7Block66CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 84 4 case7Block66CoordinatesPrefix84 case7Block66CoordChunk21

theorem case7Block66Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 66) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 66) 0 88 4 case7Block66CoordinatesPrefix88 case7Block66CoordChunk22

theorem case7Block66CacheLength :
    (case7LookupBlock case7BlockCache 66).length = 92 := by decide

theorem case7BlockChunk66 : case7RangeCheck case7BlockOk 66 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 66 case7Block66CacheLength case7Block66Coordinates)

private theorem case7Block67FastCheck : case7BlockOk 67 = true :=
  case7FastBlock_sound 67 (by decide +kernel)

theorem case7Block67CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 4 = true :=
  case7Coordinates_of_block 67 0 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 67) 4 4 = true :=
  case7Coordinates_of_block 67 4 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 67) 8 4 = true :=
  case7Coordinates_of_block 67 8 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 67) 12 4 = true :=
  case7Coordinates_of_block 67 12 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 67) 16 4 = true :=
  case7Coordinates_of_block 67 16 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 67) 20 4 = true :=
  case7Coordinates_of_block 67 20 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 67) 24 4 = true :=
  case7Coordinates_of_block 67 24 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 67) 28 4 = true :=
  case7Coordinates_of_block 67 28 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 67) 32 4 = true :=
  case7Coordinates_of_block 67 32 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 67) 36 4 = true :=
  case7Coordinates_of_block 67 36 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 67) 40 4 = true :=
  case7Coordinates_of_block 67 40 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 67) 44 4 = true :=
  case7Coordinates_of_block 67 44 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 67) 48 4 = true :=
  case7Coordinates_of_block 67 48 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 67) 52 4 = true :=
  case7Coordinates_of_block 67 52 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 67) 56 4 = true :=
  case7Coordinates_of_block 67 56 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 67) 60 4 = true :=
  case7Coordinates_of_block 67 60 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 67) 64 4 = true :=
  case7Coordinates_of_block 67 64 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 67) 68 4 = true :=
  case7Coordinates_of_block 67 68 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 67) 72 4 = true :=
  case7Coordinates_of_block 67 72 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 67) 76 4 = true :=
  case7Coordinates_of_block 67 76 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 67) 80 4 = true :=
  case7Coordinates_of_block 67 80 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 67) 84 4 = true :=
  case7Coordinates_of_block 67 84 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 67) 88 4 = true :=
  case7Coordinates_of_block 67 88 4 case7Block67FastCheck (by decide)

theorem case7Block67CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 4 4 case7Block67CoordChunk0 case7Block67CoordChunk1

theorem case7Block67CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 8 4 case7Block67CoordinatesPrefix8 case7Block67CoordChunk2

theorem case7Block67CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 12 4 case7Block67CoordinatesPrefix12 case7Block67CoordChunk3

theorem case7Block67CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 16 4 case7Block67CoordinatesPrefix16 case7Block67CoordChunk4

theorem case7Block67CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 20 4 case7Block67CoordinatesPrefix20 case7Block67CoordChunk5

theorem case7Block67CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 24 4 case7Block67CoordinatesPrefix24 case7Block67CoordChunk6

theorem case7Block67CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 28 4 case7Block67CoordinatesPrefix28 case7Block67CoordChunk7

theorem case7Block67CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 32 4 case7Block67CoordinatesPrefix32 case7Block67CoordChunk8

theorem case7Block67CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 36 4 case7Block67CoordinatesPrefix36 case7Block67CoordChunk9

theorem case7Block67CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 40 4 case7Block67CoordinatesPrefix40 case7Block67CoordChunk10

theorem case7Block67CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 44 4 case7Block67CoordinatesPrefix44 case7Block67CoordChunk11

theorem case7Block67CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 48 4 case7Block67CoordinatesPrefix48 case7Block67CoordChunk12

theorem case7Block67CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 52 4 case7Block67CoordinatesPrefix52 case7Block67CoordChunk13

theorem case7Block67CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 56 4 case7Block67CoordinatesPrefix56 case7Block67CoordChunk14

theorem case7Block67CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 60 4 case7Block67CoordinatesPrefix60 case7Block67CoordChunk15

theorem case7Block67CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 64 4 case7Block67CoordinatesPrefix64 case7Block67CoordChunk16

theorem case7Block67CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 68 4 case7Block67CoordinatesPrefix68 case7Block67CoordChunk17

theorem case7Block67CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 72 4 case7Block67CoordinatesPrefix72 case7Block67CoordChunk18

theorem case7Block67CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 76 4 case7Block67CoordinatesPrefix76 case7Block67CoordChunk19

theorem case7Block67CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 80 4 case7Block67CoordinatesPrefix80 case7Block67CoordChunk20

theorem case7Block67CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 84 4 case7Block67CoordinatesPrefix84 case7Block67CoordChunk21

theorem case7Block67Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 67) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 67) 0 88 4 case7Block67CoordinatesPrefix88 case7Block67CoordChunk22

theorem case7Block67CacheLength :
    (case7LookupBlock case7BlockCache 67).length = 92 := by decide

theorem case7BlockChunk67 : case7RangeCheck case7BlockOk 67 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 67 case7Block67CacheLength case7Block67Coordinates)

private theorem case7Block68FastCheck : case7BlockOk 68 = true :=
  case7FastBlock_sound 68 (by decide +kernel)

theorem case7Block68CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 4 = true :=
  case7Coordinates_of_block 68 0 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 68) 4 4 = true :=
  case7Coordinates_of_block 68 4 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 68) 8 4 = true :=
  case7Coordinates_of_block 68 8 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 68) 12 4 = true :=
  case7Coordinates_of_block 68 12 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 68) 16 4 = true :=
  case7Coordinates_of_block 68 16 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 68) 20 4 = true :=
  case7Coordinates_of_block 68 20 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 68) 24 4 = true :=
  case7Coordinates_of_block 68 24 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 68) 28 4 = true :=
  case7Coordinates_of_block 68 28 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 68) 32 4 = true :=
  case7Coordinates_of_block 68 32 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 68) 36 4 = true :=
  case7Coordinates_of_block 68 36 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 68) 40 4 = true :=
  case7Coordinates_of_block 68 40 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 68) 44 4 = true :=
  case7Coordinates_of_block 68 44 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 68) 48 4 = true :=
  case7Coordinates_of_block 68 48 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 68) 52 4 = true :=
  case7Coordinates_of_block 68 52 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 68) 56 4 = true :=
  case7Coordinates_of_block 68 56 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 68) 60 4 = true :=
  case7Coordinates_of_block 68 60 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 68) 64 4 = true :=
  case7Coordinates_of_block 68 64 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 68) 68 4 = true :=
  case7Coordinates_of_block 68 68 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 68) 72 4 = true :=
  case7Coordinates_of_block 68 72 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 68) 76 4 = true :=
  case7Coordinates_of_block 68 76 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 68) 80 4 = true :=
  case7Coordinates_of_block 68 80 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 68) 84 4 = true :=
  case7Coordinates_of_block 68 84 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 68) 88 4 = true :=
  case7Coordinates_of_block 68 88 4 case7Block68FastCheck (by decide)

theorem case7Block68CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 4 4 case7Block68CoordChunk0 case7Block68CoordChunk1

theorem case7Block68CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 8 4 case7Block68CoordinatesPrefix8 case7Block68CoordChunk2

theorem case7Block68CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 12 4 case7Block68CoordinatesPrefix12 case7Block68CoordChunk3

theorem case7Block68CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 16 4 case7Block68CoordinatesPrefix16 case7Block68CoordChunk4

theorem case7Block68CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 20 4 case7Block68CoordinatesPrefix20 case7Block68CoordChunk5

theorem case7Block68CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 24 4 case7Block68CoordinatesPrefix24 case7Block68CoordChunk6

theorem case7Block68CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 28 4 case7Block68CoordinatesPrefix28 case7Block68CoordChunk7

theorem case7Block68CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 32 4 case7Block68CoordinatesPrefix32 case7Block68CoordChunk8

theorem case7Block68CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 36 4 case7Block68CoordinatesPrefix36 case7Block68CoordChunk9

theorem case7Block68CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 40 4 case7Block68CoordinatesPrefix40 case7Block68CoordChunk10

theorem case7Block68CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 44 4 case7Block68CoordinatesPrefix44 case7Block68CoordChunk11

theorem case7Block68CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 48 4 case7Block68CoordinatesPrefix48 case7Block68CoordChunk12

theorem case7Block68CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 52 4 case7Block68CoordinatesPrefix52 case7Block68CoordChunk13

theorem case7Block68CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 56 4 case7Block68CoordinatesPrefix56 case7Block68CoordChunk14

theorem case7Block68CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 60 4 case7Block68CoordinatesPrefix60 case7Block68CoordChunk15

theorem case7Block68CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 64 4 case7Block68CoordinatesPrefix64 case7Block68CoordChunk16

theorem case7Block68CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 68 4 case7Block68CoordinatesPrefix68 case7Block68CoordChunk17

theorem case7Block68CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 72 4 case7Block68CoordinatesPrefix72 case7Block68CoordChunk18

theorem case7Block68CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 76 4 case7Block68CoordinatesPrefix76 case7Block68CoordChunk19

theorem case7Block68CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 80 4 case7Block68CoordinatesPrefix80 case7Block68CoordChunk20

theorem case7Block68CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 84 4 case7Block68CoordinatesPrefix84 case7Block68CoordChunk21

theorem case7Block68Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 68) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 68) 0 88 4 case7Block68CoordinatesPrefix88 case7Block68CoordChunk22

theorem case7Block68CacheLength :
    (case7LookupBlock case7BlockCache 68).length = 92 := by decide

theorem case7BlockChunk68 : case7RangeCheck case7BlockOk 68 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 68 case7Block68CacheLength case7Block68Coordinates)

private theorem case7Block69FastCheck : case7BlockOk 69 = true :=
  case7FastBlock_sound 69 (by decide +kernel)

theorem case7Block69CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 4 = true :=
  case7Coordinates_of_block 69 0 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 69) 4 4 = true :=
  case7Coordinates_of_block 69 4 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 69) 8 4 = true :=
  case7Coordinates_of_block 69 8 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 69) 12 4 = true :=
  case7Coordinates_of_block 69 12 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 69) 16 4 = true :=
  case7Coordinates_of_block 69 16 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 69) 20 4 = true :=
  case7Coordinates_of_block 69 20 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 69) 24 4 = true :=
  case7Coordinates_of_block 69 24 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 69) 28 4 = true :=
  case7Coordinates_of_block 69 28 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 69) 32 4 = true :=
  case7Coordinates_of_block 69 32 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 69) 36 4 = true :=
  case7Coordinates_of_block 69 36 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 69) 40 4 = true :=
  case7Coordinates_of_block 69 40 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 69) 44 4 = true :=
  case7Coordinates_of_block 69 44 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 69) 48 4 = true :=
  case7Coordinates_of_block 69 48 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 69) 52 4 = true :=
  case7Coordinates_of_block 69 52 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 69) 56 4 = true :=
  case7Coordinates_of_block 69 56 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 69) 60 4 = true :=
  case7Coordinates_of_block 69 60 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 69) 64 4 = true :=
  case7Coordinates_of_block 69 64 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 69) 68 4 = true :=
  case7Coordinates_of_block 69 68 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 69) 72 4 = true :=
  case7Coordinates_of_block 69 72 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 69) 76 4 = true :=
  case7Coordinates_of_block 69 76 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 69) 80 4 = true :=
  case7Coordinates_of_block 69 80 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 69) 84 4 = true :=
  case7Coordinates_of_block 69 84 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 69) 88 4 = true :=
  case7Coordinates_of_block 69 88 4 case7Block69FastCheck (by decide)

theorem case7Block69CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 4 4 case7Block69CoordChunk0 case7Block69CoordChunk1

theorem case7Block69CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 8 4 case7Block69CoordinatesPrefix8 case7Block69CoordChunk2

theorem case7Block69CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 12 4 case7Block69CoordinatesPrefix12 case7Block69CoordChunk3

theorem case7Block69CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 16 4 case7Block69CoordinatesPrefix16 case7Block69CoordChunk4

theorem case7Block69CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 20 4 case7Block69CoordinatesPrefix20 case7Block69CoordChunk5

theorem case7Block69CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 24 4 case7Block69CoordinatesPrefix24 case7Block69CoordChunk6

theorem case7Block69CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 28 4 case7Block69CoordinatesPrefix28 case7Block69CoordChunk7

theorem case7Block69CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 32 4 case7Block69CoordinatesPrefix32 case7Block69CoordChunk8

theorem case7Block69CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 36 4 case7Block69CoordinatesPrefix36 case7Block69CoordChunk9

theorem case7Block69CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 40 4 case7Block69CoordinatesPrefix40 case7Block69CoordChunk10

theorem case7Block69CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 44 4 case7Block69CoordinatesPrefix44 case7Block69CoordChunk11

theorem case7Block69CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 48 4 case7Block69CoordinatesPrefix48 case7Block69CoordChunk12

theorem case7Block69CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 52 4 case7Block69CoordinatesPrefix52 case7Block69CoordChunk13

theorem case7Block69CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 56 4 case7Block69CoordinatesPrefix56 case7Block69CoordChunk14

theorem case7Block69CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 60 4 case7Block69CoordinatesPrefix60 case7Block69CoordChunk15

theorem case7Block69CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 64 4 case7Block69CoordinatesPrefix64 case7Block69CoordChunk16

theorem case7Block69CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 68 4 case7Block69CoordinatesPrefix68 case7Block69CoordChunk17

theorem case7Block69CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 72 4 case7Block69CoordinatesPrefix72 case7Block69CoordChunk18

theorem case7Block69CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 76 4 case7Block69CoordinatesPrefix76 case7Block69CoordChunk19

theorem case7Block69CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 80 4 case7Block69CoordinatesPrefix80 case7Block69CoordChunk20

theorem case7Block69CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 84 4 case7Block69CoordinatesPrefix84 case7Block69CoordChunk21

theorem case7Block69Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 69) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 69) 0 88 4 case7Block69CoordinatesPrefix88 case7Block69CoordChunk22

theorem case7Block69CacheLength :
    (case7LookupBlock case7BlockCache 69).length = 92 := by decide

theorem case7BlockChunk69 : case7RangeCheck case7BlockOk 69 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 69 case7Block69CacheLength case7Block69Coordinates)

end Conjectures.Erdos.P931.FourThree
