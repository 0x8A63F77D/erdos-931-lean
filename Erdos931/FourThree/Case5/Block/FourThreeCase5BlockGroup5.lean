module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block60FastCheck : case5BlockOk 60 = true :=
  case5FastBlock_sound 60 (by decide +kernel)

theorem case5Block60CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 4 = true :=
  case5Coordinates_of_block 60 0 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 60) 4 4 = true :=
  case5Coordinates_of_block 60 4 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 60) 8 4 = true :=
  case5Coordinates_of_block 60 8 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 60) 12 4 = true :=
  case5Coordinates_of_block 60 12 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 60) 16 4 = true :=
  case5Coordinates_of_block 60 16 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 60) 20 4 = true :=
  case5Coordinates_of_block 60 20 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 60) 24 4 = true :=
  case5Coordinates_of_block 60 24 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 60) 28 4 = true :=
  case5Coordinates_of_block 60 28 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 60) 32 4 = true :=
  case5Coordinates_of_block 60 32 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 60) 36 4 = true :=
  case5Coordinates_of_block 60 36 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 60) 40 4 = true :=
  case5Coordinates_of_block 60 40 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 60) 44 4 = true :=
  case5Coordinates_of_block 60 44 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 60) 48 4 = true :=
  case5Coordinates_of_block 60 48 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 60) 52 4 = true :=
  case5Coordinates_of_block 60 52 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 60) 56 4 = true :=
  case5Coordinates_of_block 60 56 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 60) 60 4 = true :=
  case5Coordinates_of_block 60 60 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 60) 64 4 = true :=
  case5Coordinates_of_block 60 64 4 case5Block60FastCheck (by decide)

theorem case5Block60CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 60) 68 2 = true :=
  case5Coordinates_of_block 60 68 2 case5Block60FastCheck (by decide)

theorem case5Block60CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 4 4 case5Block60CoordChunk0 case5Block60CoordChunk1

theorem case5Block60CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 8 4 case5Block60CoordinatesPrefix8 case5Block60CoordChunk2

theorem case5Block60CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 12 4 case5Block60CoordinatesPrefix12 case5Block60CoordChunk3

theorem case5Block60CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 16 4 case5Block60CoordinatesPrefix16 case5Block60CoordChunk4

theorem case5Block60CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 20 4 case5Block60CoordinatesPrefix20 case5Block60CoordChunk5

theorem case5Block60CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 24 4 case5Block60CoordinatesPrefix24 case5Block60CoordChunk6

theorem case5Block60CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 28 4 case5Block60CoordinatesPrefix28 case5Block60CoordChunk7

theorem case5Block60CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 32 4 case5Block60CoordinatesPrefix32 case5Block60CoordChunk8

theorem case5Block60CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 36 4 case5Block60CoordinatesPrefix36 case5Block60CoordChunk9

theorem case5Block60CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 40 4 case5Block60CoordinatesPrefix40 case5Block60CoordChunk10

theorem case5Block60CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 44 4 case5Block60CoordinatesPrefix44 case5Block60CoordChunk11

theorem case5Block60CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 48 4 case5Block60CoordinatesPrefix48 case5Block60CoordChunk12

theorem case5Block60CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 52 4 case5Block60CoordinatesPrefix52 case5Block60CoordChunk13

theorem case5Block60CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 56 4 case5Block60CoordinatesPrefix56 case5Block60CoordChunk14

theorem case5Block60CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 60 4 case5Block60CoordinatesPrefix60 case5Block60CoordChunk15

theorem case5Block60CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 64 4 case5Block60CoordinatesPrefix64 case5Block60CoordChunk16

theorem case5Block60Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 60) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 60) 0 68 2 case5Block60CoordinatesPrefix68 case5Block60CoordChunk17

theorem case5Block60CacheLength :
    (case5LookupBlock case5BlockCache 60).length = 70 := by decide

theorem case5BlockChunk60 : case5RangeCheck case5BlockOk 60 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 60 case5Block60CacheLength case5Block60Coordinates)

private theorem case5Block61FastCheck : case5BlockOk 61 = true :=
  case5FastBlock_sound 61 (by decide +kernel)

theorem case5Block61CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 4 = true :=
  case5Coordinates_of_block 61 0 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 61) 4 4 = true :=
  case5Coordinates_of_block 61 4 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 61) 8 4 = true :=
  case5Coordinates_of_block 61 8 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 61) 12 4 = true :=
  case5Coordinates_of_block 61 12 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 61) 16 4 = true :=
  case5Coordinates_of_block 61 16 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 61) 20 4 = true :=
  case5Coordinates_of_block 61 20 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 61) 24 4 = true :=
  case5Coordinates_of_block 61 24 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 61) 28 4 = true :=
  case5Coordinates_of_block 61 28 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 61) 32 4 = true :=
  case5Coordinates_of_block 61 32 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 61) 36 4 = true :=
  case5Coordinates_of_block 61 36 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 61) 40 4 = true :=
  case5Coordinates_of_block 61 40 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 61) 44 4 = true :=
  case5Coordinates_of_block 61 44 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 61) 48 4 = true :=
  case5Coordinates_of_block 61 48 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 61) 52 4 = true :=
  case5Coordinates_of_block 61 52 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 61) 56 4 = true :=
  case5Coordinates_of_block 61 56 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 61) 60 4 = true :=
  case5Coordinates_of_block 61 60 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 61) 64 4 = true :=
  case5Coordinates_of_block 61 64 4 case5Block61FastCheck (by decide)

theorem case5Block61CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 61) 68 2 = true :=
  case5Coordinates_of_block 61 68 2 case5Block61FastCheck (by decide)

theorem case5Block61CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 4 4 case5Block61CoordChunk0 case5Block61CoordChunk1

theorem case5Block61CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 8 4 case5Block61CoordinatesPrefix8 case5Block61CoordChunk2

theorem case5Block61CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 12 4 case5Block61CoordinatesPrefix12 case5Block61CoordChunk3

theorem case5Block61CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 16 4 case5Block61CoordinatesPrefix16 case5Block61CoordChunk4

theorem case5Block61CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 20 4 case5Block61CoordinatesPrefix20 case5Block61CoordChunk5

theorem case5Block61CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 24 4 case5Block61CoordinatesPrefix24 case5Block61CoordChunk6

theorem case5Block61CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 28 4 case5Block61CoordinatesPrefix28 case5Block61CoordChunk7

theorem case5Block61CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 32 4 case5Block61CoordinatesPrefix32 case5Block61CoordChunk8

theorem case5Block61CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 36 4 case5Block61CoordinatesPrefix36 case5Block61CoordChunk9

theorem case5Block61CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 40 4 case5Block61CoordinatesPrefix40 case5Block61CoordChunk10

theorem case5Block61CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 44 4 case5Block61CoordinatesPrefix44 case5Block61CoordChunk11

theorem case5Block61CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 48 4 case5Block61CoordinatesPrefix48 case5Block61CoordChunk12

theorem case5Block61CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 52 4 case5Block61CoordinatesPrefix52 case5Block61CoordChunk13

theorem case5Block61CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 56 4 case5Block61CoordinatesPrefix56 case5Block61CoordChunk14

theorem case5Block61CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 60 4 case5Block61CoordinatesPrefix60 case5Block61CoordChunk15

theorem case5Block61CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 64 4 case5Block61CoordinatesPrefix64 case5Block61CoordChunk16

theorem case5Block61Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 61) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 61) 0 68 2 case5Block61CoordinatesPrefix68 case5Block61CoordChunk17

theorem case5Block61CacheLength :
    (case5LookupBlock case5BlockCache 61).length = 70 := by decide

theorem case5BlockChunk61 : case5RangeCheck case5BlockOk 61 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 61 case5Block61CacheLength case5Block61Coordinates)

private theorem case5Block62FastCheck : case5BlockOk 62 = true :=
  case5FastBlock_sound 62 (by decide +kernel)

theorem case5Block62CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 4 = true :=
  case5Coordinates_of_block 62 0 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 62) 4 4 = true :=
  case5Coordinates_of_block 62 4 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 62) 8 4 = true :=
  case5Coordinates_of_block 62 8 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 62) 12 4 = true :=
  case5Coordinates_of_block 62 12 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 62) 16 4 = true :=
  case5Coordinates_of_block 62 16 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 62) 20 4 = true :=
  case5Coordinates_of_block 62 20 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 62) 24 4 = true :=
  case5Coordinates_of_block 62 24 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 62) 28 4 = true :=
  case5Coordinates_of_block 62 28 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 62) 32 4 = true :=
  case5Coordinates_of_block 62 32 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 62) 36 4 = true :=
  case5Coordinates_of_block 62 36 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 62) 40 4 = true :=
  case5Coordinates_of_block 62 40 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 62) 44 4 = true :=
  case5Coordinates_of_block 62 44 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 62) 48 4 = true :=
  case5Coordinates_of_block 62 48 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 62) 52 4 = true :=
  case5Coordinates_of_block 62 52 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 62) 56 4 = true :=
  case5Coordinates_of_block 62 56 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 62) 60 4 = true :=
  case5Coordinates_of_block 62 60 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 62) 64 4 = true :=
  case5Coordinates_of_block 62 64 4 case5Block62FastCheck (by decide)

theorem case5Block62CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 62) 68 2 = true :=
  case5Coordinates_of_block 62 68 2 case5Block62FastCheck (by decide)

theorem case5Block62CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 4 4 case5Block62CoordChunk0 case5Block62CoordChunk1

theorem case5Block62CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 8 4 case5Block62CoordinatesPrefix8 case5Block62CoordChunk2

theorem case5Block62CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 12 4 case5Block62CoordinatesPrefix12 case5Block62CoordChunk3

theorem case5Block62CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 16 4 case5Block62CoordinatesPrefix16 case5Block62CoordChunk4

theorem case5Block62CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 20 4 case5Block62CoordinatesPrefix20 case5Block62CoordChunk5

theorem case5Block62CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 24 4 case5Block62CoordinatesPrefix24 case5Block62CoordChunk6

theorem case5Block62CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 28 4 case5Block62CoordinatesPrefix28 case5Block62CoordChunk7

theorem case5Block62CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 32 4 case5Block62CoordinatesPrefix32 case5Block62CoordChunk8

theorem case5Block62CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 36 4 case5Block62CoordinatesPrefix36 case5Block62CoordChunk9

theorem case5Block62CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 40 4 case5Block62CoordinatesPrefix40 case5Block62CoordChunk10

theorem case5Block62CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 44 4 case5Block62CoordinatesPrefix44 case5Block62CoordChunk11

theorem case5Block62CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 48 4 case5Block62CoordinatesPrefix48 case5Block62CoordChunk12

theorem case5Block62CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 52 4 case5Block62CoordinatesPrefix52 case5Block62CoordChunk13

theorem case5Block62CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 56 4 case5Block62CoordinatesPrefix56 case5Block62CoordChunk14

theorem case5Block62CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 60 4 case5Block62CoordinatesPrefix60 case5Block62CoordChunk15

theorem case5Block62CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 64 4 case5Block62CoordinatesPrefix64 case5Block62CoordChunk16

theorem case5Block62Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 62) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 62) 0 68 2 case5Block62CoordinatesPrefix68 case5Block62CoordChunk17

theorem case5Block62CacheLength :
    (case5LookupBlock case5BlockCache 62).length = 70 := by decide

theorem case5BlockChunk62 : case5RangeCheck case5BlockOk 62 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 62 case5Block62CacheLength case5Block62Coordinates)

private theorem case5Block63FastCheck : case5BlockOk 63 = true :=
  case5FastBlock_sound 63 (by decide +kernel)

theorem case5Block63CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 4 = true :=
  case5Coordinates_of_block 63 0 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 63) 4 4 = true :=
  case5Coordinates_of_block 63 4 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 63) 8 4 = true :=
  case5Coordinates_of_block 63 8 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 63) 12 4 = true :=
  case5Coordinates_of_block 63 12 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 63) 16 4 = true :=
  case5Coordinates_of_block 63 16 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 63) 20 4 = true :=
  case5Coordinates_of_block 63 20 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 63) 24 4 = true :=
  case5Coordinates_of_block 63 24 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 63) 28 4 = true :=
  case5Coordinates_of_block 63 28 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 63) 32 4 = true :=
  case5Coordinates_of_block 63 32 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 63) 36 4 = true :=
  case5Coordinates_of_block 63 36 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 63) 40 4 = true :=
  case5Coordinates_of_block 63 40 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 63) 44 4 = true :=
  case5Coordinates_of_block 63 44 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 63) 48 4 = true :=
  case5Coordinates_of_block 63 48 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 63) 52 4 = true :=
  case5Coordinates_of_block 63 52 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 63) 56 4 = true :=
  case5Coordinates_of_block 63 56 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 63) 60 4 = true :=
  case5Coordinates_of_block 63 60 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 63) 64 4 = true :=
  case5Coordinates_of_block 63 64 4 case5Block63FastCheck (by decide)

theorem case5Block63CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 63) 68 2 = true :=
  case5Coordinates_of_block 63 68 2 case5Block63FastCheck (by decide)

theorem case5Block63CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 4 4 case5Block63CoordChunk0 case5Block63CoordChunk1

theorem case5Block63CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 8 4 case5Block63CoordinatesPrefix8 case5Block63CoordChunk2

theorem case5Block63CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 12 4 case5Block63CoordinatesPrefix12 case5Block63CoordChunk3

theorem case5Block63CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 16 4 case5Block63CoordinatesPrefix16 case5Block63CoordChunk4

theorem case5Block63CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 20 4 case5Block63CoordinatesPrefix20 case5Block63CoordChunk5

theorem case5Block63CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 24 4 case5Block63CoordinatesPrefix24 case5Block63CoordChunk6

theorem case5Block63CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 28 4 case5Block63CoordinatesPrefix28 case5Block63CoordChunk7

theorem case5Block63CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 32 4 case5Block63CoordinatesPrefix32 case5Block63CoordChunk8

theorem case5Block63CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 36 4 case5Block63CoordinatesPrefix36 case5Block63CoordChunk9

theorem case5Block63CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 40 4 case5Block63CoordinatesPrefix40 case5Block63CoordChunk10

theorem case5Block63CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 44 4 case5Block63CoordinatesPrefix44 case5Block63CoordChunk11

theorem case5Block63CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 48 4 case5Block63CoordinatesPrefix48 case5Block63CoordChunk12

theorem case5Block63CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 52 4 case5Block63CoordinatesPrefix52 case5Block63CoordChunk13

theorem case5Block63CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 56 4 case5Block63CoordinatesPrefix56 case5Block63CoordChunk14

theorem case5Block63CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 60 4 case5Block63CoordinatesPrefix60 case5Block63CoordChunk15

theorem case5Block63CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 64 4 case5Block63CoordinatesPrefix64 case5Block63CoordChunk16

theorem case5Block63Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 63) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 63) 0 68 2 case5Block63CoordinatesPrefix68 case5Block63CoordChunk17

theorem case5Block63CacheLength :
    (case5LookupBlock case5BlockCache 63).length = 70 := by decide

theorem case5BlockChunk63 : case5RangeCheck case5BlockOk 63 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 63 case5Block63CacheLength case5Block63Coordinates)

private theorem case5Block64FastCheck : case5BlockOk 64 = true :=
  case5FastBlock_sound 64 (by decide +kernel)

theorem case5Block64CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 4 = true :=
  case5Coordinates_of_block 64 0 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 64) 4 4 = true :=
  case5Coordinates_of_block 64 4 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 64) 8 4 = true :=
  case5Coordinates_of_block 64 8 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 64) 12 4 = true :=
  case5Coordinates_of_block 64 12 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 64) 16 4 = true :=
  case5Coordinates_of_block 64 16 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 64) 20 4 = true :=
  case5Coordinates_of_block 64 20 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 64) 24 4 = true :=
  case5Coordinates_of_block 64 24 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 64) 28 4 = true :=
  case5Coordinates_of_block 64 28 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 64) 32 4 = true :=
  case5Coordinates_of_block 64 32 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 64) 36 4 = true :=
  case5Coordinates_of_block 64 36 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 64) 40 4 = true :=
  case5Coordinates_of_block 64 40 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 64) 44 4 = true :=
  case5Coordinates_of_block 64 44 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 64) 48 4 = true :=
  case5Coordinates_of_block 64 48 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 64) 52 4 = true :=
  case5Coordinates_of_block 64 52 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 64) 56 4 = true :=
  case5Coordinates_of_block 64 56 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 64) 60 4 = true :=
  case5Coordinates_of_block 64 60 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 64) 64 4 = true :=
  case5Coordinates_of_block 64 64 4 case5Block64FastCheck (by decide)

theorem case5Block64CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 64) 68 2 = true :=
  case5Coordinates_of_block 64 68 2 case5Block64FastCheck (by decide)

theorem case5Block64CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 4 4 case5Block64CoordChunk0 case5Block64CoordChunk1

theorem case5Block64CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 8 4 case5Block64CoordinatesPrefix8 case5Block64CoordChunk2

theorem case5Block64CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 12 4 case5Block64CoordinatesPrefix12 case5Block64CoordChunk3

theorem case5Block64CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 16 4 case5Block64CoordinatesPrefix16 case5Block64CoordChunk4

theorem case5Block64CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 20 4 case5Block64CoordinatesPrefix20 case5Block64CoordChunk5

theorem case5Block64CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 24 4 case5Block64CoordinatesPrefix24 case5Block64CoordChunk6

theorem case5Block64CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 28 4 case5Block64CoordinatesPrefix28 case5Block64CoordChunk7

theorem case5Block64CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 32 4 case5Block64CoordinatesPrefix32 case5Block64CoordChunk8

theorem case5Block64CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 36 4 case5Block64CoordinatesPrefix36 case5Block64CoordChunk9

theorem case5Block64CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 40 4 case5Block64CoordinatesPrefix40 case5Block64CoordChunk10

theorem case5Block64CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 44 4 case5Block64CoordinatesPrefix44 case5Block64CoordChunk11

theorem case5Block64CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 48 4 case5Block64CoordinatesPrefix48 case5Block64CoordChunk12

theorem case5Block64CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 52 4 case5Block64CoordinatesPrefix52 case5Block64CoordChunk13

theorem case5Block64CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 56 4 case5Block64CoordinatesPrefix56 case5Block64CoordChunk14

theorem case5Block64CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 60 4 case5Block64CoordinatesPrefix60 case5Block64CoordChunk15

theorem case5Block64CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 64 4 case5Block64CoordinatesPrefix64 case5Block64CoordChunk16

theorem case5Block64Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 64) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 64) 0 68 2 case5Block64CoordinatesPrefix68 case5Block64CoordChunk17

theorem case5Block64CacheLength :
    (case5LookupBlock case5BlockCache 64).length = 70 := by decide

theorem case5BlockChunk64 : case5RangeCheck case5BlockOk 64 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 64 case5Block64CacheLength case5Block64Coordinates)

private theorem case5Block65FastCheck : case5BlockOk 65 = true :=
  case5FastBlock_sound 65 (by decide +kernel)

theorem case5Block65CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 4 = true :=
  case5Coordinates_of_block 65 0 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 65) 4 4 = true :=
  case5Coordinates_of_block 65 4 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 65) 8 4 = true :=
  case5Coordinates_of_block 65 8 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 65) 12 4 = true :=
  case5Coordinates_of_block 65 12 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 65) 16 4 = true :=
  case5Coordinates_of_block 65 16 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 65) 20 4 = true :=
  case5Coordinates_of_block 65 20 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 65) 24 4 = true :=
  case5Coordinates_of_block 65 24 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 65) 28 4 = true :=
  case5Coordinates_of_block 65 28 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 65) 32 4 = true :=
  case5Coordinates_of_block 65 32 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 65) 36 4 = true :=
  case5Coordinates_of_block 65 36 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 65) 40 4 = true :=
  case5Coordinates_of_block 65 40 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 65) 44 4 = true :=
  case5Coordinates_of_block 65 44 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 65) 48 4 = true :=
  case5Coordinates_of_block 65 48 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 65) 52 4 = true :=
  case5Coordinates_of_block 65 52 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 65) 56 4 = true :=
  case5Coordinates_of_block 65 56 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 65) 60 4 = true :=
  case5Coordinates_of_block 65 60 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 65) 64 4 = true :=
  case5Coordinates_of_block 65 64 4 case5Block65FastCheck (by decide)

theorem case5Block65CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 65) 68 2 = true :=
  case5Coordinates_of_block 65 68 2 case5Block65FastCheck (by decide)

theorem case5Block65CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 4 4 case5Block65CoordChunk0 case5Block65CoordChunk1

theorem case5Block65CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 8 4 case5Block65CoordinatesPrefix8 case5Block65CoordChunk2

theorem case5Block65CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 12 4 case5Block65CoordinatesPrefix12 case5Block65CoordChunk3

theorem case5Block65CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 16 4 case5Block65CoordinatesPrefix16 case5Block65CoordChunk4

theorem case5Block65CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 20 4 case5Block65CoordinatesPrefix20 case5Block65CoordChunk5

theorem case5Block65CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 24 4 case5Block65CoordinatesPrefix24 case5Block65CoordChunk6

theorem case5Block65CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 28 4 case5Block65CoordinatesPrefix28 case5Block65CoordChunk7

theorem case5Block65CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 32 4 case5Block65CoordinatesPrefix32 case5Block65CoordChunk8

theorem case5Block65CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 36 4 case5Block65CoordinatesPrefix36 case5Block65CoordChunk9

theorem case5Block65CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 40 4 case5Block65CoordinatesPrefix40 case5Block65CoordChunk10

theorem case5Block65CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 44 4 case5Block65CoordinatesPrefix44 case5Block65CoordChunk11

theorem case5Block65CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 48 4 case5Block65CoordinatesPrefix48 case5Block65CoordChunk12

theorem case5Block65CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 52 4 case5Block65CoordinatesPrefix52 case5Block65CoordChunk13

theorem case5Block65CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 56 4 case5Block65CoordinatesPrefix56 case5Block65CoordChunk14

theorem case5Block65CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 60 4 case5Block65CoordinatesPrefix60 case5Block65CoordChunk15

theorem case5Block65CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 64 4 case5Block65CoordinatesPrefix64 case5Block65CoordChunk16

theorem case5Block65Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 65) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 65) 0 68 2 case5Block65CoordinatesPrefix68 case5Block65CoordChunk17

theorem case5Block65CacheLength :
    (case5LookupBlock case5BlockCache 65).length = 70 := by decide

theorem case5BlockChunk65 : case5RangeCheck case5BlockOk 65 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 65 case5Block65CacheLength case5Block65Coordinates)

private theorem case5Block66FastCheck : case5BlockOk 66 = true :=
  case5FastBlock_sound 66 (by decide +kernel)

theorem case5Block66CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 4 = true :=
  case5Coordinates_of_block 66 0 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 66) 4 4 = true :=
  case5Coordinates_of_block 66 4 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 66) 8 4 = true :=
  case5Coordinates_of_block 66 8 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 66) 12 4 = true :=
  case5Coordinates_of_block 66 12 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 66) 16 4 = true :=
  case5Coordinates_of_block 66 16 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 66) 20 4 = true :=
  case5Coordinates_of_block 66 20 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 66) 24 4 = true :=
  case5Coordinates_of_block 66 24 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 66) 28 4 = true :=
  case5Coordinates_of_block 66 28 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 66) 32 4 = true :=
  case5Coordinates_of_block 66 32 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 66) 36 4 = true :=
  case5Coordinates_of_block 66 36 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 66) 40 4 = true :=
  case5Coordinates_of_block 66 40 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 66) 44 4 = true :=
  case5Coordinates_of_block 66 44 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 66) 48 4 = true :=
  case5Coordinates_of_block 66 48 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 66) 52 4 = true :=
  case5Coordinates_of_block 66 52 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 66) 56 4 = true :=
  case5Coordinates_of_block 66 56 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 66) 60 4 = true :=
  case5Coordinates_of_block 66 60 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 66) 64 4 = true :=
  case5Coordinates_of_block 66 64 4 case5Block66FastCheck (by decide)

theorem case5Block66CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 66) 68 2 = true :=
  case5Coordinates_of_block 66 68 2 case5Block66FastCheck (by decide)

theorem case5Block66CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 4 4 case5Block66CoordChunk0 case5Block66CoordChunk1

theorem case5Block66CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 8 4 case5Block66CoordinatesPrefix8 case5Block66CoordChunk2

theorem case5Block66CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 12 4 case5Block66CoordinatesPrefix12 case5Block66CoordChunk3

theorem case5Block66CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 16 4 case5Block66CoordinatesPrefix16 case5Block66CoordChunk4

theorem case5Block66CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 20 4 case5Block66CoordinatesPrefix20 case5Block66CoordChunk5

theorem case5Block66CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 24 4 case5Block66CoordinatesPrefix24 case5Block66CoordChunk6

theorem case5Block66CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 28 4 case5Block66CoordinatesPrefix28 case5Block66CoordChunk7

theorem case5Block66CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 32 4 case5Block66CoordinatesPrefix32 case5Block66CoordChunk8

theorem case5Block66CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 36 4 case5Block66CoordinatesPrefix36 case5Block66CoordChunk9

theorem case5Block66CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 40 4 case5Block66CoordinatesPrefix40 case5Block66CoordChunk10

theorem case5Block66CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 44 4 case5Block66CoordinatesPrefix44 case5Block66CoordChunk11

theorem case5Block66CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 48 4 case5Block66CoordinatesPrefix48 case5Block66CoordChunk12

theorem case5Block66CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 52 4 case5Block66CoordinatesPrefix52 case5Block66CoordChunk13

theorem case5Block66CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 56 4 case5Block66CoordinatesPrefix56 case5Block66CoordChunk14

theorem case5Block66CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 60 4 case5Block66CoordinatesPrefix60 case5Block66CoordChunk15

theorem case5Block66CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 64 4 case5Block66CoordinatesPrefix64 case5Block66CoordChunk16

theorem case5Block66Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 66) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 66) 0 68 2 case5Block66CoordinatesPrefix68 case5Block66CoordChunk17

theorem case5Block66CacheLength :
    (case5LookupBlock case5BlockCache 66).length = 70 := by decide

theorem case5BlockChunk66 : case5RangeCheck case5BlockOk 66 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 66 case5Block66CacheLength case5Block66Coordinates)

private theorem case5Block67FastCheck : case5BlockOk 67 = true :=
  case5FastBlock_sound 67 (by decide +kernel)

theorem case5Block67CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 4 = true :=
  case5Coordinates_of_block 67 0 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 67) 4 4 = true :=
  case5Coordinates_of_block 67 4 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 67) 8 4 = true :=
  case5Coordinates_of_block 67 8 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 67) 12 4 = true :=
  case5Coordinates_of_block 67 12 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 67) 16 4 = true :=
  case5Coordinates_of_block 67 16 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 67) 20 4 = true :=
  case5Coordinates_of_block 67 20 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 67) 24 4 = true :=
  case5Coordinates_of_block 67 24 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 67) 28 4 = true :=
  case5Coordinates_of_block 67 28 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 67) 32 4 = true :=
  case5Coordinates_of_block 67 32 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 67) 36 4 = true :=
  case5Coordinates_of_block 67 36 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 67) 40 4 = true :=
  case5Coordinates_of_block 67 40 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 67) 44 4 = true :=
  case5Coordinates_of_block 67 44 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 67) 48 4 = true :=
  case5Coordinates_of_block 67 48 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 67) 52 4 = true :=
  case5Coordinates_of_block 67 52 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 67) 56 4 = true :=
  case5Coordinates_of_block 67 56 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 67) 60 4 = true :=
  case5Coordinates_of_block 67 60 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 67) 64 4 = true :=
  case5Coordinates_of_block 67 64 4 case5Block67FastCheck (by decide)

theorem case5Block67CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 67) 68 2 = true :=
  case5Coordinates_of_block 67 68 2 case5Block67FastCheck (by decide)

theorem case5Block67CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 4 4 case5Block67CoordChunk0 case5Block67CoordChunk1

theorem case5Block67CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 8 4 case5Block67CoordinatesPrefix8 case5Block67CoordChunk2

theorem case5Block67CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 12 4 case5Block67CoordinatesPrefix12 case5Block67CoordChunk3

theorem case5Block67CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 16 4 case5Block67CoordinatesPrefix16 case5Block67CoordChunk4

theorem case5Block67CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 20 4 case5Block67CoordinatesPrefix20 case5Block67CoordChunk5

theorem case5Block67CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 24 4 case5Block67CoordinatesPrefix24 case5Block67CoordChunk6

theorem case5Block67CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 28 4 case5Block67CoordinatesPrefix28 case5Block67CoordChunk7

theorem case5Block67CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 32 4 case5Block67CoordinatesPrefix32 case5Block67CoordChunk8

theorem case5Block67CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 36 4 case5Block67CoordinatesPrefix36 case5Block67CoordChunk9

theorem case5Block67CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 40 4 case5Block67CoordinatesPrefix40 case5Block67CoordChunk10

theorem case5Block67CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 44 4 case5Block67CoordinatesPrefix44 case5Block67CoordChunk11

theorem case5Block67CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 48 4 case5Block67CoordinatesPrefix48 case5Block67CoordChunk12

theorem case5Block67CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 52 4 case5Block67CoordinatesPrefix52 case5Block67CoordChunk13

theorem case5Block67CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 56 4 case5Block67CoordinatesPrefix56 case5Block67CoordChunk14

theorem case5Block67CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 60 4 case5Block67CoordinatesPrefix60 case5Block67CoordChunk15

theorem case5Block67CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 64 4 case5Block67CoordinatesPrefix64 case5Block67CoordChunk16

theorem case5Block67Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 67) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 67) 0 68 2 case5Block67CoordinatesPrefix68 case5Block67CoordChunk17

theorem case5Block67CacheLength :
    (case5LookupBlock case5BlockCache 67).length = 70 := by decide

theorem case5BlockChunk67 : case5RangeCheck case5BlockOk 67 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 67 case5Block67CacheLength case5Block67Coordinates)

private theorem case5Block68FastCheck : case5BlockOk 68 = true :=
  case5FastBlock_sound 68 (by decide +kernel)

theorem case5Block68CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 4 = true :=
  case5Coordinates_of_block 68 0 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 68) 4 4 = true :=
  case5Coordinates_of_block 68 4 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 68) 8 4 = true :=
  case5Coordinates_of_block 68 8 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 68) 12 4 = true :=
  case5Coordinates_of_block 68 12 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 68) 16 4 = true :=
  case5Coordinates_of_block 68 16 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 68) 20 4 = true :=
  case5Coordinates_of_block 68 20 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 68) 24 4 = true :=
  case5Coordinates_of_block 68 24 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 68) 28 4 = true :=
  case5Coordinates_of_block 68 28 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 68) 32 4 = true :=
  case5Coordinates_of_block 68 32 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 68) 36 4 = true :=
  case5Coordinates_of_block 68 36 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 68) 40 4 = true :=
  case5Coordinates_of_block 68 40 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 68) 44 4 = true :=
  case5Coordinates_of_block 68 44 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 68) 48 4 = true :=
  case5Coordinates_of_block 68 48 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 68) 52 4 = true :=
  case5Coordinates_of_block 68 52 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 68) 56 4 = true :=
  case5Coordinates_of_block 68 56 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 68) 60 4 = true :=
  case5Coordinates_of_block 68 60 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 68) 64 4 = true :=
  case5Coordinates_of_block 68 64 4 case5Block68FastCheck (by decide)

theorem case5Block68CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 68) 68 2 = true :=
  case5Coordinates_of_block 68 68 2 case5Block68FastCheck (by decide)

theorem case5Block68CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 4 4 case5Block68CoordChunk0 case5Block68CoordChunk1

theorem case5Block68CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 8 4 case5Block68CoordinatesPrefix8 case5Block68CoordChunk2

theorem case5Block68CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 12 4 case5Block68CoordinatesPrefix12 case5Block68CoordChunk3

theorem case5Block68CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 16 4 case5Block68CoordinatesPrefix16 case5Block68CoordChunk4

theorem case5Block68CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 20 4 case5Block68CoordinatesPrefix20 case5Block68CoordChunk5

theorem case5Block68CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 24 4 case5Block68CoordinatesPrefix24 case5Block68CoordChunk6

theorem case5Block68CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 28 4 case5Block68CoordinatesPrefix28 case5Block68CoordChunk7

theorem case5Block68CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 32 4 case5Block68CoordinatesPrefix32 case5Block68CoordChunk8

theorem case5Block68CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 36 4 case5Block68CoordinatesPrefix36 case5Block68CoordChunk9

theorem case5Block68CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 40 4 case5Block68CoordinatesPrefix40 case5Block68CoordChunk10

theorem case5Block68CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 44 4 case5Block68CoordinatesPrefix44 case5Block68CoordChunk11

theorem case5Block68CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 48 4 case5Block68CoordinatesPrefix48 case5Block68CoordChunk12

theorem case5Block68CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 52 4 case5Block68CoordinatesPrefix52 case5Block68CoordChunk13

theorem case5Block68CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 56 4 case5Block68CoordinatesPrefix56 case5Block68CoordChunk14

theorem case5Block68CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 60 4 case5Block68CoordinatesPrefix60 case5Block68CoordChunk15

theorem case5Block68CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 64 4 case5Block68CoordinatesPrefix64 case5Block68CoordChunk16

theorem case5Block68Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 68) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 68) 0 68 2 case5Block68CoordinatesPrefix68 case5Block68CoordChunk17

theorem case5Block68CacheLength :
    (case5LookupBlock case5BlockCache 68).length = 70 := by decide

theorem case5BlockChunk68 : case5RangeCheck case5BlockOk 68 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 68 case5Block68CacheLength case5Block68Coordinates)

private theorem case5Block69FastCheck : case5BlockOk 69 = true :=
  case5FastBlock_sound 69 (by decide +kernel)

theorem case5Block69CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 4 = true :=
  case5Coordinates_of_block 69 0 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 69) 4 4 = true :=
  case5Coordinates_of_block 69 4 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 69) 8 4 = true :=
  case5Coordinates_of_block 69 8 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 69) 12 4 = true :=
  case5Coordinates_of_block 69 12 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 69) 16 4 = true :=
  case5Coordinates_of_block 69 16 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 69) 20 4 = true :=
  case5Coordinates_of_block 69 20 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 69) 24 4 = true :=
  case5Coordinates_of_block 69 24 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 69) 28 4 = true :=
  case5Coordinates_of_block 69 28 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 69) 32 4 = true :=
  case5Coordinates_of_block 69 32 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 69) 36 4 = true :=
  case5Coordinates_of_block 69 36 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 69) 40 4 = true :=
  case5Coordinates_of_block 69 40 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 69) 44 4 = true :=
  case5Coordinates_of_block 69 44 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 69) 48 4 = true :=
  case5Coordinates_of_block 69 48 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 69) 52 4 = true :=
  case5Coordinates_of_block 69 52 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 69) 56 4 = true :=
  case5Coordinates_of_block 69 56 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 69) 60 4 = true :=
  case5Coordinates_of_block 69 60 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 69) 64 4 = true :=
  case5Coordinates_of_block 69 64 4 case5Block69FastCheck (by decide)

theorem case5Block69CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 69) 68 2 = true :=
  case5Coordinates_of_block 69 68 2 case5Block69FastCheck (by decide)

theorem case5Block69CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 4 4 case5Block69CoordChunk0 case5Block69CoordChunk1

theorem case5Block69CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 8 4 case5Block69CoordinatesPrefix8 case5Block69CoordChunk2

theorem case5Block69CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 12 4 case5Block69CoordinatesPrefix12 case5Block69CoordChunk3

theorem case5Block69CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 16 4 case5Block69CoordinatesPrefix16 case5Block69CoordChunk4

theorem case5Block69CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 20 4 case5Block69CoordinatesPrefix20 case5Block69CoordChunk5

theorem case5Block69CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 24 4 case5Block69CoordinatesPrefix24 case5Block69CoordChunk6

theorem case5Block69CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 28 4 case5Block69CoordinatesPrefix28 case5Block69CoordChunk7

theorem case5Block69CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 32 4 case5Block69CoordinatesPrefix32 case5Block69CoordChunk8

theorem case5Block69CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 36 4 case5Block69CoordinatesPrefix36 case5Block69CoordChunk9

theorem case5Block69CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 40 4 case5Block69CoordinatesPrefix40 case5Block69CoordChunk10

theorem case5Block69CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 44 4 case5Block69CoordinatesPrefix44 case5Block69CoordChunk11

theorem case5Block69CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 48 4 case5Block69CoordinatesPrefix48 case5Block69CoordChunk12

theorem case5Block69CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 52 4 case5Block69CoordinatesPrefix52 case5Block69CoordChunk13

theorem case5Block69CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 56 4 case5Block69CoordinatesPrefix56 case5Block69CoordChunk14

theorem case5Block69CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 60 4 case5Block69CoordinatesPrefix60 case5Block69CoordChunk15

theorem case5Block69CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 64 4 case5Block69CoordinatesPrefix64 case5Block69CoordChunk16

theorem case5Block69Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 69) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 69) 0 68 2 case5Block69CoordinatesPrefix68 case5Block69CoordChunk17

theorem case5Block69CacheLength :
    (case5LookupBlock case5BlockCache 69).length = 70 := by decide

theorem case5BlockChunk69 : case5RangeCheck case5BlockOk 69 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 69 case5Block69CacheLength case5Block69Coordinates)

private theorem case5Block70FastCheck : case5BlockOk 70 = true :=
  case5FastBlock_sound 70 (by decide +kernel)

theorem case5Block70CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 4 = true :=
  case5Coordinates_of_block 70 0 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 70) 4 4 = true :=
  case5Coordinates_of_block 70 4 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 70) 8 4 = true :=
  case5Coordinates_of_block 70 8 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 70) 12 4 = true :=
  case5Coordinates_of_block 70 12 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 70) 16 4 = true :=
  case5Coordinates_of_block 70 16 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 70) 20 4 = true :=
  case5Coordinates_of_block 70 20 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 70) 24 4 = true :=
  case5Coordinates_of_block 70 24 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 70) 28 4 = true :=
  case5Coordinates_of_block 70 28 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 70) 32 4 = true :=
  case5Coordinates_of_block 70 32 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 70) 36 4 = true :=
  case5Coordinates_of_block 70 36 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 70) 40 4 = true :=
  case5Coordinates_of_block 70 40 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 70) 44 4 = true :=
  case5Coordinates_of_block 70 44 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 70) 48 4 = true :=
  case5Coordinates_of_block 70 48 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 70) 52 4 = true :=
  case5Coordinates_of_block 70 52 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 70) 56 4 = true :=
  case5Coordinates_of_block 70 56 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 70) 60 4 = true :=
  case5Coordinates_of_block 70 60 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 70) 64 4 = true :=
  case5Coordinates_of_block 70 64 4 case5Block70FastCheck (by decide)

theorem case5Block70CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 70) 68 2 = true :=
  case5Coordinates_of_block 70 68 2 case5Block70FastCheck (by decide)

theorem case5Block70CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 4 4 case5Block70CoordChunk0 case5Block70CoordChunk1

theorem case5Block70CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 8 4 case5Block70CoordinatesPrefix8 case5Block70CoordChunk2

theorem case5Block70CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 12 4 case5Block70CoordinatesPrefix12 case5Block70CoordChunk3

theorem case5Block70CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 16 4 case5Block70CoordinatesPrefix16 case5Block70CoordChunk4

theorem case5Block70CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 20 4 case5Block70CoordinatesPrefix20 case5Block70CoordChunk5

theorem case5Block70CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 24 4 case5Block70CoordinatesPrefix24 case5Block70CoordChunk6

theorem case5Block70CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 28 4 case5Block70CoordinatesPrefix28 case5Block70CoordChunk7

theorem case5Block70CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 32 4 case5Block70CoordinatesPrefix32 case5Block70CoordChunk8

theorem case5Block70CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 36 4 case5Block70CoordinatesPrefix36 case5Block70CoordChunk9

theorem case5Block70CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 40 4 case5Block70CoordinatesPrefix40 case5Block70CoordChunk10

theorem case5Block70CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 44 4 case5Block70CoordinatesPrefix44 case5Block70CoordChunk11

theorem case5Block70CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 48 4 case5Block70CoordinatesPrefix48 case5Block70CoordChunk12

theorem case5Block70CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 52 4 case5Block70CoordinatesPrefix52 case5Block70CoordChunk13

theorem case5Block70CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 56 4 case5Block70CoordinatesPrefix56 case5Block70CoordChunk14

theorem case5Block70CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 60 4 case5Block70CoordinatesPrefix60 case5Block70CoordChunk15

theorem case5Block70CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 64 4 case5Block70CoordinatesPrefix64 case5Block70CoordChunk16

theorem case5Block70Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 70) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 70) 0 68 2 case5Block70CoordinatesPrefix68 case5Block70CoordChunk17

theorem case5Block70CacheLength :
    (case5LookupBlock case5BlockCache 70).length = 70 := by decide

theorem case5BlockChunk70 : case5RangeCheck case5BlockOk 70 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 70 case5Block70CacheLength case5Block70Coordinates)

private theorem case5Block71FastCheck : case5BlockOk 71 = true :=
  case5FastBlock_sound 71 (by decide +kernel)

theorem case5Block71CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 4 = true :=
  case5Coordinates_of_block 71 0 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 71) 4 4 = true :=
  case5Coordinates_of_block 71 4 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 71) 8 4 = true :=
  case5Coordinates_of_block 71 8 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 71) 12 4 = true :=
  case5Coordinates_of_block 71 12 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 71) 16 4 = true :=
  case5Coordinates_of_block 71 16 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 71) 20 4 = true :=
  case5Coordinates_of_block 71 20 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 71) 24 4 = true :=
  case5Coordinates_of_block 71 24 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 71) 28 4 = true :=
  case5Coordinates_of_block 71 28 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 71) 32 4 = true :=
  case5Coordinates_of_block 71 32 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 71) 36 4 = true :=
  case5Coordinates_of_block 71 36 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 71) 40 4 = true :=
  case5Coordinates_of_block 71 40 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 71) 44 4 = true :=
  case5Coordinates_of_block 71 44 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 71) 48 4 = true :=
  case5Coordinates_of_block 71 48 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 71) 52 4 = true :=
  case5Coordinates_of_block 71 52 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 71) 56 4 = true :=
  case5Coordinates_of_block 71 56 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 71) 60 4 = true :=
  case5Coordinates_of_block 71 60 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 71) 64 4 = true :=
  case5Coordinates_of_block 71 64 4 case5Block71FastCheck (by decide)

theorem case5Block71CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 71) 68 2 = true :=
  case5Coordinates_of_block 71 68 2 case5Block71FastCheck (by decide)

theorem case5Block71CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 4 4 case5Block71CoordChunk0 case5Block71CoordChunk1

theorem case5Block71CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 8 4 case5Block71CoordinatesPrefix8 case5Block71CoordChunk2

theorem case5Block71CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 12 4 case5Block71CoordinatesPrefix12 case5Block71CoordChunk3

theorem case5Block71CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 16 4 case5Block71CoordinatesPrefix16 case5Block71CoordChunk4

theorem case5Block71CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 20 4 case5Block71CoordinatesPrefix20 case5Block71CoordChunk5

theorem case5Block71CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 24 4 case5Block71CoordinatesPrefix24 case5Block71CoordChunk6

theorem case5Block71CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 28 4 case5Block71CoordinatesPrefix28 case5Block71CoordChunk7

theorem case5Block71CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 32 4 case5Block71CoordinatesPrefix32 case5Block71CoordChunk8

theorem case5Block71CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 36 4 case5Block71CoordinatesPrefix36 case5Block71CoordChunk9

theorem case5Block71CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 40 4 case5Block71CoordinatesPrefix40 case5Block71CoordChunk10

theorem case5Block71CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 44 4 case5Block71CoordinatesPrefix44 case5Block71CoordChunk11

theorem case5Block71CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 48 4 case5Block71CoordinatesPrefix48 case5Block71CoordChunk12

theorem case5Block71CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 52 4 case5Block71CoordinatesPrefix52 case5Block71CoordChunk13

theorem case5Block71CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 56 4 case5Block71CoordinatesPrefix56 case5Block71CoordChunk14

theorem case5Block71CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 60 4 case5Block71CoordinatesPrefix60 case5Block71CoordChunk15

theorem case5Block71CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 64 4 case5Block71CoordinatesPrefix64 case5Block71CoordChunk16

theorem case5Block71Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 71) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 71) 0 68 2 case5Block71CoordinatesPrefix68 case5Block71CoordChunk17

theorem case5Block71CacheLength :
    (case5LookupBlock case5BlockCache 71).length = 70 := by decide

theorem case5BlockChunk71 : case5RangeCheck case5BlockOk 71 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 71 case5Block71CacheLength case5Block71Coordinates)

end Conjectures.Erdos.P931.FourThree
