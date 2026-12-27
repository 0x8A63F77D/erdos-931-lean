module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block0FastCheck : case5BlockOk 0 = true :=
  case5FastBlock_sound 0 (by decide +kernel)

theorem case5Block0CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 4 = true :=
  case5Coordinates_of_block 0 0 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 0) 4 4 = true :=
  case5Coordinates_of_block 0 4 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 0) 8 4 = true :=
  case5Coordinates_of_block 0 8 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 0) 12 4 = true :=
  case5Coordinates_of_block 0 12 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 0) 16 4 = true :=
  case5Coordinates_of_block 0 16 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 0) 20 4 = true :=
  case5Coordinates_of_block 0 20 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 0) 24 4 = true :=
  case5Coordinates_of_block 0 24 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 0) 28 4 = true :=
  case5Coordinates_of_block 0 28 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 0) 32 4 = true :=
  case5Coordinates_of_block 0 32 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 0) 36 4 = true :=
  case5Coordinates_of_block 0 36 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 0) 40 4 = true :=
  case5Coordinates_of_block 0 40 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 0) 44 4 = true :=
  case5Coordinates_of_block 0 44 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 0) 48 4 = true :=
  case5Coordinates_of_block 0 48 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 0) 52 4 = true :=
  case5Coordinates_of_block 0 52 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 0) 56 4 = true :=
  case5Coordinates_of_block 0 56 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 0) 60 4 = true :=
  case5Coordinates_of_block 0 60 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 0) 64 4 = true :=
  case5Coordinates_of_block 0 64 4 case5Block0FastCheck (by decide)

theorem case5Block0CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 0) 68 2 = true :=
  case5Coordinates_of_block 0 68 2 case5Block0FastCheck (by decide)

theorem case5Block0CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 4 4 case5Block0CoordChunk0 case5Block0CoordChunk1

theorem case5Block0CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 8 4 case5Block0CoordinatesPrefix8 case5Block0CoordChunk2

theorem case5Block0CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 12 4 case5Block0CoordinatesPrefix12 case5Block0CoordChunk3

theorem case5Block0CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 16 4 case5Block0CoordinatesPrefix16 case5Block0CoordChunk4

theorem case5Block0CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 20 4 case5Block0CoordinatesPrefix20 case5Block0CoordChunk5

theorem case5Block0CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 24 4 case5Block0CoordinatesPrefix24 case5Block0CoordChunk6

theorem case5Block0CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 28 4 case5Block0CoordinatesPrefix28 case5Block0CoordChunk7

theorem case5Block0CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 32 4 case5Block0CoordinatesPrefix32 case5Block0CoordChunk8

theorem case5Block0CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 36 4 case5Block0CoordinatesPrefix36 case5Block0CoordChunk9

theorem case5Block0CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 40 4 case5Block0CoordinatesPrefix40 case5Block0CoordChunk10

theorem case5Block0CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 44 4 case5Block0CoordinatesPrefix44 case5Block0CoordChunk11

theorem case5Block0CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 48 4 case5Block0CoordinatesPrefix48 case5Block0CoordChunk12

theorem case5Block0CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 52 4 case5Block0CoordinatesPrefix52 case5Block0CoordChunk13

theorem case5Block0CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 56 4 case5Block0CoordinatesPrefix56 case5Block0CoordChunk14

theorem case5Block0CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 60 4 case5Block0CoordinatesPrefix60 case5Block0CoordChunk15

theorem case5Block0CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 64 4 case5Block0CoordinatesPrefix64 case5Block0CoordChunk16

theorem case5Block0Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 0) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 0) 0 68 2 case5Block0CoordinatesPrefix68 case5Block0CoordChunk17

theorem case5Block0CacheLength :
    (case5LookupBlock case5BlockCache 0).length = 70 := by decide

theorem case5BlockChunk0 : case5RangeCheck case5BlockOk 0 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 0 case5Block0CacheLength case5Block0Coordinates)

private theorem case5Block1FastCheck : case5BlockOk 1 = true :=
  case5FastBlock_sound 1 (by decide +kernel)

theorem case5Block1CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 4 = true :=
  case5Coordinates_of_block 1 0 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 1) 4 4 = true :=
  case5Coordinates_of_block 1 4 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 1) 8 4 = true :=
  case5Coordinates_of_block 1 8 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 1) 12 4 = true :=
  case5Coordinates_of_block 1 12 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 1) 16 4 = true :=
  case5Coordinates_of_block 1 16 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 1) 20 4 = true :=
  case5Coordinates_of_block 1 20 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 1) 24 4 = true :=
  case5Coordinates_of_block 1 24 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 1) 28 4 = true :=
  case5Coordinates_of_block 1 28 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 1) 32 4 = true :=
  case5Coordinates_of_block 1 32 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 1) 36 4 = true :=
  case5Coordinates_of_block 1 36 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 1) 40 4 = true :=
  case5Coordinates_of_block 1 40 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 1) 44 4 = true :=
  case5Coordinates_of_block 1 44 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 1) 48 4 = true :=
  case5Coordinates_of_block 1 48 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 1) 52 4 = true :=
  case5Coordinates_of_block 1 52 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 1) 56 4 = true :=
  case5Coordinates_of_block 1 56 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 1) 60 4 = true :=
  case5Coordinates_of_block 1 60 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 1) 64 4 = true :=
  case5Coordinates_of_block 1 64 4 case5Block1FastCheck (by decide)

theorem case5Block1CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 1) 68 2 = true :=
  case5Coordinates_of_block 1 68 2 case5Block1FastCheck (by decide)

theorem case5Block1CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 4 4 case5Block1CoordChunk0 case5Block1CoordChunk1

theorem case5Block1CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 8 4 case5Block1CoordinatesPrefix8 case5Block1CoordChunk2

theorem case5Block1CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 12 4 case5Block1CoordinatesPrefix12 case5Block1CoordChunk3

theorem case5Block1CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 16 4 case5Block1CoordinatesPrefix16 case5Block1CoordChunk4

theorem case5Block1CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 20 4 case5Block1CoordinatesPrefix20 case5Block1CoordChunk5

theorem case5Block1CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 24 4 case5Block1CoordinatesPrefix24 case5Block1CoordChunk6

theorem case5Block1CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 28 4 case5Block1CoordinatesPrefix28 case5Block1CoordChunk7

theorem case5Block1CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 32 4 case5Block1CoordinatesPrefix32 case5Block1CoordChunk8

theorem case5Block1CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 36 4 case5Block1CoordinatesPrefix36 case5Block1CoordChunk9

theorem case5Block1CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 40 4 case5Block1CoordinatesPrefix40 case5Block1CoordChunk10

theorem case5Block1CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 44 4 case5Block1CoordinatesPrefix44 case5Block1CoordChunk11

theorem case5Block1CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 48 4 case5Block1CoordinatesPrefix48 case5Block1CoordChunk12

theorem case5Block1CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 52 4 case5Block1CoordinatesPrefix52 case5Block1CoordChunk13

theorem case5Block1CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 56 4 case5Block1CoordinatesPrefix56 case5Block1CoordChunk14

theorem case5Block1CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 60 4 case5Block1CoordinatesPrefix60 case5Block1CoordChunk15

theorem case5Block1CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 64 4 case5Block1CoordinatesPrefix64 case5Block1CoordChunk16

theorem case5Block1Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 1) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 1) 0 68 2 case5Block1CoordinatesPrefix68 case5Block1CoordChunk17

theorem case5Block1CacheLength :
    (case5LookupBlock case5BlockCache 1).length = 70 := by decide

theorem case5BlockChunk1 : case5RangeCheck case5BlockOk 1 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 1 case5Block1CacheLength case5Block1Coordinates)

private theorem case5Block2FastCheck : case5BlockOk 2 = true :=
  case5FastBlock_sound 2 (by decide +kernel)

theorem case5Block2CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 4 = true :=
  case5Coordinates_of_block 2 0 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 2) 4 4 = true :=
  case5Coordinates_of_block 2 4 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 2) 8 4 = true :=
  case5Coordinates_of_block 2 8 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 2) 12 4 = true :=
  case5Coordinates_of_block 2 12 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 2) 16 4 = true :=
  case5Coordinates_of_block 2 16 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 2) 20 4 = true :=
  case5Coordinates_of_block 2 20 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 2) 24 4 = true :=
  case5Coordinates_of_block 2 24 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 2) 28 4 = true :=
  case5Coordinates_of_block 2 28 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 2) 32 4 = true :=
  case5Coordinates_of_block 2 32 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 2) 36 4 = true :=
  case5Coordinates_of_block 2 36 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 2) 40 4 = true :=
  case5Coordinates_of_block 2 40 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 2) 44 4 = true :=
  case5Coordinates_of_block 2 44 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 2) 48 4 = true :=
  case5Coordinates_of_block 2 48 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 2) 52 4 = true :=
  case5Coordinates_of_block 2 52 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 2) 56 4 = true :=
  case5Coordinates_of_block 2 56 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 2) 60 4 = true :=
  case5Coordinates_of_block 2 60 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 2) 64 4 = true :=
  case5Coordinates_of_block 2 64 4 case5Block2FastCheck (by decide)

theorem case5Block2CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 2) 68 2 = true :=
  case5Coordinates_of_block 2 68 2 case5Block2FastCheck (by decide)

theorem case5Block2CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 4 4 case5Block2CoordChunk0 case5Block2CoordChunk1

theorem case5Block2CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 8 4 case5Block2CoordinatesPrefix8 case5Block2CoordChunk2

theorem case5Block2CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 12 4 case5Block2CoordinatesPrefix12 case5Block2CoordChunk3

theorem case5Block2CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 16 4 case5Block2CoordinatesPrefix16 case5Block2CoordChunk4

theorem case5Block2CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 20 4 case5Block2CoordinatesPrefix20 case5Block2CoordChunk5

theorem case5Block2CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 24 4 case5Block2CoordinatesPrefix24 case5Block2CoordChunk6

theorem case5Block2CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 28 4 case5Block2CoordinatesPrefix28 case5Block2CoordChunk7

theorem case5Block2CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 32 4 case5Block2CoordinatesPrefix32 case5Block2CoordChunk8

theorem case5Block2CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 36 4 case5Block2CoordinatesPrefix36 case5Block2CoordChunk9

theorem case5Block2CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 40 4 case5Block2CoordinatesPrefix40 case5Block2CoordChunk10

theorem case5Block2CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 44 4 case5Block2CoordinatesPrefix44 case5Block2CoordChunk11

theorem case5Block2CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 48 4 case5Block2CoordinatesPrefix48 case5Block2CoordChunk12

theorem case5Block2CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 52 4 case5Block2CoordinatesPrefix52 case5Block2CoordChunk13

theorem case5Block2CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 56 4 case5Block2CoordinatesPrefix56 case5Block2CoordChunk14

theorem case5Block2CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 60 4 case5Block2CoordinatesPrefix60 case5Block2CoordChunk15

theorem case5Block2CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 64 4 case5Block2CoordinatesPrefix64 case5Block2CoordChunk16

theorem case5Block2Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 2) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 2) 0 68 2 case5Block2CoordinatesPrefix68 case5Block2CoordChunk17

theorem case5Block2CacheLength :
    (case5LookupBlock case5BlockCache 2).length = 70 := by decide

theorem case5BlockChunk2 : case5RangeCheck case5BlockOk 2 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 2 case5Block2CacheLength case5Block2Coordinates)

private theorem case5Block3FastCheck : case5BlockOk 3 = true :=
  case5FastBlock_sound 3 (by decide +kernel)

theorem case5Block3CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 4 = true :=
  case5Coordinates_of_block 3 0 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 3) 4 4 = true :=
  case5Coordinates_of_block 3 4 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 3) 8 4 = true :=
  case5Coordinates_of_block 3 8 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 3) 12 4 = true :=
  case5Coordinates_of_block 3 12 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 3) 16 4 = true :=
  case5Coordinates_of_block 3 16 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 3) 20 4 = true :=
  case5Coordinates_of_block 3 20 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 3) 24 4 = true :=
  case5Coordinates_of_block 3 24 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 3) 28 4 = true :=
  case5Coordinates_of_block 3 28 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 3) 32 4 = true :=
  case5Coordinates_of_block 3 32 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 3) 36 4 = true :=
  case5Coordinates_of_block 3 36 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 3) 40 4 = true :=
  case5Coordinates_of_block 3 40 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 3) 44 4 = true :=
  case5Coordinates_of_block 3 44 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 3) 48 4 = true :=
  case5Coordinates_of_block 3 48 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 3) 52 4 = true :=
  case5Coordinates_of_block 3 52 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 3) 56 4 = true :=
  case5Coordinates_of_block 3 56 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 3) 60 4 = true :=
  case5Coordinates_of_block 3 60 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 3) 64 4 = true :=
  case5Coordinates_of_block 3 64 4 case5Block3FastCheck (by decide)

theorem case5Block3CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 3) 68 2 = true :=
  case5Coordinates_of_block 3 68 2 case5Block3FastCheck (by decide)

theorem case5Block3CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 4 4 case5Block3CoordChunk0 case5Block3CoordChunk1

theorem case5Block3CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 8 4 case5Block3CoordinatesPrefix8 case5Block3CoordChunk2

theorem case5Block3CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 12 4 case5Block3CoordinatesPrefix12 case5Block3CoordChunk3

theorem case5Block3CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 16 4 case5Block3CoordinatesPrefix16 case5Block3CoordChunk4

theorem case5Block3CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 20 4 case5Block3CoordinatesPrefix20 case5Block3CoordChunk5

theorem case5Block3CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 24 4 case5Block3CoordinatesPrefix24 case5Block3CoordChunk6

theorem case5Block3CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 28 4 case5Block3CoordinatesPrefix28 case5Block3CoordChunk7

theorem case5Block3CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 32 4 case5Block3CoordinatesPrefix32 case5Block3CoordChunk8

theorem case5Block3CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 36 4 case5Block3CoordinatesPrefix36 case5Block3CoordChunk9

theorem case5Block3CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 40 4 case5Block3CoordinatesPrefix40 case5Block3CoordChunk10

theorem case5Block3CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 44 4 case5Block3CoordinatesPrefix44 case5Block3CoordChunk11

theorem case5Block3CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 48 4 case5Block3CoordinatesPrefix48 case5Block3CoordChunk12

theorem case5Block3CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 52 4 case5Block3CoordinatesPrefix52 case5Block3CoordChunk13

theorem case5Block3CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 56 4 case5Block3CoordinatesPrefix56 case5Block3CoordChunk14

theorem case5Block3CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 60 4 case5Block3CoordinatesPrefix60 case5Block3CoordChunk15

theorem case5Block3CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 64 4 case5Block3CoordinatesPrefix64 case5Block3CoordChunk16

theorem case5Block3Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 3) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 3) 0 68 2 case5Block3CoordinatesPrefix68 case5Block3CoordChunk17

theorem case5Block3CacheLength :
    (case5LookupBlock case5BlockCache 3).length = 70 := by decide

theorem case5BlockChunk3 : case5RangeCheck case5BlockOk 3 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 3 case5Block3CacheLength case5Block3Coordinates)

private theorem case5Block4FastCheck : case5BlockOk 4 = true :=
  case5FastBlock_sound 4 (by decide +kernel)

theorem case5Block4CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 4 = true :=
  case5Coordinates_of_block 4 0 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 4) 4 4 = true :=
  case5Coordinates_of_block 4 4 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 4) 8 4 = true :=
  case5Coordinates_of_block 4 8 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 4) 12 4 = true :=
  case5Coordinates_of_block 4 12 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 4) 16 4 = true :=
  case5Coordinates_of_block 4 16 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 4) 20 4 = true :=
  case5Coordinates_of_block 4 20 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 4) 24 4 = true :=
  case5Coordinates_of_block 4 24 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 4) 28 4 = true :=
  case5Coordinates_of_block 4 28 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 4) 32 4 = true :=
  case5Coordinates_of_block 4 32 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 4) 36 4 = true :=
  case5Coordinates_of_block 4 36 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 4) 40 4 = true :=
  case5Coordinates_of_block 4 40 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 4) 44 4 = true :=
  case5Coordinates_of_block 4 44 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 4) 48 4 = true :=
  case5Coordinates_of_block 4 48 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 4) 52 4 = true :=
  case5Coordinates_of_block 4 52 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 4) 56 4 = true :=
  case5Coordinates_of_block 4 56 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 4) 60 4 = true :=
  case5Coordinates_of_block 4 60 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 4) 64 4 = true :=
  case5Coordinates_of_block 4 64 4 case5Block4FastCheck (by decide)

theorem case5Block4CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 4) 68 2 = true :=
  case5Coordinates_of_block 4 68 2 case5Block4FastCheck (by decide)

theorem case5Block4CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 4 4 case5Block4CoordChunk0 case5Block4CoordChunk1

theorem case5Block4CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 8 4 case5Block4CoordinatesPrefix8 case5Block4CoordChunk2

theorem case5Block4CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 12 4 case5Block4CoordinatesPrefix12 case5Block4CoordChunk3

theorem case5Block4CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 16 4 case5Block4CoordinatesPrefix16 case5Block4CoordChunk4

theorem case5Block4CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 20 4 case5Block4CoordinatesPrefix20 case5Block4CoordChunk5

theorem case5Block4CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 24 4 case5Block4CoordinatesPrefix24 case5Block4CoordChunk6

theorem case5Block4CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 28 4 case5Block4CoordinatesPrefix28 case5Block4CoordChunk7

theorem case5Block4CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 32 4 case5Block4CoordinatesPrefix32 case5Block4CoordChunk8

theorem case5Block4CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 36 4 case5Block4CoordinatesPrefix36 case5Block4CoordChunk9

theorem case5Block4CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 40 4 case5Block4CoordinatesPrefix40 case5Block4CoordChunk10

theorem case5Block4CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 44 4 case5Block4CoordinatesPrefix44 case5Block4CoordChunk11

theorem case5Block4CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 48 4 case5Block4CoordinatesPrefix48 case5Block4CoordChunk12

theorem case5Block4CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 52 4 case5Block4CoordinatesPrefix52 case5Block4CoordChunk13

theorem case5Block4CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 56 4 case5Block4CoordinatesPrefix56 case5Block4CoordChunk14

theorem case5Block4CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 60 4 case5Block4CoordinatesPrefix60 case5Block4CoordChunk15

theorem case5Block4CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 64 4 case5Block4CoordinatesPrefix64 case5Block4CoordChunk16

theorem case5Block4Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 4) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 4) 0 68 2 case5Block4CoordinatesPrefix68 case5Block4CoordChunk17

theorem case5Block4CacheLength :
    (case5LookupBlock case5BlockCache 4).length = 70 := by decide

theorem case5BlockChunk4 : case5RangeCheck case5BlockOk 4 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 4 case5Block4CacheLength case5Block4Coordinates)

private theorem case5Block5FastCheck : case5BlockOk 5 = true :=
  case5FastBlock_sound 5 (by decide +kernel)

theorem case5Block5CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 4 = true :=
  case5Coordinates_of_block 5 0 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 5) 4 4 = true :=
  case5Coordinates_of_block 5 4 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 5) 8 4 = true :=
  case5Coordinates_of_block 5 8 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 5) 12 4 = true :=
  case5Coordinates_of_block 5 12 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 5) 16 4 = true :=
  case5Coordinates_of_block 5 16 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 5) 20 4 = true :=
  case5Coordinates_of_block 5 20 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 5) 24 4 = true :=
  case5Coordinates_of_block 5 24 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 5) 28 4 = true :=
  case5Coordinates_of_block 5 28 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 5) 32 4 = true :=
  case5Coordinates_of_block 5 32 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 5) 36 4 = true :=
  case5Coordinates_of_block 5 36 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 5) 40 4 = true :=
  case5Coordinates_of_block 5 40 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 5) 44 4 = true :=
  case5Coordinates_of_block 5 44 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 5) 48 4 = true :=
  case5Coordinates_of_block 5 48 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 5) 52 4 = true :=
  case5Coordinates_of_block 5 52 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 5) 56 4 = true :=
  case5Coordinates_of_block 5 56 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 5) 60 4 = true :=
  case5Coordinates_of_block 5 60 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 5) 64 4 = true :=
  case5Coordinates_of_block 5 64 4 case5Block5FastCheck (by decide)

theorem case5Block5CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 5) 68 2 = true :=
  case5Coordinates_of_block 5 68 2 case5Block5FastCheck (by decide)

theorem case5Block5CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 4 4 case5Block5CoordChunk0 case5Block5CoordChunk1

theorem case5Block5CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 8 4 case5Block5CoordinatesPrefix8 case5Block5CoordChunk2

theorem case5Block5CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 12 4 case5Block5CoordinatesPrefix12 case5Block5CoordChunk3

theorem case5Block5CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 16 4 case5Block5CoordinatesPrefix16 case5Block5CoordChunk4

theorem case5Block5CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 20 4 case5Block5CoordinatesPrefix20 case5Block5CoordChunk5

theorem case5Block5CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 24 4 case5Block5CoordinatesPrefix24 case5Block5CoordChunk6

theorem case5Block5CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 28 4 case5Block5CoordinatesPrefix28 case5Block5CoordChunk7

theorem case5Block5CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 32 4 case5Block5CoordinatesPrefix32 case5Block5CoordChunk8

theorem case5Block5CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 36 4 case5Block5CoordinatesPrefix36 case5Block5CoordChunk9

theorem case5Block5CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 40 4 case5Block5CoordinatesPrefix40 case5Block5CoordChunk10

theorem case5Block5CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 44 4 case5Block5CoordinatesPrefix44 case5Block5CoordChunk11

theorem case5Block5CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 48 4 case5Block5CoordinatesPrefix48 case5Block5CoordChunk12

theorem case5Block5CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 52 4 case5Block5CoordinatesPrefix52 case5Block5CoordChunk13

theorem case5Block5CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 56 4 case5Block5CoordinatesPrefix56 case5Block5CoordChunk14

theorem case5Block5CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 60 4 case5Block5CoordinatesPrefix60 case5Block5CoordChunk15

theorem case5Block5CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 64 4 case5Block5CoordinatesPrefix64 case5Block5CoordChunk16

theorem case5Block5Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 5) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 5) 0 68 2 case5Block5CoordinatesPrefix68 case5Block5CoordChunk17

theorem case5Block5CacheLength :
    (case5LookupBlock case5BlockCache 5).length = 70 := by decide

theorem case5BlockChunk5 : case5RangeCheck case5BlockOk 5 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 5 case5Block5CacheLength case5Block5Coordinates)

private theorem case5Block6FastCheck : case5BlockOk 6 = true :=
  case5FastBlock_sound 6 (by decide +kernel)

theorem case5Block6CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 4 = true :=
  case5Coordinates_of_block 6 0 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 6) 4 4 = true :=
  case5Coordinates_of_block 6 4 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 6) 8 4 = true :=
  case5Coordinates_of_block 6 8 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 6) 12 4 = true :=
  case5Coordinates_of_block 6 12 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 6) 16 4 = true :=
  case5Coordinates_of_block 6 16 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 6) 20 4 = true :=
  case5Coordinates_of_block 6 20 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 6) 24 4 = true :=
  case5Coordinates_of_block 6 24 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 6) 28 4 = true :=
  case5Coordinates_of_block 6 28 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 6) 32 4 = true :=
  case5Coordinates_of_block 6 32 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 6) 36 4 = true :=
  case5Coordinates_of_block 6 36 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 6) 40 4 = true :=
  case5Coordinates_of_block 6 40 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 6) 44 4 = true :=
  case5Coordinates_of_block 6 44 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 6) 48 4 = true :=
  case5Coordinates_of_block 6 48 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 6) 52 4 = true :=
  case5Coordinates_of_block 6 52 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 6) 56 4 = true :=
  case5Coordinates_of_block 6 56 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 6) 60 4 = true :=
  case5Coordinates_of_block 6 60 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 6) 64 4 = true :=
  case5Coordinates_of_block 6 64 4 case5Block6FastCheck (by decide)

theorem case5Block6CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 6) 68 2 = true :=
  case5Coordinates_of_block 6 68 2 case5Block6FastCheck (by decide)

theorem case5Block6CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 4 4 case5Block6CoordChunk0 case5Block6CoordChunk1

theorem case5Block6CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 8 4 case5Block6CoordinatesPrefix8 case5Block6CoordChunk2

theorem case5Block6CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 12 4 case5Block6CoordinatesPrefix12 case5Block6CoordChunk3

theorem case5Block6CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 16 4 case5Block6CoordinatesPrefix16 case5Block6CoordChunk4

theorem case5Block6CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 20 4 case5Block6CoordinatesPrefix20 case5Block6CoordChunk5

theorem case5Block6CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 24 4 case5Block6CoordinatesPrefix24 case5Block6CoordChunk6

theorem case5Block6CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 28 4 case5Block6CoordinatesPrefix28 case5Block6CoordChunk7

theorem case5Block6CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 32 4 case5Block6CoordinatesPrefix32 case5Block6CoordChunk8

theorem case5Block6CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 36 4 case5Block6CoordinatesPrefix36 case5Block6CoordChunk9

theorem case5Block6CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 40 4 case5Block6CoordinatesPrefix40 case5Block6CoordChunk10

theorem case5Block6CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 44 4 case5Block6CoordinatesPrefix44 case5Block6CoordChunk11

theorem case5Block6CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 48 4 case5Block6CoordinatesPrefix48 case5Block6CoordChunk12

theorem case5Block6CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 52 4 case5Block6CoordinatesPrefix52 case5Block6CoordChunk13

theorem case5Block6CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 56 4 case5Block6CoordinatesPrefix56 case5Block6CoordChunk14

theorem case5Block6CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 60 4 case5Block6CoordinatesPrefix60 case5Block6CoordChunk15

theorem case5Block6CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 64 4 case5Block6CoordinatesPrefix64 case5Block6CoordChunk16

theorem case5Block6Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 6) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 6) 0 68 2 case5Block6CoordinatesPrefix68 case5Block6CoordChunk17

theorem case5Block6CacheLength :
    (case5LookupBlock case5BlockCache 6).length = 70 := by decide

theorem case5BlockChunk6 : case5RangeCheck case5BlockOk 6 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 6 case5Block6CacheLength case5Block6Coordinates)

private theorem case5Block7FastCheck : case5BlockOk 7 = true :=
  case5FastBlock_sound 7 (by decide +kernel)

theorem case5Block7CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 4 = true :=
  case5Coordinates_of_block 7 0 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 7) 4 4 = true :=
  case5Coordinates_of_block 7 4 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 7) 8 4 = true :=
  case5Coordinates_of_block 7 8 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 7) 12 4 = true :=
  case5Coordinates_of_block 7 12 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 7) 16 4 = true :=
  case5Coordinates_of_block 7 16 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 7) 20 4 = true :=
  case5Coordinates_of_block 7 20 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 7) 24 4 = true :=
  case5Coordinates_of_block 7 24 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 7) 28 4 = true :=
  case5Coordinates_of_block 7 28 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 7) 32 4 = true :=
  case5Coordinates_of_block 7 32 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 7) 36 4 = true :=
  case5Coordinates_of_block 7 36 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 7) 40 4 = true :=
  case5Coordinates_of_block 7 40 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 7) 44 4 = true :=
  case5Coordinates_of_block 7 44 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 7) 48 4 = true :=
  case5Coordinates_of_block 7 48 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 7) 52 4 = true :=
  case5Coordinates_of_block 7 52 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 7) 56 4 = true :=
  case5Coordinates_of_block 7 56 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 7) 60 4 = true :=
  case5Coordinates_of_block 7 60 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 7) 64 4 = true :=
  case5Coordinates_of_block 7 64 4 case5Block7FastCheck (by decide)

theorem case5Block7CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 7) 68 2 = true :=
  case5Coordinates_of_block 7 68 2 case5Block7FastCheck (by decide)

theorem case5Block7CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 4 4 case5Block7CoordChunk0 case5Block7CoordChunk1

theorem case5Block7CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 8 4 case5Block7CoordinatesPrefix8 case5Block7CoordChunk2

theorem case5Block7CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 12 4 case5Block7CoordinatesPrefix12 case5Block7CoordChunk3

theorem case5Block7CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 16 4 case5Block7CoordinatesPrefix16 case5Block7CoordChunk4

theorem case5Block7CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 20 4 case5Block7CoordinatesPrefix20 case5Block7CoordChunk5

theorem case5Block7CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 24 4 case5Block7CoordinatesPrefix24 case5Block7CoordChunk6

theorem case5Block7CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 28 4 case5Block7CoordinatesPrefix28 case5Block7CoordChunk7

theorem case5Block7CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 32 4 case5Block7CoordinatesPrefix32 case5Block7CoordChunk8

theorem case5Block7CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 36 4 case5Block7CoordinatesPrefix36 case5Block7CoordChunk9

theorem case5Block7CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 40 4 case5Block7CoordinatesPrefix40 case5Block7CoordChunk10

theorem case5Block7CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 44 4 case5Block7CoordinatesPrefix44 case5Block7CoordChunk11

theorem case5Block7CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 48 4 case5Block7CoordinatesPrefix48 case5Block7CoordChunk12

theorem case5Block7CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 52 4 case5Block7CoordinatesPrefix52 case5Block7CoordChunk13

theorem case5Block7CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 56 4 case5Block7CoordinatesPrefix56 case5Block7CoordChunk14

theorem case5Block7CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 60 4 case5Block7CoordinatesPrefix60 case5Block7CoordChunk15

theorem case5Block7CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 64 4 case5Block7CoordinatesPrefix64 case5Block7CoordChunk16

theorem case5Block7Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 7) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 7) 0 68 2 case5Block7CoordinatesPrefix68 case5Block7CoordChunk17

theorem case5Block7CacheLength :
    (case5LookupBlock case5BlockCache 7).length = 70 := by decide

theorem case5BlockChunk7 : case5RangeCheck case5BlockOk 7 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 7 case5Block7CacheLength case5Block7Coordinates)

private theorem case5Block8FastCheck : case5BlockOk 8 = true :=
  case5FastBlock_sound 8 (by decide +kernel)

theorem case5Block8CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 4 = true :=
  case5Coordinates_of_block 8 0 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 8) 4 4 = true :=
  case5Coordinates_of_block 8 4 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 8) 8 4 = true :=
  case5Coordinates_of_block 8 8 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 8) 12 4 = true :=
  case5Coordinates_of_block 8 12 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 8) 16 4 = true :=
  case5Coordinates_of_block 8 16 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 8) 20 4 = true :=
  case5Coordinates_of_block 8 20 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 8) 24 4 = true :=
  case5Coordinates_of_block 8 24 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 8) 28 4 = true :=
  case5Coordinates_of_block 8 28 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 8) 32 4 = true :=
  case5Coordinates_of_block 8 32 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 8) 36 4 = true :=
  case5Coordinates_of_block 8 36 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 8) 40 4 = true :=
  case5Coordinates_of_block 8 40 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 8) 44 4 = true :=
  case5Coordinates_of_block 8 44 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 8) 48 4 = true :=
  case5Coordinates_of_block 8 48 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 8) 52 4 = true :=
  case5Coordinates_of_block 8 52 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 8) 56 4 = true :=
  case5Coordinates_of_block 8 56 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 8) 60 4 = true :=
  case5Coordinates_of_block 8 60 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 8) 64 4 = true :=
  case5Coordinates_of_block 8 64 4 case5Block8FastCheck (by decide)

theorem case5Block8CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 8) 68 2 = true :=
  case5Coordinates_of_block 8 68 2 case5Block8FastCheck (by decide)

theorem case5Block8CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 4 4 case5Block8CoordChunk0 case5Block8CoordChunk1

theorem case5Block8CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 8 4 case5Block8CoordinatesPrefix8 case5Block8CoordChunk2

theorem case5Block8CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 12 4 case5Block8CoordinatesPrefix12 case5Block8CoordChunk3

theorem case5Block8CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 16 4 case5Block8CoordinatesPrefix16 case5Block8CoordChunk4

theorem case5Block8CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 20 4 case5Block8CoordinatesPrefix20 case5Block8CoordChunk5

theorem case5Block8CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 24 4 case5Block8CoordinatesPrefix24 case5Block8CoordChunk6

theorem case5Block8CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 28 4 case5Block8CoordinatesPrefix28 case5Block8CoordChunk7

theorem case5Block8CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 32 4 case5Block8CoordinatesPrefix32 case5Block8CoordChunk8

theorem case5Block8CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 36 4 case5Block8CoordinatesPrefix36 case5Block8CoordChunk9

theorem case5Block8CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 40 4 case5Block8CoordinatesPrefix40 case5Block8CoordChunk10

theorem case5Block8CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 44 4 case5Block8CoordinatesPrefix44 case5Block8CoordChunk11

theorem case5Block8CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 48 4 case5Block8CoordinatesPrefix48 case5Block8CoordChunk12

theorem case5Block8CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 52 4 case5Block8CoordinatesPrefix52 case5Block8CoordChunk13

theorem case5Block8CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 56 4 case5Block8CoordinatesPrefix56 case5Block8CoordChunk14

theorem case5Block8CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 60 4 case5Block8CoordinatesPrefix60 case5Block8CoordChunk15

theorem case5Block8CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 64 4 case5Block8CoordinatesPrefix64 case5Block8CoordChunk16

theorem case5Block8Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 8) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 8) 0 68 2 case5Block8CoordinatesPrefix68 case5Block8CoordChunk17

theorem case5Block8CacheLength :
    (case5LookupBlock case5BlockCache 8).length = 70 := by decide

theorem case5BlockChunk8 : case5RangeCheck case5BlockOk 8 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 8 case5Block8CacheLength case5Block8Coordinates)

private theorem case5Block9FastCheck : case5BlockOk 9 = true :=
  case5FastBlock_sound 9 (by decide +kernel)

theorem case5Block9CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 4 = true :=
  case5Coordinates_of_block 9 0 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 9) 4 4 = true :=
  case5Coordinates_of_block 9 4 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 9) 8 4 = true :=
  case5Coordinates_of_block 9 8 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 9) 12 4 = true :=
  case5Coordinates_of_block 9 12 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 9) 16 4 = true :=
  case5Coordinates_of_block 9 16 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 9) 20 4 = true :=
  case5Coordinates_of_block 9 20 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 9) 24 4 = true :=
  case5Coordinates_of_block 9 24 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 9) 28 4 = true :=
  case5Coordinates_of_block 9 28 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 9) 32 4 = true :=
  case5Coordinates_of_block 9 32 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 9) 36 4 = true :=
  case5Coordinates_of_block 9 36 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 9) 40 4 = true :=
  case5Coordinates_of_block 9 40 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 9) 44 4 = true :=
  case5Coordinates_of_block 9 44 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 9) 48 4 = true :=
  case5Coordinates_of_block 9 48 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 9) 52 4 = true :=
  case5Coordinates_of_block 9 52 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 9) 56 4 = true :=
  case5Coordinates_of_block 9 56 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 9) 60 4 = true :=
  case5Coordinates_of_block 9 60 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 9) 64 4 = true :=
  case5Coordinates_of_block 9 64 4 case5Block9FastCheck (by decide)

theorem case5Block9CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 9) 68 2 = true :=
  case5Coordinates_of_block 9 68 2 case5Block9FastCheck (by decide)

theorem case5Block9CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 4 4 case5Block9CoordChunk0 case5Block9CoordChunk1

theorem case5Block9CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 8 4 case5Block9CoordinatesPrefix8 case5Block9CoordChunk2

theorem case5Block9CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 12 4 case5Block9CoordinatesPrefix12 case5Block9CoordChunk3

theorem case5Block9CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 16 4 case5Block9CoordinatesPrefix16 case5Block9CoordChunk4

theorem case5Block9CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 20 4 case5Block9CoordinatesPrefix20 case5Block9CoordChunk5

theorem case5Block9CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 24 4 case5Block9CoordinatesPrefix24 case5Block9CoordChunk6

theorem case5Block9CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 28 4 case5Block9CoordinatesPrefix28 case5Block9CoordChunk7

theorem case5Block9CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 32 4 case5Block9CoordinatesPrefix32 case5Block9CoordChunk8

theorem case5Block9CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 36 4 case5Block9CoordinatesPrefix36 case5Block9CoordChunk9

theorem case5Block9CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 40 4 case5Block9CoordinatesPrefix40 case5Block9CoordChunk10

theorem case5Block9CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 44 4 case5Block9CoordinatesPrefix44 case5Block9CoordChunk11

theorem case5Block9CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 48 4 case5Block9CoordinatesPrefix48 case5Block9CoordChunk12

theorem case5Block9CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 52 4 case5Block9CoordinatesPrefix52 case5Block9CoordChunk13

theorem case5Block9CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 56 4 case5Block9CoordinatesPrefix56 case5Block9CoordChunk14

theorem case5Block9CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 60 4 case5Block9CoordinatesPrefix60 case5Block9CoordChunk15

theorem case5Block9CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 64 4 case5Block9CoordinatesPrefix64 case5Block9CoordChunk16

theorem case5Block9Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 9) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 9) 0 68 2 case5Block9CoordinatesPrefix68 case5Block9CoordChunk17

theorem case5Block9CacheLength :
    (case5LookupBlock case5BlockCache 9).length = 70 := by decide

theorem case5BlockChunk9 : case5RangeCheck case5BlockOk 9 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 9 case5Block9CacheLength case5Block9Coordinates)

private theorem case5Block10FastCheck : case5BlockOk 10 = true :=
  case5FastBlock_sound 10 (by decide +kernel)

theorem case5Block10CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 4 = true :=
  case5Coordinates_of_block 10 0 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 10) 4 4 = true :=
  case5Coordinates_of_block 10 4 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 10) 8 4 = true :=
  case5Coordinates_of_block 10 8 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 10) 12 4 = true :=
  case5Coordinates_of_block 10 12 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 10) 16 4 = true :=
  case5Coordinates_of_block 10 16 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 10) 20 4 = true :=
  case5Coordinates_of_block 10 20 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 10) 24 4 = true :=
  case5Coordinates_of_block 10 24 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 10) 28 4 = true :=
  case5Coordinates_of_block 10 28 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 10) 32 4 = true :=
  case5Coordinates_of_block 10 32 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 10) 36 4 = true :=
  case5Coordinates_of_block 10 36 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 10) 40 4 = true :=
  case5Coordinates_of_block 10 40 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 10) 44 4 = true :=
  case5Coordinates_of_block 10 44 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 10) 48 4 = true :=
  case5Coordinates_of_block 10 48 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 10) 52 4 = true :=
  case5Coordinates_of_block 10 52 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 10) 56 4 = true :=
  case5Coordinates_of_block 10 56 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 10) 60 4 = true :=
  case5Coordinates_of_block 10 60 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 10) 64 4 = true :=
  case5Coordinates_of_block 10 64 4 case5Block10FastCheck (by decide)

theorem case5Block10CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 10) 68 2 = true :=
  case5Coordinates_of_block 10 68 2 case5Block10FastCheck (by decide)

theorem case5Block10CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 4 4 case5Block10CoordChunk0 case5Block10CoordChunk1

theorem case5Block10CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 8 4 case5Block10CoordinatesPrefix8 case5Block10CoordChunk2

theorem case5Block10CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 12 4 case5Block10CoordinatesPrefix12 case5Block10CoordChunk3

theorem case5Block10CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 16 4 case5Block10CoordinatesPrefix16 case5Block10CoordChunk4

theorem case5Block10CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 20 4 case5Block10CoordinatesPrefix20 case5Block10CoordChunk5

theorem case5Block10CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 24 4 case5Block10CoordinatesPrefix24 case5Block10CoordChunk6

theorem case5Block10CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 28 4 case5Block10CoordinatesPrefix28 case5Block10CoordChunk7

theorem case5Block10CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 32 4 case5Block10CoordinatesPrefix32 case5Block10CoordChunk8

theorem case5Block10CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 36 4 case5Block10CoordinatesPrefix36 case5Block10CoordChunk9

theorem case5Block10CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 40 4 case5Block10CoordinatesPrefix40 case5Block10CoordChunk10

theorem case5Block10CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 44 4 case5Block10CoordinatesPrefix44 case5Block10CoordChunk11

theorem case5Block10CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 48 4 case5Block10CoordinatesPrefix48 case5Block10CoordChunk12

theorem case5Block10CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 52 4 case5Block10CoordinatesPrefix52 case5Block10CoordChunk13

theorem case5Block10CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 56 4 case5Block10CoordinatesPrefix56 case5Block10CoordChunk14

theorem case5Block10CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 60 4 case5Block10CoordinatesPrefix60 case5Block10CoordChunk15

theorem case5Block10CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 64 4 case5Block10CoordinatesPrefix64 case5Block10CoordChunk16

theorem case5Block10Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 10) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 10) 0 68 2 case5Block10CoordinatesPrefix68 case5Block10CoordChunk17

theorem case5Block10CacheLength :
    (case5LookupBlock case5BlockCache 10).length = 70 := by decide

theorem case5BlockChunk10 : case5RangeCheck case5BlockOk 10 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 10 case5Block10CacheLength case5Block10Coordinates)

private theorem case5Block11FastCheck : case5BlockOk 11 = true :=
  case5FastBlock_sound 11 (by decide +kernel)

theorem case5Block11CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 4 = true :=
  case5Coordinates_of_block 11 0 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 11) 4 4 = true :=
  case5Coordinates_of_block 11 4 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 11) 8 4 = true :=
  case5Coordinates_of_block 11 8 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 11) 12 4 = true :=
  case5Coordinates_of_block 11 12 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 11) 16 4 = true :=
  case5Coordinates_of_block 11 16 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 11) 20 4 = true :=
  case5Coordinates_of_block 11 20 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 11) 24 4 = true :=
  case5Coordinates_of_block 11 24 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 11) 28 4 = true :=
  case5Coordinates_of_block 11 28 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 11) 32 4 = true :=
  case5Coordinates_of_block 11 32 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 11) 36 4 = true :=
  case5Coordinates_of_block 11 36 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 11) 40 4 = true :=
  case5Coordinates_of_block 11 40 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 11) 44 4 = true :=
  case5Coordinates_of_block 11 44 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 11) 48 4 = true :=
  case5Coordinates_of_block 11 48 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 11) 52 4 = true :=
  case5Coordinates_of_block 11 52 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 11) 56 4 = true :=
  case5Coordinates_of_block 11 56 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 11) 60 4 = true :=
  case5Coordinates_of_block 11 60 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 11) 64 4 = true :=
  case5Coordinates_of_block 11 64 4 case5Block11FastCheck (by decide)

theorem case5Block11CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 11) 68 2 = true :=
  case5Coordinates_of_block 11 68 2 case5Block11FastCheck (by decide)

theorem case5Block11CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 4 4 case5Block11CoordChunk0 case5Block11CoordChunk1

theorem case5Block11CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 8 4 case5Block11CoordinatesPrefix8 case5Block11CoordChunk2

theorem case5Block11CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 12 4 case5Block11CoordinatesPrefix12 case5Block11CoordChunk3

theorem case5Block11CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 16 4 case5Block11CoordinatesPrefix16 case5Block11CoordChunk4

theorem case5Block11CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 20 4 case5Block11CoordinatesPrefix20 case5Block11CoordChunk5

theorem case5Block11CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 24 4 case5Block11CoordinatesPrefix24 case5Block11CoordChunk6

theorem case5Block11CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 28 4 case5Block11CoordinatesPrefix28 case5Block11CoordChunk7

theorem case5Block11CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 32 4 case5Block11CoordinatesPrefix32 case5Block11CoordChunk8

theorem case5Block11CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 36 4 case5Block11CoordinatesPrefix36 case5Block11CoordChunk9

theorem case5Block11CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 40 4 case5Block11CoordinatesPrefix40 case5Block11CoordChunk10

theorem case5Block11CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 44 4 case5Block11CoordinatesPrefix44 case5Block11CoordChunk11

theorem case5Block11CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 48 4 case5Block11CoordinatesPrefix48 case5Block11CoordChunk12

theorem case5Block11CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 52 4 case5Block11CoordinatesPrefix52 case5Block11CoordChunk13

theorem case5Block11CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 56 4 case5Block11CoordinatesPrefix56 case5Block11CoordChunk14

theorem case5Block11CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 60 4 case5Block11CoordinatesPrefix60 case5Block11CoordChunk15

theorem case5Block11CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 64 4 case5Block11CoordinatesPrefix64 case5Block11CoordChunk16

theorem case5Block11Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 11) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 11) 0 68 2 case5Block11CoordinatesPrefix68 case5Block11CoordChunk17

theorem case5Block11CacheLength :
    (case5LookupBlock case5BlockCache 11).length = 70 := by decide

theorem case5BlockChunk11 : case5RangeCheck case5BlockOk 11 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 11 case5Block11CacheLength case5Block11Coordinates)

end Conjectures.Erdos.P931.FourThree
