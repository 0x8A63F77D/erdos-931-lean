module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block48FastCheck : case5BlockOk 48 = true :=
  case5FastBlock_sound 48 (by decide +kernel)

theorem case5Block48CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 4 = true :=
  case5Coordinates_of_block 48 0 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 48) 4 4 = true :=
  case5Coordinates_of_block 48 4 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 48) 8 4 = true :=
  case5Coordinates_of_block 48 8 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 48) 12 4 = true :=
  case5Coordinates_of_block 48 12 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 48) 16 4 = true :=
  case5Coordinates_of_block 48 16 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 48) 20 4 = true :=
  case5Coordinates_of_block 48 20 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 48) 24 4 = true :=
  case5Coordinates_of_block 48 24 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 48) 28 4 = true :=
  case5Coordinates_of_block 48 28 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 48) 32 4 = true :=
  case5Coordinates_of_block 48 32 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 48) 36 4 = true :=
  case5Coordinates_of_block 48 36 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 48) 40 4 = true :=
  case5Coordinates_of_block 48 40 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 48) 44 4 = true :=
  case5Coordinates_of_block 48 44 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 48) 48 4 = true :=
  case5Coordinates_of_block 48 48 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 48) 52 4 = true :=
  case5Coordinates_of_block 48 52 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 48) 56 4 = true :=
  case5Coordinates_of_block 48 56 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 48) 60 4 = true :=
  case5Coordinates_of_block 48 60 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 48) 64 4 = true :=
  case5Coordinates_of_block 48 64 4 case5Block48FastCheck (by decide)

theorem case5Block48CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 48) 68 2 = true :=
  case5Coordinates_of_block 48 68 2 case5Block48FastCheck (by decide)

theorem case5Block48CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 4 4 case5Block48CoordChunk0 case5Block48CoordChunk1

theorem case5Block48CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 8 4 case5Block48CoordinatesPrefix8 case5Block48CoordChunk2

theorem case5Block48CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 12 4 case5Block48CoordinatesPrefix12 case5Block48CoordChunk3

theorem case5Block48CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 16 4 case5Block48CoordinatesPrefix16 case5Block48CoordChunk4

theorem case5Block48CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 20 4 case5Block48CoordinatesPrefix20 case5Block48CoordChunk5

theorem case5Block48CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 24 4 case5Block48CoordinatesPrefix24 case5Block48CoordChunk6

theorem case5Block48CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 28 4 case5Block48CoordinatesPrefix28 case5Block48CoordChunk7

theorem case5Block48CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 32 4 case5Block48CoordinatesPrefix32 case5Block48CoordChunk8

theorem case5Block48CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 36 4 case5Block48CoordinatesPrefix36 case5Block48CoordChunk9

theorem case5Block48CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 40 4 case5Block48CoordinatesPrefix40 case5Block48CoordChunk10

theorem case5Block48CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 44 4 case5Block48CoordinatesPrefix44 case5Block48CoordChunk11

theorem case5Block48CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 48 4 case5Block48CoordinatesPrefix48 case5Block48CoordChunk12

theorem case5Block48CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 52 4 case5Block48CoordinatesPrefix52 case5Block48CoordChunk13

theorem case5Block48CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 56 4 case5Block48CoordinatesPrefix56 case5Block48CoordChunk14

theorem case5Block48CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 60 4 case5Block48CoordinatesPrefix60 case5Block48CoordChunk15

theorem case5Block48CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 64 4 case5Block48CoordinatesPrefix64 case5Block48CoordChunk16

theorem case5Block48Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 48) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 48) 0 68 2 case5Block48CoordinatesPrefix68 case5Block48CoordChunk17

theorem case5Block48CacheLength :
    (case5LookupBlock case5BlockCache 48).length = 70 := by decide

theorem case5BlockChunk48 : case5RangeCheck case5BlockOk 48 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 48 case5Block48CacheLength case5Block48Coordinates)

private theorem case5Block49FastCheck : case5BlockOk 49 = true :=
  case5FastBlock_sound 49 (by decide +kernel)

theorem case5Block49CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 4 = true :=
  case5Coordinates_of_block 49 0 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 49) 4 4 = true :=
  case5Coordinates_of_block 49 4 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 49) 8 4 = true :=
  case5Coordinates_of_block 49 8 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 49) 12 4 = true :=
  case5Coordinates_of_block 49 12 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 49) 16 4 = true :=
  case5Coordinates_of_block 49 16 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 49) 20 4 = true :=
  case5Coordinates_of_block 49 20 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 49) 24 4 = true :=
  case5Coordinates_of_block 49 24 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 49) 28 4 = true :=
  case5Coordinates_of_block 49 28 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 49) 32 4 = true :=
  case5Coordinates_of_block 49 32 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 49) 36 4 = true :=
  case5Coordinates_of_block 49 36 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 49) 40 4 = true :=
  case5Coordinates_of_block 49 40 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 49) 44 4 = true :=
  case5Coordinates_of_block 49 44 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 49) 48 4 = true :=
  case5Coordinates_of_block 49 48 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 49) 52 4 = true :=
  case5Coordinates_of_block 49 52 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 49) 56 4 = true :=
  case5Coordinates_of_block 49 56 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 49) 60 4 = true :=
  case5Coordinates_of_block 49 60 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 49) 64 4 = true :=
  case5Coordinates_of_block 49 64 4 case5Block49FastCheck (by decide)

theorem case5Block49CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 49) 68 2 = true :=
  case5Coordinates_of_block 49 68 2 case5Block49FastCheck (by decide)

theorem case5Block49CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 4 4 case5Block49CoordChunk0 case5Block49CoordChunk1

theorem case5Block49CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 8 4 case5Block49CoordinatesPrefix8 case5Block49CoordChunk2

theorem case5Block49CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 12 4 case5Block49CoordinatesPrefix12 case5Block49CoordChunk3

theorem case5Block49CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 16 4 case5Block49CoordinatesPrefix16 case5Block49CoordChunk4

theorem case5Block49CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 20 4 case5Block49CoordinatesPrefix20 case5Block49CoordChunk5

theorem case5Block49CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 24 4 case5Block49CoordinatesPrefix24 case5Block49CoordChunk6

theorem case5Block49CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 28 4 case5Block49CoordinatesPrefix28 case5Block49CoordChunk7

theorem case5Block49CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 32 4 case5Block49CoordinatesPrefix32 case5Block49CoordChunk8

theorem case5Block49CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 36 4 case5Block49CoordinatesPrefix36 case5Block49CoordChunk9

theorem case5Block49CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 40 4 case5Block49CoordinatesPrefix40 case5Block49CoordChunk10

theorem case5Block49CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 44 4 case5Block49CoordinatesPrefix44 case5Block49CoordChunk11

theorem case5Block49CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 48 4 case5Block49CoordinatesPrefix48 case5Block49CoordChunk12

theorem case5Block49CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 52 4 case5Block49CoordinatesPrefix52 case5Block49CoordChunk13

theorem case5Block49CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 56 4 case5Block49CoordinatesPrefix56 case5Block49CoordChunk14

theorem case5Block49CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 60 4 case5Block49CoordinatesPrefix60 case5Block49CoordChunk15

theorem case5Block49CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 64 4 case5Block49CoordinatesPrefix64 case5Block49CoordChunk16

theorem case5Block49Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 49) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 49) 0 68 2 case5Block49CoordinatesPrefix68 case5Block49CoordChunk17

theorem case5Block49CacheLength :
    (case5LookupBlock case5BlockCache 49).length = 70 := by decide

theorem case5BlockChunk49 : case5RangeCheck case5BlockOk 49 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 49 case5Block49CacheLength case5Block49Coordinates)

private theorem case5Block50FastCheck : case5BlockOk 50 = true :=
  case5FastBlock_sound 50 (by decide +kernel)

theorem case5Block50CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 4 = true :=
  case5Coordinates_of_block 50 0 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 50) 4 4 = true :=
  case5Coordinates_of_block 50 4 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 50) 8 4 = true :=
  case5Coordinates_of_block 50 8 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 50) 12 4 = true :=
  case5Coordinates_of_block 50 12 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 50) 16 4 = true :=
  case5Coordinates_of_block 50 16 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 50) 20 4 = true :=
  case5Coordinates_of_block 50 20 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 50) 24 4 = true :=
  case5Coordinates_of_block 50 24 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 50) 28 4 = true :=
  case5Coordinates_of_block 50 28 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 50) 32 4 = true :=
  case5Coordinates_of_block 50 32 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 50) 36 4 = true :=
  case5Coordinates_of_block 50 36 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 50) 40 4 = true :=
  case5Coordinates_of_block 50 40 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 50) 44 4 = true :=
  case5Coordinates_of_block 50 44 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 50) 48 4 = true :=
  case5Coordinates_of_block 50 48 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 50) 52 4 = true :=
  case5Coordinates_of_block 50 52 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 50) 56 4 = true :=
  case5Coordinates_of_block 50 56 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 50) 60 4 = true :=
  case5Coordinates_of_block 50 60 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 50) 64 4 = true :=
  case5Coordinates_of_block 50 64 4 case5Block50FastCheck (by decide)

theorem case5Block50CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 50) 68 2 = true :=
  case5Coordinates_of_block 50 68 2 case5Block50FastCheck (by decide)

theorem case5Block50CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 4 4 case5Block50CoordChunk0 case5Block50CoordChunk1

theorem case5Block50CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 8 4 case5Block50CoordinatesPrefix8 case5Block50CoordChunk2

theorem case5Block50CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 12 4 case5Block50CoordinatesPrefix12 case5Block50CoordChunk3

theorem case5Block50CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 16 4 case5Block50CoordinatesPrefix16 case5Block50CoordChunk4

theorem case5Block50CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 20 4 case5Block50CoordinatesPrefix20 case5Block50CoordChunk5

theorem case5Block50CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 24 4 case5Block50CoordinatesPrefix24 case5Block50CoordChunk6

theorem case5Block50CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 28 4 case5Block50CoordinatesPrefix28 case5Block50CoordChunk7

theorem case5Block50CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 32 4 case5Block50CoordinatesPrefix32 case5Block50CoordChunk8

theorem case5Block50CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 36 4 case5Block50CoordinatesPrefix36 case5Block50CoordChunk9

theorem case5Block50CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 40 4 case5Block50CoordinatesPrefix40 case5Block50CoordChunk10

theorem case5Block50CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 44 4 case5Block50CoordinatesPrefix44 case5Block50CoordChunk11

theorem case5Block50CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 48 4 case5Block50CoordinatesPrefix48 case5Block50CoordChunk12

theorem case5Block50CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 52 4 case5Block50CoordinatesPrefix52 case5Block50CoordChunk13

theorem case5Block50CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 56 4 case5Block50CoordinatesPrefix56 case5Block50CoordChunk14

theorem case5Block50CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 60 4 case5Block50CoordinatesPrefix60 case5Block50CoordChunk15

theorem case5Block50CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 64 4 case5Block50CoordinatesPrefix64 case5Block50CoordChunk16

theorem case5Block50Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 50) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 50) 0 68 2 case5Block50CoordinatesPrefix68 case5Block50CoordChunk17

theorem case5Block50CacheLength :
    (case5LookupBlock case5BlockCache 50).length = 70 := by decide

theorem case5BlockChunk50 : case5RangeCheck case5BlockOk 50 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 50 case5Block50CacheLength case5Block50Coordinates)

private theorem case5Block51FastCheck : case5BlockOk 51 = true :=
  case5FastBlock_sound 51 (by decide +kernel)

theorem case5Block51CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 4 = true :=
  case5Coordinates_of_block 51 0 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 51) 4 4 = true :=
  case5Coordinates_of_block 51 4 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 51) 8 4 = true :=
  case5Coordinates_of_block 51 8 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 51) 12 4 = true :=
  case5Coordinates_of_block 51 12 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 51) 16 4 = true :=
  case5Coordinates_of_block 51 16 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 51) 20 4 = true :=
  case5Coordinates_of_block 51 20 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 51) 24 4 = true :=
  case5Coordinates_of_block 51 24 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 51) 28 4 = true :=
  case5Coordinates_of_block 51 28 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 51) 32 4 = true :=
  case5Coordinates_of_block 51 32 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 51) 36 4 = true :=
  case5Coordinates_of_block 51 36 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 51) 40 4 = true :=
  case5Coordinates_of_block 51 40 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 51) 44 4 = true :=
  case5Coordinates_of_block 51 44 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 51) 48 4 = true :=
  case5Coordinates_of_block 51 48 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 51) 52 4 = true :=
  case5Coordinates_of_block 51 52 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 51) 56 4 = true :=
  case5Coordinates_of_block 51 56 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 51) 60 4 = true :=
  case5Coordinates_of_block 51 60 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 51) 64 4 = true :=
  case5Coordinates_of_block 51 64 4 case5Block51FastCheck (by decide)

theorem case5Block51CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 51) 68 2 = true :=
  case5Coordinates_of_block 51 68 2 case5Block51FastCheck (by decide)

theorem case5Block51CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 4 4 case5Block51CoordChunk0 case5Block51CoordChunk1

theorem case5Block51CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 8 4 case5Block51CoordinatesPrefix8 case5Block51CoordChunk2

theorem case5Block51CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 12 4 case5Block51CoordinatesPrefix12 case5Block51CoordChunk3

theorem case5Block51CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 16 4 case5Block51CoordinatesPrefix16 case5Block51CoordChunk4

theorem case5Block51CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 20 4 case5Block51CoordinatesPrefix20 case5Block51CoordChunk5

theorem case5Block51CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 24 4 case5Block51CoordinatesPrefix24 case5Block51CoordChunk6

theorem case5Block51CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 28 4 case5Block51CoordinatesPrefix28 case5Block51CoordChunk7

theorem case5Block51CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 32 4 case5Block51CoordinatesPrefix32 case5Block51CoordChunk8

theorem case5Block51CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 36 4 case5Block51CoordinatesPrefix36 case5Block51CoordChunk9

theorem case5Block51CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 40 4 case5Block51CoordinatesPrefix40 case5Block51CoordChunk10

theorem case5Block51CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 44 4 case5Block51CoordinatesPrefix44 case5Block51CoordChunk11

theorem case5Block51CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 48 4 case5Block51CoordinatesPrefix48 case5Block51CoordChunk12

theorem case5Block51CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 52 4 case5Block51CoordinatesPrefix52 case5Block51CoordChunk13

theorem case5Block51CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 56 4 case5Block51CoordinatesPrefix56 case5Block51CoordChunk14

theorem case5Block51CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 60 4 case5Block51CoordinatesPrefix60 case5Block51CoordChunk15

theorem case5Block51CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 64 4 case5Block51CoordinatesPrefix64 case5Block51CoordChunk16

theorem case5Block51Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 51) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 51) 0 68 2 case5Block51CoordinatesPrefix68 case5Block51CoordChunk17

theorem case5Block51CacheLength :
    (case5LookupBlock case5BlockCache 51).length = 70 := by decide

theorem case5BlockChunk51 : case5RangeCheck case5BlockOk 51 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 51 case5Block51CacheLength case5Block51Coordinates)

private theorem case5Block52FastCheck : case5BlockOk 52 = true :=
  case5FastBlock_sound 52 (by decide +kernel)

theorem case5Block52CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 4 = true :=
  case5Coordinates_of_block 52 0 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 52) 4 4 = true :=
  case5Coordinates_of_block 52 4 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 52) 8 4 = true :=
  case5Coordinates_of_block 52 8 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 52) 12 4 = true :=
  case5Coordinates_of_block 52 12 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 52) 16 4 = true :=
  case5Coordinates_of_block 52 16 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 52) 20 4 = true :=
  case5Coordinates_of_block 52 20 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 52) 24 4 = true :=
  case5Coordinates_of_block 52 24 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 52) 28 4 = true :=
  case5Coordinates_of_block 52 28 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 52) 32 4 = true :=
  case5Coordinates_of_block 52 32 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 52) 36 4 = true :=
  case5Coordinates_of_block 52 36 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 52) 40 4 = true :=
  case5Coordinates_of_block 52 40 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 52) 44 4 = true :=
  case5Coordinates_of_block 52 44 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 52) 48 4 = true :=
  case5Coordinates_of_block 52 48 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 52) 52 4 = true :=
  case5Coordinates_of_block 52 52 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 52) 56 4 = true :=
  case5Coordinates_of_block 52 56 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 52) 60 4 = true :=
  case5Coordinates_of_block 52 60 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 52) 64 4 = true :=
  case5Coordinates_of_block 52 64 4 case5Block52FastCheck (by decide)

theorem case5Block52CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 52) 68 2 = true :=
  case5Coordinates_of_block 52 68 2 case5Block52FastCheck (by decide)

theorem case5Block52CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 4 4 case5Block52CoordChunk0 case5Block52CoordChunk1

theorem case5Block52CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 8 4 case5Block52CoordinatesPrefix8 case5Block52CoordChunk2

theorem case5Block52CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 12 4 case5Block52CoordinatesPrefix12 case5Block52CoordChunk3

theorem case5Block52CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 16 4 case5Block52CoordinatesPrefix16 case5Block52CoordChunk4

theorem case5Block52CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 20 4 case5Block52CoordinatesPrefix20 case5Block52CoordChunk5

theorem case5Block52CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 24 4 case5Block52CoordinatesPrefix24 case5Block52CoordChunk6

theorem case5Block52CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 28 4 case5Block52CoordinatesPrefix28 case5Block52CoordChunk7

theorem case5Block52CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 32 4 case5Block52CoordinatesPrefix32 case5Block52CoordChunk8

theorem case5Block52CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 36 4 case5Block52CoordinatesPrefix36 case5Block52CoordChunk9

theorem case5Block52CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 40 4 case5Block52CoordinatesPrefix40 case5Block52CoordChunk10

theorem case5Block52CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 44 4 case5Block52CoordinatesPrefix44 case5Block52CoordChunk11

theorem case5Block52CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 48 4 case5Block52CoordinatesPrefix48 case5Block52CoordChunk12

theorem case5Block52CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 52 4 case5Block52CoordinatesPrefix52 case5Block52CoordChunk13

theorem case5Block52CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 56 4 case5Block52CoordinatesPrefix56 case5Block52CoordChunk14

theorem case5Block52CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 60 4 case5Block52CoordinatesPrefix60 case5Block52CoordChunk15

theorem case5Block52CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 64 4 case5Block52CoordinatesPrefix64 case5Block52CoordChunk16

theorem case5Block52Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 52) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 52) 0 68 2 case5Block52CoordinatesPrefix68 case5Block52CoordChunk17

theorem case5Block52CacheLength :
    (case5LookupBlock case5BlockCache 52).length = 70 := by decide

theorem case5BlockChunk52 : case5RangeCheck case5BlockOk 52 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 52 case5Block52CacheLength case5Block52Coordinates)

private theorem case5Block53FastCheck : case5BlockOk 53 = true :=
  case5FastBlock_sound 53 (by decide +kernel)

theorem case5Block53CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 4 = true :=
  case5Coordinates_of_block 53 0 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 53) 4 4 = true :=
  case5Coordinates_of_block 53 4 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 53) 8 4 = true :=
  case5Coordinates_of_block 53 8 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 53) 12 4 = true :=
  case5Coordinates_of_block 53 12 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 53) 16 4 = true :=
  case5Coordinates_of_block 53 16 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 53) 20 4 = true :=
  case5Coordinates_of_block 53 20 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 53) 24 4 = true :=
  case5Coordinates_of_block 53 24 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 53) 28 4 = true :=
  case5Coordinates_of_block 53 28 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 53) 32 4 = true :=
  case5Coordinates_of_block 53 32 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 53) 36 4 = true :=
  case5Coordinates_of_block 53 36 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 53) 40 4 = true :=
  case5Coordinates_of_block 53 40 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 53) 44 4 = true :=
  case5Coordinates_of_block 53 44 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 53) 48 4 = true :=
  case5Coordinates_of_block 53 48 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 53) 52 4 = true :=
  case5Coordinates_of_block 53 52 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 53) 56 4 = true :=
  case5Coordinates_of_block 53 56 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 53) 60 4 = true :=
  case5Coordinates_of_block 53 60 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 53) 64 4 = true :=
  case5Coordinates_of_block 53 64 4 case5Block53FastCheck (by decide)

theorem case5Block53CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 53) 68 2 = true :=
  case5Coordinates_of_block 53 68 2 case5Block53FastCheck (by decide)

theorem case5Block53CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 4 4 case5Block53CoordChunk0 case5Block53CoordChunk1

theorem case5Block53CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 8 4 case5Block53CoordinatesPrefix8 case5Block53CoordChunk2

theorem case5Block53CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 12 4 case5Block53CoordinatesPrefix12 case5Block53CoordChunk3

theorem case5Block53CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 16 4 case5Block53CoordinatesPrefix16 case5Block53CoordChunk4

theorem case5Block53CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 20 4 case5Block53CoordinatesPrefix20 case5Block53CoordChunk5

theorem case5Block53CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 24 4 case5Block53CoordinatesPrefix24 case5Block53CoordChunk6

theorem case5Block53CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 28 4 case5Block53CoordinatesPrefix28 case5Block53CoordChunk7

theorem case5Block53CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 32 4 case5Block53CoordinatesPrefix32 case5Block53CoordChunk8

theorem case5Block53CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 36 4 case5Block53CoordinatesPrefix36 case5Block53CoordChunk9

theorem case5Block53CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 40 4 case5Block53CoordinatesPrefix40 case5Block53CoordChunk10

theorem case5Block53CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 44 4 case5Block53CoordinatesPrefix44 case5Block53CoordChunk11

theorem case5Block53CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 48 4 case5Block53CoordinatesPrefix48 case5Block53CoordChunk12

theorem case5Block53CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 52 4 case5Block53CoordinatesPrefix52 case5Block53CoordChunk13

theorem case5Block53CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 56 4 case5Block53CoordinatesPrefix56 case5Block53CoordChunk14

theorem case5Block53CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 60 4 case5Block53CoordinatesPrefix60 case5Block53CoordChunk15

theorem case5Block53CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 64 4 case5Block53CoordinatesPrefix64 case5Block53CoordChunk16

theorem case5Block53Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 53) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 53) 0 68 2 case5Block53CoordinatesPrefix68 case5Block53CoordChunk17

theorem case5Block53CacheLength :
    (case5LookupBlock case5BlockCache 53).length = 70 := by decide

theorem case5BlockChunk53 : case5RangeCheck case5BlockOk 53 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 53 case5Block53CacheLength case5Block53Coordinates)

private theorem case5Block54FastCheck : case5BlockOk 54 = true :=
  case5FastBlock_sound 54 (by decide +kernel)

theorem case5Block54CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 4 = true :=
  case5Coordinates_of_block 54 0 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 54) 4 4 = true :=
  case5Coordinates_of_block 54 4 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 54) 8 4 = true :=
  case5Coordinates_of_block 54 8 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 54) 12 4 = true :=
  case5Coordinates_of_block 54 12 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 54) 16 4 = true :=
  case5Coordinates_of_block 54 16 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 54) 20 4 = true :=
  case5Coordinates_of_block 54 20 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 54) 24 4 = true :=
  case5Coordinates_of_block 54 24 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 54) 28 4 = true :=
  case5Coordinates_of_block 54 28 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 54) 32 4 = true :=
  case5Coordinates_of_block 54 32 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 54) 36 4 = true :=
  case5Coordinates_of_block 54 36 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 54) 40 4 = true :=
  case5Coordinates_of_block 54 40 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 54) 44 4 = true :=
  case5Coordinates_of_block 54 44 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 54) 48 4 = true :=
  case5Coordinates_of_block 54 48 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 54) 52 4 = true :=
  case5Coordinates_of_block 54 52 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 54) 56 4 = true :=
  case5Coordinates_of_block 54 56 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 54) 60 4 = true :=
  case5Coordinates_of_block 54 60 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 54) 64 4 = true :=
  case5Coordinates_of_block 54 64 4 case5Block54FastCheck (by decide)

theorem case5Block54CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 54) 68 2 = true :=
  case5Coordinates_of_block 54 68 2 case5Block54FastCheck (by decide)

theorem case5Block54CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 4 4 case5Block54CoordChunk0 case5Block54CoordChunk1

theorem case5Block54CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 8 4 case5Block54CoordinatesPrefix8 case5Block54CoordChunk2

theorem case5Block54CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 12 4 case5Block54CoordinatesPrefix12 case5Block54CoordChunk3

theorem case5Block54CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 16 4 case5Block54CoordinatesPrefix16 case5Block54CoordChunk4

theorem case5Block54CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 20 4 case5Block54CoordinatesPrefix20 case5Block54CoordChunk5

theorem case5Block54CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 24 4 case5Block54CoordinatesPrefix24 case5Block54CoordChunk6

theorem case5Block54CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 28 4 case5Block54CoordinatesPrefix28 case5Block54CoordChunk7

theorem case5Block54CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 32 4 case5Block54CoordinatesPrefix32 case5Block54CoordChunk8

theorem case5Block54CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 36 4 case5Block54CoordinatesPrefix36 case5Block54CoordChunk9

theorem case5Block54CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 40 4 case5Block54CoordinatesPrefix40 case5Block54CoordChunk10

theorem case5Block54CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 44 4 case5Block54CoordinatesPrefix44 case5Block54CoordChunk11

theorem case5Block54CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 48 4 case5Block54CoordinatesPrefix48 case5Block54CoordChunk12

theorem case5Block54CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 52 4 case5Block54CoordinatesPrefix52 case5Block54CoordChunk13

theorem case5Block54CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 56 4 case5Block54CoordinatesPrefix56 case5Block54CoordChunk14

theorem case5Block54CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 60 4 case5Block54CoordinatesPrefix60 case5Block54CoordChunk15

theorem case5Block54CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 64 4 case5Block54CoordinatesPrefix64 case5Block54CoordChunk16

theorem case5Block54Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 54) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 54) 0 68 2 case5Block54CoordinatesPrefix68 case5Block54CoordChunk17

theorem case5Block54CacheLength :
    (case5LookupBlock case5BlockCache 54).length = 70 := by decide

theorem case5BlockChunk54 : case5RangeCheck case5BlockOk 54 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 54 case5Block54CacheLength case5Block54Coordinates)

private theorem case5Block55FastCheck : case5BlockOk 55 = true :=
  case5FastBlock_sound 55 (by decide +kernel)

theorem case5Block55CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 4 = true :=
  case5Coordinates_of_block 55 0 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 55) 4 4 = true :=
  case5Coordinates_of_block 55 4 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 55) 8 4 = true :=
  case5Coordinates_of_block 55 8 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 55) 12 4 = true :=
  case5Coordinates_of_block 55 12 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 55) 16 4 = true :=
  case5Coordinates_of_block 55 16 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 55) 20 4 = true :=
  case5Coordinates_of_block 55 20 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 55) 24 4 = true :=
  case5Coordinates_of_block 55 24 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 55) 28 4 = true :=
  case5Coordinates_of_block 55 28 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 55) 32 4 = true :=
  case5Coordinates_of_block 55 32 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 55) 36 4 = true :=
  case5Coordinates_of_block 55 36 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 55) 40 4 = true :=
  case5Coordinates_of_block 55 40 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 55) 44 4 = true :=
  case5Coordinates_of_block 55 44 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 55) 48 4 = true :=
  case5Coordinates_of_block 55 48 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 55) 52 4 = true :=
  case5Coordinates_of_block 55 52 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 55) 56 4 = true :=
  case5Coordinates_of_block 55 56 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 55) 60 4 = true :=
  case5Coordinates_of_block 55 60 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 55) 64 4 = true :=
  case5Coordinates_of_block 55 64 4 case5Block55FastCheck (by decide)

theorem case5Block55CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 55) 68 2 = true :=
  case5Coordinates_of_block 55 68 2 case5Block55FastCheck (by decide)

theorem case5Block55CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 4 4 case5Block55CoordChunk0 case5Block55CoordChunk1

theorem case5Block55CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 8 4 case5Block55CoordinatesPrefix8 case5Block55CoordChunk2

theorem case5Block55CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 12 4 case5Block55CoordinatesPrefix12 case5Block55CoordChunk3

theorem case5Block55CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 16 4 case5Block55CoordinatesPrefix16 case5Block55CoordChunk4

theorem case5Block55CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 20 4 case5Block55CoordinatesPrefix20 case5Block55CoordChunk5

theorem case5Block55CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 24 4 case5Block55CoordinatesPrefix24 case5Block55CoordChunk6

theorem case5Block55CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 28 4 case5Block55CoordinatesPrefix28 case5Block55CoordChunk7

theorem case5Block55CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 32 4 case5Block55CoordinatesPrefix32 case5Block55CoordChunk8

theorem case5Block55CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 36 4 case5Block55CoordinatesPrefix36 case5Block55CoordChunk9

theorem case5Block55CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 40 4 case5Block55CoordinatesPrefix40 case5Block55CoordChunk10

theorem case5Block55CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 44 4 case5Block55CoordinatesPrefix44 case5Block55CoordChunk11

theorem case5Block55CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 48 4 case5Block55CoordinatesPrefix48 case5Block55CoordChunk12

theorem case5Block55CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 52 4 case5Block55CoordinatesPrefix52 case5Block55CoordChunk13

theorem case5Block55CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 56 4 case5Block55CoordinatesPrefix56 case5Block55CoordChunk14

theorem case5Block55CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 60 4 case5Block55CoordinatesPrefix60 case5Block55CoordChunk15

theorem case5Block55CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 64 4 case5Block55CoordinatesPrefix64 case5Block55CoordChunk16

theorem case5Block55Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 55) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 55) 0 68 2 case5Block55CoordinatesPrefix68 case5Block55CoordChunk17

theorem case5Block55CacheLength :
    (case5LookupBlock case5BlockCache 55).length = 70 := by decide

theorem case5BlockChunk55 : case5RangeCheck case5BlockOk 55 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 55 case5Block55CacheLength case5Block55Coordinates)

private theorem case5Block56FastCheck : case5BlockOk 56 = true :=
  case5FastBlock_sound 56 (by decide +kernel)

theorem case5Block56CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 4 = true :=
  case5Coordinates_of_block 56 0 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 56) 4 4 = true :=
  case5Coordinates_of_block 56 4 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 56) 8 4 = true :=
  case5Coordinates_of_block 56 8 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 56) 12 4 = true :=
  case5Coordinates_of_block 56 12 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 56) 16 4 = true :=
  case5Coordinates_of_block 56 16 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 56) 20 4 = true :=
  case5Coordinates_of_block 56 20 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 56) 24 4 = true :=
  case5Coordinates_of_block 56 24 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 56) 28 4 = true :=
  case5Coordinates_of_block 56 28 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 56) 32 4 = true :=
  case5Coordinates_of_block 56 32 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 56) 36 4 = true :=
  case5Coordinates_of_block 56 36 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 56) 40 4 = true :=
  case5Coordinates_of_block 56 40 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 56) 44 4 = true :=
  case5Coordinates_of_block 56 44 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 56) 48 4 = true :=
  case5Coordinates_of_block 56 48 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 56) 52 4 = true :=
  case5Coordinates_of_block 56 52 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 56) 56 4 = true :=
  case5Coordinates_of_block 56 56 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 56) 60 4 = true :=
  case5Coordinates_of_block 56 60 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 56) 64 4 = true :=
  case5Coordinates_of_block 56 64 4 case5Block56FastCheck (by decide)

theorem case5Block56CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 56) 68 2 = true :=
  case5Coordinates_of_block 56 68 2 case5Block56FastCheck (by decide)

theorem case5Block56CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 4 4 case5Block56CoordChunk0 case5Block56CoordChunk1

theorem case5Block56CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 8 4 case5Block56CoordinatesPrefix8 case5Block56CoordChunk2

theorem case5Block56CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 12 4 case5Block56CoordinatesPrefix12 case5Block56CoordChunk3

theorem case5Block56CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 16 4 case5Block56CoordinatesPrefix16 case5Block56CoordChunk4

theorem case5Block56CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 20 4 case5Block56CoordinatesPrefix20 case5Block56CoordChunk5

theorem case5Block56CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 24 4 case5Block56CoordinatesPrefix24 case5Block56CoordChunk6

theorem case5Block56CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 28 4 case5Block56CoordinatesPrefix28 case5Block56CoordChunk7

theorem case5Block56CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 32 4 case5Block56CoordinatesPrefix32 case5Block56CoordChunk8

theorem case5Block56CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 36 4 case5Block56CoordinatesPrefix36 case5Block56CoordChunk9

theorem case5Block56CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 40 4 case5Block56CoordinatesPrefix40 case5Block56CoordChunk10

theorem case5Block56CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 44 4 case5Block56CoordinatesPrefix44 case5Block56CoordChunk11

theorem case5Block56CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 48 4 case5Block56CoordinatesPrefix48 case5Block56CoordChunk12

theorem case5Block56CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 52 4 case5Block56CoordinatesPrefix52 case5Block56CoordChunk13

theorem case5Block56CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 56 4 case5Block56CoordinatesPrefix56 case5Block56CoordChunk14

theorem case5Block56CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 60 4 case5Block56CoordinatesPrefix60 case5Block56CoordChunk15

theorem case5Block56CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 64 4 case5Block56CoordinatesPrefix64 case5Block56CoordChunk16

theorem case5Block56Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 56) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 56) 0 68 2 case5Block56CoordinatesPrefix68 case5Block56CoordChunk17

theorem case5Block56CacheLength :
    (case5LookupBlock case5BlockCache 56).length = 70 := by decide

theorem case5BlockChunk56 : case5RangeCheck case5BlockOk 56 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 56 case5Block56CacheLength case5Block56Coordinates)

private theorem case5Block57FastCheck : case5BlockOk 57 = true :=
  case5FastBlock_sound 57 (by decide +kernel)

theorem case5Block57CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 4 = true :=
  case5Coordinates_of_block 57 0 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 57) 4 4 = true :=
  case5Coordinates_of_block 57 4 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 57) 8 4 = true :=
  case5Coordinates_of_block 57 8 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 57) 12 4 = true :=
  case5Coordinates_of_block 57 12 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 57) 16 4 = true :=
  case5Coordinates_of_block 57 16 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 57) 20 4 = true :=
  case5Coordinates_of_block 57 20 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 57) 24 4 = true :=
  case5Coordinates_of_block 57 24 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 57) 28 4 = true :=
  case5Coordinates_of_block 57 28 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 57) 32 4 = true :=
  case5Coordinates_of_block 57 32 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 57) 36 4 = true :=
  case5Coordinates_of_block 57 36 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 57) 40 4 = true :=
  case5Coordinates_of_block 57 40 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 57) 44 4 = true :=
  case5Coordinates_of_block 57 44 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 57) 48 4 = true :=
  case5Coordinates_of_block 57 48 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 57) 52 4 = true :=
  case5Coordinates_of_block 57 52 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 57) 56 4 = true :=
  case5Coordinates_of_block 57 56 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 57) 60 4 = true :=
  case5Coordinates_of_block 57 60 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 57) 64 4 = true :=
  case5Coordinates_of_block 57 64 4 case5Block57FastCheck (by decide)

theorem case5Block57CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 57) 68 2 = true :=
  case5Coordinates_of_block 57 68 2 case5Block57FastCheck (by decide)

theorem case5Block57CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 4 4 case5Block57CoordChunk0 case5Block57CoordChunk1

theorem case5Block57CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 8 4 case5Block57CoordinatesPrefix8 case5Block57CoordChunk2

theorem case5Block57CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 12 4 case5Block57CoordinatesPrefix12 case5Block57CoordChunk3

theorem case5Block57CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 16 4 case5Block57CoordinatesPrefix16 case5Block57CoordChunk4

theorem case5Block57CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 20 4 case5Block57CoordinatesPrefix20 case5Block57CoordChunk5

theorem case5Block57CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 24 4 case5Block57CoordinatesPrefix24 case5Block57CoordChunk6

theorem case5Block57CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 28 4 case5Block57CoordinatesPrefix28 case5Block57CoordChunk7

theorem case5Block57CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 32 4 case5Block57CoordinatesPrefix32 case5Block57CoordChunk8

theorem case5Block57CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 36 4 case5Block57CoordinatesPrefix36 case5Block57CoordChunk9

theorem case5Block57CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 40 4 case5Block57CoordinatesPrefix40 case5Block57CoordChunk10

theorem case5Block57CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 44 4 case5Block57CoordinatesPrefix44 case5Block57CoordChunk11

theorem case5Block57CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 48 4 case5Block57CoordinatesPrefix48 case5Block57CoordChunk12

theorem case5Block57CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 52 4 case5Block57CoordinatesPrefix52 case5Block57CoordChunk13

theorem case5Block57CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 56 4 case5Block57CoordinatesPrefix56 case5Block57CoordChunk14

theorem case5Block57CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 60 4 case5Block57CoordinatesPrefix60 case5Block57CoordChunk15

theorem case5Block57CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 64 4 case5Block57CoordinatesPrefix64 case5Block57CoordChunk16

theorem case5Block57Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 57) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 57) 0 68 2 case5Block57CoordinatesPrefix68 case5Block57CoordChunk17

theorem case5Block57CacheLength :
    (case5LookupBlock case5BlockCache 57).length = 70 := by decide

theorem case5BlockChunk57 : case5RangeCheck case5BlockOk 57 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 57 case5Block57CacheLength case5Block57Coordinates)

private theorem case5Block58FastCheck : case5BlockOk 58 = true :=
  case5FastBlock_sound 58 (by decide +kernel)

theorem case5Block58CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 4 = true :=
  case5Coordinates_of_block 58 0 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 58) 4 4 = true :=
  case5Coordinates_of_block 58 4 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 58) 8 4 = true :=
  case5Coordinates_of_block 58 8 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 58) 12 4 = true :=
  case5Coordinates_of_block 58 12 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 58) 16 4 = true :=
  case5Coordinates_of_block 58 16 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 58) 20 4 = true :=
  case5Coordinates_of_block 58 20 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 58) 24 4 = true :=
  case5Coordinates_of_block 58 24 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 58) 28 4 = true :=
  case5Coordinates_of_block 58 28 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 58) 32 4 = true :=
  case5Coordinates_of_block 58 32 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 58) 36 4 = true :=
  case5Coordinates_of_block 58 36 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 58) 40 4 = true :=
  case5Coordinates_of_block 58 40 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 58) 44 4 = true :=
  case5Coordinates_of_block 58 44 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 58) 48 4 = true :=
  case5Coordinates_of_block 58 48 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 58) 52 4 = true :=
  case5Coordinates_of_block 58 52 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 58) 56 4 = true :=
  case5Coordinates_of_block 58 56 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 58) 60 4 = true :=
  case5Coordinates_of_block 58 60 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 58) 64 4 = true :=
  case5Coordinates_of_block 58 64 4 case5Block58FastCheck (by decide)

theorem case5Block58CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 58) 68 2 = true :=
  case5Coordinates_of_block 58 68 2 case5Block58FastCheck (by decide)

theorem case5Block58CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 4 4 case5Block58CoordChunk0 case5Block58CoordChunk1

theorem case5Block58CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 8 4 case5Block58CoordinatesPrefix8 case5Block58CoordChunk2

theorem case5Block58CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 12 4 case5Block58CoordinatesPrefix12 case5Block58CoordChunk3

theorem case5Block58CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 16 4 case5Block58CoordinatesPrefix16 case5Block58CoordChunk4

theorem case5Block58CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 20 4 case5Block58CoordinatesPrefix20 case5Block58CoordChunk5

theorem case5Block58CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 24 4 case5Block58CoordinatesPrefix24 case5Block58CoordChunk6

theorem case5Block58CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 28 4 case5Block58CoordinatesPrefix28 case5Block58CoordChunk7

theorem case5Block58CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 32 4 case5Block58CoordinatesPrefix32 case5Block58CoordChunk8

theorem case5Block58CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 36 4 case5Block58CoordinatesPrefix36 case5Block58CoordChunk9

theorem case5Block58CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 40 4 case5Block58CoordinatesPrefix40 case5Block58CoordChunk10

theorem case5Block58CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 44 4 case5Block58CoordinatesPrefix44 case5Block58CoordChunk11

theorem case5Block58CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 48 4 case5Block58CoordinatesPrefix48 case5Block58CoordChunk12

theorem case5Block58CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 52 4 case5Block58CoordinatesPrefix52 case5Block58CoordChunk13

theorem case5Block58CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 56 4 case5Block58CoordinatesPrefix56 case5Block58CoordChunk14

theorem case5Block58CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 60 4 case5Block58CoordinatesPrefix60 case5Block58CoordChunk15

theorem case5Block58CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 64 4 case5Block58CoordinatesPrefix64 case5Block58CoordChunk16

theorem case5Block58Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 58) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 58) 0 68 2 case5Block58CoordinatesPrefix68 case5Block58CoordChunk17

theorem case5Block58CacheLength :
    (case5LookupBlock case5BlockCache 58).length = 70 := by decide

theorem case5BlockChunk58 : case5RangeCheck case5BlockOk 58 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 58 case5Block58CacheLength case5Block58Coordinates)

private theorem case5Block59FastCheck : case5BlockOk 59 = true :=
  case5FastBlock_sound 59 (by decide +kernel)

theorem case5Block59CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 4 = true :=
  case5Coordinates_of_block 59 0 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 59) 4 4 = true :=
  case5Coordinates_of_block 59 4 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 59) 8 4 = true :=
  case5Coordinates_of_block 59 8 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 59) 12 4 = true :=
  case5Coordinates_of_block 59 12 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 59) 16 4 = true :=
  case5Coordinates_of_block 59 16 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 59) 20 4 = true :=
  case5Coordinates_of_block 59 20 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 59) 24 4 = true :=
  case5Coordinates_of_block 59 24 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 59) 28 4 = true :=
  case5Coordinates_of_block 59 28 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 59) 32 4 = true :=
  case5Coordinates_of_block 59 32 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 59) 36 4 = true :=
  case5Coordinates_of_block 59 36 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 59) 40 4 = true :=
  case5Coordinates_of_block 59 40 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 59) 44 4 = true :=
  case5Coordinates_of_block 59 44 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 59) 48 4 = true :=
  case5Coordinates_of_block 59 48 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 59) 52 4 = true :=
  case5Coordinates_of_block 59 52 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 59) 56 4 = true :=
  case5Coordinates_of_block 59 56 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 59) 60 4 = true :=
  case5Coordinates_of_block 59 60 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 59) 64 4 = true :=
  case5Coordinates_of_block 59 64 4 case5Block59FastCheck (by decide)

theorem case5Block59CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 59) 68 2 = true :=
  case5Coordinates_of_block 59 68 2 case5Block59FastCheck (by decide)

theorem case5Block59CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 4 4 case5Block59CoordChunk0 case5Block59CoordChunk1

theorem case5Block59CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 8 4 case5Block59CoordinatesPrefix8 case5Block59CoordChunk2

theorem case5Block59CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 12 4 case5Block59CoordinatesPrefix12 case5Block59CoordChunk3

theorem case5Block59CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 16 4 case5Block59CoordinatesPrefix16 case5Block59CoordChunk4

theorem case5Block59CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 20 4 case5Block59CoordinatesPrefix20 case5Block59CoordChunk5

theorem case5Block59CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 24 4 case5Block59CoordinatesPrefix24 case5Block59CoordChunk6

theorem case5Block59CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 28 4 case5Block59CoordinatesPrefix28 case5Block59CoordChunk7

theorem case5Block59CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 32 4 case5Block59CoordinatesPrefix32 case5Block59CoordChunk8

theorem case5Block59CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 36 4 case5Block59CoordinatesPrefix36 case5Block59CoordChunk9

theorem case5Block59CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 40 4 case5Block59CoordinatesPrefix40 case5Block59CoordChunk10

theorem case5Block59CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 44 4 case5Block59CoordinatesPrefix44 case5Block59CoordChunk11

theorem case5Block59CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 48 4 case5Block59CoordinatesPrefix48 case5Block59CoordChunk12

theorem case5Block59CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 52 4 case5Block59CoordinatesPrefix52 case5Block59CoordChunk13

theorem case5Block59CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 56 4 case5Block59CoordinatesPrefix56 case5Block59CoordChunk14

theorem case5Block59CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 60 4 case5Block59CoordinatesPrefix60 case5Block59CoordChunk15

theorem case5Block59CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 64 4 case5Block59CoordinatesPrefix64 case5Block59CoordChunk16

theorem case5Block59Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 59) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 59) 0 68 2 case5Block59CoordinatesPrefix68 case5Block59CoordChunk17

theorem case5Block59CacheLength :
    (case5LookupBlock case5BlockCache 59).length = 70 := by decide

theorem case5BlockChunk59 : case5RangeCheck case5BlockOk 59 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 59 case5Block59CacheLength case5Block59Coordinates)

end Conjectures.Erdos.P931.FourThree
