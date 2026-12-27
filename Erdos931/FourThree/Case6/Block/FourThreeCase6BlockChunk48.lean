module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block48FastCheck : case6BlockOk 48 = true :=
  case6FastBlock_sound 48 (by decide +kernel)

theorem case6Block48CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 4 = true :=
  case6Coordinates_of_block 48 0 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 48) 4 4 = true :=
  case6Coordinates_of_block 48 4 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 48) 8 4 = true :=
  case6Coordinates_of_block 48 8 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 48) 12 4 = true :=
  case6Coordinates_of_block 48 12 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 48) 16 4 = true :=
  case6Coordinates_of_block 48 16 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 48) 20 4 = true :=
  case6Coordinates_of_block 48 20 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 48) 24 4 = true :=
  case6Coordinates_of_block 48 24 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 48) 28 4 = true :=
  case6Coordinates_of_block 48 28 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 48) 32 4 = true :=
  case6Coordinates_of_block 48 32 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 48) 36 4 = true :=
  case6Coordinates_of_block 48 36 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 48) 40 4 = true :=
  case6Coordinates_of_block 48 40 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 48) 44 4 = true :=
  case6Coordinates_of_block 48 44 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 48) 48 4 = true :=
  case6Coordinates_of_block 48 48 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 48) 52 4 = true :=
  case6Coordinates_of_block 48 52 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 48) 56 4 = true :=
  case6Coordinates_of_block 48 56 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 48) 60 4 = true :=
  case6Coordinates_of_block 48 60 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 48) 64 4 = true :=
  case6Coordinates_of_block 48 64 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 48) 68 4 = true :=
  case6Coordinates_of_block 48 68 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 48) 72 4 = true :=
  case6Coordinates_of_block 48 72 4 case6Block48FastCheck (by decide)

theorem case6Block48CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 48) 76 1 = true :=
  case6Coordinates_of_block 48 76 1 case6Block48FastCheck (by decide)

theorem case6Block48CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 4 4 case6Block48CoordChunk0 case6Block48CoordChunk1

theorem case6Block48CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 8 4 case6Block48CoordinatesPrefix8 case6Block48CoordChunk2

theorem case6Block48CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 12 4 case6Block48CoordinatesPrefix12 case6Block48CoordChunk3

theorem case6Block48CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 16 4 case6Block48CoordinatesPrefix16 case6Block48CoordChunk4

theorem case6Block48CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 20 4 case6Block48CoordinatesPrefix20 case6Block48CoordChunk5

theorem case6Block48CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 24 4 case6Block48CoordinatesPrefix24 case6Block48CoordChunk6

theorem case6Block48CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 28 4 case6Block48CoordinatesPrefix28 case6Block48CoordChunk7

theorem case6Block48CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 32 4 case6Block48CoordinatesPrefix32 case6Block48CoordChunk8

theorem case6Block48CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 36 4 case6Block48CoordinatesPrefix36 case6Block48CoordChunk9

theorem case6Block48CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 40 4 case6Block48CoordinatesPrefix40 case6Block48CoordChunk10

theorem case6Block48CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 44 4 case6Block48CoordinatesPrefix44 case6Block48CoordChunk11

theorem case6Block48CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 48 4 case6Block48CoordinatesPrefix48 case6Block48CoordChunk12

theorem case6Block48CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 52 4 case6Block48CoordinatesPrefix52 case6Block48CoordChunk13

theorem case6Block48CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 56 4 case6Block48CoordinatesPrefix56 case6Block48CoordChunk14

theorem case6Block48CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 60 4 case6Block48CoordinatesPrefix60 case6Block48CoordChunk15

theorem case6Block48CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 64 4 case6Block48CoordinatesPrefix64 case6Block48CoordChunk16

theorem case6Block48CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 68 4 case6Block48CoordinatesPrefix68 case6Block48CoordChunk17

theorem case6Block48CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 72 4 case6Block48CoordinatesPrefix72 case6Block48CoordChunk18

theorem case6Block48Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 76 1 case6Block48CoordinatesPrefix76 case6Block48CoordChunk19

theorem case6Block48CacheLength :
    (case6LookupBlock case6BlockCache 48).length = 77 := by decide

theorem case6BlockChunk48 : case6RangeCheck case6BlockOk 48 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 48 case6Block48CacheLength case6Block48Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block49FastCheck : case6BlockOk 49 = true :=
  case6FastBlock_sound 49 (by decide +kernel)

theorem case6Block49CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 4 = true :=
  case6Coordinates_of_block 49 0 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 49) 4 4 = true :=
  case6Coordinates_of_block 49 4 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 49) 8 4 = true :=
  case6Coordinates_of_block 49 8 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 49) 12 4 = true :=
  case6Coordinates_of_block 49 12 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 49) 16 4 = true :=
  case6Coordinates_of_block 49 16 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 49) 20 4 = true :=
  case6Coordinates_of_block 49 20 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 49) 24 4 = true :=
  case6Coordinates_of_block 49 24 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 49) 28 4 = true :=
  case6Coordinates_of_block 49 28 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 49) 32 4 = true :=
  case6Coordinates_of_block 49 32 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 49) 36 4 = true :=
  case6Coordinates_of_block 49 36 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 49) 40 4 = true :=
  case6Coordinates_of_block 49 40 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 49) 44 4 = true :=
  case6Coordinates_of_block 49 44 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 49) 48 4 = true :=
  case6Coordinates_of_block 49 48 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 49) 52 4 = true :=
  case6Coordinates_of_block 49 52 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 49) 56 4 = true :=
  case6Coordinates_of_block 49 56 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 49) 60 4 = true :=
  case6Coordinates_of_block 49 60 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 49) 64 4 = true :=
  case6Coordinates_of_block 49 64 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 49) 68 4 = true :=
  case6Coordinates_of_block 49 68 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 49) 72 4 = true :=
  case6Coordinates_of_block 49 72 4 case6Block49FastCheck (by decide)

theorem case6Block49CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 49) 76 1 = true :=
  case6Coordinates_of_block 49 76 1 case6Block49FastCheck (by decide)

theorem case6Block49CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 4 4 case6Block49CoordChunk0 case6Block49CoordChunk1

theorem case6Block49CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 8 4 case6Block49CoordinatesPrefix8 case6Block49CoordChunk2

theorem case6Block49CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 12 4 case6Block49CoordinatesPrefix12 case6Block49CoordChunk3

theorem case6Block49CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 16 4 case6Block49CoordinatesPrefix16 case6Block49CoordChunk4

theorem case6Block49CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 20 4 case6Block49CoordinatesPrefix20 case6Block49CoordChunk5

theorem case6Block49CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 24 4 case6Block49CoordinatesPrefix24 case6Block49CoordChunk6

theorem case6Block49CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 28 4 case6Block49CoordinatesPrefix28 case6Block49CoordChunk7

theorem case6Block49CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 32 4 case6Block49CoordinatesPrefix32 case6Block49CoordChunk8

theorem case6Block49CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 36 4 case6Block49CoordinatesPrefix36 case6Block49CoordChunk9

theorem case6Block49CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 40 4 case6Block49CoordinatesPrefix40 case6Block49CoordChunk10

theorem case6Block49CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 44 4 case6Block49CoordinatesPrefix44 case6Block49CoordChunk11

theorem case6Block49CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 48 4 case6Block49CoordinatesPrefix48 case6Block49CoordChunk12

theorem case6Block49CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 52 4 case6Block49CoordinatesPrefix52 case6Block49CoordChunk13

theorem case6Block49CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 56 4 case6Block49CoordinatesPrefix56 case6Block49CoordChunk14

theorem case6Block49CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 60 4 case6Block49CoordinatesPrefix60 case6Block49CoordChunk15

theorem case6Block49CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 64 4 case6Block49CoordinatesPrefix64 case6Block49CoordChunk16

theorem case6Block49CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 68 4 case6Block49CoordinatesPrefix68 case6Block49CoordChunk17

theorem case6Block49CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 72 4 case6Block49CoordinatesPrefix72 case6Block49CoordChunk18

theorem case6Block49Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 76 1 case6Block49CoordinatesPrefix76 case6Block49CoordChunk19

theorem case6Block49CacheLength :
    (case6LookupBlock case6BlockCache 49).length = 77 := by decide

theorem case6BlockChunk49 : case6RangeCheck case6BlockOk 49 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 49 case6Block49CacheLength case6Block49Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block50FastCheck : case6BlockOk 50 = true :=
  case6FastBlock_sound 50 (by decide +kernel)

theorem case6Block50CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 4 = true :=
  case6Coordinates_of_block 50 0 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 50) 4 4 = true :=
  case6Coordinates_of_block 50 4 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 50) 8 4 = true :=
  case6Coordinates_of_block 50 8 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 50) 12 4 = true :=
  case6Coordinates_of_block 50 12 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 50) 16 4 = true :=
  case6Coordinates_of_block 50 16 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 50) 20 4 = true :=
  case6Coordinates_of_block 50 20 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 50) 24 4 = true :=
  case6Coordinates_of_block 50 24 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 50) 28 4 = true :=
  case6Coordinates_of_block 50 28 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 50) 32 4 = true :=
  case6Coordinates_of_block 50 32 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 50) 36 4 = true :=
  case6Coordinates_of_block 50 36 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 50) 40 4 = true :=
  case6Coordinates_of_block 50 40 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 50) 44 4 = true :=
  case6Coordinates_of_block 50 44 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 50) 48 4 = true :=
  case6Coordinates_of_block 50 48 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 50) 52 4 = true :=
  case6Coordinates_of_block 50 52 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 50) 56 4 = true :=
  case6Coordinates_of_block 50 56 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 50) 60 4 = true :=
  case6Coordinates_of_block 50 60 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 50) 64 4 = true :=
  case6Coordinates_of_block 50 64 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 50) 68 4 = true :=
  case6Coordinates_of_block 50 68 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 50) 72 4 = true :=
  case6Coordinates_of_block 50 72 4 case6Block50FastCheck (by decide)

theorem case6Block50CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 50) 76 1 = true :=
  case6Coordinates_of_block 50 76 1 case6Block50FastCheck (by decide)

theorem case6Block50CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 4 4 case6Block50CoordChunk0 case6Block50CoordChunk1

theorem case6Block50CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 8 4 case6Block50CoordinatesPrefix8 case6Block50CoordChunk2

theorem case6Block50CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 12 4 case6Block50CoordinatesPrefix12 case6Block50CoordChunk3

theorem case6Block50CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 16 4 case6Block50CoordinatesPrefix16 case6Block50CoordChunk4

theorem case6Block50CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 20 4 case6Block50CoordinatesPrefix20 case6Block50CoordChunk5

theorem case6Block50CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 24 4 case6Block50CoordinatesPrefix24 case6Block50CoordChunk6

theorem case6Block50CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 28 4 case6Block50CoordinatesPrefix28 case6Block50CoordChunk7

theorem case6Block50CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 32 4 case6Block50CoordinatesPrefix32 case6Block50CoordChunk8

theorem case6Block50CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 36 4 case6Block50CoordinatesPrefix36 case6Block50CoordChunk9

theorem case6Block50CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 40 4 case6Block50CoordinatesPrefix40 case6Block50CoordChunk10

theorem case6Block50CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 44 4 case6Block50CoordinatesPrefix44 case6Block50CoordChunk11

theorem case6Block50CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 48 4 case6Block50CoordinatesPrefix48 case6Block50CoordChunk12

theorem case6Block50CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 52 4 case6Block50CoordinatesPrefix52 case6Block50CoordChunk13

theorem case6Block50CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 56 4 case6Block50CoordinatesPrefix56 case6Block50CoordChunk14

theorem case6Block50CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 60 4 case6Block50CoordinatesPrefix60 case6Block50CoordChunk15

theorem case6Block50CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 64 4 case6Block50CoordinatesPrefix64 case6Block50CoordChunk16

theorem case6Block50CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 68 4 case6Block50CoordinatesPrefix68 case6Block50CoordChunk17

theorem case6Block50CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 72 4 case6Block50CoordinatesPrefix72 case6Block50CoordChunk18

theorem case6Block50Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 76 1 case6Block50CoordinatesPrefix76 case6Block50CoordChunk19

theorem case6Block50CacheLength :
    (case6LookupBlock case6BlockCache 50).length = 77 := by decide

theorem case6BlockChunk50 : case6RangeCheck case6BlockOk 50 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 50 case6Block50CacheLength case6Block50Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block51FastCheck : case6BlockOk 51 = true :=
  case6FastBlock_sound 51 (by decide +kernel)

theorem case6Block51CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 4 = true :=
  case6Coordinates_of_block 51 0 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 51) 4 4 = true :=
  case6Coordinates_of_block 51 4 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 51) 8 4 = true :=
  case6Coordinates_of_block 51 8 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 51) 12 4 = true :=
  case6Coordinates_of_block 51 12 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 51) 16 4 = true :=
  case6Coordinates_of_block 51 16 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 51) 20 4 = true :=
  case6Coordinates_of_block 51 20 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 51) 24 4 = true :=
  case6Coordinates_of_block 51 24 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 51) 28 4 = true :=
  case6Coordinates_of_block 51 28 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 51) 32 4 = true :=
  case6Coordinates_of_block 51 32 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 51) 36 4 = true :=
  case6Coordinates_of_block 51 36 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 51) 40 4 = true :=
  case6Coordinates_of_block 51 40 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 51) 44 4 = true :=
  case6Coordinates_of_block 51 44 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 51) 48 4 = true :=
  case6Coordinates_of_block 51 48 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 51) 52 4 = true :=
  case6Coordinates_of_block 51 52 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 51) 56 4 = true :=
  case6Coordinates_of_block 51 56 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 51) 60 4 = true :=
  case6Coordinates_of_block 51 60 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 51) 64 4 = true :=
  case6Coordinates_of_block 51 64 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 51) 68 4 = true :=
  case6Coordinates_of_block 51 68 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 51) 72 4 = true :=
  case6Coordinates_of_block 51 72 4 case6Block51FastCheck (by decide)

theorem case6Block51CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 51) 76 1 = true :=
  case6Coordinates_of_block 51 76 1 case6Block51FastCheck (by decide)

theorem case6Block51CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 4 4 case6Block51CoordChunk0 case6Block51CoordChunk1

theorem case6Block51CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 8 4 case6Block51CoordinatesPrefix8 case6Block51CoordChunk2

theorem case6Block51CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 12 4 case6Block51CoordinatesPrefix12 case6Block51CoordChunk3

theorem case6Block51CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 16 4 case6Block51CoordinatesPrefix16 case6Block51CoordChunk4

theorem case6Block51CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 20 4 case6Block51CoordinatesPrefix20 case6Block51CoordChunk5

theorem case6Block51CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 24 4 case6Block51CoordinatesPrefix24 case6Block51CoordChunk6

theorem case6Block51CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 28 4 case6Block51CoordinatesPrefix28 case6Block51CoordChunk7

theorem case6Block51CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 32 4 case6Block51CoordinatesPrefix32 case6Block51CoordChunk8

theorem case6Block51CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 36 4 case6Block51CoordinatesPrefix36 case6Block51CoordChunk9

theorem case6Block51CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 40 4 case6Block51CoordinatesPrefix40 case6Block51CoordChunk10

theorem case6Block51CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 44 4 case6Block51CoordinatesPrefix44 case6Block51CoordChunk11

theorem case6Block51CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 48 4 case6Block51CoordinatesPrefix48 case6Block51CoordChunk12

theorem case6Block51CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 52 4 case6Block51CoordinatesPrefix52 case6Block51CoordChunk13

theorem case6Block51CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 56 4 case6Block51CoordinatesPrefix56 case6Block51CoordChunk14

theorem case6Block51CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 60 4 case6Block51CoordinatesPrefix60 case6Block51CoordChunk15

theorem case6Block51CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 64 4 case6Block51CoordinatesPrefix64 case6Block51CoordChunk16

theorem case6Block51CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 68 4 case6Block51CoordinatesPrefix68 case6Block51CoordChunk17

theorem case6Block51CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 72 4 case6Block51CoordinatesPrefix72 case6Block51CoordChunk18

theorem case6Block51Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 76 1 case6Block51CoordinatesPrefix76 case6Block51CoordChunk19

theorem case6Block51CacheLength :
    (case6LookupBlock case6BlockCache 51).length = 77 := by decide

theorem case6BlockChunk51 : case6RangeCheck case6BlockOk 51 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 51 case6Block51CacheLength case6Block51Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block52FastCheck : case6BlockOk 52 = true :=
  case6FastBlock_sound 52 (by decide +kernel)

theorem case6Block52CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 4 = true :=
  case6Coordinates_of_block 52 0 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 52) 4 4 = true :=
  case6Coordinates_of_block 52 4 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 52) 8 4 = true :=
  case6Coordinates_of_block 52 8 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 52) 12 4 = true :=
  case6Coordinates_of_block 52 12 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 52) 16 4 = true :=
  case6Coordinates_of_block 52 16 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 52) 20 4 = true :=
  case6Coordinates_of_block 52 20 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 52) 24 4 = true :=
  case6Coordinates_of_block 52 24 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 52) 28 4 = true :=
  case6Coordinates_of_block 52 28 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 52) 32 4 = true :=
  case6Coordinates_of_block 52 32 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 52) 36 4 = true :=
  case6Coordinates_of_block 52 36 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 52) 40 4 = true :=
  case6Coordinates_of_block 52 40 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 52) 44 4 = true :=
  case6Coordinates_of_block 52 44 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 52) 48 4 = true :=
  case6Coordinates_of_block 52 48 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 52) 52 4 = true :=
  case6Coordinates_of_block 52 52 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 52) 56 4 = true :=
  case6Coordinates_of_block 52 56 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 52) 60 4 = true :=
  case6Coordinates_of_block 52 60 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 52) 64 4 = true :=
  case6Coordinates_of_block 52 64 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 52) 68 4 = true :=
  case6Coordinates_of_block 52 68 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 52) 72 4 = true :=
  case6Coordinates_of_block 52 72 4 case6Block52FastCheck (by decide)

theorem case6Block52CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 52) 76 1 = true :=
  case6Coordinates_of_block 52 76 1 case6Block52FastCheck (by decide)

theorem case6Block52CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 4 4 case6Block52CoordChunk0 case6Block52CoordChunk1

theorem case6Block52CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 8 4 case6Block52CoordinatesPrefix8 case6Block52CoordChunk2

theorem case6Block52CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 12 4 case6Block52CoordinatesPrefix12 case6Block52CoordChunk3

theorem case6Block52CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 16 4 case6Block52CoordinatesPrefix16 case6Block52CoordChunk4

theorem case6Block52CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 20 4 case6Block52CoordinatesPrefix20 case6Block52CoordChunk5

theorem case6Block52CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 24 4 case6Block52CoordinatesPrefix24 case6Block52CoordChunk6

theorem case6Block52CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 28 4 case6Block52CoordinatesPrefix28 case6Block52CoordChunk7

theorem case6Block52CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 32 4 case6Block52CoordinatesPrefix32 case6Block52CoordChunk8

theorem case6Block52CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 36 4 case6Block52CoordinatesPrefix36 case6Block52CoordChunk9

theorem case6Block52CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 40 4 case6Block52CoordinatesPrefix40 case6Block52CoordChunk10

theorem case6Block52CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 44 4 case6Block52CoordinatesPrefix44 case6Block52CoordChunk11

theorem case6Block52CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 48 4 case6Block52CoordinatesPrefix48 case6Block52CoordChunk12

theorem case6Block52CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 52 4 case6Block52CoordinatesPrefix52 case6Block52CoordChunk13

theorem case6Block52CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 56 4 case6Block52CoordinatesPrefix56 case6Block52CoordChunk14

theorem case6Block52CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 60 4 case6Block52CoordinatesPrefix60 case6Block52CoordChunk15

theorem case6Block52CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 64 4 case6Block52CoordinatesPrefix64 case6Block52CoordChunk16

theorem case6Block52CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 68 4 case6Block52CoordinatesPrefix68 case6Block52CoordChunk17

theorem case6Block52CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 72 4 case6Block52CoordinatesPrefix72 case6Block52CoordChunk18

theorem case6Block52Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 76 1 case6Block52CoordinatesPrefix76 case6Block52CoordChunk19

theorem case6Block52CacheLength :
    (case6LookupBlock case6BlockCache 52).length = 77 := by decide

theorem case6BlockChunk52 : case6RangeCheck case6BlockOk 52 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 52 case6Block52CacheLength case6Block52Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block53FastCheck : case6BlockOk 53 = true :=
  case6FastBlock_sound 53 (by decide +kernel)

theorem case6Block53CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 4 = true :=
  case6Coordinates_of_block 53 0 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 53) 4 4 = true :=
  case6Coordinates_of_block 53 4 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 53) 8 4 = true :=
  case6Coordinates_of_block 53 8 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 53) 12 4 = true :=
  case6Coordinates_of_block 53 12 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 53) 16 4 = true :=
  case6Coordinates_of_block 53 16 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 53) 20 4 = true :=
  case6Coordinates_of_block 53 20 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 53) 24 4 = true :=
  case6Coordinates_of_block 53 24 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 53) 28 4 = true :=
  case6Coordinates_of_block 53 28 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 53) 32 4 = true :=
  case6Coordinates_of_block 53 32 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 53) 36 4 = true :=
  case6Coordinates_of_block 53 36 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 53) 40 4 = true :=
  case6Coordinates_of_block 53 40 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 53) 44 4 = true :=
  case6Coordinates_of_block 53 44 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 53) 48 4 = true :=
  case6Coordinates_of_block 53 48 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 53) 52 4 = true :=
  case6Coordinates_of_block 53 52 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 53) 56 4 = true :=
  case6Coordinates_of_block 53 56 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 53) 60 4 = true :=
  case6Coordinates_of_block 53 60 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 53) 64 4 = true :=
  case6Coordinates_of_block 53 64 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 53) 68 4 = true :=
  case6Coordinates_of_block 53 68 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 53) 72 4 = true :=
  case6Coordinates_of_block 53 72 4 case6Block53FastCheck (by decide)

theorem case6Block53CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 53) 76 1 = true :=
  case6Coordinates_of_block 53 76 1 case6Block53FastCheck (by decide)

theorem case6Block53CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 4 4 case6Block53CoordChunk0 case6Block53CoordChunk1

theorem case6Block53CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 8 4 case6Block53CoordinatesPrefix8 case6Block53CoordChunk2

theorem case6Block53CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 12 4 case6Block53CoordinatesPrefix12 case6Block53CoordChunk3

theorem case6Block53CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 16 4 case6Block53CoordinatesPrefix16 case6Block53CoordChunk4

theorem case6Block53CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 20 4 case6Block53CoordinatesPrefix20 case6Block53CoordChunk5

theorem case6Block53CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 24 4 case6Block53CoordinatesPrefix24 case6Block53CoordChunk6

theorem case6Block53CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 28 4 case6Block53CoordinatesPrefix28 case6Block53CoordChunk7

theorem case6Block53CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 32 4 case6Block53CoordinatesPrefix32 case6Block53CoordChunk8

theorem case6Block53CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 36 4 case6Block53CoordinatesPrefix36 case6Block53CoordChunk9

theorem case6Block53CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 40 4 case6Block53CoordinatesPrefix40 case6Block53CoordChunk10

theorem case6Block53CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 44 4 case6Block53CoordinatesPrefix44 case6Block53CoordChunk11

theorem case6Block53CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 48 4 case6Block53CoordinatesPrefix48 case6Block53CoordChunk12

theorem case6Block53CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 52 4 case6Block53CoordinatesPrefix52 case6Block53CoordChunk13

theorem case6Block53CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 56 4 case6Block53CoordinatesPrefix56 case6Block53CoordChunk14

theorem case6Block53CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 60 4 case6Block53CoordinatesPrefix60 case6Block53CoordChunk15

theorem case6Block53CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 64 4 case6Block53CoordinatesPrefix64 case6Block53CoordChunk16

theorem case6Block53CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 68 4 case6Block53CoordinatesPrefix68 case6Block53CoordChunk17

theorem case6Block53CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 72 4 case6Block53CoordinatesPrefix72 case6Block53CoordChunk18

theorem case6Block53Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 76 1 case6Block53CoordinatesPrefix76 case6Block53CoordChunk19

theorem case6Block53CacheLength :
    (case6LookupBlock case6BlockCache 53).length = 77 := by decide

theorem case6BlockChunk53 : case6RangeCheck case6BlockOk 53 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 53 case6Block53CacheLength case6Block53Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block54FastCheck : case6BlockOk 54 = true :=
  case6FastBlock_sound 54 (by decide +kernel)

theorem case6Block54CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 4 = true :=
  case6Coordinates_of_block 54 0 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 54) 4 4 = true :=
  case6Coordinates_of_block 54 4 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 54) 8 4 = true :=
  case6Coordinates_of_block 54 8 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 54) 12 4 = true :=
  case6Coordinates_of_block 54 12 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 54) 16 4 = true :=
  case6Coordinates_of_block 54 16 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 54) 20 4 = true :=
  case6Coordinates_of_block 54 20 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 54) 24 4 = true :=
  case6Coordinates_of_block 54 24 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 54) 28 4 = true :=
  case6Coordinates_of_block 54 28 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 54) 32 4 = true :=
  case6Coordinates_of_block 54 32 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 54) 36 4 = true :=
  case6Coordinates_of_block 54 36 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 54) 40 4 = true :=
  case6Coordinates_of_block 54 40 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 54) 44 4 = true :=
  case6Coordinates_of_block 54 44 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 54) 48 4 = true :=
  case6Coordinates_of_block 54 48 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 54) 52 4 = true :=
  case6Coordinates_of_block 54 52 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 54) 56 4 = true :=
  case6Coordinates_of_block 54 56 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 54) 60 4 = true :=
  case6Coordinates_of_block 54 60 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 54) 64 4 = true :=
  case6Coordinates_of_block 54 64 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 54) 68 4 = true :=
  case6Coordinates_of_block 54 68 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 54) 72 4 = true :=
  case6Coordinates_of_block 54 72 4 case6Block54FastCheck (by decide)

theorem case6Block54CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 54) 76 1 = true :=
  case6Coordinates_of_block 54 76 1 case6Block54FastCheck (by decide)

theorem case6Block54CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 4 4 case6Block54CoordChunk0 case6Block54CoordChunk1

theorem case6Block54CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 8 4 case6Block54CoordinatesPrefix8 case6Block54CoordChunk2

theorem case6Block54CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 12 4 case6Block54CoordinatesPrefix12 case6Block54CoordChunk3

theorem case6Block54CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 16 4 case6Block54CoordinatesPrefix16 case6Block54CoordChunk4

theorem case6Block54CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 20 4 case6Block54CoordinatesPrefix20 case6Block54CoordChunk5

theorem case6Block54CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 24 4 case6Block54CoordinatesPrefix24 case6Block54CoordChunk6

theorem case6Block54CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 28 4 case6Block54CoordinatesPrefix28 case6Block54CoordChunk7

theorem case6Block54CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 32 4 case6Block54CoordinatesPrefix32 case6Block54CoordChunk8

theorem case6Block54CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 36 4 case6Block54CoordinatesPrefix36 case6Block54CoordChunk9

theorem case6Block54CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 40 4 case6Block54CoordinatesPrefix40 case6Block54CoordChunk10

theorem case6Block54CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 44 4 case6Block54CoordinatesPrefix44 case6Block54CoordChunk11

theorem case6Block54CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 48 4 case6Block54CoordinatesPrefix48 case6Block54CoordChunk12

theorem case6Block54CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 52 4 case6Block54CoordinatesPrefix52 case6Block54CoordChunk13

theorem case6Block54CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 56 4 case6Block54CoordinatesPrefix56 case6Block54CoordChunk14

theorem case6Block54CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 60 4 case6Block54CoordinatesPrefix60 case6Block54CoordChunk15

theorem case6Block54CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 64 4 case6Block54CoordinatesPrefix64 case6Block54CoordChunk16

theorem case6Block54CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 68 4 case6Block54CoordinatesPrefix68 case6Block54CoordChunk17

theorem case6Block54CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 72 4 case6Block54CoordinatesPrefix72 case6Block54CoordChunk18

theorem case6Block54Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 76 1 case6Block54CoordinatesPrefix76 case6Block54CoordChunk19

theorem case6Block54CacheLength :
    (case6LookupBlock case6BlockCache 54).length = 77 := by decide

theorem case6BlockChunk54 : case6RangeCheck case6BlockOk 54 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 54 case6Block54CacheLength case6Block54Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block55FastCheck : case6BlockOk 55 = true :=
  case6FastBlock_sound 55 (by decide +kernel)

theorem case6Block55CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 4 = true :=
  case6Coordinates_of_block 55 0 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 55) 4 4 = true :=
  case6Coordinates_of_block 55 4 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 55) 8 4 = true :=
  case6Coordinates_of_block 55 8 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 55) 12 4 = true :=
  case6Coordinates_of_block 55 12 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 55) 16 4 = true :=
  case6Coordinates_of_block 55 16 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 55) 20 4 = true :=
  case6Coordinates_of_block 55 20 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 55) 24 4 = true :=
  case6Coordinates_of_block 55 24 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 55) 28 4 = true :=
  case6Coordinates_of_block 55 28 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 55) 32 4 = true :=
  case6Coordinates_of_block 55 32 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 55) 36 4 = true :=
  case6Coordinates_of_block 55 36 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 55) 40 4 = true :=
  case6Coordinates_of_block 55 40 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 55) 44 4 = true :=
  case6Coordinates_of_block 55 44 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 55) 48 4 = true :=
  case6Coordinates_of_block 55 48 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 55) 52 4 = true :=
  case6Coordinates_of_block 55 52 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 55) 56 4 = true :=
  case6Coordinates_of_block 55 56 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 55) 60 4 = true :=
  case6Coordinates_of_block 55 60 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 55) 64 4 = true :=
  case6Coordinates_of_block 55 64 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 55) 68 4 = true :=
  case6Coordinates_of_block 55 68 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 55) 72 4 = true :=
  case6Coordinates_of_block 55 72 4 case6Block55FastCheck (by decide)

theorem case6Block55CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 55) 76 1 = true :=
  case6Coordinates_of_block 55 76 1 case6Block55FastCheck (by decide)

theorem case6Block55CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 4 4 case6Block55CoordChunk0 case6Block55CoordChunk1

theorem case6Block55CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 8 4 case6Block55CoordinatesPrefix8 case6Block55CoordChunk2

theorem case6Block55CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 12 4 case6Block55CoordinatesPrefix12 case6Block55CoordChunk3

theorem case6Block55CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 16 4 case6Block55CoordinatesPrefix16 case6Block55CoordChunk4

theorem case6Block55CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 20 4 case6Block55CoordinatesPrefix20 case6Block55CoordChunk5

theorem case6Block55CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 24 4 case6Block55CoordinatesPrefix24 case6Block55CoordChunk6

theorem case6Block55CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 28 4 case6Block55CoordinatesPrefix28 case6Block55CoordChunk7

theorem case6Block55CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 32 4 case6Block55CoordinatesPrefix32 case6Block55CoordChunk8

theorem case6Block55CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 36 4 case6Block55CoordinatesPrefix36 case6Block55CoordChunk9

theorem case6Block55CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 40 4 case6Block55CoordinatesPrefix40 case6Block55CoordChunk10

theorem case6Block55CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 44 4 case6Block55CoordinatesPrefix44 case6Block55CoordChunk11

theorem case6Block55CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 48 4 case6Block55CoordinatesPrefix48 case6Block55CoordChunk12

theorem case6Block55CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 52 4 case6Block55CoordinatesPrefix52 case6Block55CoordChunk13

theorem case6Block55CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 56 4 case6Block55CoordinatesPrefix56 case6Block55CoordChunk14

theorem case6Block55CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 60 4 case6Block55CoordinatesPrefix60 case6Block55CoordChunk15

theorem case6Block55CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 64 4 case6Block55CoordinatesPrefix64 case6Block55CoordChunk16

theorem case6Block55CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 68 4 case6Block55CoordinatesPrefix68 case6Block55CoordChunk17

theorem case6Block55CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 72 4 case6Block55CoordinatesPrefix72 case6Block55CoordChunk18

theorem case6Block55Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 76 1 case6Block55CoordinatesPrefix76 case6Block55CoordChunk19

theorem case6Block55CacheLength :
    (case6LookupBlock case6BlockCache 55).length = 77 := by decide

theorem case6BlockChunk55 : case6RangeCheck case6BlockOk 55 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 55 case6Block55CacheLength case6Block55Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block56FastCheck : case6BlockOk 56 = true :=
  case6FastBlock_sound 56 (by decide +kernel)

theorem case6Block56CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 4 = true :=
  case6Coordinates_of_block 56 0 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 56) 4 4 = true :=
  case6Coordinates_of_block 56 4 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 56) 8 4 = true :=
  case6Coordinates_of_block 56 8 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 56) 12 4 = true :=
  case6Coordinates_of_block 56 12 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 56) 16 4 = true :=
  case6Coordinates_of_block 56 16 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 56) 20 4 = true :=
  case6Coordinates_of_block 56 20 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 56) 24 4 = true :=
  case6Coordinates_of_block 56 24 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 56) 28 4 = true :=
  case6Coordinates_of_block 56 28 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 56) 32 4 = true :=
  case6Coordinates_of_block 56 32 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 56) 36 4 = true :=
  case6Coordinates_of_block 56 36 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 56) 40 4 = true :=
  case6Coordinates_of_block 56 40 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 56) 44 4 = true :=
  case6Coordinates_of_block 56 44 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 56) 48 4 = true :=
  case6Coordinates_of_block 56 48 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 56) 52 4 = true :=
  case6Coordinates_of_block 56 52 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 56) 56 4 = true :=
  case6Coordinates_of_block 56 56 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 56) 60 4 = true :=
  case6Coordinates_of_block 56 60 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 56) 64 4 = true :=
  case6Coordinates_of_block 56 64 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 56) 68 4 = true :=
  case6Coordinates_of_block 56 68 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 56) 72 4 = true :=
  case6Coordinates_of_block 56 72 4 case6Block56FastCheck (by decide)

theorem case6Block56CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 56) 76 1 = true :=
  case6Coordinates_of_block 56 76 1 case6Block56FastCheck (by decide)

theorem case6Block56CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 4 4 case6Block56CoordChunk0 case6Block56CoordChunk1

theorem case6Block56CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 8 4 case6Block56CoordinatesPrefix8 case6Block56CoordChunk2

theorem case6Block56CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 12 4 case6Block56CoordinatesPrefix12 case6Block56CoordChunk3

theorem case6Block56CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 16 4 case6Block56CoordinatesPrefix16 case6Block56CoordChunk4

theorem case6Block56CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 20 4 case6Block56CoordinatesPrefix20 case6Block56CoordChunk5

theorem case6Block56CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 24 4 case6Block56CoordinatesPrefix24 case6Block56CoordChunk6

theorem case6Block56CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 28 4 case6Block56CoordinatesPrefix28 case6Block56CoordChunk7

theorem case6Block56CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 32 4 case6Block56CoordinatesPrefix32 case6Block56CoordChunk8

theorem case6Block56CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 36 4 case6Block56CoordinatesPrefix36 case6Block56CoordChunk9

theorem case6Block56CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 40 4 case6Block56CoordinatesPrefix40 case6Block56CoordChunk10

theorem case6Block56CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 44 4 case6Block56CoordinatesPrefix44 case6Block56CoordChunk11

theorem case6Block56CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 48 4 case6Block56CoordinatesPrefix48 case6Block56CoordChunk12

theorem case6Block56CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 52 4 case6Block56CoordinatesPrefix52 case6Block56CoordChunk13

theorem case6Block56CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 56 4 case6Block56CoordinatesPrefix56 case6Block56CoordChunk14

theorem case6Block56CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 60 4 case6Block56CoordinatesPrefix60 case6Block56CoordChunk15

theorem case6Block56CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 64 4 case6Block56CoordinatesPrefix64 case6Block56CoordChunk16

theorem case6Block56CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 68 4 case6Block56CoordinatesPrefix68 case6Block56CoordChunk17

theorem case6Block56CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 72 4 case6Block56CoordinatesPrefix72 case6Block56CoordChunk18

theorem case6Block56Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 76 1 case6Block56CoordinatesPrefix76 case6Block56CoordChunk19

theorem case6Block56CacheLength :
    (case6LookupBlock case6BlockCache 56).length = 77 := by decide

theorem case6BlockChunk56 : case6RangeCheck case6BlockOk 56 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 56 case6Block56CacheLength case6Block56Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block57FastCheck : case6BlockOk 57 = true :=
  case6FastBlock_sound 57 (by decide +kernel)

theorem case6Block57CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 4 = true :=
  case6Coordinates_of_block 57 0 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 57) 4 4 = true :=
  case6Coordinates_of_block 57 4 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 57) 8 4 = true :=
  case6Coordinates_of_block 57 8 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 57) 12 4 = true :=
  case6Coordinates_of_block 57 12 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 57) 16 4 = true :=
  case6Coordinates_of_block 57 16 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 57) 20 4 = true :=
  case6Coordinates_of_block 57 20 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 57) 24 4 = true :=
  case6Coordinates_of_block 57 24 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 57) 28 4 = true :=
  case6Coordinates_of_block 57 28 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 57) 32 4 = true :=
  case6Coordinates_of_block 57 32 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 57) 36 4 = true :=
  case6Coordinates_of_block 57 36 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 57) 40 4 = true :=
  case6Coordinates_of_block 57 40 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 57) 44 4 = true :=
  case6Coordinates_of_block 57 44 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 57) 48 4 = true :=
  case6Coordinates_of_block 57 48 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 57) 52 4 = true :=
  case6Coordinates_of_block 57 52 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 57) 56 4 = true :=
  case6Coordinates_of_block 57 56 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 57) 60 4 = true :=
  case6Coordinates_of_block 57 60 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 57) 64 4 = true :=
  case6Coordinates_of_block 57 64 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 57) 68 4 = true :=
  case6Coordinates_of_block 57 68 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 57) 72 4 = true :=
  case6Coordinates_of_block 57 72 4 case6Block57FastCheck (by decide)

theorem case6Block57CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 57) 76 1 = true :=
  case6Coordinates_of_block 57 76 1 case6Block57FastCheck (by decide)

theorem case6Block57CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 4 4 case6Block57CoordChunk0 case6Block57CoordChunk1

theorem case6Block57CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 8 4 case6Block57CoordinatesPrefix8 case6Block57CoordChunk2

theorem case6Block57CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 12 4 case6Block57CoordinatesPrefix12 case6Block57CoordChunk3

theorem case6Block57CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 16 4 case6Block57CoordinatesPrefix16 case6Block57CoordChunk4

theorem case6Block57CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 20 4 case6Block57CoordinatesPrefix20 case6Block57CoordChunk5

theorem case6Block57CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 24 4 case6Block57CoordinatesPrefix24 case6Block57CoordChunk6

theorem case6Block57CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 28 4 case6Block57CoordinatesPrefix28 case6Block57CoordChunk7

theorem case6Block57CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 32 4 case6Block57CoordinatesPrefix32 case6Block57CoordChunk8

theorem case6Block57CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 36 4 case6Block57CoordinatesPrefix36 case6Block57CoordChunk9

theorem case6Block57CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 40 4 case6Block57CoordinatesPrefix40 case6Block57CoordChunk10

theorem case6Block57CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 44 4 case6Block57CoordinatesPrefix44 case6Block57CoordChunk11

theorem case6Block57CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 48 4 case6Block57CoordinatesPrefix48 case6Block57CoordChunk12

theorem case6Block57CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 52 4 case6Block57CoordinatesPrefix52 case6Block57CoordChunk13

theorem case6Block57CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 56 4 case6Block57CoordinatesPrefix56 case6Block57CoordChunk14

theorem case6Block57CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 60 4 case6Block57CoordinatesPrefix60 case6Block57CoordChunk15

theorem case6Block57CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 64 4 case6Block57CoordinatesPrefix64 case6Block57CoordChunk16

theorem case6Block57CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 68 4 case6Block57CoordinatesPrefix68 case6Block57CoordChunk17

theorem case6Block57CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 72 4 case6Block57CoordinatesPrefix72 case6Block57CoordChunk18

theorem case6Block57Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 76 1 case6Block57CoordinatesPrefix76 case6Block57CoordChunk19

theorem case6Block57CacheLength :
    (case6LookupBlock case6BlockCache 57).length = 77 := by decide

theorem case6BlockChunk57 : case6RangeCheck case6BlockOk 57 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 57 case6Block57CacheLength case6Block57Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block58FastCheck : case6BlockOk 58 = true :=
  case6FastBlock_sound 58 (by decide +kernel)

theorem case6Block58CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 4 = true :=
  case6Coordinates_of_block 58 0 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 58) 4 4 = true :=
  case6Coordinates_of_block 58 4 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 58) 8 4 = true :=
  case6Coordinates_of_block 58 8 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 58) 12 4 = true :=
  case6Coordinates_of_block 58 12 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 58) 16 4 = true :=
  case6Coordinates_of_block 58 16 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 58) 20 4 = true :=
  case6Coordinates_of_block 58 20 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 58) 24 4 = true :=
  case6Coordinates_of_block 58 24 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 58) 28 4 = true :=
  case6Coordinates_of_block 58 28 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 58) 32 4 = true :=
  case6Coordinates_of_block 58 32 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 58) 36 4 = true :=
  case6Coordinates_of_block 58 36 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 58) 40 4 = true :=
  case6Coordinates_of_block 58 40 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 58) 44 4 = true :=
  case6Coordinates_of_block 58 44 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 58) 48 4 = true :=
  case6Coordinates_of_block 58 48 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 58) 52 4 = true :=
  case6Coordinates_of_block 58 52 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 58) 56 4 = true :=
  case6Coordinates_of_block 58 56 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 58) 60 4 = true :=
  case6Coordinates_of_block 58 60 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 58) 64 4 = true :=
  case6Coordinates_of_block 58 64 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 58) 68 4 = true :=
  case6Coordinates_of_block 58 68 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 58) 72 4 = true :=
  case6Coordinates_of_block 58 72 4 case6Block58FastCheck (by decide)

theorem case6Block58CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 58) 76 1 = true :=
  case6Coordinates_of_block 58 76 1 case6Block58FastCheck (by decide)

theorem case6Block58CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 4 4 case6Block58CoordChunk0 case6Block58CoordChunk1

theorem case6Block58CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 8 4 case6Block58CoordinatesPrefix8 case6Block58CoordChunk2

theorem case6Block58CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 12 4 case6Block58CoordinatesPrefix12 case6Block58CoordChunk3

theorem case6Block58CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 16 4 case6Block58CoordinatesPrefix16 case6Block58CoordChunk4

theorem case6Block58CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 20 4 case6Block58CoordinatesPrefix20 case6Block58CoordChunk5

theorem case6Block58CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 24 4 case6Block58CoordinatesPrefix24 case6Block58CoordChunk6

theorem case6Block58CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 28 4 case6Block58CoordinatesPrefix28 case6Block58CoordChunk7

theorem case6Block58CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 32 4 case6Block58CoordinatesPrefix32 case6Block58CoordChunk8

theorem case6Block58CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 36 4 case6Block58CoordinatesPrefix36 case6Block58CoordChunk9

theorem case6Block58CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 40 4 case6Block58CoordinatesPrefix40 case6Block58CoordChunk10

theorem case6Block58CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 44 4 case6Block58CoordinatesPrefix44 case6Block58CoordChunk11

theorem case6Block58CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 48 4 case6Block58CoordinatesPrefix48 case6Block58CoordChunk12

theorem case6Block58CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 52 4 case6Block58CoordinatesPrefix52 case6Block58CoordChunk13

theorem case6Block58CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 56 4 case6Block58CoordinatesPrefix56 case6Block58CoordChunk14

theorem case6Block58CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 60 4 case6Block58CoordinatesPrefix60 case6Block58CoordChunk15

theorem case6Block58CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 64 4 case6Block58CoordinatesPrefix64 case6Block58CoordChunk16

theorem case6Block58CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 68 4 case6Block58CoordinatesPrefix68 case6Block58CoordChunk17

theorem case6Block58CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 72 4 case6Block58CoordinatesPrefix72 case6Block58CoordChunk18

theorem case6Block58Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 58) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 58) 0 76 1 case6Block58CoordinatesPrefix76 case6Block58CoordChunk19

theorem case6Block58CacheLength :
    (case6LookupBlock case6BlockCache 58).length = 77 := by decide

theorem case6BlockChunk58 : case6RangeCheck case6BlockOk 58 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 58 case6Block58CacheLength case6Block58Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block59FastCheck : case6BlockOk 59 = true :=
  case6FastBlock_sound 59 (by decide +kernel)

theorem case6Block59CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 4 = true :=
  case6Coordinates_of_block 59 0 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 59) 4 4 = true :=
  case6Coordinates_of_block 59 4 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 59) 8 4 = true :=
  case6Coordinates_of_block 59 8 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 59) 12 4 = true :=
  case6Coordinates_of_block 59 12 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 59) 16 4 = true :=
  case6Coordinates_of_block 59 16 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 59) 20 4 = true :=
  case6Coordinates_of_block 59 20 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 59) 24 4 = true :=
  case6Coordinates_of_block 59 24 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 59) 28 4 = true :=
  case6Coordinates_of_block 59 28 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 59) 32 4 = true :=
  case6Coordinates_of_block 59 32 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 59) 36 4 = true :=
  case6Coordinates_of_block 59 36 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 59) 40 4 = true :=
  case6Coordinates_of_block 59 40 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 59) 44 4 = true :=
  case6Coordinates_of_block 59 44 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 59) 48 4 = true :=
  case6Coordinates_of_block 59 48 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 59) 52 4 = true :=
  case6Coordinates_of_block 59 52 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 59) 56 4 = true :=
  case6Coordinates_of_block 59 56 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 59) 60 4 = true :=
  case6Coordinates_of_block 59 60 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 59) 64 4 = true :=
  case6Coordinates_of_block 59 64 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 59) 68 4 = true :=
  case6Coordinates_of_block 59 68 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 59) 72 4 = true :=
  case6Coordinates_of_block 59 72 4 case6Block59FastCheck (by decide)

theorem case6Block59CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 59) 76 1 = true :=
  case6Coordinates_of_block 59 76 1 case6Block59FastCheck (by decide)

theorem case6Block59CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 4 4 case6Block59CoordChunk0 case6Block59CoordChunk1

theorem case6Block59CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 8 4 case6Block59CoordinatesPrefix8 case6Block59CoordChunk2

theorem case6Block59CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 12 4 case6Block59CoordinatesPrefix12 case6Block59CoordChunk3

theorem case6Block59CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 16 4 case6Block59CoordinatesPrefix16 case6Block59CoordChunk4

theorem case6Block59CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 20 4 case6Block59CoordinatesPrefix20 case6Block59CoordChunk5

theorem case6Block59CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 24 4 case6Block59CoordinatesPrefix24 case6Block59CoordChunk6

theorem case6Block59CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 28 4 case6Block59CoordinatesPrefix28 case6Block59CoordChunk7

theorem case6Block59CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 32 4 case6Block59CoordinatesPrefix32 case6Block59CoordChunk8

theorem case6Block59CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 36 4 case6Block59CoordinatesPrefix36 case6Block59CoordChunk9

theorem case6Block59CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 40 4 case6Block59CoordinatesPrefix40 case6Block59CoordChunk10

theorem case6Block59CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 44 4 case6Block59CoordinatesPrefix44 case6Block59CoordChunk11

theorem case6Block59CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 48 4 case6Block59CoordinatesPrefix48 case6Block59CoordChunk12

theorem case6Block59CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 52 4 case6Block59CoordinatesPrefix52 case6Block59CoordChunk13

theorem case6Block59CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 56 4 case6Block59CoordinatesPrefix56 case6Block59CoordChunk14

theorem case6Block59CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 60 4 case6Block59CoordinatesPrefix60 case6Block59CoordChunk15

theorem case6Block59CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 64 4 case6Block59CoordinatesPrefix64 case6Block59CoordChunk16

theorem case6Block59CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 68 4 case6Block59CoordinatesPrefix68 case6Block59CoordChunk17

theorem case6Block59CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 72 4 case6Block59CoordinatesPrefix72 case6Block59CoordChunk18

theorem case6Block59Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 76 1 case6Block59CoordinatesPrefix76 case6Block59CoordChunk19

theorem case6Block59CacheLength :
    (case6LookupBlock case6BlockCache 59).length = 77 := by decide

theorem case6BlockChunk59 : case6RangeCheck case6BlockOk 59 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 59 case6Block59CacheLength case6Block59Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block60FastCheck : case6BlockOk 60 = true :=
  case6FastBlock_sound 60 (by decide +kernel)

theorem case6Block60CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 4 = true :=
  case6Coordinates_of_block 60 0 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 60) 4 4 = true :=
  case6Coordinates_of_block 60 4 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 60) 8 4 = true :=
  case6Coordinates_of_block 60 8 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 60) 12 4 = true :=
  case6Coordinates_of_block 60 12 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 60) 16 4 = true :=
  case6Coordinates_of_block 60 16 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 60) 20 4 = true :=
  case6Coordinates_of_block 60 20 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 60) 24 4 = true :=
  case6Coordinates_of_block 60 24 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 60) 28 4 = true :=
  case6Coordinates_of_block 60 28 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 60) 32 4 = true :=
  case6Coordinates_of_block 60 32 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 60) 36 4 = true :=
  case6Coordinates_of_block 60 36 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 60) 40 4 = true :=
  case6Coordinates_of_block 60 40 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 60) 44 4 = true :=
  case6Coordinates_of_block 60 44 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 60) 48 4 = true :=
  case6Coordinates_of_block 60 48 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 60) 52 4 = true :=
  case6Coordinates_of_block 60 52 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 60) 56 4 = true :=
  case6Coordinates_of_block 60 56 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 60) 60 4 = true :=
  case6Coordinates_of_block 60 60 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 60) 64 4 = true :=
  case6Coordinates_of_block 60 64 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 60) 68 4 = true :=
  case6Coordinates_of_block 60 68 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 60) 72 4 = true :=
  case6Coordinates_of_block 60 72 4 case6Block60FastCheck (by decide)

theorem case6Block60CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 60) 76 1 = true :=
  case6Coordinates_of_block 60 76 1 case6Block60FastCheck (by decide)

theorem case6Block60CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 4 4 case6Block60CoordChunk0 case6Block60CoordChunk1

theorem case6Block60CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 8 4 case6Block60CoordinatesPrefix8 case6Block60CoordChunk2

theorem case6Block60CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 12 4 case6Block60CoordinatesPrefix12 case6Block60CoordChunk3

theorem case6Block60CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 16 4 case6Block60CoordinatesPrefix16 case6Block60CoordChunk4

theorem case6Block60CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 20 4 case6Block60CoordinatesPrefix20 case6Block60CoordChunk5

theorem case6Block60CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 24 4 case6Block60CoordinatesPrefix24 case6Block60CoordChunk6

theorem case6Block60CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 28 4 case6Block60CoordinatesPrefix28 case6Block60CoordChunk7

theorem case6Block60CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 32 4 case6Block60CoordinatesPrefix32 case6Block60CoordChunk8

theorem case6Block60CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 36 4 case6Block60CoordinatesPrefix36 case6Block60CoordChunk9

theorem case6Block60CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 40 4 case6Block60CoordinatesPrefix40 case6Block60CoordChunk10

theorem case6Block60CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 44 4 case6Block60CoordinatesPrefix44 case6Block60CoordChunk11

theorem case6Block60CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 48 4 case6Block60CoordinatesPrefix48 case6Block60CoordChunk12

theorem case6Block60CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 52 4 case6Block60CoordinatesPrefix52 case6Block60CoordChunk13

theorem case6Block60CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 56 4 case6Block60CoordinatesPrefix56 case6Block60CoordChunk14

theorem case6Block60CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 60 4 case6Block60CoordinatesPrefix60 case6Block60CoordChunk15

theorem case6Block60CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 64 4 case6Block60CoordinatesPrefix64 case6Block60CoordChunk16

theorem case6Block60CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 68 4 case6Block60CoordinatesPrefix68 case6Block60CoordChunk17

theorem case6Block60CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 72 4 case6Block60CoordinatesPrefix72 case6Block60CoordChunk18

theorem case6Block60Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 76 1 case6Block60CoordinatesPrefix76 case6Block60CoordChunk19

theorem case6Block60CacheLength :
    (case6LookupBlock case6BlockCache 60).length = 77 := by decide

theorem case6BlockChunk60 : case6RangeCheck case6BlockOk 60 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 60 case6Block60CacheLength case6Block60Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block61FastCheck : case6BlockOk 61 = true :=
  case6FastBlock_sound 61 (by decide +kernel)

theorem case6Block61CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 4 = true :=
  case6Coordinates_of_block 61 0 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 61) 4 4 = true :=
  case6Coordinates_of_block 61 4 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 61) 8 4 = true :=
  case6Coordinates_of_block 61 8 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 61) 12 4 = true :=
  case6Coordinates_of_block 61 12 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 61) 16 4 = true :=
  case6Coordinates_of_block 61 16 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 61) 20 4 = true :=
  case6Coordinates_of_block 61 20 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 61) 24 4 = true :=
  case6Coordinates_of_block 61 24 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 61) 28 4 = true :=
  case6Coordinates_of_block 61 28 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 61) 32 4 = true :=
  case6Coordinates_of_block 61 32 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 61) 36 4 = true :=
  case6Coordinates_of_block 61 36 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 61) 40 4 = true :=
  case6Coordinates_of_block 61 40 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 61) 44 4 = true :=
  case6Coordinates_of_block 61 44 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 61) 48 4 = true :=
  case6Coordinates_of_block 61 48 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 61) 52 4 = true :=
  case6Coordinates_of_block 61 52 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 61) 56 4 = true :=
  case6Coordinates_of_block 61 56 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 61) 60 4 = true :=
  case6Coordinates_of_block 61 60 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 61) 64 4 = true :=
  case6Coordinates_of_block 61 64 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 61) 68 4 = true :=
  case6Coordinates_of_block 61 68 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 61) 72 4 = true :=
  case6Coordinates_of_block 61 72 4 case6Block61FastCheck (by decide)

theorem case6Block61CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 61) 76 1 = true :=
  case6Coordinates_of_block 61 76 1 case6Block61FastCheck (by decide)

theorem case6Block61CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 4 4 case6Block61CoordChunk0 case6Block61CoordChunk1

theorem case6Block61CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 8 4 case6Block61CoordinatesPrefix8 case6Block61CoordChunk2

theorem case6Block61CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 12 4 case6Block61CoordinatesPrefix12 case6Block61CoordChunk3

theorem case6Block61CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 16 4 case6Block61CoordinatesPrefix16 case6Block61CoordChunk4

theorem case6Block61CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 20 4 case6Block61CoordinatesPrefix20 case6Block61CoordChunk5

theorem case6Block61CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 24 4 case6Block61CoordinatesPrefix24 case6Block61CoordChunk6

theorem case6Block61CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 28 4 case6Block61CoordinatesPrefix28 case6Block61CoordChunk7

theorem case6Block61CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 32 4 case6Block61CoordinatesPrefix32 case6Block61CoordChunk8

theorem case6Block61CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 36 4 case6Block61CoordinatesPrefix36 case6Block61CoordChunk9

theorem case6Block61CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 40 4 case6Block61CoordinatesPrefix40 case6Block61CoordChunk10

theorem case6Block61CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 44 4 case6Block61CoordinatesPrefix44 case6Block61CoordChunk11

theorem case6Block61CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 48 4 case6Block61CoordinatesPrefix48 case6Block61CoordChunk12

theorem case6Block61CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 52 4 case6Block61CoordinatesPrefix52 case6Block61CoordChunk13

theorem case6Block61CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 56 4 case6Block61CoordinatesPrefix56 case6Block61CoordChunk14

theorem case6Block61CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 60 4 case6Block61CoordinatesPrefix60 case6Block61CoordChunk15

theorem case6Block61CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 64 4 case6Block61CoordinatesPrefix64 case6Block61CoordChunk16

theorem case6Block61CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 68 4 case6Block61CoordinatesPrefix68 case6Block61CoordChunk17

theorem case6Block61CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 72 4 case6Block61CoordinatesPrefix72 case6Block61CoordChunk18

theorem case6Block61Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 76 1 case6Block61CoordinatesPrefix76 case6Block61CoordChunk19

theorem case6Block61CacheLength :
    (case6LookupBlock case6BlockCache 61).length = 77 := by decide

theorem case6BlockChunk61 : case6RangeCheck case6BlockOk 61 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 61 case6Block61CacheLength case6Block61Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block62FastCheck : case6BlockOk 62 = true :=
  case6FastBlock_sound 62 (by decide +kernel)

theorem case6Block62CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 4 = true :=
  case6Coordinates_of_block 62 0 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 62) 4 4 = true :=
  case6Coordinates_of_block 62 4 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 62) 8 4 = true :=
  case6Coordinates_of_block 62 8 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 62) 12 4 = true :=
  case6Coordinates_of_block 62 12 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 62) 16 4 = true :=
  case6Coordinates_of_block 62 16 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 62) 20 4 = true :=
  case6Coordinates_of_block 62 20 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 62) 24 4 = true :=
  case6Coordinates_of_block 62 24 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 62) 28 4 = true :=
  case6Coordinates_of_block 62 28 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 62) 32 4 = true :=
  case6Coordinates_of_block 62 32 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 62) 36 4 = true :=
  case6Coordinates_of_block 62 36 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 62) 40 4 = true :=
  case6Coordinates_of_block 62 40 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 62) 44 4 = true :=
  case6Coordinates_of_block 62 44 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 62) 48 4 = true :=
  case6Coordinates_of_block 62 48 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 62) 52 4 = true :=
  case6Coordinates_of_block 62 52 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 62) 56 4 = true :=
  case6Coordinates_of_block 62 56 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 62) 60 4 = true :=
  case6Coordinates_of_block 62 60 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 62) 64 4 = true :=
  case6Coordinates_of_block 62 64 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 62) 68 4 = true :=
  case6Coordinates_of_block 62 68 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 62) 72 4 = true :=
  case6Coordinates_of_block 62 72 4 case6Block62FastCheck (by decide)

theorem case6Block62CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 62) 76 1 = true :=
  case6Coordinates_of_block 62 76 1 case6Block62FastCheck (by decide)

theorem case6Block62CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 4 4 case6Block62CoordChunk0 case6Block62CoordChunk1

theorem case6Block62CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 8 4 case6Block62CoordinatesPrefix8 case6Block62CoordChunk2

theorem case6Block62CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 12 4 case6Block62CoordinatesPrefix12 case6Block62CoordChunk3

theorem case6Block62CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 16 4 case6Block62CoordinatesPrefix16 case6Block62CoordChunk4

theorem case6Block62CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 20 4 case6Block62CoordinatesPrefix20 case6Block62CoordChunk5

theorem case6Block62CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 24 4 case6Block62CoordinatesPrefix24 case6Block62CoordChunk6

theorem case6Block62CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 28 4 case6Block62CoordinatesPrefix28 case6Block62CoordChunk7

theorem case6Block62CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 32 4 case6Block62CoordinatesPrefix32 case6Block62CoordChunk8

theorem case6Block62CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 36 4 case6Block62CoordinatesPrefix36 case6Block62CoordChunk9

theorem case6Block62CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 40 4 case6Block62CoordinatesPrefix40 case6Block62CoordChunk10

theorem case6Block62CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 44 4 case6Block62CoordinatesPrefix44 case6Block62CoordChunk11

theorem case6Block62CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 48 4 case6Block62CoordinatesPrefix48 case6Block62CoordChunk12

theorem case6Block62CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 52 4 case6Block62CoordinatesPrefix52 case6Block62CoordChunk13

theorem case6Block62CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 56 4 case6Block62CoordinatesPrefix56 case6Block62CoordChunk14

theorem case6Block62CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 60 4 case6Block62CoordinatesPrefix60 case6Block62CoordChunk15

theorem case6Block62CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 64 4 case6Block62CoordinatesPrefix64 case6Block62CoordChunk16

theorem case6Block62CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 68 4 case6Block62CoordinatesPrefix68 case6Block62CoordChunk17

theorem case6Block62CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 72 4 case6Block62CoordinatesPrefix72 case6Block62CoordChunk18

theorem case6Block62Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 76 1 case6Block62CoordinatesPrefix76 case6Block62CoordChunk19

theorem case6Block62CacheLength :
    (case6LookupBlock case6BlockCache 62).length = 77 := by decide

theorem case6BlockChunk62 : case6RangeCheck case6BlockOk 62 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 62 case6Block62CacheLength case6Block62Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block63FastCheck : case6BlockOk 63 = true :=
  case6FastBlock_sound 63 (by decide +kernel)

theorem case6Block63CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 4 = true :=
  case6Coordinates_of_block 63 0 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 63) 4 4 = true :=
  case6Coordinates_of_block 63 4 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 63) 8 4 = true :=
  case6Coordinates_of_block 63 8 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 63) 12 4 = true :=
  case6Coordinates_of_block 63 12 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 63) 16 4 = true :=
  case6Coordinates_of_block 63 16 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 63) 20 4 = true :=
  case6Coordinates_of_block 63 20 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 63) 24 4 = true :=
  case6Coordinates_of_block 63 24 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 63) 28 4 = true :=
  case6Coordinates_of_block 63 28 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 63) 32 4 = true :=
  case6Coordinates_of_block 63 32 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 63) 36 4 = true :=
  case6Coordinates_of_block 63 36 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 63) 40 4 = true :=
  case6Coordinates_of_block 63 40 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 63) 44 4 = true :=
  case6Coordinates_of_block 63 44 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 63) 48 4 = true :=
  case6Coordinates_of_block 63 48 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 63) 52 4 = true :=
  case6Coordinates_of_block 63 52 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 63) 56 4 = true :=
  case6Coordinates_of_block 63 56 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 63) 60 4 = true :=
  case6Coordinates_of_block 63 60 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 63) 64 4 = true :=
  case6Coordinates_of_block 63 64 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 63) 68 4 = true :=
  case6Coordinates_of_block 63 68 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 63) 72 4 = true :=
  case6Coordinates_of_block 63 72 4 case6Block63FastCheck (by decide)

theorem case6Block63CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 63) 76 1 = true :=
  case6Coordinates_of_block 63 76 1 case6Block63FastCheck (by decide)

theorem case6Block63CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 4 4 case6Block63CoordChunk0 case6Block63CoordChunk1

theorem case6Block63CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 8 4 case6Block63CoordinatesPrefix8 case6Block63CoordChunk2

theorem case6Block63CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 12 4 case6Block63CoordinatesPrefix12 case6Block63CoordChunk3

theorem case6Block63CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 16 4 case6Block63CoordinatesPrefix16 case6Block63CoordChunk4

theorem case6Block63CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 20 4 case6Block63CoordinatesPrefix20 case6Block63CoordChunk5

theorem case6Block63CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 24 4 case6Block63CoordinatesPrefix24 case6Block63CoordChunk6

theorem case6Block63CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 28 4 case6Block63CoordinatesPrefix28 case6Block63CoordChunk7

theorem case6Block63CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 32 4 case6Block63CoordinatesPrefix32 case6Block63CoordChunk8

theorem case6Block63CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 36 4 case6Block63CoordinatesPrefix36 case6Block63CoordChunk9

theorem case6Block63CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 40 4 case6Block63CoordinatesPrefix40 case6Block63CoordChunk10

theorem case6Block63CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 44 4 case6Block63CoordinatesPrefix44 case6Block63CoordChunk11

theorem case6Block63CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 48 4 case6Block63CoordinatesPrefix48 case6Block63CoordChunk12

theorem case6Block63CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 52 4 case6Block63CoordinatesPrefix52 case6Block63CoordChunk13

theorem case6Block63CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 56 4 case6Block63CoordinatesPrefix56 case6Block63CoordChunk14

theorem case6Block63CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 60 4 case6Block63CoordinatesPrefix60 case6Block63CoordChunk15

theorem case6Block63CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 64 4 case6Block63CoordinatesPrefix64 case6Block63CoordChunk16

theorem case6Block63CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 68 4 case6Block63CoordinatesPrefix68 case6Block63CoordChunk17

theorem case6Block63CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 72 4 case6Block63CoordinatesPrefix72 case6Block63CoordChunk18

theorem case6Block63Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 76 1 case6Block63CoordinatesPrefix76 case6Block63CoordChunk19

theorem case6Block63CacheLength :
    (case6LookupBlock case6BlockCache 63).length = 77 := by decide

theorem case6BlockChunk63 : case6RangeCheck case6BlockOk 63 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 63 case6Block63CacheLength case6Block63Coordinates)

end Conjectures.Erdos.P931.FourThree
