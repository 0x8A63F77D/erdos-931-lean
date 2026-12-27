module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block0FastCheck : case6BlockOk 0 = true :=
  case6FastBlock_sound 0 (by decide +kernel)

theorem case6Block0CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 4 = true :=
  case6Coordinates_of_block 0 0 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 0) 4 4 = true :=
  case6Coordinates_of_block 0 4 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 0) 8 4 = true :=
  case6Coordinates_of_block 0 8 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 0) 12 4 = true :=
  case6Coordinates_of_block 0 12 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 0) 16 4 = true :=
  case6Coordinates_of_block 0 16 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 0) 20 4 = true :=
  case6Coordinates_of_block 0 20 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 0) 24 4 = true :=
  case6Coordinates_of_block 0 24 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 0) 28 4 = true :=
  case6Coordinates_of_block 0 28 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 0) 32 4 = true :=
  case6Coordinates_of_block 0 32 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 0) 36 4 = true :=
  case6Coordinates_of_block 0 36 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 0) 40 4 = true :=
  case6Coordinates_of_block 0 40 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 0) 44 4 = true :=
  case6Coordinates_of_block 0 44 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 0) 48 4 = true :=
  case6Coordinates_of_block 0 48 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 0) 52 4 = true :=
  case6Coordinates_of_block 0 52 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 0) 56 4 = true :=
  case6Coordinates_of_block 0 56 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 0) 60 4 = true :=
  case6Coordinates_of_block 0 60 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 0) 64 4 = true :=
  case6Coordinates_of_block 0 64 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 0) 68 4 = true :=
  case6Coordinates_of_block 0 68 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 0) 72 4 = true :=
  case6Coordinates_of_block 0 72 4 case6Block0FastCheck (by decide)

theorem case6Block0CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 0) 76 1 = true :=
  case6Coordinates_of_block 0 76 1 case6Block0FastCheck (by decide)

theorem case6Block0CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 4 4 case6Block0CoordChunk0 case6Block0CoordChunk1

theorem case6Block0CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 8 4 case6Block0CoordinatesPrefix8 case6Block0CoordChunk2

theorem case6Block0CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 12 4 case6Block0CoordinatesPrefix12 case6Block0CoordChunk3

theorem case6Block0CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 16 4 case6Block0CoordinatesPrefix16 case6Block0CoordChunk4

theorem case6Block0CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 20 4 case6Block0CoordinatesPrefix20 case6Block0CoordChunk5

theorem case6Block0CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 24 4 case6Block0CoordinatesPrefix24 case6Block0CoordChunk6

theorem case6Block0CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 28 4 case6Block0CoordinatesPrefix28 case6Block0CoordChunk7

theorem case6Block0CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 32 4 case6Block0CoordinatesPrefix32 case6Block0CoordChunk8

theorem case6Block0CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 36 4 case6Block0CoordinatesPrefix36 case6Block0CoordChunk9

theorem case6Block0CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 40 4 case6Block0CoordinatesPrefix40 case6Block0CoordChunk10

theorem case6Block0CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 44 4 case6Block0CoordinatesPrefix44 case6Block0CoordChunk11

theorem case6Block0CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 48 4 case6Block0CoordinatesPrefix48 case6Block0CoordChunk12

theorem case6Block0CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 52 4 case6Block0CoordinatesPrefix52 case6Block0CoordChunk13

theorem case6Block0CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 56 4 case6Block0CoordinatesPrefix56 case6Block0CoordChunk14

theorem case6Block0CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 60 4 case6Block0CoordinatesPrefix60 case6Block0CoordChunk15

theorem case6Block0CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 64 4 case6Block0CoordinatesPrefix64 case6Block0CoordChunk16

theorem case6Block0CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 68 4 case6Block0CoordinatesPrefix68 case6Block0CoordChunk17

theorem case6Block0CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 72 4 case6Block0CoordinatesPrefix72 case6Block0CoordChunk18

theorem case6Block0Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 76 1 case6Block0CoordinatesPrefix76 case6Block0CoordChunk19

theorem case6Block0CacheLength :
    (case6LookupBlock case6BlockCache 0).length = 77 := by decide

theorem case6BlockChunk0 : case6RangeCheck case6BlockOk 0 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 0 case6Block0CacheLength case6Block0Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block1FastCheck : case6BlockOk 1 = true :=
  case6FastBlock_sound 1 (by decide +kernel)

theorem case6Block1CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 4 = true :=
  case6Coordinates_of_block 1 0 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 1) 4 4 = true :=
  case6Coordinates_of_block 1 4 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 1) 8 4 = true :=
  case6Coordinates_of_block 1 8 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 1) 12 4 = true :=
  case6Coordinates_of_block 1 12 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 1) 16 4 = true :=
  case6Coordinates_of_block 1 16 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 1) 20 4 = true :=
  case6Coordinates_of_block 1 20 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 1) 24 4 = true :=
  case6Coordinates_of_block 1 24 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 1) 28 4 = true :=
  case6Coordinates_of_block 1 28 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 1) 32 4 = true :=
  case6Coordinates_of_block 1 32 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 1) 36 4 = true :=
  case6Coordinates_of_block 1 36 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 1) 40 4 = true :=
  case6Coordinates_of_block 1 40 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 1) 44 4 = true :=
  case6Coordinates_of_block 1 44 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 1) 48 4 = true :=
  case6Coordinates_of_block 1 48 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 1) 52 4 = true :=
  case6Coordinates_of_block 1 52 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 1) 56 4 = true :=
  case6Coordinates_of_block 1 56 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 1) 60 4 = true :=
  case6Coordinates_of_block 1 60 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 1) 64 4 = true :=
  case6Coordinates_of_block 1 64 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 1) 68 4 = true :=
  case6Coordinates_of_block 1 68 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 1) 72 4 = true :=
  case6Coordinates_of_block 1 72 4 case6Block1FastCheck (by decide)

theorem case6Block1CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 1) 76 1 = true :=
  case6Coordinates_of_block 1 76 1 case6Block1FastCheck (by decide)

theorem case6Block1CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 4 4 case6Block1CoordChunk0 case6Block1CoordChunk1

theorem case6Block1CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 8 4 case6Block1CoordinatesPrefix8 case6Block1CoordChunk2

theorem case6Block1CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 12 4 case6Block1CoordinatesPrefix12 case6Block1CoordChunk3

theorem case6Block1CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 16 4 case6Block1CoordinatesPrefix16 case6Block1CoordChunk4

theorem case6Block1CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 20 4 case6Block1CoordinatesPrefix20 case6Block1CoordChunk5

theorem case6Block1CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 24 4 case6Block1CoordinatesPrefix24 case6Block1CoordChunk6

theorem case6Block1CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 28 4 case6Block1CoordinatesPrefix28 case6Block1CoordChunk7

theorem case6Block1CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 32 4 case6Block1CoordinatesPrefix32 case6Block1CoordChunk8

theorem case6Block1CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 36 4 case6Block1CoordinatesPrefix36 case6Block1CoordChunk9

theorem case6Block1CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 40 4 case6Block1CoordinatesPrefix40 case6Block1CoordChunk10

theorem case6Block1CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 44 4 case6Block1CoordinatesPrefix44 case6Block1CoordChunk11

theorem case6Block1CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 48 4 case6Block1CoordinatesPrefix48 case6Block1CoordChunk12

theorem case6Block1CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 52 4 case6Block1CoordinatesPrefix52 case6Block1CoordChunk13

theorem case6Block1CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 56 4 case6Block1CoordinatesPrefix56 case6Block1CoordChunk14

theorem case6Block1CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 60 4 case6Block1CoordinatesPrefix60 case6Block1CoordChunk15

theorem case6Block1CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 64 4 case6Block1CoordinatesPrefix64 case6Block1CoordChunk16

theorem case6Block1CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 68 4 case6Block1CoordinatesPrefix68 case6Block1CoordChunk17

theorem case6Block1CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 72 4 case6Block1CoordinatesPrefix72 case6Block1CoordChunk18

theorem case6Block1Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 76 1 case6Block1CoordinatesPrefix76 case6Block1CoordChunk19

theorem case6Block1CacheLength :
    (case6LookupBlock case6BlockCache 1).length = 77 := by decide

theorem case6BlockChunk1 : case6RangeCheck case6BlockOk 1 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 1 case6Block1CacheLength case6Block1Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block2FastCheck : case6BlockOk 2 = true :=
  case6FastBlock_sound 2 (by decide +kernel)

theorem case6Block2CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 4 = true :=
  case6Coordinates_of_block 2 0 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 2) 4 4 = true :=
  case6Coordinates_of_block 2 4 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 2) 8 4 = true :=
  case6Coordinates_of_block 2 8 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 2) 12 4 = true :=
  case6Coordinates_of_block 2 12 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 2) 16 4 = true :=
  case6Coordinates_of_block 2 16 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 2) 20 4 = true :=
  case6Coordinates_of_block 2 20 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 2) 24 4 = true :=
  case6Coordinates_of_block 2 24 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 2) 28 4 = true :=
  case6Coordinates_of_block 2 28 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 2) 32 4 = true :=
  case6Coordinates_of_block 2 32 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 2) 36 4 = true :=
  case6Coordinates_of_block 2 36 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 2) 40 4 = true :=
  case6Coordinates_of_block 2 40 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 2) 44 4 = true :=
  case6Coordinates_of_block 2 44 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 2) 48 4 = true :=
  case6Coordinates_of_block 2 48 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 2) 52 4 = true :=
  case6Coordinates_of_block 2 52 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 2) 56 4 = true :=
  case6Coordinates_of_block 2 56 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 2) 60 4 = true :=
  case6Coordinates_of_block 2 60 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 2) 64 4 = true :=
  case6Coordinates_of_block 2 64 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 2) 68 4 = true :=
  case6Coordinates_of_block 2 68 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 2) 72 4 = true :=
  case6Coordinates_of_block 2 72 4 case6Block2FastCheck (by decide)

theorem case6Block2CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 2) 76 1 = true :=
  case6Coordinates_of_block 2 76 1 case6Block2FastCheck (by decide)

theorem case6Block2CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 4 4 case6Block2CoordChunk0 case6Block2CoordChunk1

theorem case6Block2CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 8 4 case6Block2CoordinatesPrefix8 case6Block2CoordChunk2

theorem case6Block2CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 12 4 case6Block2CoordinatesPrefix12 case6Block2CoordChunk3

theorem case6Block2CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 16 4 case6Block2CoordinatesPrefix16 case6Block2CoordChunk4

theorem case6Block2CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 20 4 case6Block2CoordinatesPrefix20 case6Block2CoordChunk5

theorem case6Block2CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 24 4 case6Block2CoordinatesPrefix24 case6Block2CoordChunk6

theorem case6Block2CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 28 4 case6Block2CoordinatesPrefix28 case6Block2CoordChunk7

theorem case6Block2CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 32 4 case6Block2CoordinatesPrefix32 case6Block2CoordChunk8

theorem case6Block2CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 36 4 case6Block2CoordinatesPrefix36 case6Block2CoordChunk9

theorem case6Block2CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 40 4 case6Block2CoordinatesPrefix40 case6Block2CoordChunk10

theorem case6Block2CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 44 4 case6Block2CoordinatesPrefix44 case6Block2CoordChunk11

theorem case6Block2CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 48 4 case6Block2CoordinatesPrefix48 case6Block2CoordChunk12

theorem case6Block2CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 52 4 case6Block2CoordinatesPrefix52 case6Block2CoordChunk13

theorem case6Block2CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 56 4 case6Block2CoordinatesPrefix56 case6Block2CoordChunk14

theorem case6Block2CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 60 4 case6Block2CoordinatesPrefix60 case6Block2CoordChunk15

theorem case6Block2CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 64 4 case6Block2CoordinatesPrefix64 case6Block2CoordChunk16

theorem case6Block2CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 68 4 case6Block2CoordinatesPrefix68 case6Block2CoordChunk17

theorem case6Block2CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 72 4 case6Block2CoordinatesPrefix72 case6Block2CoordChunk18

theorem case6Block2Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 2) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 2) 0 76 1 case6Block2CoordinatesPrefix76 case6Block2CoordChunk19

theorem case6Block2CacheLength :
    (case6LookupBlock case6BlockCache 2).length = 77 := by decide

theorem case6BlockChunk2 : case6RangeCheck case6BlockOk 2 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 2 case6Block2CacheLength case6Block2Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block3FastCheck : case6BlockOk 3 = true :=
  case6FastBlock_sound 3 (by decide +kernel)

theorem case6Block3CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 4 = true :=
  case6Coordinates_of_block 3 0 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 3) 4 4 = true :=
  case6Coordinates_of_block 3 4 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 3) 8 4 = true :=
  case6Coordinates_of_block 3 8 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 3) 12 4 = true :=
  case6Coordinates_of_block 3 12 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 3) 16 4 = true :=
  case6Coordinates_of_block 3 16 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 3) 20 4 = true :=
  case6Coordinates_of_block 3 20 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 3) 24 4 = true :=
  case6Coordinates_of_block 3 24 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 3) 28 4 = true :=
  case6Coordinates_of_block 3 28 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 3) 32 4 = true :=
  case6Coordinates_of_block 3 32 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 3) 36 4 = true :=
  case6Coordinates_of_block 3 36 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 3) 40 4 = true :=
  case6Coordinates_of_block 3 40 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 3) 44 4 = true :=
  case6Coordinates_of_block 3 44 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 3) 48 4 = true :=
  case6Coordinates_of_block 3 48 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 3) 52 4 = true :=
  case6Coordinates_of_block 3 52 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 3) 56 4 = true :=
  case6Coordinates_of_block 3 56 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 3) 60 4 = true :=
  case6Coordinates_of_block 3 60 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 3) 64 4 = true :=
  case6Coordinates_of_block 3 64 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 3) 68 4 = true :=
  case6Coordinates_of_block 3 68 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 3) 72 4 = true :=
  case6Coordinates_of_block 3 72 4 case6Block3FastCheck (by decide)

theorem case6Block3CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 3) 76 1 = true :=
  case6Coordinates_of_block 3 76 1 case6Block3FastCheck (by decide)

theorem case6Block3CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 4 4 case6Block3CoordChunk0 case6Block3CoordChunk1

theorem case6Block3CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 8 4 case6Block3CoordinatesPrefix8 case6Block3CoordChunk2

theorem case6Block3CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 12 4 case6Block3CoordinatesPrefix12 case6Block3CoordChunk3

theorem case6Block3CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 16 4 case6Block3CoordinatesPrefix16 case6Block3CoordChunk4

theorem case6Block3CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 20 4 case6Block3CoordinatesPrefix20 case6Block3CoordChunk5

theorem case6Block3CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 24 4 case6Block3CoordinatesPrefix24 case6Block3CoordChunk6

theorem case6Block3CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 28 4 case6Block3CoordinatesPrefix28 case6Block3CoordChunk7

theorem case6Block3CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 32 4 case6Block3CoordinatesPrefix32 case6Block3CoordChunk8

theorem case6Block3CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 36 4 case6Block3CoordinatesPrefix36 case6Block3CoordChunk9

theorem case6Block3CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 40 4 case6Block3CoordinatesPrefix40 case6Block3CoordChunk10

theorem case6Block3CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 44 4 case6Block3CoordinatesPrefix44 case6Block3CoordChunk11

theorem case6Block3CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 48 4 case6Block3CoordinatesPrefix48 case6Block3CoordChunk12

theorem case6Block3CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 52 4 case6Block3CoordinatesPrefix52 case6Block3CoordChunk13

theorem case6Block3CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 56 4 case6Block3CoordinatesPrefix56 case6Block3CoordChunk14

theorem case6Block3CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 60 4 case6Block3CoordinatesPrefix60 case6Block3CoordChunk15

theorem case6Block3CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 64 4 case6Block3CoordinatesPrefix64 case6Block3CoordChunk16

theorem case6Block3CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 68 4 case6Block3CoordinatesPrefix68 case6Block3CoordChunk17

theorem case6Block3CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 72 4 case6Block3CoordinatesPrefix72 case6Block3CoordChunk18

theorem case6Block3Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 76 1 case6Block3CoordinatesPrefix76 case6Block3CoordChunk19

theorem case6Block3CacheLength :
    (case6LookupBlock case6BlockCache 3).length = 77 := by decide

theorem case6BlockChunk3 : case6RangeCheck case6BlockOk 3 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 3 case6Block3CacheLength case6Block3Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block4FastCheck : case6BlockOk 4 = true :=
  case6FastBlock_sound 4 (by decide +kernel)

theorem case6Block4CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 4 = true :=
  case6Coordinates_of_block 4 0 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 4) 4 4 = true :=
  case6Coordinates_of_block 4 4 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 4) 8 4 = true :=
  case6Coordinates_of_block 4 8 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 4) 12 4 = true :=
  case6Coordinates_of_block 4 12 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 4) 16 4 = true :=
  case6Coordinates_of_block 4 16 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 4) 20 4 = true :=
  case6Coordinates_of_block 4 20 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 4) 24 4 = true :=
  case6Coordinates_of_block 4 24 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 4) 28 4 = true :=
  case6Coordinates_of_block 4 28 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 4) 32 4 = true :=
  case6Coordinates_of_block 4 32 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 4) 36 4 = true :=
  case6Coordinates_of_block 4 36 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 4) 40 4 = true :=
  case6Coordinates_of_block 4 40 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 4) 44 4 = true :=
  case6Coordinates_of_block 4 44 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 4) 48 4 = true :=
  case6Coordinates_of_block 4 48 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 4) 52 4 = true :=
  case6Coordinates_of_block 4 52 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 4) 56 4 = true :=
  case6Coordinates_of_block 4 56 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 4) 60 4 = true :=
  case6Coordinates_of_block 4 60 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 4) 64 4 = true :=
  case6Coordinates_of_block 4 64 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 4) 68 4 = true :=
  case6Coordinates_of_block 4 68 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 4) 72 4 = true :=
  case6Coordinates_of_block 4 72 4 case6Block4FastCheck (by decide)

theorem case6Block4CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 4) 76 1 = true :=
  case6Coordinates_of_block 4 76 1 case6Block4FastCheck (by decide)

theorem case6Block4CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 4 4 case6Block4CoordChunk0 case6Block4CoordChunk1

theorem case6Block4CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 8 4 case6Block4CoordinatesPrefix8 case6Block4CoordChunk2

theorem case6Block4CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 12 4 case6Block4CoordinatesPrefix12 case6Block4CoordChunk3

theorem case6Block4CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 16 4 case6Block4CoordinatesPrefix16 case6Block4CoordChunk4

theorem case6Block4CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 20 4 case6Block4CoordinatesPrefix20 case6Block4CoordChunk5

theorem case6Block4CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 24 4 case6Block4CoordinatesPrefix24 case6Block4CoordChunk6

theorem case6Block4CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 28 4 case6Block4CoordinatesPrefix28 case6Block4CoordChunk7

theorem case6Block4CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 32 4 case6Block4CoordinatesPrefix32 case6Block4CoordChunk8

theorem case6Block4CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 36 4 case6Block4CoordinatesPrefix36 case6Block4CoordChunk9

theorem case6Block4CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 40 4 case6Block4CoordinatesPrefix40 case6Block4CoordChunk10

theorem case6Block4CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 44 4 case6Block4CoordinatesPrefix44 case6Block4CoordChunk11

theorem case6Block4CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 48 4 case6Block4CoordinatesPrefix48 case6Block4CoordChunk12

theorem case6Block4CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 52 4 case6Block4CoordinatesPrefix52 case6Block4CoordChunk13

theorem case6Block4CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 56 4 case6Block4CoordinatesPrefix56 case6Block4CoordChunk14

theorem case6Block4CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 60 4 case6Block4CoordinatesPrefix60 case6Block4CoordChunk15

theorem case6Block4CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 64 4 case6Block4CoordinatesPrefix64 case6Block4CoordChunk16

theorem case6Block4CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 68 4 case6Block4CoordinatesPrefix68 case6Block4CoordChunk17

theorem case6Block4CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 72 4 case6Block4CoordinatesPrefix72 case6Block4CoordChunk18

theorem case6Block4Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 76 1 case6Block4CoordinatesPrefix76 case6Block4CoordChunk19

theorem case6Block4CacheLength :
    (case6LookupBlock case6BlockCache 4).length = 77 := by decide

theorem case6BlockChunk4 : case6RangeCheck case6BlockOk 4 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 4 case6Block4CacheLength case6Block4Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block5FastCheck : case6BlockOk 5 = true :=
  case6FastBlock_sound 5 (by decide +kernel)

theorem case6Block5CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 4 = true :=
  case6Coordinates_of_block 5 0 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 5) 4 4 = true :=
  case6Coordinates_of_block 5 4 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 5) 8 4 = true :=
  case6Coordinates_of_block 5 8 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 5) 12 4 = true :=
  case6Coordinates_of_block 5 12 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 5) 16 4 = true :=
  case6Coordinates_of_block 5 16 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 5) 20 4 = true :=
  case6Coordinates_of_block 5 20 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 5) 24 4 = true :=
  case6Coordinates_of_block 5 24 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 5) 28 4 = true :=
  case6Coordinates_of_block 5 28 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 5) 32 4 = true :=
  case6Coordinates_of_block 5 32 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 5) 36 4 = true :=
  case6Coordinates_of_block 5 36 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 5) 40 4 = true :=
  case6Coordinates_of_block 5 40 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 5) 44 4 = true :=
  case6Coordinates_of_block 5 44 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 5) 48 4 = true :=
  case6Coordinates_of_block 5 48 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 5) 52 4 = true :=
  case6Coordinates_of_block 5 52 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 5) 56 4 = true :=
  case6Coordinates_of_block 5 56 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 5) 60 4 = true :=
  case6Coordinates_of_block 5 60 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 5) 64 4 = true :=
  case6Coordinates_of_block 5 64 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 5) 68 4 = true :=
  case6Coordinates_of_block 5 68 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 5) 72 4 = true :=
  case6Coordinates_of_block 5 72 4 case6Block5FastCheck (by decide)

theorem case6Block5CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 5) 76 1 = true :=
  case6Coordinates_of_block 5 76 1 case6Block5FastCheck (by decide)

theorem case6Block5CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 4 4 case6Block5CoordChunk0 case6Block5CoordChunk1

theorem case6Block5CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 8 4 case6Block5CoordinatesPrefix8 case6Block5CoordChunk2

theorem case6Block5CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 12 4 case6Block5CoordinatesPrefix12 case6Block5CoordChunk3

theorem case6Block5CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 16 4 case6Block5CoordinatesPrefix16 case6Block5CoordChunk4

theorem case6Block5CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 20 4 case6Block5CoordinatesPrefix20 case6Block5CoordChunk5

theorem case6Block5CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 24 4 case6Block5CoordinatesPrefix24 case6Block5CoordChunk6

theorem case6Block5CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 28 4 case6Block5CoordinatesPrefix28 case6Block5CoordChunk7

theorem case6Block5CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 32 4 case6Block5CoordinatesPrefix32 case6Block5CoordChunk8

theorem case6Block5CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 36 4 case6Block5CoordinatesPrefix36 case6Block5CoordChunk9

theorem case6Block5CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 40 4 case6Block5CoordinatesPrefix40 case6Block5CoordChunk10

theorem case6Block5CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 44 4 case6Block5CoordinatesPrefix44 case6Block5CoordChunk11

theorem case6Block5CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 48 4 case6Block5CoordinatesPrefix48 case6Block5CoordChunk12

theorem case6Block5CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 52 4 case6Block5CoordinatesPrefix52 case6Block5CoordChunk13

theorem case6Block5CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 56 4 case6Block5CoordinatesPrefix56 case6Block5CoordChunk14

theorem case6Block5CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 60 4 case6Block5CoordinatesPrefix60 case6Block5CoordChunk15

theorem case6Block5CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 64 4 case6Block5CoordinatesPrefix64 case6Block5CoordChunk16

theorem case6Block5CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 68 4 case6Block5CoordinatesPrefix68 case6Block5CoordChunk17

theorem case6Block5CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 72 4 case6Block5CoordinatesPrefix72 case6Block5CoordChunk18

theorem case6Block5Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 76 1 case6Block5CoordinatesPrefix76 case6Block5CoordChunk19

theorem case6Block5CacheLength :
    (case6LookupBlock case6BlockCache 5).length = 77 := by decide

theorem case6BlockChunk5 : case6RangeCheck case6BlockOk 5 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 5 case6Block5CacheLength case6Block5Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block6FastCheck : case6BlockOk 6 = true :=
  case6FastBlock_sound 6 (by decide +kernel)

theorem case6Block6CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 4 = true :=
  case6Coordinates_of_block 6 0 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 6) 4 4 = true :=
  case6Coordinates_of_block 6 4 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 6) 8 4 = true :=
  case6Coordinates_of_block 6 8 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 6) 12 4 = true :=
  case6Coordinates_of_block 6 12 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 6) 16 4 = true :=
  case6Coordinates_of_block 6 16 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 6) 20 4 = true :=
  case6Coordinates_of_block 6 20 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 6) 24 4 = true :=
  case6Coordinates_of_block 6 24 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 6) 28 4 = true :=
  case6Coordinates_of_block 6 28 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 6) 32 4 = true :=
  case6Coordinates_of_block 6 32 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 6) 36 4 = true :=
  case6Coordinates_of_block 6 36 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 6) 40 4 = true :=
  case6Coordinates_of_block 6 40 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 6) 44 4 = true :=
  case6Coordinates_of_block 6 44 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 6) 48 4 = true :=
  case6Coordinates_of_block 6 48 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 6) 52 4 = true :=
  case6Coordinates_of_block 6 52 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 6) 56 4 = true :=
  case6Coordinates_of_block 6 56 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 6) 60 4 = true :=
  case6Coordinates_of_block 6 60 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 6) 64 4 = true :=
  case6Coordinates_of_block 6 64 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 6) 68 4 = true :=
  case6Coordinates_of_block 6 68 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 6) 72 4 = true :=
  case6Coordinates_of_block 6 72 4 case6Block6FastCheck (by decide)

theorem case6Block6CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 6) 76 1 = true :=
  case6Coordinates_of_block 6 76 1 case6Block6FastCheck (by decide)

theorem case6Block6CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 4 4 case6Block6CoordChunk0 case6Block6CoordChunk1

theorem case6Block6CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 8 4 case6Block6CoordinatesPrefix8 case6Block6CoordChunk2

theorem case6Block6CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 12 4 case6Block6CoordinatesPrefix12 case6Block6CoordChunk3

theorem case6Block6CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 16 4 case6Block6CoordinatesPrefix16 case6Block6CoordChunk4

theorem case6Block6CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 20 4 case6Block6CoordinatesPrefix20 case6Block6CoordChunk5

theorem case6Block6CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 24 4 case6Block6CoordinatesPrefix24 case6Block6CoordChunk6

theorem case6Block6CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 28 4 case6Block6CoordinatesPrefix28 case6Block6CoordChunk7

theorem case6Block6CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 32 4 case6Block6CoordinatesPrefix32 case6Block6CoordChunk8

theorem case6Block6CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 36 4 case6Block6CoordinatesPrefix36 case6Block6CoordChunk9

theorem case6Block6CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 40 4 case6Block6CoordinatesPrefix40 case6Block6CoordChunk10

theorem case6Block6CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 44 4 case6Block6CoordinatesPrefix44 case6Block6CoordChunk11

theorem case6Block6CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 48 4 case6Block6CoordinatesPrefix48 case6Block6CoordChunk12

theorem case6Block6CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 52 4 case6Block6CoordinatesPrefix52 case6Block6CoordChunk13

theorem case6Block6CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 56 4 case6Block6CoordinatesPrefix56 case6Block6CoordChunk14

theorem case6Block6CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 60 4 case6Block6CoordinatesPrefix60 case6Block6CoordChunk15

theorem case6Block6CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 64 4 case6Block6CoordinatesPrefix64 case6Block6CoordChunk16

theorem case6Block6CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 68 4 case6Block6CoordinatesPrefix68 case6Block6CoordChunk17

theorem case6Block6CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 72 4 case6Block6CoordinatesPrefix72 case6Block6CoordChunk18

theorem case6Block6Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 76 1 case6Block6CoordinatesPrefix76 case6Block6CoordChunk19

theorem case6Block6CacheLength :
    (case6LookupBlock case6BlockCache 6).length = 77 := by decide

theorem case6BlockChunk6 : case6RangeCheck case6BlockOk 6 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 6 case6Block6CacheLength case6Block6Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block7FastCheck : case6BlockOk 7 = true :=
  case6FastBlock_sound 7 (by decide +kernel)

theorem case6Block7CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 4 = true :=
  case6Coordinates_of_block 7 0 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 7) 4 4 = true :=
  case6Coordinates_of_block 7 4 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 7) 8 4 = true :=
  case6Coordinates_of_block 7 8 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 7) 12 4 = true :=
  case6Coordinates_of_block 7 12 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 7) 16 4 = true :=
  case6Coordinates_of_block 7 16 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 7) 20 4 = true :=
  case6Coordinates_of_block 7 20 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 7) 24 4 = true :=
  case6Coordinates_of_block 7 24 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 7) 28 4 = true :=
  case6Coordinates_of_block 7 28 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 7) 32 4 = true :=
  case6Coordinates_of_block 7 32 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 7) 36 4 = true :=
  case6Coordinates_of_block 7 36 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 7) 40 4 = true :=
  case6Coordinates_of_block 7 40 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 7) 44 4 = true :=
  case6Coordinates_of_block 7 44 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 7) 48 4 = true :=
  case6Coordinates_of_block 7 48 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 7) 52 4 = true :=
  case6Coordinates_of_block 7 52 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 7) 56 4 = true :=
  case6Coordinates_of_block 7 56 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 7) 60 4 = true :=
  case6Coordinates_of_block 7 60 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 7) 64 4 = true :=
  case6Coordinates_of_block 7 64 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 7) 68 4 = true :=
  case6Coordinates_of_block 7 68 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 7) 72 4 = true :=
  case6Coordinates_of_block 7 72 4 case6Block7FastCheck (by decide)

theorem case6Block7CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 7) 76 1 = true :=
  case6Coordinates_of_block 7 76 1 case6Block7FastCheck (by decide)

theorem case6Block7CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 4 4 case6Block7CoordChunk0 case6Block7CoordChunk1

theorem case6Block7CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 8 4 case6Block7CoordinatesPrefix8 case6Block7CoordChunk2

theorem case6Block7CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 12 4 case6Block7CoordinatesPrefix12 case6Block7CoordChunk3

theorem case6Block7CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 16 4 case6Block7CoordinatesPrefix16 case6Block7CoordChunk4

theorem case6Block7CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 20 4 case6Block7CoordinatesPrefix20 case6Block7CoordChunk5

theorem case6Block7CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 24 4 case6Block7CoordinatesPrefix24 case6Block7CoordChunk6

theorem case6Block7CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 28 4 case6Block7CoordinatesPrefix28 case6Block7CoordChunk7

theorem case6Block7CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 32 4 case6Block7CoordinatesPrefix32 case6Block7CoordChunk8

theorem case6Block7CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 36 4 case6Block7CoordinatesPrefix36 case6Block7CoordChunk9

theorem case6Block7CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 40 4 case6Block7CoordinatesPrefix40 case6Block7CoordChunk10

theorem case6Block7CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 44 4 case6Block7CoordinatesPrefix44 case6Block7CoordChunk11

theorem case6Block7CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 48 4 case6Block7CoordinatesPrefix48 case6Block7CoordChunk12

theorem case6Block7CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 52 4 case6Block7CoordinatesPrefix52 case6Block7CoordChunk13

theorem case6Block7CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 56 4 case6Block7CoordinatesPrefix56 case6Block7CoordChunk14

theorem case6Block7CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 60 4 case6Block7CoordinatesPrefix60 case6Block7CoordChunk15

theorem case6Block7CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 64 4 case6Block7CoordinatesPrefix64 case6Block7CoordChunk16

theorem case6Block7CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 68 4 case6Block7CoordinatesPrefix68 case6Block7CoordChunk17

theorem case6Block7CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 72 4 case6Block7CoordinatesPrefix72 case6Block7CoordChunk18

theorem case6Block7Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 76 1 case6Block7CoordinatesPrefix76 case6Block7CoordChunk19

theorem case6Block7CacheLength :
    (case6LookupBlock case6BlockCache 7).length = 77 := by decide

theorem case6BlockChunk7 : case6RangeCheck case6BlockOk 7 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 7 case6Block7CacheLength case6Block7Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block8FastCheck : case6BlockOk 8 = true :=
  case6FastBlock_sound 8 (by decide +kernel)

theorem case6Block8CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 4 = true :=
  case6Coordinates_of_block 8 0 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 8) 4 4 = true :=
  case6Coordinates_of_block 8 4 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 8) 8 4 = true :=
  case6Coordinates_of_block 8 8 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 8) 12 4 = true :=
  case6Coordinates_of_block 8 12 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 8) 16 4 = true :=
  case6Coordinates_of_block 8 16 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 8) 20 4 = true :=
  case6Coordinates_of_block 8 20 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 8) 24 4 = true :=
  case6Coordinates_of_block 8 24 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 8) 28 4 = true :=
  case6Coordinates_of_block 8 28 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 8) 32 4 = true :=
  case6Coordinates_of_block 8 32 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 8) 36 4 = true :=
  case6Coordinates_of_block 8 36 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 8) 40 4 = true :=
  case6Coordinates_of_block 8 40 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 8) 44 4 = true :=
  case6Coordinates_of_block 8 44 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 8) 48 4 = true :=
  case6Coordinates_of_block 8 48 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 8) 52 4 = true :=
  case6Coordinates_of_block 8 52 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 8) 56 4 = true :=
  case6Coordinates_of_block 8 56 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 8) 60 4 = true :=
  case6Coordinates_of_block 8 60 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 8) 64 4 = true :=
  case6Coordinates_of_block 8 64 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 8) 68 4 = true :=
  case6Coordinates_of_block 8 68 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 8) 72 4 = true :=
  case6Coordinates_of_block 8 72 4 case6Block8FastCheck (by decide)

theorem case6Block8CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 8) 76 1 = true :=
  case6Coordinates_of_block 8 76 1 case6Block8FastCheck (by decide)

theorem case6Block8CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 4 4 case6Block8CoordChunk0 case6Block8CoordChunk1

theorem case6Block8CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 8 4 case6Block8CoordinatesPrefix8 case6Block8CoordChunk2

theorem case6Block8CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 12 4 case6Block8CoordinatesPrefix12 case6Block8CoordChunk3

theorem case6Block8CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 16 4 case6Block8CoordinatesPrefix16 case6Block8CoordChunk4

theorem case6Block8CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 20 4 case6Block8CoordinatesPrefix20 case6Block8CoordChunk5

theorem case6Block8CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 24 4 case6Block8CoordinatesPrefix24 case6Block8CoordChunk6

theorem case6Block8CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 28 4 case6Block8CoordinatesPrefix28 case6Block8CoordChunk7

theorem case6Block8CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 32 4 case6Block8CoordinatesPrefix32 case6Block8CoordChunk8

theorem case6Block8CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 36 4 case6Block8CoordinatesPrefix36 case6Block8CoordChunk9

theorem case6Block8CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 40 4 case6Block8CoordinatesPrefix40 case6Block8CoordChunk10

theorem case6Block8CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 44 4 case6Block8CoordinatesPrefix44 case6Block8CoordChunk11

theorem case6Block8CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 48 4 case6Block8CoordinatesPrefix48 case6Block8CoordChunk12

theorem case6Block8CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 52 4 case6Block8CoordinatesPrefix52 case6Block8CoordChunk13

theorem case6Block8CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 56 4 case6Block8CoordinatesPrefix56 case6Block8CoordChunk14

theorem case6Block8CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 60 4 case6Block8CoordinatesPrefix60 case6Block8CoordChunk15

theorem case6Block8CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 64 4 case6Block8CoordinatesPrefix64 case6Block8CoordChunk16

theorem case6Block8CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 68 4 case6Block8CoordinatesPrefix68 case6Block8CoordChunk17

theorem case6Block8CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 72 4 case6Block8CoordinatesPrefix72 case6Block8CoordChunk18

theorem case6Block8Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 76 1 case6Block8CoordinatesPrefix76 case6Block8CoordChunk19

theorem case6Block8CacheLength :
    (case6LookupBlock case6BlockCache 8).length = 77 := by decide

theorem case6BlockChunk8 : case6RangeCheck case6BlockOk 8 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 8 case6Block8CacheLength case6Block8Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block9FastCheck : case6BlockOk 9 = true :=
  case6FastBlock_sound 9 (by decide +kernel)

theorem case6Block9CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 4 = true :=
  case6Coordinates_of_block 9 0 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 9) 4 4 = true :=
  case6Coordinates_of_block 9 4 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 9) 8 4 = true :=
  case6Coordinates_of_block 9 8 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 9) 12 4 = true :=
  case6Coordinates_of_block 9 12 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 9) 16 4 = true :=
  case6Coordinates_of_block 9 16 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 9) 20 4 = true :=
  case6Coordinates_of_block 9 20 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 9) 24 4 = true :=
  case6Coordinates_of_block 9 24 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 9) 28 4 = true :=
  case6Coordinates_of_block 9 28 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 9) 32 4 = true :=
  case6Coordinates_of_block 9 32 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 9) 36 4 = true :=
  case6Coordinates_of_block 9 36 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 9) 40 4 = true :=
  case6Coordinates_of_block 9 40 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 9) 44 4 = true :=
  case6Coordinates_of_block 9 44 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 9) 48 4 = true :=
  case6Coordinates_of_block 9 48 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 9) 52 4 = true :=
  case6Coordinates_of_block 9 52 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 9) 56 4 = true :=
  case6Coordinates_of_block 9 56 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 9) 60 4 = true :=
  case6Coordinates_of_block 9 60 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 9) 64 4 = true :=
  case6Coordinates_of_block 9 64 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 9) 68 4 = true :=
  case6Coordinates_of_block 9 68 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 9) 72 4 = true :=
  case6Coordinates_of_block 9 72 4 case6Block9FastCheck (by decide)

theorem case6Block9CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 9) 76 1 = true :=
  case6Coordinates_of_block 9 76 1 case6Block9FastCheck (by decide)

theorem case6Block9CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 4 4 case6Block9CoordChunk0 case6Block9CoordChunk1

theorem case6Block9CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 8 4 case6Block9CoordinatesPrefix8 case6Block9CoordChunk2

theorem case6Block9CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 12 4 case6Block9CoordinatesPrefix12 case6Block9CoordChunk3

theorem case6Block9CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 16 4 case6Block9CoordinatesPrefix16 case6Block9CoordChunk4

theorem case6Block9CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 20 4 case6Block9CoordinatesPrefix20 case6Block9CoordChunk5

theorem case6Block9CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 24 4 case6Block9CoordinatesPrefix24 case6Block9CoordChunk6

theorem case6Block9CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 28 4 case6Block9CoordinatesPrefix28 case6Block9CoordChunk7

theorem case6Block9CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 32 4 case6Block9CoordinatesPrefix32 case6Block9CoordChunk8

theorem case6Block9CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 36 4 case6Block9CoordinatesPrefix36 case6Block9CoordChunk9

theorem case6Block9CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 40 4 case6Block9CoordinatesPrefix40 case6Block9CoordChunk10

theorem case6Block9CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 44 4 case6Block9CoordinatesPrefix44 case6Block9CoordChunk11

theorem case6Block9CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 48 4 case6Block9CoordinatesPrefix48 case6Block9CoordChunk12

theorem case6Block9CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 52 4 case6Block9CoordinatesPrefix52 case6Block9CoordChunk13

theorem case6Block9CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 56 4 case6Block9CoordinatesPrefix56 case6Block9CoordChunk14

theorem case6Block9CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 60 4 case6Block9CoordinatesPrefix60 case6Block9CoordChunk15

theorem case6Block9CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 64 4 case6Block9CoordinatesPrefix64 case6Block9CoordChunk16

theorem case6Block9CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 68 4 case6Block9CoordinatesPrefix68 case6Block9CoordChunk17

theorem case6Block9CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 72 4 case6Block9CoordinatesPrefix72 case6Block9CoordChunk18

theorem case6Block9Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 76 1 case6Block9CoordinatesPrefix76 case6Block9CoordChunk19

theorem case6Block9CacheLength :
    (case6LookupBlock case6BlockCache 9).length = 77 := by decide

theorem case6BlockChunk9 : case6RangeCheck case6BlockOk 9 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 9 case6Block9CacheLength case6Block9Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block10FastCheck : case6BlockOk 10 = true :=
  case6FastBlock_sound 10 (by decide +kernel)

theorem case6Block10CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 4 = true :=
  case6Coordinates_of_block 10 0 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 10) 4 4 = true :=
  case6Coordinates_of_block 10 4 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 10) 8 4 = true :=
  case6Coordinates_of_block 10 8 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 10) 12 4 = true :=
  case6Coordinates_of_block 10 12 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 10) 16 4 = true :=
  case6Coordinates_of_block 10 16 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 10) 20 4 = true :=
  case6Coordinates_of_block 10 20 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 10) 24 4 = true :=
  case6Coordinates_of_block 10 24 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 10) 28 4 = true :=
  case6Coordinates_of_block 10 28 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 10) 32 4 = true :=
  case6Coordinates_of_block 10 32 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 10) 36 4 = true :=
  case6Coordinates_of_block 10 36 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 10) 40 4 = true :=
  case6Coordinates_of_block 10 40 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 10) 44 4 = true :=
  case6Coordinates_of_block 10 44 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 10) 48 4 = true :=
  case6Coordinates_of_block 10 48 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 10) 52 4 = true :=
  case6Coordinates_of_block 10 52 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 10) 56 4 = true :=
  case6Coordinates_of_block 10 56 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 10) 60 4 = true :=
  case6Coordinates_of_block 10 60 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 10) 64 4 = true :=
  case6Coordinates_of_block 10 64 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 10) 68 4 = true :=
  case6Coordinates_of_block 10 68 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 10) 72 4 = true :=
  case6Coordinates_of_block 10 72 4 case6Block10FastCheck (by decide)

theorem case6Block10CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 10) 76 1 = true :=
  case6Coordinates_of_block 10 76 1 case6Block10FastCheck (by decide)

theorem case6Block10CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 4 4 case6Block10CoordChunk0 case6Block10CoordChunk1

theorem case6Block10CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 8 4 case6Block10CoordinatesPrefix8 case6Block10CoordChunk2

theorem case6Block10CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 12 4 case6Block10CoordinatesPrefix12 case6Block10CoordChunk3

theorem case6Block10CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 16 4 case6Block10CoordinatesPrefix16 case6Block10CoordChunk4

theorem case6Block10CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 20 4 case6Block10CoordinatesPrefix20 case6Block10CoordChunk5

theorem case6Block10CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 24 4 case6Block10CoordinatesPrefix24 case6Block10CoordChunk6

theorem case6Block10CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 28 4 case6Block10CoordinatesPrefix28 case6Block10CoordChunk7

theorem case6Block10CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 32 4 case6Block10CoordinatesPrefix32 case6Block10CoordChunk8

theorem case6Block10CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 36 4 case6Block10CoordinatesPrefix36 case6Block10CoordChunk9

theorem case6Block10CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 40 4 case6Block10CoordinatesPrefix40 case6Block10CoordChunk10

theorem case6Block10CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 44 4 case6Block10CoordinatesPrefix44 case6Block10CoordChunk11

theorem case6Block10CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 48 4 case6Block10CoordinatesPrefix48 case6Block10CoordChunk12

theorem case6Block10CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 52 4 case6Block10CoordinatesPrefix52 case6Block10CoordChunk13

theorem case6Block10CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 56 4 case6Block10CoordinatesPrefix56 case6Block10CoordChunk14

theorem case6Block10CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 60 4 case6Block10CoordinatesPrefix60 case6Block10CoordChunk15

theorem case6Block10CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 64 4 case6Block10CoordinatesPrefix64 case6Block10CoordChunk16

theorem case6Block10CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 68 4 case6Block10CoordinatesPrefix68 case6Block10CoordChunk17

theorem case6Block10CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 72 4 case6Block10CoordinatesPrefix72 case6Block10CoordChunk18

theorem case6Block10Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 10) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 10) 0 76 1 case6Block10CoordinatesPrefix76 case6Block10CoordChunk19

theorem case6Block10CacheLength :
    (case6LookupBlock case6BlockCache 10).length = 77 := by decide

theorem case6BlockChunk10 : case6RangeCheck case6BlockOk 10 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 10 case6Block10CacheLength case6Block10Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block11FastCheck : case6BlockOk 11 = true :=
  case6FastBlock_sound 11 (by decide +kernel)

theorem case6Block11CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 4 = true :=
  case6Coordinates_of_block 11 0 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 11) 4 4 = true :=
  case6Coordinates_of_block 11 4 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 11) 8 4 = true :=
  case6Coordinates_of_block 11 8 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 11) 12 4 = true :=
  case6Coordinates_of_block 11 12 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 11) 16 4 = true :=
  case6Coordinates_of_block 11 16 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 11) 20 4 = true :=
  case6Coordinates_of_block 11 20 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 11) 24 4 = true :=
  case6Coordinates_of_block 11 24 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 11) 28 4 = true :=
  case6Coordinates_of_block 11 28 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 11) 32 4 = true :=
  case6Coordinates_of_block 11 32 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 11) 36 4 = true :=
  case6Coordinates_of_block 11 36 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 11) 40 4 = true :=
  case6Coordinates_of_block 11 40 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 11) 44 4 = true :=
  case6Coordinates_of_block 11 44 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 11) 48 4 = true :=
  case6Coordinates_of_block 11 48 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 11) 52 4 = true :=
  case6Coordinates_of_block 11 52 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 11) 56 4 = true :=
  case6Coordinates_of_block 11 56 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 11) 60 4 = true :=
  case6Coordinates_of_block 11 60 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 11) 64 4 = true :=
  case6Coordinates_of_block 11 64 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 11) 68 4 = true :=
  case6Coordinates_of_block 11 68 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 11) 72 4 = true :=
  case6Coordinates_of_block 11 72 4 case6Block11FastCheck (by decide)

theorem case6Block11CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 11) 76 1 = true :=
  case6Coordinates_of_block 11 76 1 case6Block11FastCheck (by decide)

theorem case6Block11CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 4 4 case6Block11CoordChunk0 case6Block11CoordChunk1

theorem case6Block11CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 8 4 case6Block11CoordinatesPrefix8 case6Block11CoordChunk2

theorem case6Block11CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 12 4 case6Block11CoordinatesPrefix12 case6Block11CoordChunk3

theorem case6Block11CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 16 4 case6Block11CoordinatesPrefix16 case6Block11CoordChunk4

theorem case6Block11CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 20 4 case6Block11CoordinatesPrefix20 case6Block11CoordChunk5

theorem case6Block11CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 24 4 case6Block11CoordinatesPrefix24 case6Block11CoordChunk6

theorem case6Block11CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 28 4 case6Block11CoordinatesPrefix28 case6Block11CoordChunk7

theorem case6Block11CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 32 4 case6Block11CoordinatesPrefix32 case6Block11CoordChunk8

theorem case6Block11CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 36 4 case6Block11CoordinatesPrefix36 case6Block11CoordChunk9

theorem case6Block11CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 40 4 case6Block11CoordinatesPrefix40 case6Block11CoordChunk10

theorem case6Block11CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 44 4 case6Block11CoordinatesPrefix44 case6Block11CoordChunk11

theorem case6Block11CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 48 4 case6Block11CoordinatesPrefix48 case6Block11CoordChunk12

theorem case6Block11CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 52 4 case6Block11CoordinatesPrefix52 case6Block11CoordChunk13

theorem case6Block11CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 56 4 case6Block11CoordinatesPrefix56 case6Block11CoordChunk14

theorem case6Block11CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 60 4 case6Block11CoordinatesPrefix60 case6Block11CoordChunk15

theorem case6Block11CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 64 4 case6Block11CoordinatesPrefix64 case6Block11CoordChunk16

theorem case6Block11CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 68 4 case6Block11CoordinatesPrefix68 case6Block11CoordChunk17

theorem case6Block11CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 72 4 case6Block11CoordinatesPrefix72 case6Block11CoordChunk18

theorem case6Block11Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 76 1 case6Block11CoordinatesPrefix76 case6Block11CoordChunk19

theorem case6Block11CacheLength :
    (case6LookupBlock case6BlockCache 11).length = 77 := by decide

theorem case6BlockChunk11 : case6RangeCheck case6BlockOk 11 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 11 case6Block11CacheLength case6Block11Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block12FastCheck : case6BlockOk 12 = true :=
  case6FastBlock_sound 12 (by decide +kernel)

theorem case6Block12CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 4 = true :=
  case6Coordinates_of_block 12 0 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 12) 4 4 = true :=
  case6Coordinates_of_block 12 4 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 12) 8 4 = true :=
  case6Coordinates_of_block 12 8 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 12) 12 4 = true :=
  case6Coordinates_of_block 12 12 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 12) 16 4 = true :=
  case6Coordinates_of_block 12 16 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 12) 20 4 = true :=
  case6Coordinates_of_block 12 20 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 12) 24 4 = true :=
  case6Coordinates_of_block 12 24 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 12) 28 4 = true :=
  case6Coordinates_of_block 12 28 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 12) 32 4 = true :=
  case6Coordinates_of_block 12 32 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 12) 36 4 = true :=
  case6Coordinates_of_block 12 36 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 12) 40 4 = true :=
  case6Coordinates_of_block 12 40 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 12) 44 4 = true :=
  case6Coordinates_of_block 12 44 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 12) 48 4 = true :=
  case6Coordinates_of_block 12 48 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 12) 52 4 = true :=
  case6Coordinates_of_block 12 52 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 12) 56 4 = true :=
  case6Coordinates_of_block 12 56 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 12) 60 4 = true :=
  case6Coordinates_of_block 12 60 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 12) 64 4 = true :=
  case6Coordinates_of_block 12 64 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 12) 68 4 = true :=
  case6Coordinates_of_block 12 68 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 12) 72 4 = true :=
  case6Coordinates_of_block 12 72 4 case6Block12FastCheck (by decide)

theorem case6Block12CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 12) 76 1 = true :=
  case6Coordinates_of_block 12 76 1 case6Block12FastCheck (by decide)

theorem case6Block12CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 4 4 case6Block12CoordChunk0 case6Block12CoordChunk1

theorem case6Block12CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 8 4 case6Block12CoordinatesPrefix8 case6Block12CoordChunk2

theorem case6Block12CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 12 4 case6Block12CoordinatesPrefix12 case6Block12CoordChunk3

theorem case6Block12CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 16 4 case6Block12CoordinatesPrefix16 case6Block12CoordChunk4

theorem case6Block12CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 20 4 case6Block12CoordinatesPrefix20 case6Block12CoordChunk5

theorem case6Block12CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 24 4 case6Block12CoordinatesPrefix24 case6Block12CoordChunk6

theorem case6Block12CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 28 4 case6Block12CoordinatesPrefix28 case6Block12CoordChunk7

theorem case6Block12CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 32 4 case6Block12CoordinatesPrefix32 case6Block12CoordChunk8

theorem case6Block12CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 36 4 case6Block12CoordinatesPrefix36 case6Block12CoordChunk9

theorem case6Block12CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 40 4 case6Block12CoordinatesPrefix40 case6Block12CoordChunk10

theorem case6Block12CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 44 4 case6Block12CoordinatesPrefix44 case6Block12CoordChunk11

theorem case6Block12CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 48 4 case6Block12CoordinatesPrefix48 case6Block12CoordChunk12

theorem case6Block12CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 52 4 case6Block12CoordinatesPrefix52 case6Block12CoordChunk13

theorem case6Block12CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 56 4 case6Block12CoordinatesPrefix56 case6Block12CoordChunk14

theorem case6Block12CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 60 4 case6Block12CoordinatesPrefix60 case6Block12CoordChunk15

theorem case6Block12CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 64 4 case6Block12CoordinatesPrefix64 case6Block12CoordChunk16

theorem case6Block12CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 68 4 case6Block12CoordinatesPrefix68 case6Block12CoordChunk17

theorem case6Block12CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 72 4 case6Block12CoordinatesPrefix72 case6Block12CoordChunk18

theorem case6Block12Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 76 1 case6Block12CoordinatesPrefix76 case6Block12CoordChunk19

theorem case6Block12CacheLength :
    (case6LookupBlock case6BlockCache 12).length = 77 := by decide

theorem case6BlockChunk12 : case6RangeCheck case6BlockOk 12 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 12 case6Block12CacheLength case6Block12Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block13FastCheck : case6BlockOk 13 = true :=
  case6FastBlock_sound 13 (by decide +kernel)

theorem case6Block13CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 4 = true :=
  case6Coordinates_of_block 13 0 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 13) 4 4 = true :=
  case6Coordinates_of_block 13 4 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 13) 8 4 = true :=
  case6Coordinates_of_block 13 8 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 13) 12 4 = true :=
  case6Coordinates_of_block 13 12 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 13) 16 4 = true :=
  case6Coordinates_of_block 13 16 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 13) 20 4 = true :=
  case6Coordinates_of_block 13 20 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 13) 24 4 = true :=
  case6Coordinates_of_block 13 24 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 13) 28 4 = true :=
  case6Coordinates_of_block 13 28 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 13) 32 4 = true :=
  case6Coordinates_of_block 13 32 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 13) 36 4 = true :=
  case6Coordinates_of_block 13 36 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 13) 40 4 = true :=
  case6Coordinates_of_block 13 40 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 13) 44 4 = true :=
  case6Coordinates_of_block 13 44 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 13) 48 4 = true :=
  case6Coordinates_of_block 13 48 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 13) 52 4 = true :=
  case6Coordinates_of_block 13 52 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 13) 56 4 = true :=
  case6Coordinates_of_block 13 56 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 13) 60 4 = true :=
  case6Coordinates_of_block 13 60 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 13) 64 4 = true :=
  case6Coordinates_of_block 13 64 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 13) 68 4 = true :=
  case6Coordinates_of_block 13 68 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 13) 72 4 = true :=
  case6Coordinates_of_block 13 72 4 case6Block13FastCheck (by decide)

theorem case6Block13CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 13) 76 1 = true :=
  case6Coordinates_of_block 13 76 1 case6Block13FastCheck (by decide)

theorem case6Block13CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 4 4 case6Block13CoordChunk0 case6Block13CoordChunk1

theorem case6Block13CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 8 4 case6Block13CoordinatesPrefix8 case6Block13CoordChunk2

theorem case6Block13CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 12 4 case6Block13CoordinatesPrefix12 case6Block13CoordChunk3

theorem case6Block13CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 16 4 case6Block13CoordinatesPrefix16 case6Block13CoordChunk4

theorem case6Block13CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 20 4 case6Block13CoordinatesPrefix20 case6Block13CoordChunk5

theorem case6Block13CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 24 4 case6Block13CoordinatesPrefix24 case6Block13CoordChunk6

theorem case6Block13CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 28 4 case6Block13CoordinatesPrefix28 case6Block13CoordChunk7

theorem case6Block13CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 32 4 case6Block13CoordinatesPrefix32 case6Block13CoordChunk8

theorem case6Block13CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 36 4 case6Block13CoordinatesPrefix36 case6Block13CoordChunk9

theorem case6Block13CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 40 4 case6Block13CoordinatesPrefix40 case6Block13CoordChunk10

theorem case6Block13CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 44 4 case6Block13CoordinatesPrefix44 case6Block13CoordChunk11

theorem case6Block13CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 48 4 case6Block13CoordinatesPrefix48 case6Block13CoordChunk12

theorem case6Block13CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 52 4 case6Block13CoordinatesPrefix52 case6Block13CoordChunk13

theorem case6Block13CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 56 4 case6Block13CoordinatesPrefix56 case6Block13CoordChunk14

theorem case6Block13CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 60 4 case6Block13CoordinatesPrefix60 case6Block13CoordChunk15

theorem case6Block13CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 64 4 case6Block13CoordinatesPrefix64 case6Block13CoordChunk16

theorem case6Block13CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 68 4 case6Block13CoordinatesPrefix68 case6Block13CoordChunk17

theorem case6Block13CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 72 4 case6Block13CoordinatesPrefix72 case6Block13CoordChunk18

theorem case6Block13Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 76 1 case6Block13CoordinatesPrefix76 case6Block13CoordChunk19

theorem case6Block13CacheLength :
    (case6LookupBlock case6BlockCache 13).length = 77 := by decide

theorem case6BlockChunk13 : case6RangeCheck case6BlockOk 13 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 13 case6Block13CacheLength case6Block13Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block14FastCheck : case6BlockOk 14 = true :=
  case6FastBlock_sound 14 (by decide +kernel)

theorem case6Block14CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 4 = true :=
  case6Coordinates_of_block 14 0 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 14) 4 4 = true :=
  case6Coordinates_of_block 14 4 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 14) 8 4 = true :=
  case6Coordinates_of_block 14 8 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 14) 12 4 = true :=
  case6Coordinates_of_block 14 12 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 14) 16 4 = true :=
  case6Coordinates_of_block 14 16 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 14) 20 4 = true :=
  case6Coordinates_of_block 14 20 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 14) 24 4 = true :=
  case6Coordinates_of_block 14 24 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 14) 28 4 = true :=
  case6Coordinates_of_block 14 28 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 14) 32 4 = true :=
  case6Coordinates_of_block 14 32 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 14) 36 4 = true :=
  case6Coordinates_of_block 14 36 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 14) 40 4 = true :=
  case6Coordinates_of_block 14 40 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 14) 44 4 = true :=
  case6Coordinates_of_block 14 44 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 14) 48 4 = true :=
  case6Coordinates_of_block 14 48 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 14) 52 4 = true :=
  case6Coordinates_of_block 14 52 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 14) 56 4 = true :=
  case6Coordinates_of_block 14 56 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 14) 60 4 = true :=
  case6Coordinates_of_block 14 60 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 14) 64 4 = true :=
  case6Coordinates_of_block 14 64 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 14) 68 4 = true :=
  case6Coordinates_of_block 14 68 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 14) 72 4 = true :=
  case6Coordinates_of_block 14 72 4 case6Block14FastCheck (by decide)

theorem case6Block14CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 14) 76 1 = true :=
  case6Coordinates_of_block 14 76 1 case6Block14FastCheck (by decide)

theorem case6Block14CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 4 4 case6Block14CoordChunk0 case6Block14CoordChunk1

theorem case6Block14CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 8 4 case6Block14CoordinatesPrefix8 case6Block14CoordChunk2

theorem case6Block14CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 12 4 case6Block14CoordinatesPrefix12 case6Block14CoordChunk3

theorem case6Block14CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 16 4 case6Block14CoordinatesPrefix16 case6Block14CoordChunk4

theorem case6Block14CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 20 4 case6Block14CoordinatesPrefix20 case6Block14CoordChunk5

theorem case6Block14CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 24 4 case6Block14CoordinatesPrefix24 case6Block14CoordChunk6

theorem case6Block14CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 28 4 case6Block14CoordinatesPrefix28 case6Block14CoordChunk7

theorem case6Block14CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 32 4 case6Block14CoordinatesPrefix32 case6Block14CoordChunk8

theorem case6Block14CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 36 4 case6Block14CoordinatesPrefix36 case6Block14CoordChunk9

theorem case6Block14CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 40 4 case6Block14CoordinatesPrefix40 case6Block14CoordChunk10

theorem case6Block14CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 44 4 case6Block14CoordinatesPrefix44 case6Block14CoordChunk11

theorem case6Block14CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 48 4 case6Block14CoordinatesPrefix48 case6Block14CoordChunk12

theorem case6Block14CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 52 4 case6Block14CoordinatesPrefix52 case6Block14CoordChunk13

theorem case6Block14CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 56 4 case6Block14CoordinatesPrefix56 case6Block14CoordChunk14

theorem case6Block14CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 60 4 case6Block14CoordinatesPrefix60 case6Block14CoordChunk15

theorem case6Block14CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 64 4 case6Block14CoordinatesPrefix64 case6Block14CoordChunk16

theorem case6Block14CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 68 4 case6Block14CoordinatesPrefix68 case6Block14CoordChunk17

theorem case6Block14CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 72 4 case6Block14CoordinatesPrefix72 case6Block14CoordChunk18

theorem case6Block14Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 76 1 case6Block14CoordinatesPrefix76 case6Block14CoordChunk19

theorem case6Block14CacheLength :
    (case6LookupBlock case6BlockCache 14).length = 77 := by decide

theorem case6BlockChunk14 : case6RangeCheck case6BlockOk 14 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 14 case6Block14CacheLength case6Block14Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block15FastCheck : case6BlockOk 15 = true :=
  case6FastBlock_sound 15 (by decide +kernel)

theorem case6Block15CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 4 = true :=
  case6Coordinates_of_block 15 0 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 15) 4 4 = true :=
  case6Coordinates_of_block 15 4 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 15) 8 4 = true :=
  case6Coordinates_of_block 15 8 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 15) 12 4 = true :=
  case6Coordinates_of_block 15 12 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 15) 16 4 = true :=
  case6Coordinates_of_block 15 16 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 15) 20 4 = true :=
  case6Coordinates_of_block 15 20 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 15) 24 4 = true :=
  case6Coordinates_of_block 15 24 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 15) 28 4 = true :=
  case6Coordinates_of_block 15 28 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 15) 32 4 = true :=
  case6Coordinates_of_block 15 32 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 15) 36 4 = true :=
  case6Coordinates_of_block 15 36 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 15) 40 4 = true :=
  case6Coordinates_of_block 15 40 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 15) 44 4 = true :=
  case6Coordinates_of_block 15 44 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 15) 48 4 = true :=
  case6Coordinates_of_block 15 48 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 15) 52 4 = true :=
  case6Coordinates_of_block 15 52 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 15) 56 4 = true :=
  case6Coordinates_of_block 15 56 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 15) 60 4 = true :=
  case6Coordinates_of_block 15 60 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 15) 64 4 = true :=
  case6Coordinates_of_block 15 64 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 15) 68 4 = true :=
  case6Coordinates_of_block 15 68 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 15) 72 4 = true :=
  case6Coordinates_of_block 15 72 4 case6Block15FastCheck (by decide)

theorem case6Block15CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 15) 76 1 = true :=
  case6Coordinates_of_block 15 76 1 case6Block15FastCheck (by decide)

theorem case6Block15CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 4 4 case6Block15CoordChunk0 case6Block15CoordChunk1

theorem case6Block15CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 8 4 case6Block15CoordinatesPrefix8 case6Block15CoordChunk2

theorem case6Block15CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 12 4 case6Block15CoordinatesPrefix12 case6Block15CoordChunk3

theorem case6Block15CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 16 4 case6Block15CoordinatesPrefix16 case6Block15CoordChunk4

theorem case6Block15CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 20 4 case6Block15CoordinatesPrefix20 case6Block15CoordChunk5

theorem case6Block15CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 24 4 case6Block15CoordinatesPrefix24 case6Block15CoordChunk6

theorem case6Block15CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 28 4 case6Block15CoordinatesPrefix28 case6Block15CoordChunk7

theorem case6Block15CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 32 4 case6Block15CoordinatesPrefix32 case6Block15CoordChunk8

theorem case6Block15CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 36 4 case6Block15CoordinatesPrefix36 case6Block15CoordChunk9

theorem case6Block15CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 40 4 case6Block15CoordinatesPrefix40 case6Block15CoordChunk10

theorem case6Block15CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 44 4 case6Block15CoordinatesPrefix44 case6Block15CoordChunk11

theorem case6Block15CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 48 4 case6Block15CoordinatesPrefix48 case6Block15CoordChunk12

theorem case6Block15CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 52 4 case6Block15CoordinatesPrefix52 case6Block15CoordChunk13

theorem case6Block15CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 56 4 case6Block15CoordinatesPrefix56 case6Block15CoordChunk14

theorem case6Block15CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 60 4 case6Block15CoordinatesPrefix60 case6Block15CoordChunk15

theorem case6Block15CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 64 4 case6Block15CoordinatesPrefix64 case6Block15CoordChunk16

theorem case6Block15CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 68 4 case6Block15CoordinatesPrefix68 case6Block15CoordChunk17

theorem case6Block15CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 72 4 case6Block15CoordinatesPrefix72 case6Block15CoordChunk18

theorem case6Block15Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 76 1 case6Block15CoordinatesPrefix76 case6Block15CoordChunk19

theorem case6Block15CacheLength :
    (case6LookupBlock case6BlockCache 15).length = 77 := by decide

theorem case6BlockChunk15 : case6RangeCheck case6BlockOk 15 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 15 case6Block15CacheLength case6Block15Coordinates)

end Conjectures.Erdos.P931.FourThree
