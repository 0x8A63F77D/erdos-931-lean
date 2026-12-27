module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block0FastCheck : case4BlockOk 0 = true :=
  case4FastBlock_sound 0 (by decide +kernel)

theorem case4Block0CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 4 = true :=
  case4Coordinates_of_block 0 0 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 0) 4 4 = true :=
  case4Coordinates_of_block 0 4 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 0) 8 4 = true :=
  case4Coordinates_of_block 0 8 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 0) 12 4 = true :=
  case4Coordinates_of_block 0 12 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 0) 16 4 = true :=
  case4Coordinates_of_block 0 16 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 0) 20 4 = true :=
  case4Coordinates_of_block 0 20 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 0) 24 4 = true :=
  case4Coordinates_of_block 0 24 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 0) 28 4 = true :=
  case4Coordinates_of_block 0 28 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 0) 32 4 = true :=
  case4Coordinates_of_block 0 32 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 0) 36 4 = true :=
  case4Coordinates_of_block 0 36 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 0) 40 4 = true :=
  case4Coordinates_of_block 0 40 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 0) 44 4 = true :=
  case4Coordinates_of_block 0 44 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 0) 48 4 = true :=
  case4Coordinates_of_block 0 48 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 0) 52 4 = true :=
  case4Coordinates_of_block 0 52 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 0) 56 4 = true :=
  case4Coordinates_of_block 0 56 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 0) 60 4 = true :=
  case4Coordinates_of_block 0 60 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 0) 64 4 = true :=
  case4Coordinates_of_block 0 64 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 0) 68 4 = true :=
  case4Coordinates_of_block 0 68 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 0) 72 4 = true :=
  case4Coordinates_of_block 0 72 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 0) 76 4 = true :=
  case4Coordinates_of_block 0 76 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 0) 80 4 = true :=
  case4Coordinates_of_block 0 80 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 0) 84 4 = true :=
  case4Coordinates_of_block 0 84 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 0) 88 4 = true :=
  case4Coordinates_of_block 0 88 4 case4Block0FastCheck (by decide)

theorem case4Block0CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 4 4 case4Block0CoordChunk0 case4Block0CoordChunk1

theorem case4Block0CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 8 4 case4Block0CoordinatesPrefix8 case4Block0CoordChunk2

theorem case4Block0CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 12 4 case4Block0CoordinatesPrefix12 case4Block0CoordChunk3

theorem case4Block0CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 16 4 case4Block0CoordinatesPrefix16 case4Block0CoordChunk4

theorem case4Block0CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 20 4 case4Block0CoordinatesPrefix20 case4Block0CoordChunk5

theorem case4Block0CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 24 4 case4Block0CoordinatesPrefix24 case4Block0CoordChunk6

theorem case4Block0CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 28 4 case4Block0CoordinatesPrefix28 case4Block0CoordChunk7

theorem case4Block0CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 32 4 case4Block0CoordinatesPrefix32 case4Block0CoordChunk8

theorem case4Block0CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 36 4 case4Block0CoordinatesPrefix36 case4Block0CoordChunk9

theorem case4Block0CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 40 4 case4Block0CoordinatesPrefix40 case4Block0CoordChunk10

theorem case4Block0CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 44 4 case4Block0CoordinatesPrefix44 case4Block0CoordChunk11

theorem case4Block0CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 48 4 case4Block0CoordinatesPrefix48 case4Block0CoordChunk12

theorem case4Block0CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 52 4 case4Block0CoordinatesPrefix52 case4Block0CoordChunk13

theorem case4Block0CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 56 4 case4Block0CoordinatesPrefix56 case4Block0CoordChunk14

theorem case4Block0CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 60 4 case4Block0CoordinatesPrefix60 case4Block0CoordChunk15

theorem case4Block0CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 64 4 case4Block0CoordinatesPrefix64 case4Block0CoordChunk16

theorem case4Block0CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 68 4 case4Block0CoordinatesPrefix68 case4Block0CoordChunk17

theorem case4Block0CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 72 4 case4Block0CoordinatesPrefix72 case4Block0CoordChunk18

theorem case4Block0CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 76 4 case4Block0CoordinatesPrefix76 case4Block0CoordChunk19

theorem case4Block0CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 80 4 case4Block0CoordinatesPrefix80 case4Block0CoordChunk20

theorem case4Block0CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 84 4 case4Block0CoordinatesPrefix84 case4Block0CoordChunk21

theorem case4Block0Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 0) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 0) 0 88 4 case4Block0CoordinatesPrefix88 case4Block0CoordChunk22

theorem case4Block0CacheLength :
    (case4LookupBlock case4BlockCache 0).length = 92 := by decide

theorem case4BlockChunk0 : case4RangeCheck case4BlockOk 0 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 0 case4Block0CacheLength case4Block0Coordinates)

private theorem case4Block1FastCheck : case4BlockOk 1 = true :=
  case4FastBlock_sound 1 (by decide +kernel)

theorem case4Block1CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 4 = true :=
  case4Coordinates_of_block 1 0 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 1) 4 4 = true :=
  case4Coordinates_of_block 1 4 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 1) 8 4 = true :=
  case4Coordinates_of_block 1 8 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 1) 12 4 = true :=
  case4Coordinates_of_block 1 12 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 1) 16 4 = true :=
  case4Coordinates_of_block 1 16 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 1) 20 4 = true :=
  case4Coordinates_of_block 1 20 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 1) 24 4 = true :=
  case4Coordinates_of_block 1 24 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 1) 28 4 = true :=
  case4Coordinates_of_block 1 28 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 1) 32 4 = true :=
  case4Coordinates_of_block 1 32 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 1) 36 4 = true :=
  case4Coordinates_of_block 1 36 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 1) 40 4 = true :=
  case4Coordinates_of_block 1 40 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 1) 44 4 = true :=
  case4Coordinates_of_block 1 44 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 1) 48 4 = true :=
  case4Coordinates_of_block 1 48 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 1) 52 4 = true :=
  case4Coordinates_of_block 1 52 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 1) 56 4 = true :=
  case4Coordinates_of_block 1 56 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 1) 60 4 = true :=
  case4Coordinates_of_block 1 60 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 1) 64 4 = true :=
  case4Coordinates_of_block 1 64 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 1) 68 4 = true :=
  case4Coordinates_of_block 1 68 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 1) 72 4 = true :=
  case4Coordinates_of_block 1 72 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 1) 76 4 = true :=
  case4Coordinates_of_block 1 76 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 1) 80 4 = true :=
  case4Coordinates_of_block 1 80 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 1) 84 4 = true :=
  case4Coordinates_of_block 1 84 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 1) 88 4 = true :=
  case4Coordinates_of_block 1 88 4 case4Block1FastCheck (by decide)

theorem case4Block1CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 4 4 case4Block1CoordChunk0 case4Block1CoordChunk1

theorem case4Block1CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 8 4 case4Block1CoordinatesPrefix8 case4Block1CoordChunk2

theorem case4Block1CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 12 4 case4Block1CoordinatesPrefix12 case4Block1CoordChunk3

theorem case4Block1CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 16 4 case4Block1CoordinatesPrefix16 case4Block1CoordChunk4

theorem case4Block1CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 20 4 case4Block1CoordinatesPrefix20 case4Block1CoordChunk5

theorem case4Block1CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 24 4 case4Block1CoordinatesPrefix24 case4Block1CoordChunk6

theorem case4Block1CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 28 4 case4Block1CoordinatesPrefix28 case4Block1CoordChunk7

theorem case4Block1CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 32 4 case4Block1CoordinatesPrefix32 case4Block1CoordChunk8

theorem case4Block1CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 36 4 case4Block1CoordinatesPrefix36 case4Block1CoordChunk9

theorem case4Block1CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 40 4 case4Block1CoordinatesPrefix40 case4Block1CoordChunk10

theorem case4Block1CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 44 4 case4Block1CoordinatesPrefix44 case4Block1CoordChunk11

theorem case4Block1CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 48 4 case4Block1CoordinatesPrefix48 case4Block1CoordChunk12

theorem case4Block1CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 52 4 case4Block1CoordinatesPrefix52 case4Block1CoordChunk13

theorem case4Block1CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 56 4 case4Block1CoordinatesPrefix56 case4Block1CoordChunk14

theorem case4Block1CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 60 4 case4Block1CoordinatesPrefix60 case4Block1CoordChunk15

theorem case4Block1CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 64 4 case4Block1CoordinatesPrefix64 case4Block1CoordChunk16

theorem case4Block1CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 68 4 case4Block1CoordinatesPrefix68 case4Block1CoordChunk17

theorem case4Block1CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 72 4 case4Block1CoordinatesPrefix72 case4Block1CoordChunk18

theorem case4Block1CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 76 4 case4Block1CoordinatesPrefix76 case4Block1CoordChunk19

theorem case4Block1CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 80 4 case4Block1CoordinatesPrefix80 case4Block1CoordChunk20

theorem case4Block1CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 84 4 case4Block1CoordinatesPrefix84 case4Block1CoordChunk21

theorem case4Block1Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 1) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 1) 0 88 4 case4Block1CoordinatesPrefix88 case4Block1CoordChunk22

theorem case4Block1CacheLength :
    (case4LookupBlock case4BlockCache 1).length = 92 := by decide

theorem case4BlockChunk1 : case4RangeCheck case4BlockOk 1 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 1 case4Block1CacheLength case4Block1Coordinates)

private theorem case4Block2FastCheck : case4BlockOk 2 = true :=
  case4FastBlock_sound 2 (by decide +kernel)

theorem case4Block2CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 4 = true :=
  case4Coordinates_of_block 2 0 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 2) 4 4 = true :=
  case4Coordinates_of_block 2 4 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 2) 8 4 = true :=
  case4Coordinates_of_block 2 8 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 2) 12 4 = true :=
  case4Coordinates_of_block 2 12 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 2) 16 4 = true :=
  case4Coordinates_of_block 2 16 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 2) 20 4 = true :=
  case4Coordinates_of_block 2 20 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 2) 24 4 = true :=
  case4Coordinates_of_block 2 24 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 2) 28 4 = true :=
  case4Coordinates_of_block 2 28 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 2) 32 4 = true :=
  case4Coordinates_of_block 2 32 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 2) 36 4 = true :=
  case4Coordinates_of_block 2 36 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 2) 40 4 = true :=
  case4Coordinates_of_block 2 40 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 2) 44 4 = true :=
  case4Coordinates_of_block 2 44 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 2) 48 4 = true :=
  case4Coordinates_of_block 2 48 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 2) 52 4 = true :=
  case4Coordinates_of_block 2 52 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 2) 56 4 = true :=
  case4Coordinates_of_block 2 56 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 2) 60 4 = true :=
  case4Coordinates_of_block 2 60 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 2) 64 4 = true :=
  case4Coordinates_of_block 2 64 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 2) 68 4 = true :=
  case4Coordinates_of_block 2 68 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 2) 72 4 = true :=
  case4Coordinates_of_block 2 72 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 2) 76 4 = true :=
  case4Coordinates_of_block 2 76 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 2) 80 4 = true :=
  case4Coordinates_of_block 2 80 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 2) 84 4 = true :=
  case4Coordinates_of_block 2 84 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 2) 88 4 = true :=
  case4Coordinates_of_block 2 88 4 case4Block2FastCheck (by decide)

theorem case4Block2CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 4 4 case4Block2CoordChunk0 case4Block2CoordChunk1

theorem case4Block2CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 8 4 case4Block2CoordinatesPrefix8 case4Block2CoordChunk2

theorem case4Block2CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 12 4 case4Block2CoordinatesPrefix12 case4Block2CoordChunk3

theorem case4Block2CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 16 4 case4Block2CoordinatesPrefix16 case4Block2CoordChunk4

theorem case4Block2CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 20 4 case4Block2CoordinatesPrefix20 case4Block2CoordChunk5

theorem case4Block2CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 24 4 case4Block2CoordinatesPrefix24 case4Block2CoordChunk6

theorem case4Block2CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 28 4 case4Block2CoordinatesPrefix28 case4Block2CoordChunk7

theorem case4Block2CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 32 4 case4Block2CoordinatesPrefix32 case4Block2CoordChunk8

theorem case4Block2CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 36 4 case4Block2CoordinatesPrefix36 case4Block2CoordChunk9

theorem case4Block2CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 40 4 case4Block2CoordinatesPrefix40 case4Block2CoordChunk10

theorem case4Block2CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 44 4 case4Block2CoordinatesPrefix44 case4Block2CoordChunk11

theorem case4Block2CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 48 4 case4Block2CoordinatesPrefix48 case4Block2CoordChunk12

theorem case4Block2CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 52 4 case4Block2CoordinatesPrefix52 case4Block2CoordChunk13

theorem case4Block2CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 56 4 case4Block2CoordinatesPrefix56 case4Block2CoordChunk14

theorem case4Block2CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 60 4 case4Block2CoordinatesPrefix60 case4Block2CoordChunk15

theorem case4Block2CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 64 4 case4Block2CoordinatesPrefix64 case4Block2CoordChunk16

theorem case4Block2CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 68 4 case4Block2CoordinatesPrefix68 case4Block2CoordChunk17

theorem case4Block2CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 72 4 case4Block2CoordinatesPrefix72 case4Block2CoordChunk18

theorem case4Block2CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 76 4 case4Block2CoordinatesPrefix76 case4Block2CoordChunk19

theorem case4Block2CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 80 4 case4Block2CoordinatesPrefix80 case4Block2CoordChunk20

theorem case4Block2CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 84 4 case4Block2CoordinatesPrefix84 case4Block2CoordChunk21

theorem case4Block2Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 2) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 2) 0 88 4 case4Block2CoordinatesPrefix88 case4Block2CoordChunk22

theorem case4Block2CacheLength :
    (case4LookupBlock case4BlockCache 2).length = 92 := by decide

theorem case4BlockChunk2 : case4RangeCheck case4BlockOk 2 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 2 case4Block2CacheLength case4Block2Coordinates)

private theorem case4Block3FastCheck : case4BlockOk 3 = true :=
  case4FastBlock_sound 3 (by decide +kernel)

theorem case4Block3CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 4 = true :=
  case4Coordinates_of_block 3 0 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 3) 4 4 = true :=
  case4Coordinates_of_block 3 4 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 3) 8 4 = true :=
  case4Coordinates_of_block 3 8 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 3) 12 4 = true :=
  case4Coordinates_of_block 3 12 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 3) 16 4 = true :=
  case4Coordinates_of_block 3 16 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 3) 20 4 = true :=
  case4Coordinates_of_block 3 20 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 3) 24 4 = true :=
  case4Coordinates_of_block 3 24 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 3) 28 4 = true :=
  case4Coordinates_of_block 3 28 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 3) 32 4 = true :=
  case4Coordinates_of_block 3 32 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 3) 36 4 = true :=
  case4Coordinates_of_block 3 36 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 3) 40 4 = true :=
  case4Coordinates_of_block 3 40 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 3) 44 4 = true :=
  case4Coordinates_of_block 3 44 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 3) 48 4 = true :=
  case4Coordinates_of_block 3 48 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 3) 52 4 = true :=
  case4Coordinates_of_block 3 52 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 3) 56 4 = true :=
  case4Coordinates_of_block 3 56 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 3) 60 4 = true :=
  case4Coordinates_of_block 3 60 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 3) 64 4 = true :=
  case4Coordinates_of_block 3 64 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 3) 68 4 = true :=
  case4Coordinates_of_block 3 68 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 3) 72 4 = true :=
  case4Coordinates_of_block 3 72 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 3) 76 4 = true :=
  case4Coordinates_of_block 3 76 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 3) 80 4 = true :=
  case4Coordinates_of_block 3 80 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 3) 84 4 = true :=
  case4Coordinates_of_block 3 84 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 3) 88 4 = true :=
  case4Coordinates_of_block 3 88 4 case4Block3FastCheck (by decide)

theorem case4Block3CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 4 4 case4Block3CoordChunk0 case4Block3CoordChunk1

theorem case4Block3CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 8 4 case4Block3CoordinatesPrefix8 case4Block3CoordChunk2

theorem case4Block3CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 12 4 case4Block3CoordinatesPrefix12 case4Block3CoordChunk3

theorem case4Block3CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 16 4 case4Block3CoordinatesPrefix16 case4Block3CoordChunk4

theorem case4Block3CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 20 4 case4Block3CoordinatesPrefix20 case4Block3CoordChunk5

theorem case4Block3CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 24 4 case4Block3CoordinatesPrefix24 case4Block3CoordChunk6

theorem case4Block3CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 28 4 case4Block3CoordinatesPrefix28 case4Block3CoordChunk7

theorem case4Block3CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 32 4 case4Block3CoordinatesPrefix32 case4Block3CoordChunk8

theorem case4Block3CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 36 4 case4Block3CoordinatesPrefix36 case4Block3CoordChunk9

theorem case4Block3CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 40 4 case4Block3CoordinatesPrefix40 case4Block3CoordChunk10

theorem case4Block3CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 44 4 case4Block3CoordinatesPrefix44 case4Block3CoordChunk11

theorem case4Block3CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 48 4 case4Block3CoordinatesPrefix48 case4Block3CoordChunk12

theorem case4Block3CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 52 4 case4Block3CoordinatesPrefix52 case4Block3CoordChunk13

theorem case4Block3CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 56 4 case4Block3CoordinatesPrefix56 case4Block3CoordChunk14

theorem case4Block3CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 60 4 case4Block3CoordinatesPrefix60 case4Block3CoordChunk15

theorem case4Block3CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 64 4 case4Block3CoordinatesPrefix64 case4Block3CoordChunk16

theorem case4Block3CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 68 4 case4Block3CoordinatesPrefix68 case4Block3CoordChunk17

theorem case4Block3CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 72 4 case4Block3CoordinatesPrefix72 case4Block3CoordChunk18

theorem case4Block3CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 76 4 case4Block3CoordinatesPrefix76 case4Block3CoordChunk19

theorem case4Block3CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 80 4 case4Block3CoordinatesPrefix80 case4Block3CoordChunk20

theorem case4Block3CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 84 4 case4Block3CoordinatesPrefix84 case4Block3CoordChunk21

theorem case4Block3Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 3) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 3) 0 88 4 case4Block3CoordinatesPrefix88 case4Block3CoordChunk22

theorem case4Block3CacheLength :
    (case4LookupBlock case4BlockCache 3).length = 92 := by decide

theorem case4BlockChunk3 : case4RangeCheck case4BlockOk 3 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 3 case4Block3CacheLength case4Block3Coordinates)

private theorem case4Block4FastCheck : case4BlockOk 4 = true :=
  case4FastBlock_sound 4 (by decide +kernel)

theorem case4Block4CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 4 = true :=
  case4Coordinates_of_block 4 0 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 4) 4 4 = true :=
  case4Coordinates_of_block 4 4 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 4) 8 4 = true :=
  case4Coordinates_of_block 4 8 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 4) 12 4 = true :=
  case4Coordinates_of_block 4 12 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 4) 16 4 = true :=
  case4Coordinates_of_block 4 16 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 4) 20 4 = true :=
  case4Coordinates_of_block 4 20 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 4) 24 4 = true :=
  case4Coordinates_of_block 4 24 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 4) 28 4 = true :=
  case4Coordinates_of_block 4 28 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 4) 32 4 = true :=
  case4Coordinates_of_block 4 32 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 4) 36 4 = true :=
  case4Coordinates_of_block 4 36 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 4) 40 4 = true :=
  case4Coordinates_of_block 4 40 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 4) 44 4 = true :=
  case4Coordinates_of_block 4 44 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 4) 48 4 = true :=
  case4Coordinates_of_block 4 48 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 4) 52 4 = true :=
  case4Coordinates_of_block 4 52 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 4) 56 4 = true :=
  case4Coordinates_of_block 4 56 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 4) 60 4 = true :=
  case4Coordinates_of_block 4 60 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 4) 64 4 = true :=
  case4Coordinates_of_block 4 64 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 4) 68 4 = true :=
  case4Coordinates_of_block 4 68 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 4) 72 4 = true :=
  case4Coordinates_of_block 4 72 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 4) 76 4 = true :=
  case4Coordinates_of_block 4 76 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 4) 80 4 = true :=
  case4Coordinates_of_block 4 80 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 4) 84 4 = true :=
  case4Coordinates_of_block 4 84 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 4) 88 4 = true :=
  case4Coordinates_of_block 4 88 4 case4Block4FastCheck (by decide)

theorem case4Block4CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 4 4 case4Block4CoordChunk0 case4Block4CoordChunk1

theorem case4Block4CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 8 4 case4Block4CoordinatesPrefix8 case4Block4CoordChunk2

theorem case4Block4CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 12 4 case4Block4CoordinatesPrefix12 case4Block4CoordChunk3

theorem case4Block4CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 16 4 case4Block4CoordinatesPrefix16 case4Block4CoordChunk4

theorem case4Block4CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 20 4 case4Block4CoordinatesPrefix20 case4Block4CoordChunk5

theorem case4Block4CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 24 4 case4Block4CoordinatesPrefix24 case4Block4CoordChunk6

theorem case4Block4CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 28 4 case4Block4CoordinatesPrefix28 case4Block4CoordChunk7

theorem case4Block4CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 32 4 case4Block4CoordinatesPrefix32 case4Block4CoordChunk8

theorem case4Block4CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 36 4 case4Block4CoordinatesPrefix36 case4Block4CoordChunk9

theorem case4Block4CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 40 4 case4Block4CoordinatesPrefix40 case4Block4CoordChunk10

theorem case4Block4CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 44 4 case4Block4CoordinatesPrefix44 case4Block4CoordChunk11

theorem case4Block4CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 48 4 case4Block4CoordinatesPrefix48 case4Block4CoordChunk12

theorem case4Block4CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 52 4 case4Block4CoordinatesPrefix52 case4Block4CoordChunk13

theorem case4Block4CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 56 4 case4Block4CoordinatesPrefix56 case4Block4CoordChunk14

theorem case4Block4CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 60 4 case4Block4CoordinatesPrefix60 case4Block4CoordChunk15

theorem case4Block4CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 64 4 case4Block4CoordinatesPrefix64 case4Block4CoordChunk16

theorem case4Block4CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 68 4 case4Block4CoordinatesPrefix68 case4Block4CoordChunk17

theorem case4Block4CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 72 4 case4Block4CoordinatesPrefix72 case4Block4CoordChunk18

theorem case4Block4CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 76 4 case4Block4CoordinatesPrefix76 case4Block4CoordChunk19

theorem case4Block4CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 80 4 case4Block4CoordinatesPrefix80 case4Block4CoordChunk20

theorem case4Block4CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 84 4 case4Block4CoordinatesPrefix84 case4Block4CoordChunk21

theorem case4Block4Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 4) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 4) 0 88 4 case4Block4CoordinatesPrefix88 case4Block4CoordChunk22

theorem case4Block4CacheLength :
    (case4LookupBlock case4BlockCache 4).length = 92 := by decide

theorem case4BlockChunk4 : case4RangeCheck case4BlockOk 4 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 4 case4Block4CacheLength case4Block4Coordinates)

private theorem case4Block5FastCheck : case4BlockOk 5 = true :=
  case4FastBlock_sound 5 (by decide +kernel)

theorem case4Block5CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 4 = true :=
  case4Coordinates_of_block 5 0 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 5) 4 4 = true :=
  case4Coordinates_of_block 5 4 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 5) 8 4 = true :=
  case4Coordinates_of_block 5 8 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 5) 12 4 = true :=
  case4Coordinates_of_block 5 12 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 5) 16 4 = true :=
  case4Coordinates_of_block 5 16 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 5) 20 4 = true :=
  case4Coordinates_of_block 5 20 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 5) 24 4 = true :=
  case4Coordinates_of_block 5 24 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 5) 28 4 = true :=
  case4Coordinates_of_block 5 28 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 5) 32 4 = true :=
  case4Coordinates_of_block 5 32 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 5) 36 4 = true :=
  case4Coordinates_of_block 5 36 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 5) 40 4 = true :=
  case4Coordinates_of_block 5 40 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 5) 44 4 = true :=
  case4Coordinates_of_block 5 44 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 5) 48 4 = true :=
  case4Coordinates_of_block 5 48 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 5) 52 4 = true :=
  case4Coordinates_of_block 5 52 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 5) 56 4 = true :=
  case4Coordinates_of_block 5 56 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 5) 60 4 = true :=
  case4Coordinates_of_block 5 60 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 5) 64 4 = true :=
  case4Coordinates_of_block 5 64 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 5) 68 4 = true :=
  case4Coordinates_of_block 5 68 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 5) 72 4 = true :=
  case4Coordinates_of_block 5 72 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 5) 76 4 = true :=
  case4Coordinates_of_block 5 76 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 5) 80 4 = true :=
  case4Coordinates_of_block 5 80 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 5) 84 4 = true :=
  case4Coordinates_of_block 5 84 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 5) 88 4 = true :=
  case4Coordinates_of_block 5 88 4 case4Block5FastCheck (by decide)

theorem case4Block5CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 4 4 case4Block5CoordChunk0 case4Block5CoordChunk1

theorem case4Block5CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 8 4 case4Block5CoordinatesPrefix8 case4Block5CoordChunk2

theorem case4Block5CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 12 4 case4Block5CoordinatesPrefix12 case4Block5CoordChunk3

theorem case4Block5CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 16 4 case4Block5CoordinatesPrefix16 case4Block5CoordChunk4

theorem case4Block5CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 20 4 case4Block5CoordinatesPrefix20 case4Block5CoordChunk5

theorem case4Block5CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 24 4 case4Block5CoordinatesPrefix24 case4Block5CoordChunk6

theorem case4Block5CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 28 4 case4Block5CoordinatesPrefix28 case4Block5CoordChunk7

theorem case4Block5CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 32 4 case4Block5CoordinatesPrefix32 case4Block5CoordChunk8

theorem case4Block5CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 36 4 case4Block5CoordinatesPrefix36 case4Block5CoordChunk9

theorem case4Block5CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 40 4 case4Block5CoordinatesPrefix40 case4Block5CoordChunk10

theorem case4Block5CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 44 4 case4Block5CoordinatesPrefix44 case4Block5CoordChunk11

theorem case4Block5CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 48 4 case4Block5CoordinatesPrefix48 case4Block5CoordChunk12

theorem case4Block5CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 52 4 case4Block5CoordinatesPrefix52 case4Block5CoordChunk13

theorem case4Block5CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 56 4 case4Block5CoordinatesPrefix56 case4Block5CoordChunk14

theorem case4Block5CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 60 4 case4Block5CoordinatesPrefix60 case4Block5CoordChunk15

theorem case4Block5CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 64 4 case4Block5CoordinatesPrefix64 case4Block5CoordChunk16

theorem case4Block5CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 68 4 case4Block5CoordinatesPrefix68 case4Block5CoordChunk17

theorem case4Block5CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 72 4 case4Block5CoordinatesPrefix72 case4Block5CoordChunk18

theorem case4Block5CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 76 4 case4Block5CoordinatesPrefix76 case4Block5CoordChunk19

theorem case4Block5CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 80 4 case4Block5CoordinatesPrefix80 case4Block5CoordChunk20

theorem case4Block5CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 84 4 case4Block5CoordinatesPrefix84 case4Block5CoordChunk21

theorem case4Block5Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 5) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 5) 0 88 4 case4Block5CoordinatesPrefix88 case4Block5CoordChunk22

theorem case4Block5CacheLength :
    (case4LookupBlock case4BlockCache 5).length = 92 := by decide

theorem case4BlockChunk5 : case4RangeCheck case4BlockOk 5 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 5 case4Block5CacheLength case4Block5Coordinates)

private theorem case4Block6FastCheck : case4BlockOk 6 = true :=
  case4FastBlock_sound 6 (by decide +kernel)

theorem case4Block6CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 4 = true :=
  case4Coordinates_of_block 6 0 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 6) 4 4 = true :=
  case4Coordinates_of_block 6 4 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 6) 8 4 = true :=
  case4Coordinates_of_block 6 8 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 6) 12 4 = true :=
  case4Coordinates_of_block 6 12 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 6) 16 4 = true :=
  case4Coordinates_of_block 6 16 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 6) 20 4 = true :=
  case4Coordinates_of_block 6 20 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 6) 24 4 = true :=
  case4Coordinates_of_block 6 24 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 6) 28 4 = true :=
  case4Coordinates_of_block 6 28 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 6) 32 4 = true :=
  case4Coordinates_of_block 6 32 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 6) 36 4 = true :=
  case4Coordinates_of_block 6 36 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 6) 40 4 = true :=
  case4Coordinates_of_block 6 40 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 6) 44 4 = true :=
  case4Coordinates_of_block 6 44 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 6) 48 4 = true :=
  case4Coordinates_of_block 6 48 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 6) 52 4 = true :=
  case4Coordinates_of_block 6 52 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 6) 56 4 = true :=
  case4Coordinates_of_block 6 56 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 6) 60 4 = true :=
  case4Coordinates_of_block 6 60 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 6) 64 4 = true :=
  case4Coordinates_of_block 6 64 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 6) 68 4 = true :=
  case4Coordinates_of_block 6 68 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 6) 72 4 = true :=
  case4Coordinates_of_block 6 72 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 6) 76 4 = true :=
  case4Coordinates_of_block 6 76 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 6) 80 4 = true :=
  case4Coordinates_of_block 6 80 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 6) 84 4 = true :=
  case4Coordinates_of_block 6 84 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 6) 88 4 = true :=
  case4Coordinates_of_block 6 88 4 case4Block6FastCheck (by decide)

theorem case4Block6CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 4 4 case4Block6CoordChunk0 case4Block6CoordChunk1

theorem case4Block6CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 8 4 case4Block6CoordinatesPrefix8 case4Block6CoordChunk2

theorem case4Block6CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 12 4 case4Block6CoordinatesPrefix12 case4Block6CoordChunk3

theorem case4Block6CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 16 4 case4Block6CoordinatesPrefix16 case4Block6CoordChunk4

theorem case4Block6CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 20 4 case4Block6CoordinatesPrefix20 case4Block6CoordChunk5

theorem case4Block6CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 24 4 case4Block6CoordinatesPrefix24 case4Block6CoordChunk6

theorem case4Block6CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 28 4 case4Block6CoordinatesPrefix28 case4Block6CoordChunk7

theorem case4Block6CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 32 4 case4Block6CoordinatesPrefix32 case4Block6CoordChunk8

theorem case4Block6CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 36 4 case4Block6CoordinatesPrefix36 case4Block6CoordChunk9

theorem case4Block6CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 40 4 case4Block6CoordinatesPrefix40 case4Block6CoordChunk10

theorem case4Block6CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 44 4 case4Block6CoordinatesPrefix44 case4Block6CoordChunk11

theorem case4Block6CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 48 4 case4Block6CoordinatesPrefix48 case4Block6CoordChunk12

theorem case4Block6CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 52 4 case4Block6CoordinatesPrefix52 case4Block6CoordChunk13

theorem case4Block6CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 56 4 case4Block6CoordinatesPrefix56 case4Block6CoordChunk14

theorem case4Block6CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 60 4 case4Block6CoordinatesPrefix60 case4Block6CoordChunk15

theorem case4Block6CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 64 4 case4Block6CoordinatesPrefix64 case4Block6CoordChunk16

theorem case4Block6CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 68 4 case4Block6CoordinatesPrefix68 case4Block6CoordChunk17

theorem case4Block6CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 72 4 case4Block6CoordinatesPrefix72 case4Block6CoordChunk18

theorem case4Block6CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 76 4 case4Block6CoordinatesPrefix76 case4Block6CoordChunk19

theorem case4Block6CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 80 4 case4Block6CoordinatesPrefix80 case4Block6CoordChunk20

theorem case4Block6CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 84 4 case4Block6CoordinatesPrefix84 case4Block6CoordChunk21

theorem case4Block6Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 6) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 6) 0 88 4 case4Block6CoordinatesPrefix88 case4Block6CoordChunk22

theorem case4Block6CacheLength :
    (case4LookupBlock case4BlockCache 6).length = 92 := by decide

theorem case4BlockChunk6 : case4RangeCheck case4BlockOk 6 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 6 case4Block6CacheLength case4Block6Coordinates)

private theorem case4Block7FastCheck : case4BlockOk 7 = true :=
  case4FastBlock_sound 7 (by decide +kernel)

theorem case4Block7CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 4 = true :=
  case4Coordinates_of_block 7 0 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 7) 4 4 = true :=
  case4Coordinates_of_block 7 4 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 7) 8 4 = true :=
  case4Coordinates_of_block 7 8 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 7) 12 4 = true :=
  case4Coordinates_of_block 7 12 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 7) 16 4 = true :=
  case4Coordinates_of_block 7 16 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 7) 20 4 = true :=
  case4Coordinates_of_block 7 20 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 7) 24 4 = true :=
  case4Coordinates_of_block 7 24 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 7) 28 4 = true :=
  case4Coordinates_of_block 7 28 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 7) 32 4 = true :=
  case4Coordinates_of_block 7 32 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 7) 36 4 = true :=
  case4Coordinates_of_block 7 36 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 7) 40 4 = true :=
  case4Coordinates_of_block 7 40 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 7) 44 4 = true :=
  case4Coordinates_of_block 7 44 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 7) 48 4 = true :=
  case4Coordinates_of_block 7 48 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 7) 52 4 = true :=
  case4Coordinates_of_block 7 52 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 7) 56 4 = true :=
  case4Coordinates_of_block 7 56 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 7) 60 4 = true :=
  case4Coordinates_of_block 7 60 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 7) 64 4 = true :=
  case4Coordinates_of_block 7 64 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 7) 68 4 = true :=
  case4Coordinates_of_block 7 68 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 7) 72 4 = true :=
  case4Coordinates_of_block 7 72 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 7) 76 4 = true :=
  case4Coordinates_of_block 7 76 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 7) 80 4 = true :=
  case4Coordinates_of_block 7 80 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 7) 84 4 = true :=
  case4Coordinates_of_block 7 84 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 7) 88 4 = true :=
  case4Coordinates_of_block 7 88 4 case4Block7FastCheck (by decide)

theorem case4Block7CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 4 4 case4Block7CoordChunk0 case4Block7CoordChunk1

theorem case4Block7CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 8 4 case4Block7CoordinatesPrefix8 case4Block7CoordChunk2

theorem case4Block7CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 12 4 case4Block7CoordinatesPrefix12 case4Block7CoordChunk3

theorem case4Block7CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 16 4 case4Block7CoordinatesPrefix16 case4Block7CoordChunk4

theorem case4Block7CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 20 4 case4Block7CoordinatesPrefix20 case4Block7CoordChunk5

theorem case4Block7CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 24 4 case4Block7CoordinatesPrefix24 case4Block7CoordChunk6

theorem case4Block7CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 28 4 case4Block7CoordinatesPrefix28 case4Block7CoordChunk7

theorem case4Block7CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 32 4 case4Block7CoordinatesPrefix32 case4Block7CoordChunk8

theorem case4Block7CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 36 4 case4Block7CoordinatesPrefix36 case4Block7CoordChunk9

theorem case4Block7CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 40 4 case4Block7CoordinatesPrefix40 case4Block7CoordChunk10

theorem case4Block7CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 44 4 case4Block7CoordinatesPrefix44 case4Block7CoordChunk11

theorem case4Block7CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 48 4 case4Block7CoordinatesPrefix48 case4Block7CoordChunk12

theorem case4Block7CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 52 4 case4Block7CoordinatesPrefix52 case4Block7CoordChunk13

theorem case4Block7CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 56 4 case4Block7CoordinatesPrefix56 case4Block7CoordChunk14

theorem case4Block7CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 60 4 case4Block7CoordinatesPrefix60 case4Block7CoordChunk15

theorem case4Block7CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 64 4 case4Block7CoordinatesPrefix64 case4Block7CoordChunk16

theorem case4Block7CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 68 4 case4Block7CoordinatesPrefix68 case4Block7CoordChunk17

theorem case4Block7CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 72 4 case4Block7CoordinatesPrefix72 case4Block7CoordChunk18

theorem case4Block7CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 76 4 case4Block7CoordinatesPrefix76 case4Block7CoordChunk19

theorem case4Block7CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 80 4 case4Block7CoordinatesPrefix80 case4Block7CoordChunk20

theorem case4Block7CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 84 4 case4Block7CoordinatesPrefix84 case4Block7CoordChunk21

theorem case4Block7Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 7) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 7) 0 88 4 case4Block7CoordinatesPrefix88 case4Block7CoordChunk22

theorem case4Block7CacheLength :
    (case4LookupBlock case4BlockCache 7).length = 92 := by decide

theorem case4BlockChunk7 : case4RangeCheck case4BlockOk 7 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 7 case4Block7CacheLength case4Block7Coordinates)

private theorem case4Block8FastCheck : case4BlockOk 8 = true :=
  case4FastBlock_sound 8 (by decide +kernel)

theorem case4Block8CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 4 = true :=
  case4Coordinates_of_block 8 0 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 8) 4 4 = true :=
  case4Coordinates_of_block 8 4 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 8) 8 4 = true :=
  case4Coordinates_of_block 8 8 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 8) 12 4 = true :=
  case4Coordinates_of_block 8 12 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 8) 16 4 = true :=
  case4Coordinates_of_block 8 16 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 8) 20 4 = true :=
  case4Coordinates_of_block 8 20 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 8) 24 4 = true :=
  case4Coordinates_of_block 8 24 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 8) 28 4 = true :=
  case4Coordinates_of_block 8 28 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 8) 32 4 = true :=
  case4Coordinates_of_block 8 32 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 8) 36 4 = true :=
  case4Coordinates_of_block 8 36 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 8) 40 4 = true :=
  case4Coordinates_of_block 8 40 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 8) 44 4 = true :=
  case4Coordinates_of_block 8 44 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 8) 48 4 = true :=
  case4Coordinates_of_block 8 48 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 8) 52 4 = true :=
  case4Coordinates_of_block 8 52 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 8) 56 4 = true :=
  case4Coordinates_of_block 8 56 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 8) 60 4 = true :=
  case4Coordinates_of_block 8 60 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 8) 64 4 = true :=
  case4Coordinates_of_block 8 64 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 8) 68 4 = true :=
  case4Coordinates_of_block 8 68 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 8) 72 4 = true :=
  case4Coordinates_of_block 8 72 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 8) 76 4 = true :=
  case4Coordinates_of_block 8 76 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 8) 80 4 = true :=
  case4Coordinates_of_block 8 80 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 8) 84 4 = true :=
  case4Coordinates_of_block 8 84 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 8) 88 4 = true :=
  case4Coordinates_of_block 8 88 4 case4Block8FastCheck (by decide)

theorem case4Block8CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 4 4 case4Block8CoordChunk0 case4Block8CoordChunk1

theorem case4Block8CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 8 4 case4Block8CoordinatesPrefix8 case4Block8CoordChunk2

theorem case4Block8CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 12 4 case4Block8CoordinatesPrefix12 case4Block8CoordChunk3

theorem case4Block8CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 16 4 case4Block8CoordinatesPrefix16 case4Block8CoordChunk4

theorem case4Block8CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 20 4 case4Block8CoordinatesPrefix20 case4Block8CoordChunk5

theorem case4Block8CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 24 4 case4Block8CoordinatesPrefix24 case4Block8CoordChunk6

theorem case4Block8CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 28 4 case4Block8CoordinatesPrefix28 case4Block8CoordChunk7

theorem case4Block8CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 32 4 case4Block8CoordinatesPrefix32 case4Block8CoordChunk8

theorem case4Block8CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 36 4 case4Block8CoordinatesPrefix36 case4Block8CoordChunk9

theorem case4Block8CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 40 4 case4Block8CoordinatesPrefix40 case4Block8CoordChunk10

theorem case4Block8CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 44 4 case4Block8CoordinatesPrefix44 case4Block8CoordChunk11

theorem case4Block8CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 48 4 case4Block8CoordinatesPrefix48 case4Block8CoordChunk12

theorem case4Block8CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 52 4 case4Block8CoordinatesPrefix52 case4Block8CoordChunk13

theorem case4Block8CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 56 4 case4Block8CoordinatesPrefix56 case4Block8CoordChunk14

theorem case4Block8CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 60 4 case4Block8CoordinatesPrefix60 case4Block8CoordChunk15

theorem case4Block8CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 64 4 case4Block8CoordinatesPrefix64 case4Block8CoordChunk16

theorem case4Block8CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 68 4 case4Block8CoordinatesPrefix68 case4Block8CoordChunk17

theorem case4Block8CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 72 4 case4Block8CoordinatesPrefix72 case4Block8CoordChunk18

theorem case4Block8CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 76 4 case4Block8CoordinatesPrefix76 case4Block8CoordChunk19

theorem case4Block8CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 80 4 case4Block8CoordinatesPrefix80 case4Block8CoordChunk20

theorem case4Block8CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 84 4 case4Block8CoordinatesPrefix84 case4Block8CoordChunk21

theorem case4Block8Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 8) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 8) 0 88 4 case4Block8CoordinatesPrefix88 case4Block8CoordChunk22

theorem case4Block8CacheLength :
    (case4LookupBlock case4BlockCache 8).length = 92 := by decide

theorem case4BlockChunk8 : case4RangeCheck case4BlockOk 8 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 8 case4Block8CacheLength case4Block8Coordinates)

private theorem case4Block9FastCheck : case4BlockOk 9 = true :=
  case4FastBlock_sound 9 (by decide +kernel)

theorem case4Block9CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 4 = true :=
  case4Coordinates_of_block 9 0 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 9) 4 4 = true :=
  case4Coordinates_of_block 9 4 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 9) 8 4 = true :=
  case4Coordinates_of_block 9 8 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 9) 12 4 = true :=
  case4Coordinates_of_block 9 12 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 9) 16 4 = true :=
  case4Coordinates_of_block 9 16 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 9) 20 4 = true :=
  case4Coordinates_of_block 9 20 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 9) 24 4 = true :=
  case4Coordinates_of_block 9 24 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 9) 28 4 = true :=
  case4Coordinates_of_block 9 28 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 9) 32 4 = true :=
  case4Coordinates_of_block 9 32 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 9) 36 4 = true :=
  case4Coordinates_of_block 9 36 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 9) 40 4 = true :=
  case4Coordinates_of_block 9 40 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 9) 44 4 = true :=
  case4Coordinates_of_block 9 44 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 9) 48 4 = true :=
  case4Coordinates_of_block 9 48 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 9) 52 4 = true :=
  case4Coordinates_of_block 9 52 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 9) 56 4 = true :=
  case4Coordinates_of_block 9 56 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 9) 60 4 = true :=
  case4Coordinates_of_block 9 60 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 9) 64 4 = true :=
  case4Coordinates_of_block 9 64 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 9) 68 4 = true :=
  case4Coordinates_of_block 9 68 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 9) 72 4 = true :=
  case4Coordinates_of_block 9 72 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 9) 76 4 = true :=
  case4Coordinates_of_block 9 76 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 9) 80 4 = true :=
  case4Coordinates_of_block 9 80 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 9) 84 4 = true :=
  case4Coordinates_of_block 9 84 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 9) 88 4 = true :=
  case4Coordinates_of_block 9 88 4 case4Block9FastCheck (by decide)

theorem case4Block9CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 4 4 case4Block9CoordChunk0 case4Block9CoordChunk1

theorem case4Block9CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 8 4 case4Block9CoordinatesPrefix8 case4Block9CoordChunk2

theorem case4Block9CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 12 4 case4Block9CoordinatesPrefix12 case4Block9CoordChunk3

theorem case4Block9CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 16 4 case4Block9CoordinatesPrefix16 case4Block9CoordChunk4

theorem case4Block9CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 20 4 case4Block9CoordinatesPrefix20 case4Block9CoordChunk5

theorem case4Block9CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 24 4 case4Block9CoordinatesPrefix24 case4Block9CoordChunk6

theorem case4Block9CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 28 4 case4Block9CoordinatesPrefix28 case4Block9CoordChunk7

theorem case4Block9CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 32 4 case4Block9CoordinatesPrefix32 case4Block9CoordChunk8

theorem case4Block9CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 36 4 case4Block9CoordinatesPrefix36 case4Block9CoordChunk9

theorem case4Block9CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 40 4 case4Block9CoordinatesPrefix40 case4Block9CoordChunk10

theorem case4Block9CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 44 4 case4Block9CoordinatesPrefix44 case4Block9CoordChunk11

theorem case4Block9CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 48 4 case4Block9CoordinatesPrefix48 case4Block9CoordChunk12

theorem case4Block9CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 52 4 case4Block9CoordinatesPrefix52 case4Block9CoordChunk13

theorem case4Block9CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 56 4 case4Block9CoordinatesPrefix56 case4Block9CoordChunk14

theorem case4Block9CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 60 4 case4Block9CoordinatesPrefix60 case4Block9CoordChunk15

theorem case4Block9CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 64 4 case4Block9CoordinatesPrefix64 case4Block9CoordChunk16

theorem case4Block9CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 68 4 case4Block9CoordinatesPrefix68 case4Block9CoordChunk17

theorem case4Block9CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 72 4 case4Block9CoordinatesPrefix72 case4Block9CoordChunk18

theorem case4Block9CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 76 4 case4Block9CoordinatesPrefix76 case4Block9CoordChunk19

theorem case4Block9CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 80 4 case4Block9CoordinatesPrefix80 case4Block9CoordChunk20

theorem case4Block9CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 84 4 case4Block9CoordinatesPrefix84 case4Block9CoordChunk21

theorem case4Block9Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 9) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 9) 0 88 4 case4Block9CoordinatesPrefix88 case4Block9CoordChunk22

theorem case4Block9CacheLength :
    (case4LookupBlock case4BlockCache 9).length = 92 := by decide

theorem case4BlockChunk9 : case4RangeCheck case4BlockOk 9 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 9 case4Block9CacheLength case4Block9Coordinates)

end Conjectures.Erdos.P931.FourThree
