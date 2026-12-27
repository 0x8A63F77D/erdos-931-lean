module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block40FastCheck : case7BlockOk 40 = true :=
  case7FastBlock_sound 40 (by decide +kernel)

theorem case7Block40CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 4 = true :=
  case7Coordinates_of_block 40 0 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 40) 4 4 = true :=
  case7Coordinates_of_block 40 4 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 40) 8 4 = true :=
  case7Coordinates_of_block 40 8 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 40) 12 4 = true :=
  case7Coordinates_of_block 40 12 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 40) 16 4 = true :=
  case7Coordinates_of_block 40 16 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 40) 20 4 = true :=
  case7Coordinates_of_block 40 20 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 40) 24 4 = true :=
  case7Coordinates_of_block 40 24 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 40) 28 4 = true :=
  case7Coordinates_of_block 40 28 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 40) 32 4 = true :=
  case7Coordinates_of_block 40 32 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 40) 36 4 = true :=
  case7Coordinates_of_block 40 36 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 40) 40 4 = true :=
  case7Coordinates_of_block 40 40 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 40) 44 4 = true :=
  case7Coordinates_of_block 40 44 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 40) 48 4 = true :=
  case7Coordinates_of_block 40 48 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 40) 52 4 = true :=
  case7Coordinates_of_block 40 52 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 40) 56 4 = true :=
  case7Coordinates_of_block 40 56 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 40) 60 4 = true :=
  case7Coordinates_of_block 40 60 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 40) 64 4 = true :=
  case7Coordinates_of_block 40 64 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 40) 68 4 = true :=
  case7Coordinates_of_block 40 68 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 40) 72 4 = true :=
  case7Coordinates_of_block 40 72 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 40) 76 4 = true :=
  case7Coordinates_of_block 40 76 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 40) 80 4 = true :=
  case7Coordinates_of_block 40 80 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 40) 84 4 = true :=
  case7Coordinates_of_block 40 84 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 40) 88 4 = true :=
  case7Coordinates_of_block 40 88 4 case7Block40FastCheck (by decide)

theorem case7Block40CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 4 4 case7Block40CoordChunk0 case7Block40CoordChunk1

theorem case7Block40CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 8 4 case7Block40CoordinatesPrefix8 case7Block40CoordChunk2

theorem case7Block40CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 12 4 case7Block40CoordinatesPrefix12 case7Block40CoordChunk3

theorem case7Block40CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 16 4 case7Block40CoordinatesPrefix16 case7Block40CoordChunk4

theorem case7Block40CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 20 4 case7Block40CoordinatesPrefix20 case7Block40CoordChunk5

theorem case7Block40CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 24 4 case7Block40CoordinatesPrefix24 case7Block40CoordChunk6

theorem case7Block40CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 28 4 case7Block40CoordinatesPrefix28 case7Block40CoordChunk7

theorem case7Block40CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 32 4 case7Block40CoordinatesPrefix32 case7Block40CoordChunk8

theorem case7Block40CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 36 4 case7Block40CoordinatesPrefix36 case7Block40CoordChunk9

theorem case7Block40CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 40 4 case7Block40CoordinatesPrefix40 case7Block40CoordChunk10

theorem case7Block40CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 44 4 case7Block40CoordinatesPrefix44 case7Block40CoordChunk11

theorem case7Block40CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 48 4 case7Block40CoordinatesPrefix48 case7Block40CoordChunk12

theorem case7Block40CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 52 4 case7Block40CoordinatesPrefix52 case7Block40CoordChunk13

theorem case7Block40CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 56 4 case7Block40CoordinatesPrefix56 case7Block40CoordChunk14

theorem case7Block40CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 60 4 case7Block40CoordinatesPrefix60 case7Block40CoordChunk15

theorem case7Block40CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 64 4 case7Block40CoordinatesPrefix64 case7Block40CoordChunk16

theorem case7Block40CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 68 4 case7Block40CoordinatesPrefix68 case7Block40CoordChunk17

theorem case7Block40CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 72 4 case7Block40CoordinatesPrefix72 case7Block40CoordChunk18

theorem case7Block40CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 76 4 case7Block40CoordinatesPrefix76 case7Block40CoordChunk19

theorem case7Block40CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 80 4 case7Block40CoordinatesPrefix80 case7Block40CoordChunk20

theorem case7Block40CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 84 4 case7Block40CoordinatesPrefix84 case7Block40CoordChunk21

theorem case7Block40Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 40) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 40) 0 88 4 case7Block40CoordinatesPrefix88 case7Block40CoordChunk22

theorem case7Block40CacheLength :
    (case7LookupBlock case7BlockCache 40).length = 92 := by decide

theorem case7BlockChunk40 : case7RangeCheck case7BlockOk 40 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 40 case7Block40CacheLength case7Block40Coordinates)

private theorem case7Block41FastCheck : case7BlockOk 41 = true :=
  case7FastBlock_sound 41 (by decide +kernel)

theorem case7Block41CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 4 = true :=
  case7Coordinates_of_block 41 0 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 41) 4 4 = true :=
  case7Coordinates_of_block 41 4 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 41) 8 4 = true :=
  case7Coordinates_of_block 41 8 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 41) 12 4 = true :=
  case7Coordinates_of_block 41 12 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 41) 16 4 = true :=
  case7Coordinates_of_block 41 16 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 41) 20 4 = true :=
  case7Coordinates_of_block 41 20 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 41) 24 4 = true :=
  case7Coordinates_of_block 41 24 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 41) 28 4 = true :=
  case7Coordinates_of_block 41 28 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 41) 32 4 = true :=
  case7Coordinates_of_block 41 32 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 41) 36 4 = true :=
  case7Coordinates_of_block 41 36 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 41) 40 4 = true :=
  case7Coordinates_of_block 41 40 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 41) 44 4 = true :=
  case7Coordinates_of_block 41 44 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 41) 48 4 = true :=
  case7Coordinates_of_block 41 48 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 41) 52 4 = true :=
  case7Coordinates_of_block 41 52 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 41) 56 4 = true :=
  case7Coordinates_of_block 41 56 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 41) 60 4 = true :=
  case7Coordinates_of_block 41 60 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 41) 64 4 = true :=
  case7Coordinates_of_block 41 64 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 41) 68 4 = true :=
  case7Coordinates_of_block 41 68 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 41) 72 4 = true :=
  case7Coordinates_of_block 41 72 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 41) 76 4 = true :=
  case7Coordinates_of_block 41 76 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 41) 80 4 = true :=
  case7Coordinates_of_block 41 80 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 41) 84 4 = true :=
  case7Coordinates_of_block 41 84 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 41) 88 4 = true :=
  case7Coordinates_of_block 41 88 4 case7Block41FastCheck (by decide)

theorem case7Block41CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 4 4 case7Block41CoordChunk0 case7Block41CoordChunk1

theorem case7Block41CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 8 4 case7Block41CoordinatesPrefix8 case7Block41CoordChunk2

theorem case7Block41CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 12 4 case7Block41CoordinatesPrefix12 case7Block41CoordChunk3

theorem case7Block41CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 16 4 case7Block41CoordinatesPrefix16 case7Block41CoordChunk4

theorem case7Block41CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 20 4 case7Block41CoordinatesPrefix20 case7Block41CoordChunk5

theorem case7Block41CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 24 4 case7Block41CoordinatesPrefix24 case7Block41CoordChunk6

theorem case7Block41CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 28 4 case7Block41CoordinatesPrefix28 case7Block41CoordChunk7

theorem case7Block41CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 32 4 case7Block41CoordinatesPrefix32 case7Block41CoordChunk8

theorem case7Block41CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 36 4 case7Block41CoordinatesPrefix36 case7Block41CoordChunk9

theorem case7Block41CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 40 4 case7Block41CoordinatesPrefix40 case7Block41CoordChunk10

theorem case7Block41CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 44 4 case7Block41CoordinatesPrefix44 case7Block41CoordChunk11

theorem case7Block41CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 48 4 case7Block41CoordinatesPrefix48 case7Block41CoordChunk12

theorem case7Block41CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 52 4 case7Block41CoordinatesPrefix52 case7Block41CoordChunk13

theorem case7Block41CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 56 4 case7Block41CoordinatesPrefix56 case7Block41CoordChunk14

theorem case7Block41CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 60 4 case7Block41CoordinatesPrefix60 case7Block41CoordChunk15

theorem case7Block41CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 64 4 case7Block41CoordinatesPrefix64 case7Block41CoordChunk16

theorem case7Block41CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 68 4 case7Block41CoordinatesPrefix68 case7Block41CoordChunk17

theorem case7Block41CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 72 4 case7Block41CoordinatesPrefix72 case7Block41CoordChunk18

theorem case7Block41CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 76 4 case7Block41CoordinatesPrefix76 case7Block41CoordChunk19

theorem case7Block41CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 80 4 case7Block41CoordinatesPrefix80 case7Block41CoordChunk20

theorem case7Block41CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 84 4 case7Block41CoordinatesPrefix84 case7Block41CoordChunk21

theorem case7Block41Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 41) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 41) 0 88 4 case7Block41CoordinatesPrefix88 case7Block41CoordChunk22

theorem case7Block41CacheLength :
    (case7LookupBlock case7BlockCache 41).length = 92 := by decide

theorem case7BlockChunk41 : case7RangeCheck case7BlockOk 41 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 41 case7Block41CacheLength case7Block41Coordinates)

private theorem case7Block42FastCheck : case7BlockOk 42 = true :=
  case7FastBlock_sound 42 (by decide +kernel)

theorem case7Block42CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 4 = true :=
  case7Coordinates_of_block 42 0 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 42) 4 4 = true :=
  case7Coordinates_of_block 42 4 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 42) 8 4 = true :=
  case7Coordinates_of_block 42 8 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 42) 12 4 = true :=
  case7Coordinates_of_block 42 12 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 42) 16 4 = true :=
  case7Coordinates_of_block 42 16 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 42) 20 4 = true :=
  case7Coordinates_of_block 42 20 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 42) 24 4 = true :=
  case7Coordinates_of_block 42 24 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 42) 28 4 = true :=
  case7Coordinates_of_block 42 28 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 42) 32 4 = true :=
  case7Coordinates_of_block 42 32 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 42) 36 4 = true :=
  case7Coordinates_of_block 42 36 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 42) 40 4 = true :=
  case7Coordinates_of_block 42 40 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 42) 44 4 = true :=
  case7Coordinates_of_block 42 44 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 42) 48 4 = true :=
  case7Coordinates_of_block 42 48 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 42) 52 4 = true :=
  case7Coordinates_of_block 42 52 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 42) 56 4 = true :=
  case7Coordinates_of_block 42 56 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 42) 60 4 = true :=
  case7Coordinates_of_block 42 60 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 42) 64 4 = true :=
  case7Coordinates_of_block 42 64 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 42) 68 4 = true :=
  case7Coordinates_of_block 42 68 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 42) 72 4 = true :=
  case7Coordinates_of_block 42 72 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 42) 76 4 = true :=
  case7Coordinates_of_block 42 76 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 42) 80 4 = true :=
  case7Coordinates_of_block 42 80 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 42) 84 4 = true :=
  case7Coordinates_of_block 42 84 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 42) 88 4 = true :=
  case7Coordinates_of_block 42 88 4 case7Block42FastCheck (by decide)

theorem case7Block42CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 4 4 case7Block42CoordChunk0 case7Block42CoordChunk1

theorem case7Block42CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 8 4 case7Block42CoordinatesPrefix8 case7Block42CoordChunk2

theorem case7Block42CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 12 4 case7Block42CoordinatesPrefix12 case7Block42CoordChunk3

theorem case7Block42CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 16 4 case7Block42CoordinatesPrefix16 case7Block42CoordChunk4

theorem case7Block42CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 20 4 case7Block42CoordinatesPrefix20 case7Block42CoordChunk5

theorem case7Block42CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 24 4 case7Block42CoordinatesPrefix24 case7Block42CoordChunk6

theorem case7Block42CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 28 4 case7Block42CoordinatesPrefix28 case7Block42CoordChunk7

theorem case7Block42CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 32 4 case7Block42CoordinatesPrefix32 case7Block42CoordChunk8

theorem case7Block42CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 36 4 case7Block42CoordinatesPrefix36 case7Block42CoordChunk9

theorem case7Block42CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 40 4 case7Block42CoordinatesPrefix40 case7Block42CoordChunk10

theorem case7Block42CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 44 4 case7Block42CoordinatesPrefix44 case7Block42CoordChunk11

theorem case7Block42CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 48 4 case7Block42CoordinatesPrefix48 case7Block42CoordChunk12

theorem case7Block42CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 52 4 case7Block42CoordinatesPrefix52 case7Block42CoordChunk13

theorem case7Block42CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 56 4 case7Block42CoordinatesPrefix56 case7Block42CoordChunk14

theorem case7Block42CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 60 4 case7Block42CoordinatesPrefix60 case7Block42CoordChunk15

theorem case7Block42CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 64 4 case7Block42CoordinatesPrefix64 case7Block42CoordChunk16

theorem case7Block42CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 68 4 case7Block42CoordinatesPrefix68 case7Block42CoordChunk17

theorem case7Block42CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 72 4 case7Block42CoordinatesPrefix72 case7Block42CoordChunk18

theorem case7Block42CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 76 4 case7Block42CoordinatesPrefix76 case7Block42CoordChunk19

theorem case7Block42CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 80 4 case7Block42CoordinatesPrefix80 case7Block42CoordChunk20

theorem case7Block42CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 84 4 case7Block42CoordinatesPrefix84 case7Block42CoordChunk21

theorem case7Block42Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 42) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 42) 0 88 4 case7Block42CoordinatesPrefix88 case7Block42CoordChunk22

theorem case7Block42CacheLength :
    (case7LookupBlock case7BlockCache 42).length = 92 := by decide

theorem case7BlockChunk42 : case7RangeCheck case7BlockOk 42 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 42 case7Block42CacheLength case7Block42Coordinates)

private theorem case7Block43FastCheck : case7BlockOk 43 = true :=
  case7FastBlock_sound 43 (by decide +kernel)

theorem case7Block43CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 4 = true :=
  case7Coordinates_of_block 43 0 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 43) 4 4 = true :=
  case7Coordinates_of_block 43 4 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 43) 8 4 = true :=
  case7Coordinates_of_block 43 8 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 43) 12 4 = true :=
  case7Coordinates_of_block 43 12 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 43) 16 4 = true :=
  case7Coordinates_of_block 43 16 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 43) 20 4 = true :=
  case7Coordinates_of_block 43 20 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 43) 24 4 = true :=
  case7Coordinates_of_block 43 24 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 43) 28 4 = true :=
  case7Coordinates_of_block 43 28 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 43) 32 4 = true :=
  case7Coordinates_of_block 43 32 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 43) 36 4 = true :=
  case7Coordinates_of_block 43 36 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 43) 40 4 = true :=
  case7Coordinates_of_block 43 40 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 43) 44 4 = true :=
  case7Coordinates_of_block 43 44 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 43) 48 4 = true :=
  case7Coordinates_of_block 43 48 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 43) 52 4 = true :=
  case7Coordinates_of_block 43 52 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 43) 56 4 = true :=
  case7Coordinates_of_block 43 56 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 43) 60 4 = true :=
  case7Coordinates_of_block 43 60 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 43) 64 4 = true :=
  case7Coordinates_of_block 43 64 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 43) 68 4 = true :=
  case7Coordinates_of_block 43 68 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 43) 72 4 = true :=
  case7Coordinates_of_block 43 72 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 43) 76 4 = true :=
  case7Coordinates_of_block 43 76 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 43) 80 4 = true :=
  case7Coordinates_of_block 43 80 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 43) 84 4 = true :=
  case7Coordinates_of_block 43 84 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 43) 88 4 = true :=
  case7Coordinates_of_block 43 88 4 case7Block43FastCheck (by decide)

theorem case7Block43CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 4 4 case7Block43CoordChunk0 case7Block43CoordChunk1

theorem case7Block43CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 8 4 case7Block43CoordinatesPrefix8 case7Block43CoordChunk2

theorem case7Block43CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 12 4 case7Block43CoordinatesPrefix12 case7Block43CoordChunk3

theorem case7Block43CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 16 4 case7Block43CoordinatesPrefix16 case7Block43CoordChunk4

theorem case7Block43CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 20 4 case7Block43CoordinatesPrefix20 case7Block43CoordChunk5

theorem case7Block43CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 24 4 case7Block43CoordinatesPrefix24 case7Block43CoordChunk6

theorem case7Block43CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 28 4 case7Block43CoordinatesPrefix28 case7Block43CoordChunk7

theorem case7Block43CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 32 4 case7Block43CoordinatesPrefix32 case7Block43CoordChunk8

theorem case7Block43CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 36 4 case7Block43CoordinatesPrefix36 case7Block43CoordChunk9

theorem case7Block43CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 40 4 case7Block43CoordinatesPrefix40 case7Block43CoordChunk10

theorem case7Block43CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 44 4 case7Block43CoordinatesPrefix44 case7Block43CoordChunk11

theorem case7Block43CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 48 4 case7Block43CoordinatesPrefix48 case7Block43CoordChunk12

theorem case7Block43CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 52 4 case7Block43CoordinatesPrefix52 case7Block43CoordChunk13

theorem case7Block43CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 56 4 case7Block43CoordinatesPrefix56 case7Block43CoordChunk14

theorem case7Block43CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 60 4 case7Block43CoordinatesPrefix60 case7Block43CoordChunk15

theorem case7Block43CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 64 4 case7Block43CoordinatesPrefix64 case7Block43CoordChunk16

theorem case7Block43CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 68 4 case7Block43CoordinatesPrefix68 case7Block43CoordChunk17

theorem case7Block43CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 72 4 case7Block43CoordinatesPrefix72 case7Block43CoordChunk18

theorem case7Block43CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 76 4 case7Block43CoordinatesPrefix76 case7Block43CoordChunk19

theorem case7Block43CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 80 4 case7Block43CoordinatesPrefix80 case7Block43CoordChunk20

theorem case7Block43CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 84 4 case7Block43CoordinatesPrefix84 case7Block43CoordChunk21

theorem case7Block43Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 43) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 43) 0 88 4 case7Block43CoordinatesPrefix88 case7Block43CoordChunk22

theorem case7Block43CacheLength :
    (case7LookupBlock case7BlockCache 43).length = 92 := by decide

theorem case7BlockChunk43 : case7RangeCheck case7BlockOk 43 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 43 case7Block43CacheLength case7Block43Coordinates)

private theorem case7Block44FastCheck : case7BlockOk 44 = true :=
  case7FastBlock_sound 44 (by decide +kernel)

theorem case7Block44CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 4 = true :=
  case7Coordinates_of_block 44 0 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 44) 4 4 = true :=
  case7Coordinates_of_block 44 4 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 44) 8 4 = true :=
  case7Coordinates_of_block 44 8 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 44) 12 4 = true :=
  case7Coordinates_of_block 44 12 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 44) 16 4 = true :=
  case7Coordinates_of_block 44 16 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 44) 20 4 = true :=
  case7Coordinates_of_block 44 20 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 44) 24 4 = true :=
  case7Coordinates_of_block 44 24 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 44) 28 4 = true :=
  case7Coordinates_of_block 44 28 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 44) 32 4 = true :=
  case7Coordinates_of_block 44 32 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 44) 36 4 = true :=
  case7Coordinates_of_block 44 36 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 44) 40 4 = true :=
  case7Coordinates_of_block 44 40 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 44) 44 4 = true :=
  case7Coordinates_of_block 44 44 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 44) 48 4 = true :=
  case7Coordinates_of_block 44 48 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 44) 52 4 = true :=
  case7Coordinates_of_block 44 52 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 44) 56 4 = true :=
  case7Coordinates_of_block 44 56 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 44) 60 4 = true :=
  case7Coordinates_of_block 44 60 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 44) 64 4 = true :=
  case7Coordinates_of_block 44 64 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 44) 68 4 = true :=
  case7Coordinates_of_block 44 68 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 44) 72 4 = true :=
  case7Coordinates_of_block 44 72 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 44) 76 4 = true :=
  case7Coordinates_of_block 44 76 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 44) 80 4 = true :=
  case7Coordinates_of_block 44 80 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 44) 84 4 = true :=
  case7Coordinates_of_block 44 84 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 44) 88 4 = true :=
  case7Coordinates_of_block 44 88 4 case7Block44FastCheck (by decide)

theorem case7Block44CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 4 4 case7Block44CoordChunk0 case7Block44CoordChunk1

theorem case7Block44CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 8 4 case7Block44CoordinatesPrefix8 case7Block44CoordChunk2

theorem case7Block44CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 12 4 case7Block44CoordinatesPrefix12 case7Block44CoordChunk3

theorem case7Block44CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 16 4 case7Block44CoordinatesPrefix16 case7Block44CoordChunk4

theorem case7Block44CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 20 4 case7Block44CoordinatesPrefix20 case7Block44CoordChunk5

theorem case7Block44CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 24 4 case7Block44CoordinatesPrefix24 case7Block44CoordChunk6

theorem case7Block44CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 28 4 case7Block44CoordinatesPrefix28 case7Block44CoordChunk7

theorem case7Block44CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 32 4 case7Block44CoordinatesPrefix32 case7Block44CoordChunk8

theorem case7Block44CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 36 4 case7Block44CoordinatesPrefix36 case7Block44CoordChunk9

theorem case7Block44CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 40 4 case7Block44CoordinatesPrefix40 case7Block44CoordChunk10

theorem case7Block44CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 44 4 case7Block44CoordinatesPrefix44 case7Block44CoordChunk11

theorem case7Block44CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 48 4 case7Block44CoordinatesPrefix48 case7Block44CoordChunk12

theorem case7Block44CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 52 4 case7Block44CoordinatesPrefix52 case7Block44CoordChunk13

theorem case7Block44CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 56 4 case7Block44CoordinatesPrefix56 case7Block44CoordChunk14

theorem case7Block44CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 60 4 case7Block44CoordinatesPrefix60 case7Block44CoordChunk15

theorem case7Block44CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 64 4 case7Block44CoordinatesPrefix64 case7Block44CoordChunk16

theorem case7Block44CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 68 4 case7Block44CoordinatesPrefix68 case7Block44CoordChunk17

theorem case7Block44CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 72 4 case7Block44CoordinatesPrefix72 case7Block44CoordChunk18

theorem case7Block44CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 76 4 case7Block44CoordinatesPrefix76 case7Block44CoordChunk19

theorem case7Block44CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 80 4 case7Block44CoordinatesPrefix80 case7Block44CoordChunk20

theorem case7Block44CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 84 4 case7Block44CoordinatesPrefix84 case7Block44CoordChunk21

theorem case7Block44Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 44) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 44) 0 88 4 case7Block44CoordinatesPrefix88 case7Block44CoordChunk22

theorem case7Block44CacheLength :
    (case7LookupBlock case7BlockCache 44).length = 92 := by decide

theorem case7BlockChunk44 : case7RangeCheck case7BlockOk 44 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 44 case7Block44CacheLength case7Block44Coordinates)

private theorem case7Block45FastCheck : case7BlockOk 45 = true :=
  case7FastBlock_sound 45 (by decide +kernel)

theorem case7Block45CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 4 = true :=
  case7Coordinates_of_block 45 0 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 45) 4 4 = true :=
  case7Coordinates_of_block 45 4 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 45) 8 4 = true :=
  case7Coordinates_of_block 45 8 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 45) 12 4 = true :=
  case7Coordinates_of_block 45 12 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 45) 16 4 = true :=
  case7Coordinates_of_block 45 16 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 45) 20 4 = true :=
  case7Coordinates_of_block 45 20 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 45) 24 4 = true :=
  case7Coordinates_of_block 45 24 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 45) 28 4 = true :=
  case7Coordinates_of_block 45 28 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 45) 32 4 = true :=
  case7Coordinates_of_block 45 32 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 45) 36 4 = true :=
  case7Coordinates_of_block 45 36 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 45) 40 4 = true :=
  case7Coordinates_of_block 45 40 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 45) 44 4 = true :=
  case7Coordinates_of_block 45 44 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 45) 48 4 = true :=
  case7Coordinates_of_block 45 48 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 45) 52 4 = true :=
  case7Coordinates_of_block 45 52 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 45) 56 4 = true :=
  case7Coordinates_of_block 45 56 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 45) 60 4 = true :=
  case7Coordinates_of_block 45 60 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 45) 64 4 = true :=
  case7Coordinates_of_block 45 64 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 45) 68 4 = true :=
  case7Coordinates_of_block 45 68 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 45) 72 4 = true :=
  case7Coordinates_of_block 45 72 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 45) 76 4 = true :=
  case7Coordinates_of_block 45 76 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 45) 80 4 = true :=
  case7Coordinates_of_block 45 80 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 45) 84 4 = true :=
  case7Coordinates_of_block 45 84 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 45) 88 4 = true :=
  case7Coordinates_of_block 45 88 4 case7Block45FastCheck (by decide)

theorem case7Block45CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 4 4 case7Block45CoordChunk0 case7Block45CoordChunk1

theorem case7Block45CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 8 4 case7Block45CoordinatesPrefix8 case7Block45CoordChunk2

theorem case7Block45CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 12 4 case7Block45CoordinatesPrefix12 case7Block45CoordChunk3

theorem case7Block45CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 16 4 case7Block45CoordinatesPrefix16 case7Block45CoordChunk4

theorem case7Block45CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 20 4 case7Block45CoordinatesPrefix20 case7Block45CoordChunk5

theorem case7Block45CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 24 4 case7Block45CoordinatesPrefix24 case7Block45CoordChunk6

theorem case7Block45CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 28 4 case7Block45CoordinatesPrefix28 case7Block45CoordChunk7

theorem case7Block45CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 32 4 case7Block45CoordinatesPrefix32 case7Block45CoordChunk8

theorem case7Block45CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 36 4 case7Block45CoordinatesPrefix36 case7Block45CoordChunk9

theorem case7Block45CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 40 4 case7Block45CoordinatesPrefix40 case7Block45CoordChunk10

theorem case7Block45CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 44 4 case7Block45CoordinatesPrefix44 case7Block45CoordChunk11

theorem case7Block45CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 48 4 case7Block45CoordinatesPrefix48 case7Block45CoordChunk12

theorem case7Block45CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 52 4 case7Block45CoordinatesPrefix52 case7Block45CoordChunk13

theorem case7Block45CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 56 4 case7Block45CoordinatesPrefix56 case7Block45CoordChunk14

theorem case7Block45CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 60 4 case7Block45CoordinatesPrefix60 case7Block45CoordChunk15

theorem case7Block45CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 64 4 case7Block45CoordinatesPrefix64 case7Block45CoordChunk16

theorem case7Block45CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 68 4 case7Block45CoordinatesPrefix68 case7Block45CoordChunk17

theorem case7Block45CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 72 4 case7Block45CoordinatesPrefix72 case7Block45CoordChunk18

theorem case7Block45CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 76 4 case7Block45CoordinatesPrefix76 case7Block45CoordChunk19

theorem case7Block45CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 80 4 case7Block45CoordinatesPrefix80 case7Block45CoordChunk20

theorem case7Block45CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 84 4 case7Block45CoordinatesPrefix84 case7Block45CoordChunk21

theorem case7Block45Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 45) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 45) 0 88 4 case7Block45CoordinatesPrefix88 case7Block45CoordChunk22

theorem case7Block45CacheLength :
    (case7LookupBlock case7BlockCache 45).length = 92 := by decide

theorem case7BlockChunk45 : case7RangeCheck case7BlockOk 45 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 45 case7Block45CacheLength case7Block45Coordinates)

private theorem case7Block46FastCheck : case7BlockOk 46 = true :=
  case7FastBlock_sound 46 (by decide +kernel)

theorem case7Block46CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 4 = true :=
  case7Coordinates_of_block 46 0 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 46) 4 4 = true :=
  case7Coordinates_of_block 46 4 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 46) 8 4 = true :=
  case7Coordinates_of_block 46 8 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 46) 12 4 = true :=
  case7Coordinates_of_block 46 12 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 46) 16 4 = true :=
  case7Coordinates_of_block 46 16 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 46) 20 4 = true :=
  case7Coordinates_of_block 46 20 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 46) 24 4 = true :=
  case7Coordinates_of_block 46 24 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 46) 28 4 = true :=
  case7Coordinates_of_block 46 28 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 46) 32 4 = true :=
  case7Coordinates_of_block 46 32 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 46) 36 4 = true :=
  case7Coordinates_of_block 46 36 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 46) 40 4 = true :=
  case7Coordinates_of_block 46 40 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 46) 44 4 = true :=
  case7Coordinates_of_block 46 44 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 46) 48 4 = true :=
  case7Coordinates_of_block 46 48 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 46) 52 4 = true :=
  case7Coordinates_of_block 46 52 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 46) 56 4 = true :=
  case7Coordinates_of_block 46 56 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 46) 60 4 = true :=
  case7Coordinates_of_block 46 60 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 46) 64 4 = true :=
  case7Coordinates_of_block 46 64 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 46) 68 4 = true :=
  case7Coordinates_of_block 46 68 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 46) 72 4 = true :=
  case7Coordinates_of_block 46 72 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 46) 76 4 = true :=
  case7Coordinates_of_block 46 76 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 46) 80 4 = true :=
  case7Coordinates_of_block 46 80 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 46) 84 4 = true :=
  case7Coordinates_of_block 46 84 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 46) 88 4 = true :=
  case7Coordinates_of_block 46 88 4 case7Block46FastCheck (by decide)

theorem case7Block46CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 4 4 case7Block46CoordChunk0 case7Block46CoordChunk1

theorem case7Block46CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 8 4 case7Block46CoordinatesPrefix8 case7Block46CoordChunk2

theorem case7Block46CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 12 4 case7Block46CoordinatesPrefix12 case7Block46CoordChunk3

theorem case7Block46CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 16 4 case7Block46CoordinatesPrefix16 case7Block46CoordChunk4

theorem case7Block46CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 20 4 case7Block46CoordinatesPrefix20 case7Block46CoordChunk5

theorem case7Block46CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 24 4 case7Block46CoordinatesPrefix24 case7Block46CoordChunk6

theorem case7Block46CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 28 4 case7Block46CoordinatesPrefix28 case7Block46CoordChunk7

theorem case7Block46CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 32 4 case7Block46CoordinatesPrefix32 case7Block46CoordChunk8

theorem case7Block46CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 36 4 case7Block46CoordinatesPrefix36 case7Block46CoordChunk9

theorem case7Block46CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 40 4 case7Block46CoordinatesPrefix40 case7Block46CoordChunk10

theorem case7Block46CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 44 4 case7Block46CoordinatesPrefix44 case7Block46CoordChunk11

theorem case7Block46CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 48 4 case7Block46CoordinatesPrefix48 case7Block46CoordChunk12

theorem case7Block46CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 52 4 case7Block46CoordinatesPrefix52 case7Block46CoordChunk13

theorem case7Block46CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 56 4 case7Block46CoordinatesPrefix56 case7Block46CoordChunk14

theorem case7Block46CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 60 4 case7Block46CoordinatesPrefix60 case7Block46CoordChunk15

theorem case7Block46CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 64 4 case7Block46CoordinatesPrefix64 case7Block46CoordChunk16

theorem case7Block46CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 68 4 case7Block46CoordinatesPrefix68 case7Block46CoordChunk17

theorem case7Block46CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 72 4 case7Block46CoordinatesPrefix72 case7Block46CoordChunk18

theorem case7Block46CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 76 4 case7Block46CoordinatesPrefix76 case7Block46CoordChunk19

theorem case7Block46CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 80 4 case7Block46CoordinatesPrefix80 case7Block46CoordChunk20

theorem case7Block46CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 84 4 case7Block46CoordinatesPrefix84 case7Block46CoordChunk21

theorem case7Block46Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 46) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 46) 0 88 4 case7Block46CoordinatesPrefix88 case7Block46CoordChunk22

theorem case7Block46CacheLength :
    (case7LookupBlock case7BlockCache 46).length = 92 := by decide

theorem case7BlockChunk46 : case7RangeCheck case7BlockOk 46 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 46 case7Block46CacheLength case7Block46Coordinates)

private theorem case7Block47FastCheck : case7BlockOk 47 = true :=
  case7FastBlock_sound 47 (by decide +kernel)

theorem case7Block47CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 4 = true :=
  case7Coordinates_of_block 47 0 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 47) 4 4 = true :=
  case7Coordinates_of_block 47 4 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 47) 8 4 = true :=
  case7Coordinates_of_block 47 8 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 47) 12 4 = true :=
  case7Coordinates_of_block 47 12 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 47) 16 4 = true :=
  case7Coordinates_of_block 47 16 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 47) 20 4 = true :=
  case7Coordinates_of_block 47 20 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 47) 24 4 = true :=
  case7Coordinates_of_block 47 24 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 47) 28 4 = true :=
  case7Coordinates_of_block 47 28 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 47) 32 4 = true :=
  case7Coordinates_of_block 47 32 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 47) 36 4 = true :=
  case7Coordinates_of_block 47 36 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 47) 40 4 = true :=
  case7Coordinates_of_block 47 40 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 47) 44 4 = true :=
  case7Coordinates_of_block 47 44 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 47) 48 4 = true :=
  case7Coordinates_of_block 47 48 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 47) 52 4 = true :=
  case7Coordinates_of_block 47 52 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 47) 56 4 = true :=
  case7Coordinates_of_block 47 56 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 47) 60 4 = true :=
  case7Coordinates_of_block 47 60 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 47) 64 4 = true :=
  case7Coordinates_of_block 47 64 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 47) 68 4 = true :=
  case7Coordinates_of_block 47 68 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 47) 72 4 = true :=
  case7Coordinates_of_block 47 72 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 47) 76 4 = true :=
  case7Coordinates_of_block 47 76 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 47) 80 4 = true :=
  case7Coordinates_of_block 47 80 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 47) 84 4 = true :=
  case7Coordinates_of_block 47 84 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 47) 88 4 = true :=
  case7Coordinates_of_block 47 88 4 case7Block47FastCheck (by decide)

theorem case7Block47CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 4 4 case7Block47CoordChunk0 case7Block47CoordChunk1

theorem case7Block47CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 8 4 case7Block47CoordinatesPrefix8 case7Block47CoordChunk2

theorem case7Block47CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 12 4 case7Block47CoordinatesPrefix12 case7Block47CoordChunk3

theorem case7Block47CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 16 4 case7Block47CoordinatesPrefix16 case7Block47CoordChunk4

theorem case7Block47CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 20 4 case7Block47CoordinatesPrefix20 case7Block47CoordChunk5

theorem case7Block47CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 24 4 case7Block47CoordinatesPrefix24 case7Block47CoordChunk6

theorem case7Block47CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 28 4 case7Block47CoordinatesPrefix28 case7Block47CoordChunk7

theorem case7Block47CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 32 4 case7Block47CoordinatesPrefix32 case7Block47CoordChunk8

theorem case7Block47CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 36 4 case7Block47CoordinatesPrefix36 case7Block47CoordChunk9

theorem case7Block47CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 40 4 case7Block47CoordinatesPrefix40 case7Block47CoordChunk10

theorem case7Block47CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 44 4 case7Block47CoordinatesPrefix44 case7Block47CoordChunk11

theorem case7Block47CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 48 4 case7Block47CoordinatesPrefix48 case7Block47CoordChunk12

theorem case7Block47CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 52 4 case7Block47CoordinatesPrefix52 case7Block47CoordChunk13

theorem case7Block47CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 56 4 case7Block47CoordinatesPrefix56 case7Block47CoordChunk14

theorem case7Block47CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 60 4 case7Block47CoordinatesPrefix60 case7Block47CoordChunk15

theorem case7Block47CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 64 4 case7Block47CoordinatesPrefix64 case7Block47CoordChunk16

theorem case7Block47CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 68 4 case7Block47CoordinatesPrefix68 case7Block47CoordChunk17

theorem case7Block47CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 72 4 case7Block47CoordinatesPrefix72 case7Block47CoordChunk18

theorem case7Block47CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 76 4 case7Block47CoordinatesPrefix76 case7Block47CoordChunk19

theorem case7Block47CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 80 4 case7Block47CoordinatesPrefix80 case7Block47CoordChunk20

theorem case7Block47CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 84 4 case7Block47CoordinatesPrefix84 case7Block47CoordChunk21

theorem case7Block47Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 47) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 47) 0 88 4 case7Block47CoordinatesPrefix88 case7Block47CoordChunk22

theorem case7Block47CacheLength :
    (case7LookupBlock case7BlockCache 47).length = 92 := by decide

theorem case7BlockChunk47 : case7RangeCheck case7BlockOk 47 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 47 case7Block47CacheLength case7Block47Coordinates)

private theorem case7Block48FastCheck : case7BlockOk 48 = true :=
  case7FastBlock_sound 48 (by decide +kernel)

theorem case7Block48CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 4 = true :=
  case7Coordinates_of_block 48 0 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 48) 4 4 = true :=
  case7Coordinates_of_block 48 4 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 48) 8 4 = true :=
  case7Coordinates_of_block 48 8 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 48) 12 4 = true :=
  case7Coordinates_of_block 48 12 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 48) 16 4 = true :=
  case7Coordinates_of_block 48 16 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 48) 20 4 = true :=
  case7Coordinates_of_block 48 20 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 48) 24 4 = true :=
  case7Coordinates_of_block 48 24 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 48) 28 4 = true :=
  case7Coordinates_of_block 48 28 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 48) 32 4 = true :=
  case7Coordinates_of_block 48 32 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 48) 36 4 = true :=
  case7Coordinates_of_block 48 36 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 48) 40 4 = true :=
  case7Coordinates_of_block 48 40 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 48) 44 4 = true :=
  case7Coordinates_of_block 48 44 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 48) 48 4 = true :=
  case7Coordinates_of_block 48 48 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 48) 52 4 = true :=
  case7Coordinates_of_block 48 52 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 48) 56 4 = true :=
  case7Coordinates_of_block 48 56 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 48) 60 4 = true :=
  case7Coordinates_of_block 48 60 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 48) 64 4 = true :=
  case7Coordinates_of_block 48 64 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 48) 68 4 = true :=
  case7Coordinates_of_block 48 68 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 48) 72 4 = true :=
  case7Coordinates_of_block 48 72 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 48) 76 4 = true :=
  case7Coordinates_of_block 48 76 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 48) 80 4 = true :=
  case7Coordinates_of_block 48 80 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 48) 84 4 = true :=
  case7Coordinates_of_block 48 84 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 48) 88 4 = true :=
  case7Coordinates_of_block 48 88 4 case7Block48FastCheck (by decide)

theorem case7Block48CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 4 4 case7Block48CoordChunk0 case7Block48CoordChunk1

theorem case7Block48CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 8 4 case7Block48CoordinatesPrefix8 case7Block48CoordChunk2

theorem case7Block48CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 12 4 case7Block48CoordinatesPrefix12 case7Block48CoordChunk3

theorem case7Block48CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 16 4 case7Block48CoordinatesPrefix16 case7Block48CoordChunk4

theorem case7Block48CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 20 4 case7Block48CoordinatesPrefix20 case7Block48CoordChunk5

theorem case7Block48CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 24 4 case7Block48CoordinatesPrefix24 case7Block48CoordChunk6

theorem case7Block48CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 28 4 case7Block48CoordinatesPrefix28 case7Block48CoordChunk7

theorem case7Block48CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 32 4 case7Block48CoordinatesPrefix32 case7Block48CoordChunk8

theorem case7Block48CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 36 4 case7Block48CoordinatesPrefix36 case7Block48CoordChunk9

theorem case7Block48CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 40 4 case7Block48CoordinatesPrefix40 case7Block48CoordChunk10

theorem case7Block48CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 44 4 case7Block48CoordinatesPrefix44 case7Block48CoordChunk11

theorem case7Block48CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 48 4 case7Block48CoordinatesPrefix48 case7Block48CoordChunk12

theorem case7Block48CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 52 4 case7Block48CoordinatesPrefix52 case7Block48CoordChunk13

theorem case7Block48CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 56 4 case7Block48CoordinatesPrefix56 case7Block48CoordChunk14

theorem case7Block48CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 60 4 case7Block48CoordinatesPrefix60 case7Block48CoordChunk15

theorem case7Block48CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 64 4 case7Block48CoordinatesPrefix64 case7Block48CoordChunk16

theorem case7Block48CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 68 4 case7Block48CoordinatesPrefix68 case7Block48CoordChunk17

theorem case7Block48CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 72 4 case7Block48CoordinatesPrefix72 case7Block48CoordChunk18

theorem case7Block48CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 76 4 case7Block48CoordinatesPrefix76 case7Block48CoordChunk19

theorem case7Block48CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 80 4 case7Block48CoordinatesPrefix80 case7Block48CoordChunk20

theorem case7Block48CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 84 4 case7Block48CoordinatesPrefix84 case7Block48CoordChunk21

theorem case7Block48Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 48) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 48) 0 88 4 case7Block48CoordinatesPrefix88 case7Block48CoordChunk22

theorem case7Block48CacheLength :
    (case7LookupBlock case7BlockCache 48).length = 92 := by decide

theorem case7BlockChunk48 : case7RangeCheck case7BlockOk 48 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 48 case7Block48CacheLength case7Block48Coordinates)

private theorem case7Block49FastCheck : case7BlockOk 49 = true :=
  case7FastBlock_sound 49 (by decide +kernel)

theorem case7Block49CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 4 = true :=
  case7Coordinates_of_block 49 0 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 49) 4 4 = true :=
  case7Coordinates_of_block 49 4 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 49) 8 4 = true :=
  case7Coordinates_of_block 49 8 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 49) 12 4 = true :=
  case7Coordinates_of_block 49 12 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 49) 16 4 = true :=
  case7Coordinates_of_block 49 16 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 49) 20 4 = true :=
  case7Coordinates_of_block 49 20 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 49) 24 4 = true :=
  case7Coordinates_of_block 49 24 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 49) 28 4 = true :=
  case7Coordinates_of_block 49 28 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 49) 32 4 = true :=
  case7Coordinates_of_block 49 32 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 49) 36 4 = true :=
  case7Coordinates_of_block 49 36 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 49) 40 4 = true :=
  case7Coordinates_of_block 49 40 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 49) 44 4 = true :=
  case7Coordinates_of_block 49 44 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 49) 48 4 = true :=
  case7Coordinates_of_block 49 48 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 49) 52 4 = true :=
  case7Coordinates_of_block 49 52 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 49) 56 4 = true :=
  case7Coordinates_of_block 49 56 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 49) 60 4 = true :=
  case7Coordinates_of_block 49 60 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 49) 64 4 = true :=
  case7Coordinates_of_block 49 64 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 49) 68 4 = true :=
  case7Coordinates_of_block 49 68 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 49) 72 4 = true :=
  case7Coordinates_of_block 49 72 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 49) 76 4 = true :=
  case7Coordinates_of_block 49 76 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 49) 80 4 = true :=
  case7Coordinates_of_block 49 80 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 49) 84 4 = true :=
  case7Coordinates_of_block 49 84 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 49) 88 4 = true :=
  case7Coordinates_of_block 49 88 4 case7Block49FastCheck (by decide)

theorem case7Block49CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 4 4 case7Block49CoordChunk0 case7Block49CoordChunk1

theorem case7Block49CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 8 4 case7Block49CoordinatesPrefix8 case7Block49CoordChunk2

theorem case7Block49CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 12 4 case7Block49CoordinatesPrefix12 case7Block49CoordChunk3

theorem case7Block49CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 16 4 case7Block49CoordinatesPrefix16 case7Block49CoordChunk4

theorem case7Block49CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 20 4 case7Block49CoordinatesPrefix20 case7Block49CoordChunk5

theorem case7Block49CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 24 4 case7Block49CoordinatesPrefix24 case7Block49CoordChunk6

theorem case7Block49CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 28 4 case7Block49CoordinatesPrefix28 case7Block49CoordChunk7

theorem case7Block49CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 32 4 case7Block49CoordinatesPrefix32 case7Block49CoordChunk8

theorem case7Block49CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 36 4 case7Block49CoordinatesPrefix36 case7Block49CoordChunk9

theorem case7Block49CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 40 4 case7Block49CoordinatesPrefix40 case7Block49CoordChunk10

theorem case7Block49CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 44 4 case7Block49CoordinatesPrefix44 case7Block49CoordChunk11

theorem case7Block49CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 48 4 case7Block49CoordinatesPrefix48 case7Block49CoordChunk12

theorem case7Block49CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 52 4 case7Block49CoordinatesPrefix52 case7Block49CoordChunk13

theorem case7Block49CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 56 4 case7Block49CoordinatesPrefix56 case7Block49CoordChunk14

theorem case7Block49CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 60 4 case7Block49CoordinatesPrefix60 case7Block49CoordChunk15

theorem case7Block49CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 64 4 case7Block49CoordinatesPrefix64 case7Block49CoordChunk16

theorem case7Block49CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 68 4 case7Block49CoordinatesPrefix68 case7Block49CoordChunk17

theorem case7Block49CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 72 4 case7Block49CoordinatesPrefix72 case7Block49CoordChunk18

theorem case7Block49CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 76 4 case7Block49CoordinatesPrefix76 case7Block49CoordChunk19

theorem case7Block49CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 80 4 case7Block49CoordinatesPrefix80 case7Block49CoordChunk20

theorem case7Block49CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 84 4 case7Block49CoordinatesPrefix84 case7Block49CoordChunk21

theorem case7Block49Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 49) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 49) 0 88 4 case7Block49CoordinatesPrefix88 case7Block49CoordChunk22

theorem case7Block49CacheLength :
    (case7LookupBlock case7BlockCache 49).length = 92 := by decide

theorem case7BlockChunk49 : case7RangeCheck case7BlockOk 49 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 49 case7Block49CacheLength case7Block49Coordinates)

end Conjectures.Erdos.P931.FourThree
