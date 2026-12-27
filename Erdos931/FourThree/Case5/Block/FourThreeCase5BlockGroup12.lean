module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block144FastCheck : case5BlockOk 144 = true :=
  case5FastBlock_sound 144 (by decide +kernel)

theorem case5Block144CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 4 = true :=
  case5Coordinates_of_block 144 0 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 144) 4 4 = true :=
  case5Coordinates_of_block 144 4 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 144) 8 4 = true :=
  case5Coordinates_of_block 144 8 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 144) 12 4 = true :=
  case5Coordinates_of_block 144 12 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 144) 16 4 = true :=
  case5Coordinates_of_block 144 16 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 144) 20 4 = true :=
  case5Coordinates_of_block 144 20 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 144) 24 4 = true :=
  case5Coordinates_of_block 144 24 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 144) 28 4 = true :=
  case5Coordinates_of_block 144 28 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 144) 32 4 = true :=
  case5Coordinates_of_block 144 32 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 144) 36 4 = true :=
  case5Coordinates_of_block 144 36 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 144) 40 4 = true :=
  case5Coordinates_of_block 144 40 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 144) 44 4 = true :=
  case5Coordinates_of_block 144 44 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 144) 48 4 = true :=
  case5Coordinates_of_block 144 48 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 144) 52 4 = true :=
  case5Coordinates_of_block 144 52 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 144) 56 4 = true :=
  case5Coordinates_of_block 144 56 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 144) 60 4 = true :=
  case5Coordinates_of_block 144 60 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 144) 64 4 = true :=
  case5Coordinates_of_block 144 64 4 case5Block144FastCheck (by decide)

theorem case5Block144CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 144) 68 2 = true :=
  case5Coordinates_of_block 144 68 2 case5Block144FastCheck (by decide)

theorem case5Block144CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 4 4 case5Block144CoordChunk0 case5Block144CoordChunk1

theorem case5Block144CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 8 4 case5Block144CoordinatesPrefix8 case5Block144CoordChunk2

theorem case5Block144CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 12 4 case5Block144CoordinatesPrefix12 case5Block144CoordChunk3

theorem case5Block144CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 16 4 case5Block144CoordinatesPrefix16 case5Block144CoordChunk4

theorem case5Block144CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 20 4 case5Block144CoordinatesPrefix20 case5Block144CoordChunk5

theorem case5Block144CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 24 4 case5Block144CoordinatesPrefix24 case5Block144CoordChunk6

theorem case5Block144CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 28 4 case5Block144CoordinatesPrefix28 case5Block144CoordChunk7

theorem case5Block144CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 32 4 case5Block144CoordinatesPrefix32 case5Block144CoordChunk8

theorem case5Block144CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 36 4 case5Block144CoordinatesPrefix36 case5Block144CoordChunk9

theorem case5Block144CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 40 4 case5Block144CoordinatesPrefix40 case5Block144CoordChunk10

theorem case5Block144CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 44 4 case5Block144CoordinatesPrefix44 case5Block144CoordChunk11

theorem case5Block144CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 48 4 case5Block144CoordinatesPrefix48 case5Block144CoordChunk12

theorem case5Block144CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 52 4 case5Block144CoordinatesPrefix52 case5Block144CoordChunk13

theorem case5Block144CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 56 4 case5Block144CoordinatesPrefix56 case5Block144CoordChunk14

theorem case5Block144CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 60 4 case5Block144CoordinatesPrefix60 case5Block144CoordChunk15

theorem case5Block144CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 64 4 case5Block144CoordinatesPrefix64 case5Block144CoordChunk16

theorem case5Block144Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 144) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 144) 0 68 2 case5Block144CoordinatesPrefix68 case5Block144CoordChunk17

theorem case5Block144CacheLength :
    (case5LookupBlock case5BlockCache 144).length = 70 := by decide

theorem case5BlockChunk144 : case5RangeCheck case5BlockOk 144 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 144 case5Block144CacheLength case5Block144Coordinates)

private theorem case5Block145FastCheck : case5BlockOk 145 = true :=
  case5FastBlock_sound 145 (by decide +kernel)

theorem case5Block145CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 4 = true :=
  case5Coordinates_of_block 145 0 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 145) 4 4 = true :=
  case5Coordinates_of_block 145 4 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 145) 8 4 = true :=
  case5Coordinates_of_block 145 8 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 145) 12 4 = true :=
  case5Coordinates_of_block 145 12 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 145) 16 4 = true :=
  case5Coordinates_of_block 145 16 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 145) 20 4 = true :=
  case5Coordinates_of_block 145 20 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 145) 24 4 = true :=
  case5Coordinates_of_block 145 24 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 145) 28 4 = true :=
  case5Coordinates_of_block 145 28 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 145) 32 4 = true :=
  case5Coordinates_of_block 145 32 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 145) 36 4 = true :=
  case5Coordinates_of_block 145 36 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 145) 40 4 = true :=
  case5Coordinates_of_block 145 40 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 145) 44 4 = true :=
  case5Coordinates_of_block 145 44 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 145) 48 4 = true :=
  case5Coordinates_of_block 145 48 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 145) 52 4 = true :=
  case5Coordinates_of_block 145 52 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 145) 56 4 = true :=
  case5Coordinates_of_block 145 56 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 145) 60 4 = true :=
  case5Coordinates_of_block 145 60 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 145) 64 4 = true :=
  case5Coordinates_of_block 145 64 4 case5Block145FastCheck (by decide)

theorem case5Block145CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 145) 68 2 = true :=
  case5Coordinates_of_block 145 68 2 case5Block145FastCheck (by decide)

theorem case5Block145CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 4 4 case5Block145CoordChunk0 case5Block145CoordChunk1

theorem case5Block145CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 8 4 case5Block145CoordinatesPrefix8 case5Block145CoordChunk2

theorem case5Block145CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 12 4 case5Block145CoordinatesPrefix12 case5Block145CoordChunk3

theorem case5Block145CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 16 4 case5Block145CoordinatesPrefix16 case5Block145CoordChunk4

theorem case5Block145CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 20 4 case5Block145CoordinatesPrefix20 case5Block145CoordChunk5

theorem case5Block145CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 24 4 case5Block145CoordinatesPrefix24 case5Block145CoordChunk6

theorem case5Block145CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 28 4 case5Block145CoordinatesPrefix28 case5Block145CoordChunk7

theorem case5Block145CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 32 4 case5Block145CoordinatesPrefix32 case5Block145CoordChunk8

theorem case5Block145CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 36 4 case5Block145CoordinatesPrefix36 case5Block145CoordChunk9

theorem case5Block145CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 40 4 case5Block145CoordinatesPrefix40 case5Block145CoordChunk10

theorem case5Block145CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 44 4 case5Block145CoordinatesPrefix44 case5Block145CoordChunk11

theorem case5Block145CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 48 4 case5Block145CoordinatesPrefix48 case5Block145CoordChunk12

theorem case5Block145CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 52 4 case5Block145CoordinatesPrefix52 case5Block145CoordChunk13

theorem case5Block145CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 56 4 case5Block145CoordinatesPrefix56 case5Block145CoordChunk14

theorem case5Block145CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 60 4 case5Block145CoordinatesPrefix60 case5Block145CoordChunk15

theorem case5Block145CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 64 4 case5Block145CoordinatesPrefix64 case5Block145CoordChunk16

theorem case5Block145Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 145) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 145) 0 68 2 case5Block145CoordinatesPrefix68 case5Block145CoordChunk17

theorem case5Block145CacheLength :
    (case5LookupBlock case5BlockCache 145).length = 70 := by decide

theorem case5BlockChunk145 : case5RangeCheck case5BlockOk 145 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 145 case5Block145CacheLength case5Block145Coordinates)

private theorem case5Block146FastCheck : case5BlockOk 146 = true :=
  case5FastBlock_sound 146 (by decide +kernel)

theorem case5Block146CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 4 = true :=
  case5Coordinates_of_block 146 0 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 146) 4 4 = true :=
  case5Coordinates_of_block 146 4 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 146) 8 4 = true :=
  case5Coordinates_of_block 146 8 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 146) 12 4 = true :=
  case5Coordinates_of_block 146 12 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 146) 16 4 = true :=
  case5Coordinates_of_block 146 16 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 146) 20 4 = true :=
  case5Coordinates_of_block 146 20 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 146) 24 4 = true :=
  case5Coordinates_of_block 146 24 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 146) 28 4 = true :=
  case5Coordinates_of_block 146 28 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 146) 32 4 = true :=
  case5Coordinates_of_block 146 32 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 146) 36 4 = true :=
  case5Coordinates_of_block 146 36 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 146) 40 4 = true :=
  case5Coordinates_of_block 146 40 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 146) 44 4 = true :=
  case5Coordinates_of_block 146 44 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 146) 48 4 = true :=
  case5Coordinates_of_block 146 48 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 146) 52 4 = true :=
  case5Coordinates_of_block 146 52 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 146) 56 4 = true :=
  case5Coordinates_of_block 146 56 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 146) 60 4 = true :=
  case5Coordinates_of_block 146 60 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 146) 64 4 = true :=
  case5Coordinates_of_block 146 64 4 case5Block146FastCheck (by decide)

theorem case5Block146CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 146) 68 2 = true :=
  case5Coordinates_of_block 146 68 2 case5Block146FastCheck (by decide)

theorem case5Block146CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 4 4 case5Block146CoordChunk0 case5Block146CoordChunk1

theorem case5Block146CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 8 4 case5Block146CoordinatesPrefix8 case5Block146CoordChunk2

theorem case5Block146CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 12 4 case5Block146CoordinatesPrefix12 case5Block146CoordChunk3

theorem case5Block146CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 16 4 case5Block146CoordinatesPrefix16 case5Block146CoordChunk4

theorem case5Block146CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 20 4 case5Block146CoordinatesPrefix20 case5Block146CoordChunk5

theorem case5Block146CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 24 4 case5Block146CoordinatesPrefix24 case5Block146CoordChunk6

theorem case5Block146CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 28 4 case5Block146CoordinatesPrefix28 case5Block146CoordChunk7

theorem case5Block146CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 32 4 case5Block146CoordinatesPrefix32 case5Block146CoordChunk8

theorem case5Block146CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 36 4 case5Block146CoordinatesPrefix36 case5Block146CoordChunk9

theorem case5Block146CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 40 4 case5Block146CoordinatesPrefix40 case5Block146CoordChunk10

theorem case5Block146CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 44 4 case5Block146CoordinatesPrefix44 case5Block146CoordChunk11

theorem case5Block146CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 48 4 case5Block146CoordinatesPrefix48 case5Block146CoordChunk12

theorem case5Block146CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 52 4 case5Block146CoordinatesPrefix52 case5Block146CoordChunk13

theorem case5Block146CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 56 4 case5Block146CoordinatesPrefix56 case5Block146CoordChunk14

theorem case5Block146CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 60 4 case5Block146CoordinatesPrefix60 case5Block146CoordChunk15

theorem case5Block146CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 64 4 case5Block146CoordinatesPrefix64 case5Block146CoordChunk16

theorem case5Block146Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 146) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 146) 0 68 2 case5Block146CoordinatesPrefix68 case5Block146CoordChunk17

theorem case5Block146CacheLength :
    (case5LookupBlock case5BlockCache 146).length = 70 := by decide

theorem case5BlockChunk146 : case5RangeCheck case5BlockOk 146 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 146 case5Block146CacheLength case5Block146Coordinates)

private theorem case5Block147FastCheck : case5BlockOk 147 = true :=
  case5FastBlock_sound 147 (by decide +kernel)

theorem case5Block147CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 4 = true :=
  case5Coordinates_of_block 147 0 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 147) 4 4 = true :=
  case5Coordinates_of_block 147 4 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 147) 8 4 = true :=
  case5Coordinates_of_block 147 8 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 147) 12 4 = true :=
  case5Coordinates_of_block 147 12 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 147) 16 4 = true :=
  case5Coordinates_of_block 147 16 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 147) 20 4 = true :=
  case5Coordinates_of_block 147 20 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 147) 24 4 = true :=
  case5Coordinates_of_block 147 24 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 147) 28 4 = true :=
  case5Coordinates_of_block 147 28 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 147) 32 4 = true :=
  case5Coordinates_of_block 147 32 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 147) 36 4 = true :=
  case5Coordinates_of_block 147 36 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 147) 40 4 = true :=
  case5Coordinates_of_block 147 40 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 147) 44 4 = true :=
  case5Coordinates_of_block 147 44 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 147) 48 4 = true :=
  case5Coordinates_of_block 147 48 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 147) 52 4 = true :=
  case5Coordinates_of_block 147 52 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 147) 56 4 = true :=
  case5Coordinates_of_block 147 56 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 147) 60 4 = true :=
  case5Coordinates_of_block 147 60 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 147) 64 4 = true :=
  case5Coordinates_of_block 147 64 4 case5Block147FastCheck (by decide)

theorem case5Block147CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 147) 68 2 = true :=
  case5Coordinates_of_block 147 68 2 case5Block147FastCheck (by decide)

theorem case5Block147CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 4 4 case5Block147CoordChunk0 case5Block147CoordChunk1

theorem case5Block147CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 8 4 case5Block147CoordinatesPrefix8 case5Block147CoordChunk2

theorem case5Block147CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 12 4 case5Block147CoordinatesPrefix12 case5Block147CoordChunk3

theorem case5Block147CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 16 4 case5Block147CoordinatesPrefix16 case5Block147CoordChunk4

theorem case5Block147CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 20 4 case5Block147CoordinatesPrefix20 case5Block147CoordChunk5

theorem case5Block147CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 24 4 case5Block147CoordinatesPrefix24 case5Block147CoordChunk6

theorem case5Block147CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 28 4 case5Block147CoordinatesPrefix28 case5Block147CoordChunk7

theorem case5Block147CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 32 4 case5Block147CoordinatesPrefix32 case5Block147CoordChunk8

theorem case5Block147CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 36 4 case5Block147CoordinatesPrefix36 case5Block147CoordChunk9

theorem case5Block147CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 40 4 case5Block147CoordinatesPrefix40 case5Block147CoordChunk10

theorem case5Block147CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 44 4 case5Block147CoordinatesPrefix44 case5Block147CoordChunk11

theorem case5Block147CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 48 4 case5Block147CoordinatesPrefix48 case5Block147CoordChunk12

theorem case5Block147CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 52 4 case5Block147CoordinatesPrefix52 case5Block147CoordChunk13

theorem case5Block147CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 56 4 case5Block147CoordinatesPrefix56 case5Block147CoordChunk14

theorem case5Block147CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 60 4 case5Block147CoordinatesPrefix60 case5Block147CoordChunk15

theorem case5Block147CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 64 4 case5Block147CoordinatesPrefix64 case5Block147CoordChunk16

theorem case5Block147Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 147) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 147) 0 68 2 case5Block147CoordinatesPrefix68 case5Block147CoordChunk17

theorem case5Block147CacheLength :
    (case5LookupBlock case5BlockCache 147).length = 70 := by decide

theorem case5BlockChunk147 : case5RangeCheck case5BlockOk 147 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 147 case5Block147CacheLength case5Block147Coordinates)

private theorem case5Block148FastCheck : case5BlockOk 148 = true :=
  case5FastBlock_sound 148 (by decide +kernel)

theorem case5Block148CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 4 = true :=
  case5Coordinates_of_block 148 0 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 148) 4 4 = true :=
  case5Coordinates_of_block 148 4 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 148) 8 4 = true :=
  case5Coordinates_of_block 148 8 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 148) 12 4 = true :=
  case5Coordinates_of_block 148 12 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 148) 16 4 = true :=
  case5Coordinates_of_block 148 16 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 148) 20 4 = true :=
  case5Coordinates_of_block 148 20 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 148) 24 4 = true :=
  case5Coordinates_of_block 148 24 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 148) 28 4 = true :=
  case5Coordinates_of_block 148 28 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 148) 32 4 = true :=
  case5Coordinates_of_block 148 32 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 148) 36 4 = true :=
  case5Coordinates_of_block 148 36 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 148) 40 4 = true :=
  case5Coordinates_of_block 148 40 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 148) 44 4 = true :=
  case5Coordinates_of_block 148 44 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 148) 48 4 = true :=
  case5Coordinates_of_block 148 48 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 148) 52 4 = true :=
  case5Coordinates_of_block 148 52 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 148) 56 4 = true :=
  case5Coordinates_of_block 148 56 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 148) 60 4 = true :=
  case5Coordinates_of_block 148 60 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 148) 64 4 = true :=
  case5Coordinates_of_block 148 64 4 case5Block148FastCheck (by decide)

theorem case5Block148CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 148) 68 2 = true :=
  case5Coordinates_of_block 148 68 2 case5Block148FastCheck (by decide)

theorem case5Block148CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 4 4 case5Block148CoordChunk0 case5Block148CoordChunk1

theorem case5Block148CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 8 4 case5Block148CoordinatesPrefix8 case5Block148CoordChunk2

theorem case5Block148CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 12 4 case5Block148CoordinatesPrefix12 case5Block148CoordChunk3

theorem case5Block148CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 16 4 case5Block148CoordinatesPrefix16 case5Block148CoordChunk4

theorem case5Block148CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 20 4 case5Block148CoordinatesPrefix20 case5Block148CoordChunk5

theorem case5Block148CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 24 4 case5Block148CoordinatesPrefix24 case5Block148CoordChunk6

theorem case5Block148CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 28 4 case5Block148CoordinatesPrefix28 case5Block148CoordChunk7

theorem case5Block148CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 32 4 case5Block148CoordinatesPrefix32 case5Block148CoordChunk8

theorem case5Block148CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 36 4 case5Block148CoordinatesPrefix36 case5Block148CoordChunk9

theorem case5Block148CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 40 4 case5Block148CoordinatesPrefix40 case5Block148CoordChunk10

theorem case5Block148CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 44 4 case5Block148CoordinatesPrefix44 case5Block148CoordChunk11

theorem case5Block148CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 48 4 case5Block148CoordinatesPrefix48 case5Block148CoordChunk12

theorem case5Block148CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 52 4 case5Block148CoordinatesPrefix52 case5Block148CoordChunk13

theorem case5Block148CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 56 4 case5Block148CoordinatesPrefix56 case5Block148CoordChunk14

theorem case5Block148CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 60 4 case5Block148CoordinatesPrefix60 case5Block148CoordChunk15

theorem case5Block148CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 64 4 case5Block148CoordinatesPrefix64 case5Block148CoordChunk16

theorem case5Block148Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 148) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 148) 0 68 2 case5Block148CoordinatesPrefix68 case5Block148CoordChunk17

theorem case5Block148CacheLength :
    (case5LookupBlock case5BlockCache 148).length = 70 := by decide

theorem case5BlockChunk148 : case5RangeCheck case5BlockOk 148 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 148 case5Block148CacheLength case5Block148Coordinates)

private theorem case5Block149FastCheck : case5BlockOk 149 = true :=
  case5FastBlock_sound 149 (by decide +kernel)

theorem case5Block149CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 4 = true :=
  case5Coordinates_of_block 149 0 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 149) 4 4 = true :=
  case5Coordinates_of_block 149 4 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 149) 8 4 = true :=
  case5Coordinates_of_block 149 8 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 149) 12 4 = true :=
  case5Coordinates_of_block 149 12 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 149) 16 4 = true :=
  case5Coordinates_of_block 149 16 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 149) 20 4 = true :=
  case5Coordinates_of_block 149 20 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 149) 24 4 = true :=
  case5Coordinates_of_block 149 24 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 149) 28 4 = true :=
  case5Coordinates_of_block 149 28 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 149) 32 4 = true :=
  case5Coordinates_of_block 149 32 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 149) 36 4 = true :=
  case5Coordinates_of_block 149 36 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 149) 40 4 = true :=
  case5Coordinates_of_block 149 40 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 149) 44 4 = true :=
  case5Coordinates_of_block 149 44 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 149) 48 4 = true :=
  case5Coordinates_of_block 149 48 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 149) 52 4 = true :=
  case5Coordinates_of_block 149 52 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 149) 56 4 = true :=
  case5Coordinates_of_block 149 56 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 149) 60 4 = true :=
  case5Coordinates_of_block 149 60 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 149) 64 4 = true :=
  case5Coordinates_of_block 149 64 4 case5Block149FastCheck (by decide)

theorem case5Block149CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 149) 68 2 = true :=
  case5Coordinates_of_block 149 68 2 case5Block149FastCheck (by decide)

theorem case5Block149CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 4 4 case5Block149CoordChunk0 case5Block149CoordChunk1

theorem case5Block149CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 8 4 case5Block149CoordinatesPrefix8 case5Block149CoordChunk2

theorem case5Block149CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 12 4 case5Block149CoordinatesPrefix12 case5Block149CoordChunk3

theorem case5Block149CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 16 4 case5Block149CoordinatesPrefix16 case5Block149CoordChunk4

theorem case5Block149CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 20 4 case5Block149CoordinatesPrefix20 case5Block149CoordChunk5

theorem case5Block149CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 24 4 case5Block149CoordinatesPrefix24 case5Block149CoordChunk6

theorem case5Block149CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 28 4 case5Block149CoordinatesPrefix28 case5Block149CoordChunk7

theorem case5Block149CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 32 4 case5Block149CoordinatesPrefix32 case5Block149CoordChunk8

theorem case5Block149CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 36 4 case5Block149CoordinatesPrefix36 case5Block149CoordChunk9

theorem case5Block149CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 40 4 case5Block149CoordinatesPrefix40 case5Block149CoordChunk10

theorem case5Block149CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 44 4 case5Block149CoordinatesPrefix44 case5Block149CoordChunk11

theorem case5Block149CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 48 4 case5Block149CoordinatesPrefix48 case5Block149CoordChunk12

theorem case5Block149CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 52 4 case5Block149CoordinatesPrefix52 case5Block149CoordChunk13

theorem case5Block149CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 56 4 case5Block149CoordinatesPrefix56 case5Block149CoordChunk14

theorem case5Block149CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 60 4 case5Block149CoordinatesPrefix60 case5Block149CoordChunk15

theorem case5Block149CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 64 4 case5Block149CoordinatesPrefix64 case5Block149CoordChunk16

theorem case5Block149Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 149) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 149) 0 68 2 case5Block149CoordinatesPrefix68 case5Block149CoordChunk17

theorem case5Block149CacheLength :
    (case5LookupBlock case5BlockCache 149).length = 70 := by decide

theorem case5BlockChunk149 : case5RangeCheck case5BlockOk 149 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 149 case5Block149CacheLength case5Block149Coordinates)

private theorem case5Block150FastCheck : case5BlockOk 150 = true :=
  case5FastBlock_sound 150 (by decide +kernel)

theorem case5Block150CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 4 = true :=
  case5Coordinates_of_block 150 0 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 150) 4 4 = true :=
  case5Coordinates_of_block 150 4 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 150) 8 4 = true :=
  case5Coordinates_of_block 150 8 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 150) 12 4 = true :=
  case5Coordinates_of_block 150 12 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 150) 16 4 = true :=
  case5Coordinates_of_block 150 16 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 150) 20 4 = true :=
  case5Coordinates_of_block 150 20 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 150) 24 4 = true :=
  case5Coordinates_of_block 150 24 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 150) 28 4 = true :=
  case5Coordinates_of_block 150 28 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 150) 32 4 = true :=
  case5Coordinates_of_block 150 32 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 150) 36 4 = true :=
  case5Coordinates_of_block 150 36 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 150) 40 4 = true :=
  case5Coordinates_of_block 150 40 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 150) 44 4 = true :=
  case5Coordinates_of_block 150 44 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 150) 48 4 = true :=
  case5Coordinates_of_block 150 48 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 150) 52 4 = true :=
  case5Coordinates_of_block 150 52 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 150) 56 4 = true :=
  case5Coordinates_of_block 150 56 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 150) 60 4 = true :=
  case5Coordinates_of_block 150 60 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 150) 64 4 = true :=
  case5Coordinates_of_block 150 64 4 case5Block150FastCheck (by decide)

theorem case5Block150CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 150) 68 2 = true :=
  case5Coordinates_of_block 150 68 2 case5Block150FastCheck (by decide)

theorem case5Block150CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 4 4 case5Block150CoordChunk0 case5Block150CoordChunk1

theorem case5Block150CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 8 4 case5Block150CoordinatesPrefix8 case5Block150CoordChunk2

theorem case5Block150CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 12 4 case5Block150CoordinatesPrefix12 case5Block150CoordChunk3

theorem case5Block150CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 16 4 case5Block150CoordinatesPrefix16 case5Block150CoordChunk4

theorem case5Block150CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 20 4 case5Block150CoordinatesPrefix20 case5Block150CoordChunk5

theorem case5Block150CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 24 4 case5Block150CoordinatesPrefix24 case5Block150CoordChunk6

theorem case5Block150CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 28 4 case5Block150CoordinatesPrefix28 case5Block150CoordChunk7

theorem case5Block150CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 32 4 case5Block150CoordinatesPrefix32 case5Block150CoordChunk8

theorem case5Block150CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 36 4 case5Block150CoordinatesPrefix36 case5Block150CoordChunk9

theorem case5Block150CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 40 4 case5Block150CoordinatesPrefix40 case5Block150CoordChunk10

theorem case5Block150CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 44 4 case5Block150CoordinatesPrefix44 case5Block150CoordChunk11

theorem case5Block150CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 48 4 case5Block150CoordinatesPrefix48 case5Block150CoordChunk12

theorem case5Block150CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 52 4 case5Block150CoordinatesPrefix52 case5Block150CoordChunk13

theorem case5Block150CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 56 4 case5Block150CoordinatesPrefix56 case5Block150CoordChunk14

theorem case5Block150CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 60 4 case5Block150CoordinatesPrefix60 case5Block150CoordChunk15

theorem case5Block150CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 64 4 case5Block150CoordinatesPrefix64 case5Block150CoordChunk16

theorem case5Block150Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 150) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 150) 0 68 2 case5Block150CoordinatesPrefix68 case5Block150CoordChunk17

theorem case5Block150CacheLength :
    (case5LookupBlock case5BlockCache 150).length = 70 := by decide

theorem case5BlockChunk150 : case5RangeCheck case5BlockOk 150 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 150 case5Block150CacheLength case5Block150Coordinates)

private theorem case5Block151FastCheck : case5BlockOk 151 = true :=
  case5FastBlock_sound 151 (by decide +kernel)

theorem case5Block151CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 4 = true :=
  case5Coordinates_of_block 151 0 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 151) 4 4 = true :=
  case5Coordinates_of_block 151 4 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 151) 8 4 = true :=
  case5Coordinates_of_block 151 8 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 151) 12 4 = true :=
  case5Coordinates_of_block 151 12 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 151) 16 4 = true :=
  case5Coordinates_of_block 151 16 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 151) 20 4 = true :=
  case5Coordinates_of_block 151 20 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 151) 24 4 = true :=
  case5Coordinates_of_block 151 24 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 151) 28 4 = true :=
  case5Coordinates_of_block 151 28 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 151) 32 4 = true :=
  case5Coordinates_of_block 151 32 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 151) 36 4 = true :=
  case5Coordinates_of_block 151 36 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 151) 40 4 = true :=
  case5Coordinates_of_block 151 40 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 151) 44 4 = true :=
  case5Coordinates_of_block 151 44 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 151) 48 4 = true :=
  case5Coordinates_of_block 151 48 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 151) 52 4 = true :=
  case5Coordinates_of_block 151 52 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 151) 56 4 = true :=
  case5Coordinates_of_block 151 56 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 151) 60 4 = true :=
  case5Coordinates_of_block 151 60 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 151) 64 4 = true :=
  case5Coordinates_of_block 151 64 4 case5Block151FastCheck (by decide)

theorem case5Block151CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 151) 68 2 = true :=
  case5Coordinates_of_block 151 68 2 case5Block151FastCheck (by decide)

theorem case5Block151CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 4 4 case5Block151CoordChunk0 case5Block151CoordChunk1

theorem case5Block151CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 8 4 case5Block151CoordinatesPrefix8 case5Block151CoordChunk2

theorem case5Block151CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 12 4 case5Block151CoordinatesPrefix12 case5Block151CoordChunk3

theorem case5Block151CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 16 4 case5Block151CoordinatesPrefix16 case5Block151CoordChunk4

theorem case5Block151CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 20 4 case5Block151CoordinatesPrefix20 case5Block151CoordChunk5

theorem case5Block151CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 24 4 case5Block151CoordinatesPrefix24 case5Block151CoordChunk6

theorem case5Block151CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 28 4 case5Block151CoordinatesPrefix28 case5Block151CoordChunk7

theorem case5Block151CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 32 4 case5Block151CoordinatesPrefix32 case5Block151CoordChunk8

theorem case5Block151CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 36 4 case5Block151CoordinatesPrefix36 case5Block151CoordChunk9

theorem case5Block151CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 40 4 case5Block151CoordinatesPrefix40 case5Block151CoordChunk10

theorem case5Block151CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 44 4 case5Block151CoordinatesPrefix44 case5Block151CoordChunk11

theorem case5Block151CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 48 4 case5Block151CoordinatesPrefix48 case5Block151CoordChunk12

theorem case5Block151CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 52 4 case5Block151CoordinatesPrefix52 case5Block151CoordChunk13

theorem case5Block151CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 56 4 case5Block151CoordinatesPrefix56 case5Block151CoordChunk14

theorem case5Block151CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 60 4 case5Block151CoordinatesPrefix60 case5Block151CoordChunk15

theorem case5Block151CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 64 4 case5Block151CoordinatesPrefix64 case5Block151CoordChunk16

theorem case5Block151Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 151) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 151) 0 68 2 case5Block151CoordinatesPrefix68 case5Block151CoordChunk17

theorem case5Block151CacheLength :
    (case5LookupBlock case5BlockCache 151).length = 70 := by decide

theorem case5BlockChunk151 : case5RangeCheck case5BlockOk 151 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 151 case5Block151CacheLength case5Block151Coordinates)

private theorem case5Block152FastCheck : case5BlockOk 152 = true :=
  case5FastBlock_sound 152 (by decide +kernel)

theorem case5Block152CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 4 = true :=
  case5Coordinates_of_block 152 0 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 152) 4 4 = true :=
  case5Coordinates_of_block 152 4 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 152) 8 4 = true :=
  case5Coordinates_of_block 152 8 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 152) 12 4 = true :=
  case5Coordinates_of_block 152 12 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 152) 16 4 = true :=
  case5Coordinates_of_block 152 16 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 152) 20 4 = true :=
  case5Coordinates_of_block 152 20 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 152) 24 4 = true :=
  case5Coordinates_of_block 152 24 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 152) 28 4 = true :=
  case5Coordinates_of_block 152 28 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 152) 32 4 = true :=
  case5Coordinates_of_block 152 32 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 152) 36 4 = true :=
  case5Coordinates_of_block 152 36 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 152) 40 4 = true :=
  case5Coordinates_of_block 152 40 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 152) 44 4 = true :=
  case5Coordinates_of_block 152 44 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 152) 48 4 = true :=
  case5Coordinates_of_block 152 48 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 152) 52 4 = true :=
  case5Coordinates_of_block 152 52 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 152) 56 4 = true :=
  case5Coordinates_of_block 152 56 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 152) 60 4 = true :=
  case5Coordinates_of_block 152 60 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 152) 64 4 = true :=
  case5Coordinates_of_block 152 64 4 case5Block152FastCheck (by decide)

theorem case5Block152CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 152) 68 2 = true :=
  case5Coordinates_of_block 152 68 2 case5Block152FastCheck (by decide)

theorem case5Block152CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 4 4 case5Block152CoordChunk0 case5Block152CoordChunk1

theorem case5Block152CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 8 4 case5Block152CoordinatesPrefix8 case5Block152CoordChunk2

theorem case5Block152CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 12 4 case5Block152CoordinatesPrefix12 case5Block152CoordChunk3

theorem case5Block152CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 16 4 case5Block152CoordinatesPrefix16 case5Block152CoordChunk4

theorem case5Block152CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 20 4 case5Block152CoordinatesPrefix20 case5Block152CoordChunk5

theorem case5Block152CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 24 4 case5Block152CoordinatesPrefix24 case5Block152CoordChunk6

theorem case5Block152CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 28 4 case5Block152CoordinatesPrefix28 case5Block152CoordChunk7

theorem case5Block152CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 32 4 case5Block152CoordinatesPrefix32 case5Block152CoordChunk8

theorem case5Block152CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 36 4 case5Block152CoordinatesPrefix36 case5Block152CoordChunk9

theorem case5Block152CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 40 4 case5Block152CoordinatesPrefix40 case5Block152CoordChunk10

theorem case5Block152CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 44 4 case5Block152CoordinatesPrefix44 case5Block152CoordChunk11

theorem case5Block152CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 48 4 case5Block152CoordinatesPrefix48 case5Block152CoordChunk12

theorem case5Block152CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 52 4 case5Block152CoordinatesPrefix52 case5Block152CoordChunk13

theorem case5Block152CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 56 4 case5Block152CoordinatesPrefix56 case5Block152CoordChunk14

theorem case5Block152CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 60 4 case5Block152CoordinatesPrefix60 case5Block152CoordChunk15

theorem case5Block152CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 64 4 case5Block152CoordinatesPrefix64 case5Block152CoordChunk16

theorem case5Block152Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 152) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 152) 0 68 2 case5Block152CoordinatesPrefix68 case5Block152CoordChunk17

theorem case5Block152CacheLength :
    (case5LookupBlock case5BlockCache 152).length = 70 := by decide

theorem case5BlockChunk152 : case5RangeCheck case5BlockOk 152 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 152 case5Block152CacheLength case5Block152Coordinates)

private theorem case5Block153FastCheck : case5BlockOk 153 = true :=
  case5FastBlock_sound 153 (by decide +kernel)

theorem case5Block153CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 4 = true :=
  case5Coordinates_of_block 153 0 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 153) 4 4 = true :=
  case5Coordinates_of_block 153 4 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 153) 8 4 = true :=
  case5Coordinates_of_block 153 8 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 153) 12 4 = true :=
  case5Coordinates_of_block 153 12 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 153) 16 4 = true :=
  case5Coordinates_of_block 153 16 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 153) 20 4 = true :=
  case5Coordinates_of_block 153 20 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 153) 24 4 = true :=
  case5Coordinates_of_block 153 24 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 153) 28 4 = true :=
  case5Coordinates_of_block 153 28 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 153) 32 4 = true :=
  case5Coordinates_of_block 153 32 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 153) 36 4 = true :=
  case5Coordinates_of_block 153 36 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 153) 40 4 = true :=
  case5Coordinates_of_block 153 40 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 153) 44 4 = true :=
  case5Coordinates_of_block 153 44 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 153) 48 4 = true :=
  case5Coordinates_of_block 153 48 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 153) 52 4 = true :=
  case5Coordinates_of_block 153 52 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 153) 56 4 = true :=
  case5Coordinates_of_block 153 56 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 153) 60 4 = true :=
  case5Coordinates_of_block 153 60 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 153) 64 4 = true :=
  case5Coordinates_of_block 153 64 4 case5Block153FastCheck (by decide)

theorem case5Block153CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 153) 68 2 = true :=
  case5Coordinates_of_block 153 68 2 case5Block153FastCheck (by decide)

theorem case5Block153CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 4 4 case5Block153CoordChunk0 case5Block153CoordChunk1

theorem case5Block153CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 8 4 case5Block153CoordinatesPrefix8 case5Block153CoordChunk2

theorem case5Block153CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 12 4 case5Block153CoordinatesPrefix12 case5Block153CoordChunk3

theorem case5Block153CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 16 4 case5Block153CoordinatesPrefix16 case5Block153CoordChunk4

theorem case5Block153CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 20 4 case5Block153CoordinatesPrefix20 case5Block153CoordChunk5

theorem case5Block153CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 24 4 case5Block153CoordinatesPrefix24 case5Block153CoordChunk6

theorem case5Block153CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 28 4 case5Block153CoordinatesPrefix28 case5Block153CoordChunk7

theorem case5Block153CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 32 4 case5Block153CoordinatesPrefix32 case5Block153CoordChunk8

theorem case5Block153CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 36 4 case5Block153CoordinatesPrefix36 case5Block153CoordChunk9

theorem case5Block153CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 40 4 case5Block153CoordinatesPrefix40 case5Block153CoordChunk10

theorem case5Block153CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 44 4 case5Block153CoordinatesPrefix44 case5Block153CoordChunk11

theorem case5Block153CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 48 4 case5Block153CoordinatesPrefix48 case5Block153CoordChunk12

theorem case5Block153CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 52 4 case5Block153CoordinatesPrefix52 case5Block153CoordChunk13

theorem case5Block153CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 56 4 case5Block153CoordinatesPrefix56 case5Block153CoordChunk14

theorem case5Block153CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 60 4 case5Block153CoordinatesPrefix60 case5Block153CoordChunk15

theorem case5Block153CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 64 4 case5Block153CoordinatesPrefix64 case5Block153CoordChunk16

theorem case5Block153Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 153) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 153) 0 68 2 case5Block153CoordinatesPrefix68 case5Block153CoordChunk17

theorem case5Block153CacheLength :
    (case5LookupBlock case5BlockCache 153).length = 70 := by decide

theorem case5BlockChunk153 : case5RangeCheck case5BlockOk 153 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 153 case5Block153CacheLength case5Block153Coordinates)

end Conjectures.Erdos.P931.FourThree
