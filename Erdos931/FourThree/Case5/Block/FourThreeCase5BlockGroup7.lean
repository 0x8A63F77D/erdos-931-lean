module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block84FastCheck : case5BlockOk 84 = true :=
  case5FastBlock_sound 84 (by decide +kernel)

theorem case5Block84CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 4 = true :=
  case5Coordinates_of_block 84 0 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 84) 4 4 = true :=
  case5Coordinates_of_block 84 4 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 84) 8 4 = true :=
  case5Coordinates_of_block 84 8 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 84) 12 4 = true :=
  case5Coordinates_of_block 84 12 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 84) 16 4 = true :=
  case5Coordinates_of_block 84 16 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 84) 20 4 = true :=
  case5Coordinates_of_block 84 20 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 84) 24 4 = true :=
  case5Coordinates_of_block 84 24 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 84) 28 4 = true :=
  case5Coordinates_of_block 84 28 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 84) 32 4 = true :=
  case5Coordinates_of_block 84 32 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 84) 36 4 = true :=
  case5Coordinates_of_block 84 36 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 84) 40 4 = true :=
  case5Coordinates_of_block 84 40 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 84) 44 4 = true :=
  case5Coordinates_of_block 84 44 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 84) 48 4 = true :=
  case5Coordinates_of_block 84 48 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 84) 52 4 = true :=
  case5Coordinates_of_block 84 52 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 84) 56 4 = true :=
  case5Coordinates_of_block 84 56 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 84) 60 4 = true :=
  case5Coordinates_of_block 84 60 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 84) 64 4 = true :=
  case5Coordinates_of_block 84 64 4 case5Block84FastCheck (by decide)

theorem case5Block84CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 84) 68 2 = true :=
  case5Coordinates_of_block 84 68 2 case5Block84FastCheck (by decide)

theorem case5Block84CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 4 4 case5Block84CoordChunk0 case5Block84CoordChunk1

theorem case5Block84CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 8 4 case5Block84CoordinatesPrefix8 case5Block84CoordChunk2

theorem case5Block84CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 12 4 case5Block84CoordinatesPrefix12 case5Block84CoordChunk3

theorem case5Block84CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 16 4 case5Block84CoordinatesPrefix16 case5Block84CoordChunk4

theorem case5Block84CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 20 4 case5Block84CoordinatesPrefix20 case5Block84CoordChunk5

theorem case5Block84CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 24 4 case5Block84CoordinatesPrefix24 case5Block84CoordChunk6

theorem case5Block84CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 28 4 case5Block84CoordinatesPrefix28 case5Block84CoordChunk7

theorem case5Block84CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 32 4 case5Block84CoordinatesPrefix32 case5Block84CoordChunk8

theorem case5Block84CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 36 4 case5Block84CoordinatesPrefix36 case5Block84CoordChunk9

theorem case5Block84CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 40 4 case5Block84CoordinatesPrefix40 case5Block84CoordChunk10

theorem case5Block84CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 44 4 case5Block84CoordinatesPrefix44 case5Block84CoordChunk11

theorem case5Block84CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 48 4 case5Block84CoordinatesPrefix48 case5Block84CoordChunk12

theorem case5Block84CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 52 4 case5Block84CoordinatesPrefix52 case5Block84CoordChunk13

theorem case5Block84CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 56 4 case5Block84CoordinatesPrefix56 case5Block84CoordChunk14

theorem case5Block84CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 60 4 case5Block84CoordinatesPrefix60 case5Block84CoordChunk15

theorem case5Block84CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 64 4 case5Block84CoordinatesPrefix64 case5Block84CoordChunk16

theorem case5Block84Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 84) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 84) 0 68 2 case5Block84CoordinatesPrefix68 case5Block84CoordChunk17

theorem case5Block84CacheLength :
    (case5LookupBlock case5BlockCache 84).length = 70 := by decide

theorem case5BlockChunk84 : case5RangeCheck case5BlockOk 84 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 84 case5Block84CacheLength case5Block84Coordinates)

private theorem case5Block85FastCheck : case5BlockOk 85 = true :=
  case5FastBlock_sound 85 (by decide +kernel)

theorem case5Block85CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 4 = true :=
  case5Coordinates_of_block 85 0 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 85) 4 4 = true :=
  case5Coordinates_of_block 85 4 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 85) 8 4 = true :=
  case5Coordinates_of_block 85 8 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 85) 12 4 = true :=
  case5Coordinates_of_block 85 12 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 85) 16 4 = true :=
  case5Coordinates_of_block 85 16 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 85) 20 4 = true :=
  case5Coordinates_of_block 85 20 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 85) 24 4 = true :=
  case5Coordinates_of_block 85 24 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 85) 28 4 = true :=
  case5Coordinates_of_block 85 28 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 85) 32 4 = true :=
  case5Coordinates_of_block 85 32 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 85) 36 4 = true :=
  case5Coordinates_of_block 85 36 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 85) 40 4 = true :=
  case5Coordinates_of_block 85 40 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 85) 44 4 = true :=
  case5Coordinates_of_block 85 44 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 85) 48 4 = true :=
  case5Coordinates_of_block 85 48 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 85) 52 4 = true :=
  case5Coordinates_of_block 85 52 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 85) 56 4 = true :=
  case5Coordinates_of_block 85 56 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 85) 60 4 = true :=
  case5Coordinates_of_block 85 60 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 85) 64 4 = true :=
  case5Coordinates_of_block 85 64 4 case5Block85FastCheck (by decide)

theorem case5Block85CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 85) 68 2 = true :=
  case5Coordinates_of_block 85 68 2 case5Block85FastCheck (by decide)

theorem case5Block85CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 4 4 case5Block85CoordChunk0 case5Block85CoordChunk1

theorem case5Block85CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 8 4 case5Block85CoordinatesPrefix8 case5Block85CoordChunk2

theorem case5Block85CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 12 4 case5Block85CoordinatesPrefix12 case5Block85CoordChunk3

theorem case5Block85CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 16 4 case5Block85CoordinatesPrefix16 case5Block85CoordChunk4

theorem case5Block85CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 20 4 case5Block85CoordinatesPrefix20 case5Block85CoordChunk5

theorem case5Block85CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 24 4 case5Block85CoordinatesPrefix24 case5Block85CoordChunk6

theorem case5Block85CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 28 4 case5Block85CoordinatesPrefix28 case5Block85CoordChunk7

theorem case5Block85CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 32 4 case5Block85CoordinatesPrefix32 case5Block85CoordChunk8

theorem case5Block85CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 36 4 case5Block85CoordinatesPrefix36 case5Block85CoordChunk9

theorem case5Block85CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 40 4 case5Block85CoordinatesPrefix40 case5Block85CoordChunk10

theorem case5Block85CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 44 4 case5Block85CoordinatesPrefix44 case5Block85CoordChunk11

theorem case5Block85CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 48 4 case5Block85CoordinatesPrefix48 case5Block85CoordChunk12

theorem case5Block85CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 52 4 case5Block85CoordinatesPrefix52 case5Block85CoordChunk13

theorem case5Block85CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 56 4 case5Block85CoordinatesPrefix56 case5Block85CoordChunk14

theorem case5Block85CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 60 4 case5Block85CoordinatesPrefix60 case5Block85CoordChunk15

theorem case5Block85CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 64 4 case5Block85CoordinatesPrefix64 case5Block85CoordChunk16

theorem case5Block85Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 85) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 85) 0 68 2 case5Block85CoordinatesPrefix68 case5Block85CoordChunk17

theorem case5Block85CacheLength :
    (case5LookupBlock case5BlockCache 85).length = 70 := by decide

theorem case5BlockChunk85 : case5RangeCheck case5BlockOk 85 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 85 case5Block85CacheLength case5Block85Coordinates)

private theorem case5Block86FastCheck : case5BlockOk 86 = true :=
  case5FastBlock_sound 86 (by decide +kernel)

theorem case5Block86CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 4 = true :=
  case5Coordinates_of_block 86 0 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 86) 4 4 = true :=
  case5Coordinates_of_block 86 4 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 86) 8 4 = true :=
  case5Coordinates_of_block 86 8 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 86) 12 4 = true :=
  case5Coordinates_of_block 86 12 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 86) 16 4 = true :=
  case5Coordinates_of_block 86 16 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 86) 20 4 = true :=
  case5Coordinates_of_block 86 20 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 86) 24 4 = true :=
  case5Coordinates_of_block 86 24 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 86) 28 4 = true :=
  case5Coordinates_of_block 86 28 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 86) 32 4 = true :=
  case5Coordinates_of_block 86 32 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 86) 36 4 = true :=
  case5Coordinates_of_block 86 36 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 86) 40 4 = true :=
  case5Coordinates_of_block 86 40 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 86) 44 4 = true :=
  case5Coordinates_of_block 86 44 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 86) 48 4 = true :=
  case5Coordinates_of_block 86 48 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 86) 52 4 = true :=
  case5Coordinates_of_block 86 52 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 86) 56 4 = true :=
  case5Coordinates_of_block 86 56 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 86) 60 4 = true :=
  case5Coordinates_of_block 86 60 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 86) 64 4 = true :=
  case5Coordinates_of_block 86 64 4 case5Block86FastCheck (by decide)

theorem case5Block86CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 86) 68 2 = true :=
  case5Coordinates_of_block 86 68 2 case5Block86FastCheck (by decide)

theorem case5Block86CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 4 4 case5Block86CoordChunk0 case5Block86CoordChunk1

theorem case5Block86CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 8 4 case5Block86CoordinatesPrefix8 case5Block86CoordChunk2

theorem case5Block86CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 12 4 case5Block86CoordinatesPrefix12 case5Block86CoordChunk3

theorem case5Block86CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 16 4 case5Block86CoordinatesPrefix16 case5Block86CoordChunk4

theorem case5Block86CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 20 4 case5Block86CoordinatesPrefix20 case5Block86CoordChunk5

theorem case5Block86CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 24 4 case5Block86CoordinatesPrefix24 case5Block86CoordChunk6

theorem case5Block86CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 28 4 case5Block86CoordinatesPrefix28 case5Block86CoordChunk7

theorem case5Block86CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 32 4 case5Block86CoordinatesPrefix32 case5Block86CoordChunk8

theorem case5Block86CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 36 4 case5Block86CoordinatesPrefix36 case5Block86CoordChunk9

theorem case5Block86CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 40 4 case5Block86CoordinatesPrefix40 case5Block86CoordChunk10

theorem case5Block86CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 44 4 case5Block86CoordinatesPrefix44 case5Block86CoordChunk11

theorem case5Block86CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 48 4 case5Block86CoordinatesPrefix48 case5Block86CoordChunk12

theorem case5Block86CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 52 4 case5Block86CoordinatesPrefix52 case5Block86CoordChunk13

theorem case5Block86CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 56 4 case5Block86CoordinatesPrefix56 case5Block86CoordChunk14

theorem case5Block86CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 60 4 case5Block86CoordinatesPrefix60 case5Block86CoordChunk15

theorem case5Block86CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 64 4 case5Block86CoordinatesPrefix64 case5Block86CoordChunk16

theorem case5Block86Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 86) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 86) 0 68 2 case5Block86CoordinatesPrefix68 case5Block86CoordChunk17

theorem case5Block86CacheLength :
    (case5LookupBlock case5BlockCache 86).length = 70 := by decide

theorem case5BlockChunk86 : case5RangeCheck case5BlockOk 86 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 86 case5Block86CacheLength case5Block86Coordinates)

private theorem case5Block87FastCheck : case5BlockOk 87 = true :=
  case5FastBlock_sound 87 (by decide +kernel)

theorem case5Block87CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 4 = true :=
  case5Coordinates_of_block 87 0 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 87) 4 4 = true :=
  case5Coordinates_of_block 87 4 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 87) 8 4 = true :=
  case5Coordinates_of_block 87 8 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 87) 12 4 = true :=
  case5Coordinates_of_block 87 12 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 87) 16 4 = true :=
  case5Coordinates_of_block 87 16 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 87) 20 4 = true :=
  case5Coordinates_of_block 87 20 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 87) 24 4 = true :=
  case5Coordinates_of_block 87 24 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 87) 28 4 = true :=
  case5Coordinates_of_block 87 28 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 87) 32 4 = true :=
  case5Coordinates_of_block 87 32 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 87) 36 4 = true :=
  case5Coordinates_of_block 87 36 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 87) 40 4 = true :=
  case5Coordinates_of_block 87 40 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 87) 44 4 = true :=
  case5Coordinates_of_block 87 44 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 87) 48 4 = true :=
  case5Coordinates_of_block 87 48 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 87) 52 4 = true :=
  case5Coordinates_of_block 87 52 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 87) 56 4 = true :=
  case5Coordinates_of_block 87 56 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 87) 60 4 = true :=
  case5Coordinates_of_block 87 60 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 87) 64 4 = true :=
  case5Coordinates_of_block 87 64 4 case5Block87FastCheck (by decide)

theorem case5Block87CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 87) 68 2 = true :=
  case5Coordinates_of_block 87 68 2 case5Block87FastCheck (by decide)

theorem case5Block87CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 4 4 case5Block87CoordChunk0 case5Block87CoordChunk1

theorem case5Block87CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 8 4 case5Block87CoordinatesPrefix8 case5Block87CoordChunk2

theorem case5Block87CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 12 4 case5Block87CoordinatesPrefix12 case5Block87CoordChunk3

theorem case5Block87CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 16 4 case5Block87CoordinatesPrefix16 case5Block87CoordChunk4

theorem case5Block87CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 20 4 case5Block87CoordinatesPrefix20 case5Block87CoordChunk5

theorem case5Block87CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 24 4 case5Block87CoordinatesPrefix24 case5Block87CoordChunk6

theorem case5Block87CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 28 4 case5Block87CoordinatesPrefix28 case5Block87CoordChunk7

theorem case5Block87CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 32 4 case5Block87CoordinatesPrefix32 case5Block87CoordChunk8

theorem case5Block87CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 36 4 case5Block87CoordinatesPrefix36 case5Block87CoordChunk9

theorem case5Block87CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 40 4 case5Block87CoordinatesPrefix40 case5Block87CoordChunk10

theorem case5Block87CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 44 4 case5Block87CoordinatesPrefix44 case5Block87CoordChunk11

theorem case5Block87CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 48 4 case5Block87CoordinatesPrefix48 case5Block87CoordChunk12

theorem case5Block87CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 52 4 case5Block87CoordinatesPrefix52 case5Block87CoordChunk13

theorem case5Block87CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 56 4 case5Block87CoordinatesPrefix56 case5Block87CoordChunk14

theorem case5Block87CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 60 4 case5Block87CoordinatesPrefix60 case5Block87CoordChunk15

theorem case5Block87CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 64 4 case5Block87CoordinatesPrefix64 case5Block87CoordChunk16

theorem case5Block87Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 87) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 87) 0 68 2 case5Block87CoordinatesPrefix68 case5Block87CoordChunk17

theorem case5Block87CacheLength :
    (case5LookupBlock case5BlockCache 87).length = 70 := by decide

theorem case5BlockChunk87 : case5RangeCheck case5BlockOk 87 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 87 case5Block87CacheLength case5Block87Coordinates)

private theorem case5Block88FastCheck : case5BlockOk 88 = true :=
  case5FastBlock_sound 88 (by decide +kernel)

theorem case5Block88CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 4 = true :=
  case5Coordinates_of_block 88 0 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 88) 4 4 = true :=
  case5Coordinates_of_block 88 4 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 88) 8 4 = true :=
  case5Coordinates_of_block 88 8 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 88) 12 4 = true :=
  case5Coordinates_of_block 88 12 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 88) 16 4 = true :=
  case5Coordinates_of_block 88 16 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 88) 20 4 = true :=
  case5Coordinates_of_block 88 20 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 88) 24 4 = true :=
  case5Coordinates_of_block 88 24 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 88) 28 4 = true :=
  case5Coordinates_of_block 88 28 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 88) 32 4 = true :=
  case5Coordinates_of_block 88 32 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 88) 36 4 = true :=
  case5Coordinates_of_block 88 36 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 88) 40 4 = true :=
  case5Coordinates_of_block 88 40 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 88) 44 4 = true :=
  case5Coordinates_of_block 88 44 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 88) 48 4 = true :=
  case5Coordinates_of_block 88 48 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 88) 52 4 = true :=
  case5Coordinates_of_block 88 52 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 88) 56 4 = true :=
  case5Coordinates_of_block 88 56 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 88) 60 4 = true :=
  case5Coordinates_of_block 88 60 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 88) 64 4 = true :=
  case5Coordinates_of_block 88 64 4 case5Block88FastCheck (by decide)

theorem case5Block88CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 88) 68 2 = true :=
  case5Coordinates_of_block 88 68 2 case5Block88FastCheck (by decide)

theorem case5Block88CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 4 4 case5Block88CoordChunk0 case5Block88CoordChunk1

theorem case5Block88CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 8 4 case5Block88CoordinatesPrefix8 case5Block88CoordChunk2

theorem case5Block88CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 12 4 case5Block88CoordinatesPrefix12 case5Block88CoordChunk3

theorem case5Block88CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 16 4 case5Block88CoordinatesPrefix16 case5Block88CoordChunk4

theorem case5Block88CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 20 4 case5Block88CoordinatesPrefix20 case5Block88CoordChunk5

theorem case5Block88CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 24 4 case5Block88CoordinatesPrefix24 case5Block88CoordChunk6

theorem case5Block88CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 28 4 case5Block88CoordinatesPrefix28 case5Block88CoordChunk7

theorem case5Block88CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 32 4 case5Block88CoordinatesPrefix32 case5Block88CoordChunk8

theorem case5Block88CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 36 4 case5Block88CoordinatesPrefix36 case5Block88CoordChunk9

theorem case5Block88CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 40 4 case5Block88CoordinatesPrefix40 case5Block88CoordChunk10

theorem case5Block88CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 44 4 case5Block88CoordinatesPrefix44 case5Block88CoordChunk11

theorem case5Block88CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 48 4 case5Block88CoordinatesPrefix48 case5Block88CoordChunk12

theorem case5Block88CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 52 4 case5Block88CoordinatesPrefix52 case5Block88CoordChunk13

theorem case5Block88CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 56 4 case5Block88CoordinatesPrefix56 case5Block88CoordChunk14

theorem case5Block88CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 60 4 case5Block88CoordinatesPrefix60 case5Block88CoordChunk15

theorem case5Block88CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 64 4 case5Block88CoordinatesPrefix64 case5Block88CoordChunk16

theorem case5Block88Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 88) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 88) 0 68 2 case5Block88CoordinatesPrefix68 case5Block88CoordChunk17

theorem case5Block88CacheLength :
    (case5LookupBlock case5BlockCache 88).length = 70 := by decide

theorem case5BlockChunk88 : case5RangeCheck case5BlockOk 88 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 88 case5Block88CacheLength case5Block88Coordinates)

private theorem case5Block89FastCheck : case5BlockOk 89 = true :=
  case5FastBlock_sound 89 (by decide +kernel)

theorem case5Block89CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 4 = true :=
  case5Coordinates_of_block 89 0 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 89) 4 4 = true :=
  case5Coordinates_of_block 89 4 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 89) 8 4 = true :=
  case5Coordinates_of_block 89 8 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 89) 12 4 = true :=
  case5Coordinates_of_block 89 12 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 89) 16 4 = true :=
  case5Coordinates_of_block 89 16 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 89) 20 4 = true :=
  case5Coordinates_of_block 89 20 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 89) 24 4 = true :=
  case5Coordinates_of_block 89 24 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 89) 28 4 = true :=
  case5Coordinates_of_block 89 28 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 89) 32 4 = true :=
  case5Coordinates_of_block 89 32 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 89) 36 4 = true :=
  case5Coordinates_of_block 89 36 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 89) 40 4 = true :=
  case5Coordinates_of_block 89 40 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 89) 44 4 = true :=
  case5Coordinates_of_block 89 44 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 89) 48 4 = true :=
  case5Coordinates_of_block 89 48 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 89) 52 4 = true :=
  case5Coordinates_of_block 89 52 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 89) 56 4 = true :=
  case5Coordinates_of_block 89 56 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 89) 60 4 = true :=
  case5Coordinates_of_block 89 60 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 89) 64 4 = true :=
  case5Coordinates_of_block 89 64 4 case5Block89FastCheck (by decide)

theorem case5Block89CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 89) 68 2 = true :=
  case5Coordinates_of_block 89 68 2 case5Block89FastCheck (by decide)

theorem case5Block89CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 4 4 case5Block89CoordChunk0 case5Block89CoordChunk1

theorem case5Block89CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 8 4 case5Block89CoordinatesPrefix8 case5Block89CoordChunk2

theorem case5Block89CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 12 4 case5Block89CoordinatesPrefix12 case5Block89CoordChunk3

theorem case5Block89CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 16 4 case5Block89CoordinatesPrefix16 case5Block89CoordChunk4

theorem case5Block89CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 20 4 case5Block89CoordinatesPrefix20 case5Block89CoordChunk5

theorem case5Block89CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 24 4 case5Block89CoordinatesPrefix24 case5Block89CoordChunk6

theorem case5Block89CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 28 4 case5Block89CoordinatesPrefix28 case5Block89CoordChunk7

theorem case5Block89CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 32 4 case5Block89CoordinatesPrefix32 case5Block89CoordChunk8

theorem case5Block89CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 36 4 case5Block89CoordinatesPrefix36 case5Block89CoordChunk9

theorem case5Block89CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 40 4 case5Block89CoordinatesPrefix40 case5Block89CoordChunk10

theorem case5Block89CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 44 4 case5Block89CoordinatesPrefix44 case5Block89CoordChunk11

theorem case5Block89CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 48 4 case5Block89CoordinatesPrefix48 case5Block89CoordChunk12

theorem case5Block89CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 52 4 case5Block89CoordinatesPrefix52 case5Block89CoordChunk13

theorem case5Block89CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 56 4 case5Block89CoordinatesPrefix56 case5Block89CoordChunk14

theorem case5Block89CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 60 4 case5Block89CoordinatesPrefix60 case5Block89CoordChunk15

theorem case5Block89CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 64 4 case5Block89CoordinatesPrefix64 case5Block89CoordChunk16

theorem case5Block89Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 89) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 89) 0 68 2 case5Block89CoordinatesPrefix68 case5Block89CoordChunk17

theorem case5Block89CacheLength :
    (case5LookupBlock case5BlockCache 89).length = 70 := by decide

theorem case5BlockChunk89 : case5RangeCheck case5BlockOk 89 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 89 case5Block89CacheLength case5Block89Coordinates)

private theorem case5Block90FastCheck : case5BlockOk 90 = true :=
  case5FastBlock_sound 90 (by decide +kernel)

theorem case5Block90CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 4 = true :=
  case5Coordinates_of_block 90 0 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 90) 4 4 = true :=
  case5Coordinates_of_block 90 4 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 90) 8 4 = true :=
  case5Coordinates_of_block 90 8 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 90) 12 4 = true :=
  case5Coordinates_of_block 90 12 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 90) 16 4 = true :=
  case5Coordinates_of_block 90 16 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 90) 20 4 = true :=
  case5Coordinates_of_block 90 20 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 90) 24 4 = true :=
  case5Coordinates_of_block 90 24 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 90) 28 4 = true :=
  case5Coordinates_of_block 90 28 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 90) 32 4 = true :=
  case5Coordinates_of_block 90 32 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 90) 36 4 = true :=
  case5Coordinates_of_block 90 36 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 90) 40 4 = true :=
  case5Coordinates_of_block 90 40 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 90) 44 4 = true :=
  case5Coordinates_of_block 90 44 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 90) 48 4 = true :=
  case5Coordinates_of_block 90 48 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 90) 52 4 = true :=
  case5Coordinates_of_block 90 52 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 90) 56 4 = true :=
  case5Coordinates_of_block 90 56 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 90) 60 4 = true :=
  case5Coordinates_of_block 90 60 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 90) 64 4 = true :=
  case5Coordinates_of_block 90 64 4 case5Block90FastCheck (by decide)

theorem case5Block90CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 90) 68 2 = true :=
  case5Coordinates_of_block 90 68 2 case5Block90FastCheck (by decide)

theorem case5Block90CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 4 4 case5Block90CoordChunk0 case5Block90CoordChunk1

theorem case5Block90CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 8 4 case5Block90CoordinatesPrefix8 case5Block90CoordChunk2

theorem case5Block90CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 12 4 case5Block90CoordinatesPrefix12 case5Block90CoordChunk3

theorem case5Block90CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 16 4 case5Block90CoordinatesPrefix16 case5Block90CoordChunk4

theorem case5Block90CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 20 4 case5Block90CoordinatesPrefix20 case5Block90CoordChunk5

theorem case5Block90CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 24 4 case5Block90CoordinatesPrefix24 case5Block90CoordChunk6

theorem case5Block90CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 28 4 case5Block90CoordinatesPrefix28 case5Block90CoordChunk7

theorem case5Block90CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 32 4 case5Block90CoordinatesPrefix32 case5Block90CoordChunk8

theorem case5Block90CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 36 4 case5Block90CoordinatesPrefix36 case5Block90CoordChunk9

theorem case5Block90CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 40 4 case5Block90CoordinatesPrefix40 case5Block90CoordChunk10

theorem case5Block90CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 44 4 case5Block90CoordinatesPrefix44 case5Block90CoordChunk11

theorem case5Block90CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 48 4 case5Block90CoordinatesPrefix48 case5Block90CoordChunk12

theorem case5Block90CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 52 4 case5Block90CoordinatesPrefix52 case5Block90CoordChunk13

theorem case5Block90CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 56 4 case5Block90CoordinatesPrefix56 case5Block90CoordChunk14

theorem case5Block90CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 60 4 case5Block90CoordinatesPrefix60 case5Block90CoordChunk15

theorem case5Block90CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 64 4 case5Block90CoordinatesPrefix64 case5Block90CoordChunk16

theorem case5Block90Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 90) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 90) 0 68 2 case5Block90CoordinatesPrefix68 case5Block90CoordChunk17

theorem case5Block90CacheLength :
    (case5LookupBlock case5BlockCache 90).length = 70 := by decide

theorem case5BlockChunk90 : case5RangeCheck case5BlockOk 90 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 90 case5Block90CacheLength case5Block90Coordinates)

private theorem case5Block91FastCheck : case5BlockOk 91 = true :=
  case5FastBlock_sound 91 (by decide +kernel)

theorem case5Block91CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 4 = true :=
  case5Coordinates_of_block 91 0 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 91) 4 4 = true :=
  case5Coordinates_of_block 91 4 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 91) 8 4 = true :=
  case5Coordinates_of_block 91 8 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 91) 12 4 = true :=
  case5Coordinates_of_block 91 12 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 91) 16 4 = true :=
  case5Coordinates_of_block 91 16 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 91) 20 4 = true :=
  case5Coordinates_of_block 91 20 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 91) 24 4 = true :=
  case5Coordinates_of_block 91 24 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 91) 28 4 = true :=
  case5Coordinates_of_block 91 28 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 91) 32 4 = true :=
  case5Coordinates_of_block 91 32 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 91) 36 4 = true :=
  case5Coordinates_of_block 91 36 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 91) 40 4 = true :=
  case5Coordinates_of_block 91 40 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 91) 44 4 = true :=
  case5Coordinates_of_block 91 44 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 91) 48 4 = true :=
  case5Coordinates_of_block 91 48 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 91) 52 4 = true :=
  case5Coordinates_of_block 91 52 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 91) 56 4 = true :=
  case5Coordinates_of_block 91 56 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 91) 60 4 = true :=
  case5Coordinates_of_block 91 60 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 91) 64 4 = true :=
  case5Coordinates_of_block 91 64 4 case5Block91FastCheck (by decide)

theorem case5Block91CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 91) 68 2 = true :=
  case5Coordinates_of_block 91 68 2 case5Block91FastCheck (by decide)

theorem case5Block91CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 4 4 case5Block91CoordChunk0 case5Block91CoordChunk1

theorem case5Block91CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 8 4 case5Block91CoordinatesPrefix8 case5Block91CoordChunk2

theorem case5Block91CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 12 4 case5Block91CoordinatesPrefix12 case5Block91CoordChunk3

theorem case5Block91CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 16 4 case5Block91CoordinatesPrefix16 case5Block91CoordChunk4

theorem case5Block91CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 20 4 case5Block91CoordinatesPrefix20 case5Block91CoordChunk5

theorem case5Block91CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 24 4 case5Block91CoordinatesPrefix24 case5Block91CoordChunk6

theorem case5Block91CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 28 4 case5Block91CoordinatesPrefix28 case5Block91CoordChunk7

theorem case5Block91CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 32 4 case5Block91CoordinatesPrefix32 case5Block91CoordChunk8

theorem case5Block91CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 36 4 case5Block91CoordinatesPrefix36 case5Block91CoordChunk9

theorem case5Block91CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 40 4 case5Block91CoordinatesPrefix40 case5Block91CoordChunk10

theorem case5Block91CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 44 4 case5Block91CoordinatesPrefix44 case5Block91CoordChunk11

theorem case5Block91CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 48 4 case5Block91CoordinatesPrefix48 case5Block91CoordChunk12

theorem case5Block91CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 52 4 case5Block91CoordinatesPrefix52 case5Block91CoordChunk13

theorem case5Block91CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 56 4 case5Block91CoordinatesPrefix56 case5Block91CoordChunk14

theorem case5Block91CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 60 4 case5Block91CoordinatesPrefix60 case5Block91CoordChunk15

theorem case5Block91CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 64 4 case5Block91CoordinatesPrefix64 case5Block91CoordChunk16

theorem case5Block91Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 91) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 91) 0 68 2 case5Block91CoordinatesPrefix68 case5Block91CoordChunk17

theorem case5Block91CacheLength :
    (case5LookupBlock case5BlockCache 91).length = 70 := by decide

theorem case5BlockChunk91 : case5RangeCheck case5BlockOk 91 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 91 case5Block91CacheLength case5Block91Coordinates)

private theorem case5Block92FastCheck : case5BlockOk 92 = true :=
  case5FastBlock_sound 92 (by decide +kernel)

theorem case5Block92CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 4 = true :=
  case5Coordinates_of_block 92 0 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 92) 4 4 = true :=
  case5Coordinates_of_block 92 4 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 92) 8 4 = true :=
  case5Coordinates_of_block 92 8 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 92) 12 4 = true :=
  case5Coordinates_of_block 92 12 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 92) 16 4 = true :=
  case5Coordinates_of_block 92 16 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 92) 20 4 = true :=
  case5Coordinates_of_block 92 20 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 92) 24 4 = true :=
  case5Coordinates_of_block 92 24 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 92) 28 4 = true :=
  case5Coordinates_of_block 92 28 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 92) 32 4 = true :=
  case5Coordinates_of_block 92 32 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 92) 36 4 = true :=
  case5Coordinates_of_block 92 36 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 92) 40 4 = true :=
  case5Coordinates_of_block 92 40 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 92) 44 4 = true :=
  case5Coordinates_of_block 92 44 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 92) 48 4 = true :=
  case5Coordinates_of_block 92 48 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 92) 52 4 = true :=
  case5Coordinates_of_block 92 52 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 92) 56 4 = true :=
  case5Coordinates_of_block 92 56 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 92) 60 4 = true :=
  case5Coordinates_of_block 92 60 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 92) 64 4 = true :=
  case5Coordinates_of_block 92 64 4 case5Block92FastCheck (by decide)

theorem case5Block92CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 92) 68 2 = true :=
  case5Coordinates_of_block 92 68 2 case5Block92FastCheck (by decide)

theorem case5Block92CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 4 4 case5Block92CoordChunk0 case5Block92CoordChunk1

theorem case5Block92CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 8 4 case5Block92CoordinatesPrefix8 case5Block92CoordChunk2

theorem case5Block92CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 12 4 case5Block92CoordinatesPrefix12 case5Block92CoordChunk3

theorem case5Block92CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 16 4 case5Block92CoordinatesPrefix16 case5Block92CoordChunk4

theorem case5Block92CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 20 4 case5Block92CoordinatesPrefix20 case5Block92CoordChunk5

theorem case5Block92CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 24 4 case5Block92CoordinatesPrefix24 case5Block92CoordChunk6

theorem case5Block92CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 28 4 case5Block92CoordinatesPrefix28 case5Block92CoordChunk7

theorem case5Block92CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 32 4 case5Block92CoordinatesPrefix32 case5Block92CoordChunk8

theorem case5Block92CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 36 4 case5Block92CoordinatesPrefix36 case5Block92CoordChunk9

theorem case5Block92CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 40 4 case5Block92CoordinatesPrefix40 case5Block92CoordChunk10

theorem case5Block92CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 44 4 case5Block92CoordinatesPrefix44 case5Block92CoordChunk11

theorem case5Block92CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 48 4 case5Block92CoordinatesPrefix48 case5Block92CoordChunk12

theorem case5Block92CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 52 4 case5Block92CoordinatesPrefix52 case5Block92CoordChunk13

theorem case5Block92CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 56 4 case5Block92CoordinatesPrefix56 case5Block92CoordChunk14

theorem case5Block92CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 60 4 case5Block92CoordinatesPrefix60 case5Block92CoordChunk15

theorem case5Block92CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 64 4 case5Block92CoordinatesPrefix64 case5Block92CoordChunk16

theorem case5Block92Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 92) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 92) 0 68 2 case5Block92CoordinatesPrefix68 case5Block92CoordChunk17

theorem case5Block92CacheLength :
    (case5LookupBlock case5BlockCache 92).length = 70 := by decide

theorem case5BlockChunk92 : case5RangeCheck case5BlockOk 92 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 92 case5Block92CacheLength case5Block92Coordinates)

private theorem case5Block93FastCheck : case5BlockOk 93 = true :=
  case5FastBlock_sound 93 (by decide +kernel)

theorem case5Block93CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 4 = true :=
  case5Coordinates_of_block 93 0 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 93) 4 4 = true :=
  case5Coordinates_of_block 93 4 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 93) 8 4 = true :=
  case5Coordinates_of_block 93 8 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 93) 12 4 = true :=
  case5Coordinates_of_block 93 12 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 93) 16 4 = true :=
  case5Coordinates_of_block 93 16 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 93) 20 4 = true :=
  case5Coordinates_of_block 93 20 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 93) 24 4 = true :=
  case5Coordinates_of_block 93 24 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 93) 28 4 = true :=
  case5Coordinates_of_block 93 28 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 93) 32 4 = true :=
  case5Coordinates_of_block 93 32 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 93) 36 4 = true :=
  case5Coordinates_of_block 93 36 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 93) 40 4 = true :=
  case5Coordinates_of_block 93 40 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 93) 44 4 = true :=
  case5Coordinates_of_block 93 44 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 93) 48 4 = true :=
  case5Coordinates_of_block 93 48 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 93) 52 4 = true :=
  case5Coordinates_of_block 93 52 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 93) 56 4 = true :=
  case5Coordinates_of_block 93 56 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 93) 60 4 = true :=
  case5Coordinates_of_block 93 60 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 93) 64 4 = true :=
  case5Coordinates_of_block 93 64 4 case5Block93FastCheck (by decide)

theorem case5Block93CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 93) 68 2 = true :=
  case5Coordinates_of_block 93 68 2 case5Block93FastCheck (by decide)

theorem case5Block93CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 4 4 case5Block93CoordChunk0 case5Block93CoordChunk1

theorem case5Block93CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 8 4 case5Block93CoordinatesPrefix8 case5Block93CoordChunk2

theorem case5Block93CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 12 4 case5Block93CoordinatesPrefix12 case5Block93CoordChunk3

theorem case5Block93CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 16 4 case5Block93CoordinatesPrefix16 case5Block93CoordChunk4

theorem case5Block93CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 20 4 case5Block93CoordinatesPrefix20 case5Block93CoordChunk5

theorem case5Block93CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 24 4 case5Block93CoordinatesPrefix24 case5Block93CoordChunk6

theorem case5Block93CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 28 4 case5Block93CoordinatesPrefix28 case5Block93CoordChunk7

theorem case5Block93CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 32 4 case5Block93CoordinatesPrefix32 case5Block93CoordChunk8

theorem case5Block93CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 36 4 case5Block93CoordinatesPrefix36 case5Block93CoordChunk9

theorem case5Block93CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 40 4 case5Block93CoordinatesPrefix40 case5Block93CoordChunk10

theorem case5Block93CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 44 4 case5Block93CoordinatesPrefix44 case5Block93CoordChunk11

theorem case5Block93CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 48 4 case5Block93CoordinatesPrefix48 case5Block93CoordChunk12

theorem case5Block93CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 52 4 case5Block93CoordinatesPrefix52 case5Block93CoordChunk13

theorem case5Block93CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 56 4 case5Block93CoordinatesPrefix56 case5Block93CoordChunk14

theorem case5Block93CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 60 4 case5Block93CoordinatesPrefix60 case5Block93CoordChunk15

theorem case5Block93CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 64 4 case5Block93CoordinatesPrefix64 case5Block93CoordChunk16

theorem case5Block93Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 93) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 93) 0 68 2 case5Block93CoordinatesPrefix68 case5Block93CoordChunk17

theorem case5Block93CacheLength :
    (case5LookupBlock case5BlockCache 93).length = 70 := by decide

theorem case5BlockChunk93 : case5RangeCheck case5BlockOk 93 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 93 case5Block93CacheLength case5Block93Coordinates)

private theorem case5Block94FastCheck : case5BlockOk 94 = true :=
  case5FastBlock_sound 94 (by decide +kernel)

theorem case5Block94CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 4 = true :=
  case5Coordinates_of_block 94 0 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 94) 4 4 = true :=
  case5Coordinates_of_block 94 4 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 94) 8 4 = true :=
  case5Coordinates_of_block 94 8 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 94) 12 4 = true :=
  case5Coordinates_of_block 94 12 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 94) 16 4 = true :=
  case5Coordinates_of_block 94 16 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 94) 20 4 = true :=
  case5Coordinates_of_block 94 20 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 94) 24 4 = true :=
  case5Coordinates_of_block 94 24 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 94) 28 4 = true :=
  case5Coordinates_of_block 94 28 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 94) 32 4 = true :=
  case5Coordinates_of_block 94 32 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 94) 36 4 = true :=
  case5Coordinates_of_block 94 36 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 94) 40 4 = true :=
  case5Coordinates_of_block 94 40 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 94) 44 4 = true :=
  case5Coordinates_of_block 94 44 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 94) 48 4 = true :=
  case5Coordinates_of_block 94 48 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 94) 52 4 = true :=
  case5Coordinates_of_block 94 52 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 94) 56 4 = true :=
  case5Coordinates_of_block 94 56 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 94) 60 4 = true :=
  case5Coordinates_of_block 94 60 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 94) 64 4 = true :=
  case5Coordinates_of_block 94 64 4 case5Block94FastCheck (by decide)

theorem case5Block94CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 94) 68 2 = true :=
  case5Coordinates_of_block 94 68 2 case5Block94FastCheck (by decide)

theorem case5Block94CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 4 4 case5Block94CoordChunk0 case5Block94CoordChunk1

theorem case5Block94CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 8 4 case5Block94CoordinatesPrefix8 case5Block94CoordChunk2

theorem case5Block94CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 12 4 case5Block94CoordinatesPrefix12 case5Block94CoordChunk3

theorem case5Block94CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 16 4 case5Block94CoordinatesPrefix16 case5Block94CoordChunk4

theorem case5Block94CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 20 4 case5Block94CoordinatesPrefix20 case5Block94CoordChunk5

theorem case5Block94CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 24 4 case5Block94CoordinatesPrefix24 case5Block94CoordChunk6

theorem case5Block94CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 28 4 case5Block94CoordinatesPrefix28 case5Block94CoordChunk7

theorem case5Block94CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 32 4 case5Block94CoordinatesPrefix32 case5Block94CoordChunk8

theorem case5Block94CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 36 4 case5Block94CoordinatesPrefix36 case5Block94CoordChunk9

theorem case5Block94CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 40 4 case5Block94CoordinatesPrefix40 case5Block94CoordChunk10

theorem case5Block94CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 44 4 case5Block94CoordinatesPrefix44 case5Block94CoordChunk11

theorem case5Block94CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 48 4 case5Block94CoordinatesPrefix48 case5Block94CoordChunk12

theorem case5Block94CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 52 4 case5Block94CoordinatesPrefix52 case5Block94CoordChunk13

theorem case5Block94CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 56 4 case5Block94CoordinatesPrefix56 case5Block94CoordChunk14

theorem case5Block94CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 60 4 case5Block94CoordinatesPrefix60 case5Block94CoordChunk15

theorem case5Block94CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 64 4 case5Block94CoordinatesPrefix64 case5Block94CoordChunk16

theorem case5Block94Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 94) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 94) 0 68 2 case5Block94CoordinatesPrefix68 case5Block94CoordChunk17

theorem case5Block94CacheLength :
    (case5LookupBlock case5BlockCache 94).length = 70 := by decide

theorem case5BlockChunk94 : case5RangeCheck case5BlockOk 94 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 94 case5Block94CacheLength case5Block94Coordinates)

private theorem case5Block95FastCheck : case5BlockOk 95 = true :=
  case5FastBlock_sound 95 (by decide +kernel)

theorem case5Block95CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 4 = true :=
  case5Coordinates_of_block 95 0 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 95) 4 4 = true :=
  case5Coordinates_of_block 95 4 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 95) 8 4 = true :=
  case5Coordinates_of_block 95 8 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 95) 12 4 = true :=
  case5Coordinates_of_block 95 12 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 95) 16 4 = true :=
  case5Coordinates_of_block 95 16 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 95) 20 4 = true :=
  case5Coordinates_of_block 95 20 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 95) 24 4 = true :=
  case5Coordinates_of_block 95 24 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 95) 28 4 = true :=
  case5Coordinates_of_block 95 28 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 95) 32 4 = true :=
  case5Coordinates_of_block 95 32 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 95) 36 4 = true :=
  case5Coordinates_of_block 95 36 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 95) 40 4 = true :=
  case5Coordinates_of_block 95 40 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 95) 44 4 = true :=
  case5Coordinates_of_block 95 44 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 95) 48 4 = true :=
  case5Coordinates_of_block 95 48 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 95) 52 4 = true :=
  case5Coordinates_of_block 95 52 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 95) 56 4 = true :=
  case5Coordinates_of_block 95 56 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 95) 60 4 = true :=
  case5Coordinates_of_block 95 60 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 95) 64 4 = true :=
  case5Coordinates_of_block 95 64 4 case5Block95FastCheck (by decide)

theorem case5Block95CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 95) 68 2 = true :=
  case5Coordinates_of_block 95 68 2 case5Block95FastCheck (by decide)

theorem case5Block95CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 4 4 case5Block95CoordChunk0 case5Block95CoordChunk1

theorem case5Block95CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 8 4 case5Block95CoordinatesPrefix8 case5Block95CoordChunk2

theorem case5Block95CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 12 4 case5Block95CoordinatesPrefix12 case5Block95CoordChunk3

theorem case5Block95CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 16 4 case5Block95CoordinatesPrefix16 case5Block95CoordChunk4

theorem case5Block95CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 20 4 case5Block95CoordinatesPrefix20 case5Block95CoordChunk5

theorem case5Block95CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 24 4 case5Block95CoordinatesPrefix24 case5Block95CoordChunk6

theorem case5Block95CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 28 4 case5Block95CoordinatesPrefix28 case5Block95CoordChunk7

theorem case5Block95CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 32 4 case5Block95CoordinatesPrefix32 case5Block95CoordChunk8

theorem case5Block95CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 36 4 case5Block95CoordinatesPrefix36 case5Block95CoordChunk9

theorem case5Block95CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 40 4 case5Block95CoordinatesPrefix40 case5Block95CoordChunk10

theorem case5Block95CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 44 4 case5Block95CoordinatesPrefix44 case5Block95CoordChunk11

theorem case5Block95CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 48 4 case5Block95CoordinatesPrefix48 case5Block95CoordChunk12

theorem case5Block95CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 52 4 case5Block95CoordinatesPrefix52 case5Block95CoordChunk13

theorem case5Block95CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 56 4 case5Block95CoordinatesPrefix56 case5Block95CoordChunk14

theorem case5Block95CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 60 4 case5Block95CoordinatesPrefix60 case5Block95CoordChunk15

theorem case5Block95CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 64 4 case5Block95CoordinatesPrefix64 case5Block95CoordChunk16

theorem case5Block95Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 95) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 95) 0 68 2 case5Block95CoordinatesPrefix68 case5Block95CoordChunk17

theorem case5Block95CacheLength :
    (case5LookupBlock case5BlockCache 95).length = 70 := by decide

theorem case5BlockChunk95 : case5RangeCheck case5BlockOk 95 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 95 case5Block95CacheLength case5Block95Coordinates)

end Conjectures.Erdos.P931.FourThree
