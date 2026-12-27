module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block50FastCheck : case4BlockOk 50 = true :=
  case4FastBlock_sound 50 (by decide +kernel)

theorem case4Block50CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 4 = true :=
  case4Coordinates_of_block 50 0 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 50) 4 4 = true :=
  case4Coordinates_of_block 50 4 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 50) 8 4 = true :=
  case4Coordinates_of_block 50 8 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 50) 12 4 = true :=
  case4Coordinates_of_block 50 12 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 50) 16 4 = true :=
  case4Coordinates_of_block 50 16 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 50) 20 4 = true :=
  case4Coordinates_of_block 50 20 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 50) 24 4 = true :=
  case4Coordinates_of_block 50 24 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 50) 28 4 = true :=
  case4Coordinates_of_block 50 28 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 50) 32 4 = true :=
  case4Coordinates_of_block 50 32 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 50) 36 4 = true :=
  case4Coordinates_of_block 50 36 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 50) 40 4 = true :=
  case4Coordinates_of_block 50 40 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 50) 44 4 = true :=
  case4Coordinates_of_block 50 44 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 50) 48 4 = true :=
  case4Coordinates_of_block 50 48 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 50) 52 4 = true :=
  case4Coordinates_of_block 50 52 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 50) 56 4 = true :=
  case4Coordinates_of_block 50 56 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 50) 60 4 = true :=
  case4Coordinates_of_block 50 60 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 50) 64 4 = true :=
  case4Coordinates_of_block 50 64 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 50) 68 4 = true :=
  case4Coordinates_of_block 50 68 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 50) 72 4 = true :=
  case4Coordinates_of_block 50 72 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 50) 76 4 = true :=
  case4Coordinates_of_block 50 76 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 50) 80 4 = true :=
  case4Coordinates_of_block 50 80 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 50) 84 4 = true :=
  case4Coordinates_of_block 50 84 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 50) 88 4 = true :=
  case4Coordinates_of_block 50 88 4 case4Block50FastCheck (by decide)

theorem case4Block50CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 4 4 case4Block50CoordChunk0 case4Block50CoordChunk1

theorem case4Block50CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 8 4 case4Block50CoordinatesPrefix8 case4Block50CoordChunk2

theorem case4Block50CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 12 4 case4Block50CoordinatesPrefix12 case4Block50CoordChunk3

theorem case4Block50CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 16 4 case4Block50CoordinatesPrefix16 case4Block50CoordChunk4

theorem case4Block50CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 20 4 case4Block50CoordinatesPrefix20 case4Block50CoordChunk5

theorem case4Block50CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 24 4 case4Block50CoordinatesPrefix24 case4Block50CoordChunk6

theorem case4Block50CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 28 4 case4Block50CoordinatesPrefix28 case4Block50CoordChunk7

theorem case4Block50CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 32 4 case4Block50CoordinatesPrefix32 case4Block50CoordChunk8

theorem case4Block50CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 36 4 case4Block50CoordinatesPrefix36 case4Block50CoordChunk9

theorem case4Block50CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 40 4 case4Block50CoordinatesPrefix40 case4Block50CoordChunk10

theorem case4Block50CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 44 4 case4Block50CoordinatesPrefix44 case4Block50CoordChunk11

theorem case4Block50CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 48 4 case4Block50CoordinatesPrefix48 case4Block50CoordChunk12

theorem case4Block50CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 52 4 case4Block50CoordinatesPrefix52 case4Block50CoordChunk13

theorem case4Block50CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 56 4 case4Block50CoordinatesPrefix56 case4Block50CoordChunk14

theorem case4Block50CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 60 4 case4Block50CoordinatesPrefix60 case4Block50CoordChunk15

theorem case4Block50CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 64 4 case4Block50CoordinatesPrefix64 case4Block50CoordChunk16

theorem case4Block50CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 68 4 case4Block50CoordinatesPrefix68 case4Block50CoordChunk17

theorem case4Block50CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 72 4 case4Block50CoordinatesPrefix72 case4Block50CoordChunk18

theorem case4Block50CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 76 4 case4Block50CoordinatesPrefix76 case4Block50CoordChunk19

theorem case4Block50CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 80 4 case4Block50CoordinatesPrefix80 case4Block50CoordChunk20

theorem case4Block50CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 84 4 case4Block50CoordinatesPrefix84 case4Block50CoordChunk21

theorem case4Block50Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 50) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 50) 0 88 4 case4Block50CoordinatesPrefix88 case4Block50CoordChunk22

theorem case4Block50CacheLength :
    (case4LookupBlock case4BlockCache 50).length = 92 := by decide

theorem case4BlockChunk50 : case4RangeCheck case4BlockOk 50 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 50 case4Block50CacheLength case4Block50Coordinates)

private theorem case4Block51FastCheck : case4BlockOk 51 = true :=
  case4FastBlock_sound 51 (by decide +kernel)

theorem case4Block51CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 4 = true :=
  case4Coordinates_of_block 51 0 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 51) 4 4 = true :=
  case4Coordinates_of_block 51 4 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 51) 8 4 = true :=
  case4Coordinates_of_block 51 8 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 51) 12 4 = true :=
  case4Coordinates_of_block 51 12 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 51) 16 4 = true :=
  case4Coordinates_of_block 51 16 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 51) 20 4 = true :=
  case4Coordinates_of_block 51 20 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 51) 24 4 = true :=
  case4Coordinates_of_block 51 24 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 51) 28 4 = true :=
  case4Coordinates_of_block 51 28 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 51) 32 4 = true :=
  case4Coordinates_of_block 51 32 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 51) 36 4 = true :=
  case4Coordinates_of_block 51 36 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 51) 40 4 = true :=
  case4Coordinates_of_block 51 40 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 51) 44 4 = true :=
  case4Coordinates_of_block 51 44 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 51) 48 4 = true :=
  case4Coordinates_of_block 51 48 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 51) 52 4 = true :=
  case4Coordinates_of_block 51 52 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 51) 56 4 = true :=
  case4Coordinates_of_block 51 56 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 51) 60 4 = true :=
  case4Coordinates_of_block 51 60 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 51) 64 4 = true :=
  case4Coordinates_of_block 51 64 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 51) 68 4 = true :=
  case4Coordinates_of_block 51 68 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 51) 72 4 = true :=
  case4Coordinates_of_block 51 72 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 51) 76 4 = true :=
  case4Coordinates_of_block 51 76 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 51) 80 4 = true :=
  case4Coordinates_of_block 51 80 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 51) 84 4 = true :=
  case4Coordinates_of_block 51 84 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 51) 88 4 = true :=
  case4Coordinates_of_block 51 88 4 case4Block51FastCheck (by decide)

theorem case4Block51CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 4 4 case4Block51CoordChunk0 case4Block51CoordChunk1

theorem case4Block51CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 8 4 case4Block51CoordinatesPrefix8 case4Block51CoordChunk2

theorem case4Block51CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 12 4 case4Block51CoordinatesPrefix12 case4Block51CoordChunk3

theorem case4Block51CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 16 4 case4Block51CoordinatesPrefix16 case4Block51CoordChunk4

theorem case4Block51CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 20 4 case4Block51CoordinatesPrefix20 case4Block51CoordChunk5

theorem case4Block51CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 24 4 case4Block51CoordinatesPrefix24 case4Block51CoordChunk6

theorem case4Block51CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 28 4 case4Block51CoordinatesPrefix28 case4Block51CoordChunk7

theorem case4Block51CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 32 4 case4Block51CoordinatesPrefix32 case4Block51CoordChunk8

theorem case4Block51CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 36 4 case4Block51CoordinatesPrefix36 case4Block51CoordChunk9

theorem case4Block51CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 40 4 case4Block51CoordinatesPrefix40 case4Block51CoordChunk10

theorem case4Block51CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 44 4 case4Block51CoordinatesPrefix44 case4Block51CoordChunk11

theorem case4Block51CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 48 4 case4Block51CoordinatesPrefix48 case4Block51CoordChunk12

theorem case4Block51CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 52 4 case4Block51CoordinatesPrefix52 case4Block51CoordChunk13

theorem case4Block51CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 56 4 case4Block51CoordinatesPrefix56 case4Block51CoordChunk14

theorem case4Block51CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 60 4 case4Block51CoordinatesPrefix60 case4Block51CoordChunk15

theorem case4Block51CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 64 4 case4Block51CoordinatesPrefix64 case4Block51CoordChunk16

theorem case4Block51CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 68 4 case4Block51CoordinatesPrefix68 case4Block51CoordChunk17

theorem case4Block51CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 72 4 case4Block51CoordinatesPrefix72 case4Block51CoordChunk18

theorem case4Block51CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 76 4 case4Block51CoordinatesPrefix76 case4Block51CoordChunk19

theorem case4Block51CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 80 4 case4Block51CoordinatesPrefix80 case4Block51CoordChunk20

theorem case4Block51CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 84 4 case4Block51CoordinatesPrefix84 case4Block51CoordChunk21

theorem case4Block51Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 51) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 51) 0 88 4 case4Block51CoordinatesPrefix88 case4Block51CoordChunk22

theorem case4Block51CacheLength :
    (case4LookupBlock case4BlockCache 51).length = 92 := by decide

theorem case4BlockChunk51 : case4RangeCheck case4BlockOk 51 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 51 case4Block51CacheLength case4Block51Coordinates)

private theorem case4Block52FastCheck : case4BlockOk 52 = true :=
  case4FastBlock_sound 52 (by decide +kernel)

theorem case4Block52CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 4 = true :=
  case4Coordinates_of_block 52 0 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 52) 4 4 = true :=
  case4Coordinates_of_block 52 4 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 52) 8 4 = true :=
  case4Coordinates_of_block 52 8 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 52) 12 4 = true :=
  case4Coordinates_of_block 52 12 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 52) 16 4 = true :=
  case4Coordinates_of_block 52 16 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 52) 20 4 = true :=
  case4Coordinates_of_block 52 20 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 52) 24 4 = true :=
  case4Coordinates_of_block 52 24 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 52) 28 4 = true :=
  case4Coordinates_of_block 52 28 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 52) 32 4 = true :=
  case4Coordinates_of_block 52 32 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 52) 36 4 = true :=
  case4Coordinates_of_block 52 36 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 52) 40 4 = true :=
  case4Coordinates_of_block 52 40 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 52) 44 4 = true :=
  case4Coordinates_of_block 52 44 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 52) 48 4 = true :=
  case4Coordinates_of_block 52 48 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 52) 52 4 = true :=
  case4Coordinates_of_block 52 52 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 52) 56 4 = true :=
  case4Coordinates_of_block 52 56 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 52) 60 4 = true :=
  case4Coordinates_of_block 52 60 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 52) 64 4 = true :=
  case4Coordinates_of_block 52 64 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 52) 68 4 = true :=
  case4Coordinates_of_block 52 68 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 52) 72 4 = true :=
  case4Coordinates_of_block 52 72 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 52) 76 4 = true :=
  case4Coordinates_of_block 52 76 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 52) 80 4 = true :=
  case4Coordinates_of_block 52 80 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 52) 84 4 = true :=
  case4Coordinates_of_block 52 84 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 52) 88 4 = true :=
  case4Coordinates_of_block 52 88 4 case4Block52FastCheck (by decide)

theorem case4Block52CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 4 4 case4Block52CoordChunk0 case4Block52CoordChunk1

theorem case4Block52CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 8 4 case4Block52CoordinatesPrefix8 case4Block52CoordChunk2

theorem case4Block52CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 12 4 case4Block52CoordinatesPrefix12 case4Block52CoordChunk3

theorem case4Block52CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 16 4 case4Block52CoordinatesPrefix16 case4Block52CoordChunk4

theorem case4Block52CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 20 4 case4Block52CoordinatesPrefix20 case4Block52CoordChunk5

theorem case4Block52CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 24 4 case4Block52CoordinatesPrefix24 case4Block52CoordChunk6

theorem case4Block52CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 28 4 case4Block52CoordinatesPrefix28 case4Block52CoordChunk7

theorem case4Block52CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 32 4 case4Block52CoordinatesPrefix32 case4Block52CoordChunk8

theorem case4Block52CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 36 4 case4Block52CoordinatesPrefix36 case4Block52CoordChunk9

theorem case4Block52CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 40 4 case4Block52CoordinatesPrefix40 case4Block52CoordChunk10

theorem case4Block52CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 44 4 case4Block52CoordinatesPrefix44 case4Block52CoordChunk11

theorem case4Block52CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 48 4 case4Block52CoordinatesPrefix48 case4Block52CoordChunk12

theorem case4Block52CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 52 4 case4Block52CoordinatesPrefix52 case4Block52CoordChunk13

theorem case4Block52CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 56 4 case4Block52CoordinatesPrefix56 case4Block52CoordChunk14

theorem case4Block52CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 60 4 case4Block52CoordinatesPrefix60 case4Block52CoordChunk15

theorem case4Block52CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 64 4 case4Block52CoordinatesPrefix64 case4Block52CoordChunk16

theorem case4Block52CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 68 4 case4Block52CoordinatesPrefix68 case4Block52CoordChunk17

theorem case4Block52CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 72 4 case4Block52CoordinatesPrefix72 case4Block52CoordChunk18

theorem case4Block52CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 76 4 case4Block52CoordinatesPrefix76 case4Block52CoordChunk19

theorem case4Block52CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 80 4 case4Block52CoordinatesPrefix80 case4Block52CoordChunk20

theorem case4Block52CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 84 4 case4Block52CoordinatesPrefix84 case4Block52CoordChunk21

theorem case4Block52Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 52) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 52) 0 88 4 case4Block52CoordinatesPrefix88 case4Block52CoordChunk22

theorem case4Block52CacheLength :
    (case4LookupBlock case4BlockCache 52).length = 92 := by decide

theorem case4BlockChunk52 : case4RangeCheck case4BlockOk 52 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 52 case4Block52CacheLength case4Block52Coordinates)

private theorem case4Block53FastCheck : case4BlockOk 53 = true :=
  case4FastBlock_sound 53 (by decide +kernel)

theorem case4Block53CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 4 = true :=
  case4Coordinates_of_block 53 0 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 53) 4 4 = true :=
  case4Coordinates_of_block 53 4 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 53) 8 4 = true :=
  case4Coordinates_of_block 53 8 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 53) 12 4 = true :=
  case4Coordinates_of_block 53 12 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 53) 16 4 = true :=
  case4Coordinates_of_block 53 16 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 53) 20 4 = true :=
  case4Coordinates_of_block 53 20 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 53) 24 4 = true :=
  case4Coordinates_of_block 53 24 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 53) 28 4 = true :=
  case4Coordinates_of_block 53 28 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 53) 32 4 = true :=
  case4Coordinates_of_block 53 32 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 53) 36 4 = true :=
  case4Coordinates_of_block 53 36 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 53) 40 4 = true :=
  case4Coordinates_of_block 53 40 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 53) 44 4 = true :=
  case4Coordinates_of_block 53 44 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 53) 48 4 = true :=
  case4Coordinates_of_block 53 48 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 53) 52 4 = true :=
  case4Coordinates_of_block 53 52 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 53) 56 4 = true :=
  case4Coordinates_of_block 53 56 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 53) 60 4 = true :=
  case4Coordinates_of_block 53 60 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 53) 64 4 = true :=
  case4Coordinates_of_block 53 64 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 53) 68 4 = true :=
  case4Coordinates_of_block 53 68 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 53) 72 4 = true :=
  case4Coordinates_of_block 53 72 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 53) 76 4 = true :=
  case4Coordinates_of_block 53 76 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 53) 80 4 = true :=
  case4Coordinates_of_block 53 80 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 53) 84 4 = true :=
  case4Coordinates_of_block 53 84 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 53) 88 4 = true :=
  case4Coordinates_of_block 53 88 4 case4Block53FastCheck (by decide)

theorem case4Block53CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 4 4 case4Block53CoordChunk0 case4Block53CoordChunk1

theorem case4Block53CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 8 4 case4Block53CoordinatesPrefix8 case4Block53CoordChunk2

theorem case4Block53CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 12 4 case4Block53CoordinatesPrefix12 case4Block53CoordChunk3

theorem case4Block53CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 16 4 case4Block53CoordinatesPrefix16 case4Block53CoordChunk4

theorem case4Block53CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 20 4 case4Block53CoordinatesPrefix20 case4Block53CoordChunk5

theorem case4Block53CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 24 4 case4Block53CoordinatesPrefix24 case4Block53CoordChunk6

theorem case4Block53CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 28 4 case4Block53CoordinatesPrefix28 case4Block53CoordChunk7

theorem case4Block53CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 32 4 case4Block53CoordinatesPrefix32 case4Block53CoordChunk8

theorem case4Block53CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 36 4 case4Block53CoordinatesPrefix36 case4Block53CoordChunk9

theorem case4Block53CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 40 4 case4Block53CoordinatesPrefix40 case4Block53CoordChunk10

theorem case4Block53CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 44 4 case4Block53CoordinatesPrefix44 case4Block53CoordChunk11

theorem case4Block53CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 48 4 case4Block53CoordinatesPrefix48 case4Block53CoordChunk12

theorem case4Block53CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 52 4 case4Block53CoordinatesPrefix52 case4Block53CoordChunk13

theorem case4Block53CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 56 4 case4Block53CoordinatesPrefix56 case4Block53CoordChunk14

theorem case4Block53CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 60 4 case4Block53CoordinatesPrefix60 case4Block53CoordChunk15

theorem case4Block53CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 64 4 case4Block53CoordinatesPrefix64 case4Block53CoordChunk16

theorem case4Block53CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 68 4 case4Block53CoordinatesPrefix68 case4Block53CoordChunk17

theorem case4Block53CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 72 4 case4Block53CoordinatesPrefix72 case4Block53CoordChunk18

theorem case4Block53CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 76 4 case4Block53CoordinatesPrefix76 case4Block53CoordChunk19

theorem case4Block53CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 80 4 case4Block53CoordinatesPrefix80 case4Block53CoordChunk20

theorem case4Block53CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 84 4 case4Block53CoordinatesPrefix84 case4Block53CoordChunk21

theorem case4Block53Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 53) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 53) 0 88 4 case4Block53CoordinatesPrefix88 case4Block53CoordChunk22

theorem case4Block53CacheLength :
    (case4LookupBlock case4BlockCache 53).length = 92 := by decide

theorem case4BlockChunk53 : case4RangeCheck case4BlockOk 53 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 53 case4Block53CacheLength case4Block53Coordinates)

private theorem case4Block54FastCheck : case4BlockOk 54 = true :=
  case4FastBlock_sound 54 (by decide +kernel)

theorem case4Block54CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 4 = true :=
  case4Coordinates_of_block 54 0 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 54) 4 4 = true :=
  case4Coordinates_of_block 54 4 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 54) 8 4 = true :=
  case4Coordinates_of_block 54 8 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 54) 12 4 = true :=
  case4Coordinates_of_block 54 12 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 54) 16 4 = true :=
  case4Coordinates_of_block 54 16 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 54) 20 4 = true :=
  case4Coordinates_of_block 54 20 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 54) 24 4 = true :=
  case4Coordinates_of_block 54 24 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 54) 28 4 = true :=
  case4Coordinates_of_block 54 28 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 54) 32 4 = true :=
  case4Coordinates_of_block 54 32 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 54) 36 4 = true :=
  case4Coordinates_of_block 54 36 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 54) 40 4 = true :=
  case4Coordinates_of_block 54 40 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 54) 44 4 = true :=
  case4Coordinates_of_block 54 44 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 54) 48 4 = true :=
  case4Coordinates_of_block 54 48 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 54) 52 4 = true :=
  case4Coordinates_of_block 54 52 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 54) 56 4 = true :=
  case4Coordinates_of_block 54 56 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 54) 60 4 = true :=
  case4Coordinates_of_block 54 60 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 54) 64 4 = true :=
  case4Coordinates_of_block 54 64 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 54) 68 4 = true :=
  case4Coordinates_of_block 54 68 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 54) 72 4 = true :=
  case4Coordinates_of_block 54 72 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 54) 76 4 = true :=
  case4Coordinates_of_block 54 76 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 54) 80 4 = true :=
  case4Coordinates_of_block 54 80 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 54) 84 4 = true :=
  case4Coordinates_of_block 54 84 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 54) 88 4 = true :=
  case4Coordinates_of_block 54 88 4 case4Block54FastCheck (by decide)

theorem case4Block54CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 4 4 case4Block54CoordChunk0 case4Block54CoordChunk1

theorem case4Block54CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 8 4 case4Block54CoordinatesPrefix8 case4Block54CoordChunk2

theorem case4Block54CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 12 4 case4Block54CoordinatesPrefix12 case4Block54CoordChunk3

theorem case4Block54CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 16 4 case4Block54CoordinatesPrefix16 case4Block54CoordChunk4

theorem case4Block54CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 20 4 case4Block54CoordinatesPrefix20 case4Block54CoordChunk5

theorem case4Block54CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 24 4 case4Block54CoordinatesPrefix24 case4Block54CoordChunk6

theorem case4Block54CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 28 4 case4Block54CoordinatesPrefix28 case4Block54CoordChunk7

theorem case4Block54CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 32 4 case4Block54CoordinatesPrefix32 case4Block54CoordChunk8

theorem case4Block54CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 36 4 case4Block54CoordinatesPrefix36 case4Block54CoordChunk9

theorem case4Block54CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 40 4 case4Block54CoordinatesPrefix40 case4Block54CoordChunk10

theorem case4Block54CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 44 4 case4Block54CoordinatesPrefix44 case4Block54CoordChunk11

theorem case4Block54CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 48 4 case4Block54CoordinatesPrefix48 case4Block54CoordChunk12

theorem case4Block54CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 52 4 case4Block54CoordinatesPrefix52 case4Block54CoordChunk13

theorem case4Block54CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 56 4 case4Block54CoordinatesPrefix56 case4Block54CoordChunk14

theorem case4Block54CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 60 4 case4Block54CoordinatesPrefix60 case4Block54CoordChunk15

theorem case4Block54CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 64 4 case4Block54CoordinatesPrefix64 case4Block54CoordChunk16

theorem case4Block54CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 68 4 case4Block54CoordinatesPrefix68 case4Block54CoordChunk17

theorem case4Block54CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 72 4 case4Block54CoordinatesPrefix72 case4Block54CoordChunk18

theorem case4Block54CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 76 4 case4Block54CoordinatesPrefix76 case4Block54CoordChunk19

theorem case4Block54CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 80 4 case4Block54CoordinatesPrefix80 case4Block54CoordChunk20

theorem case4Block54CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 84 4 case4Block54CoordinatesPrefix84 case4Block54CoordChunk21

theorem case4Block54Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 54) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 54) 0 88 4 case4Block54CoordinatesPrefix88 case4Block54CoordChunk22

theorem case4Block54CacheLength :
    (case4LookupBlock case4BlockCache 54).length = 92 := by decide

theorem case4BlockChunk54 : case4RangeCheck case4BlockOk 54 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 54 case4Block54CacheLength case4Block54Coordinates)

private theorem case4Block55FastCheck : case4BlockOk 55 = true :=
  case4FastBlock_sound 55 (by decide +kernel)

theorem case4Block55CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 4 = true :=
  case4Coordinates_of_block 55 0 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 55) 4 4 = true :=
  case4Coordinates_of_block 55 4 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 55) 8 4 = true :=
  case4Coordinates_of_block 55 8 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 55) 12 4 = true :=
  case4Coordinates_of_block 55 12 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 55) 16 4 = true :=
  case4Coordinates_of_block 55 16 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 55) 20 4 = true :=
  case4Coordinates_of_block 55 20 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 55) 24 4 = true :=
  case4Coordinates_of_block 55 24 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 55) 28 4 = true :=
  case4Coordinates_of_block 55 28 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 55) 32 4 = true :=
  case4Coordinates_of_block 55 32 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 55) 36 4 = true :=
  case4Coordinates_of_block 55 36 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 55) 40 4 = true :=
  case4Coordinates_of_block 55 40 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 55) 44 4 = true :=
  case4Coordinates_of_block 55 44 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 55) 48 4 = true :=
  case4Coordinates_of_block 55 48 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 55) 52 4 = true :=
  case4Coordinates_of_block 55 52 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 55) 56 4 = true :=
  case4Coordinates_of_block 55 56 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 55) 60 4 = true :=
  case4Coordinates_of_block 55 60 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 55) 64 4 = true :=
  case4Coordinates_of_block 55 64 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 55) 68 4 = true :=
  case4Coordinates_of_block 55 68 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 55) 72 4 = true :=
  case4Coordinates_of_block 55 72 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 55) 76 4 = true :=
  case4Coordinates_of_block 55 76 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 55) 80 4 = true :=
  case4Coordinates_of_block 55 80 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 55) 84 4 = true :=
  case4Coordinates_of_block 55 84 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 55) 88 4 = true :=
  case4Coordinates_of_block 55 88 4 case4Block55FastCheck (by decide)

theorem case4Block55CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 4 4 case4Block55CoordChunk0 case4Block55CoordChunk1

theorem case4Block55CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 8 4 case4Block55CoordinatesPrefix8 case4Block55CoordChunk2

theorem case4Block55CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 12 4 case4Block55CoordinatesPrefix12 case4Block55CoordChunk3

theorem case4Block55CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 16 4 case4Block55CoordinatesPrefix16 case4Block55CoordChunk4

theorem case4Block55CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 20 4 case4Block55CoordinatesPrefix20 case4Block55CoordChunk5

theorem case4Block55CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 24 4 case4Block55CoordinatesPrefix24 case4Block55CoordChunk6

theorem case4Block55CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 28 4 case4Block55CoordinatesPrefix28 case4Block55CoordChunk7

theorem case4Block55CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 32 4 case4Block55CoordinatesPrefix32 case4Block55CoordChunk8

theorem case4Block55CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 36 4 case4Block55CoordinatesPrefix36 case4Block55CoordChunk9

theorem case4Block55CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 40 4 case4Block55CoordinatesPrefix40 case4Block55CoordChunk10

theorem case4Block55CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 44 4 case4Block55CoordinatesPrefix44 case4Block55CoordChunk11

theorem case4Block55CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 48 4 case4Block55CoordinatesPrefix48 case4Block55CoordChunk12

theorem case4Block55CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 52 4 case4Block55CoordinatesPrefix52 case4Block55CoordChunk13

theorem case4Block55CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 56 4 case4Block55CoordinatesPrefix56 case4Block55CoordChunk14

theorem case4Block55CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 60 4 case4Block55CoordinatesPrefix60 case4Block55CoordChunk15

theorem case4Block55CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 64 4 case4Block55CoordinatesPrefix64 case4Block55CoordChunk16

theorem case4Block55CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 68 4 case4Block55CoordinatesPrefix68 case4Block55CoordChunk17

theorem case4Block55CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 72 4 case4Block55CoordinatesPrefix72 case4Block55CoordChunk18

theorem case4Block55CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 76 4 case4Block55CoordinatesPrefix76 case4Block55CoordChunk19

theorem case4Block55CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 80 4 case4Block55CoordinatesPrefix80 case4Block55CoordChunk20

theorem case4Block55CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 84 4 case4Block55CoordinatesPrefix84 case4Block55CoordChunk21

theorem case4Block55Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 55) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 55) 0 88 4 case4Block55CoordinatesPrefix88 case4Block55CoordChunk22

theorem case4Block55CacheLength :
    (case4LookupBlock case4BlockCache 55).length = 92 := by decide

theorem case4BlockChunk55 : case4RangeCheck case4BlockOk 55 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 55 case4Block55CacheLength case4Block55Coordinates)

private theorem case4Block56FastCheck : case4BlockOk 56 = true :=
  case4FastBlock_sound 56 (by decide +kernel)

theorem case4Block56CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 4 = true :=
  case4Coordinates_of_block 56 0 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 56) 4 4 = true :=
  case4Coordinates_of_block 56 4 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 56) 8 4 = true :=
  case4Coordinates_of_block 56 8 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 56) 12 4 = true :=
  case4Coordinates_of_block 56 12 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 56) 16 4 = true :=
  case4Coordinates_of_block 56 16 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 56) 20 4 = true :=
  case4Coordinates_of_block 56 20 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 56) 24 4 = true :=
  case4Coordinates_of_block 56 24 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 56) 28 4 = true :=
  case4Coordinates_of_block 56 28 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 56) 32 4 = true :=
  case4Coordinates_of_block 56 32 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 56) 36 4 = true :=
  case4Coordinates_of_block 56 36 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 56) 40 4 = true :=
  case4Coordinates_of_block 56 40 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 56) 44 4 = true :=
  case4Coordinates_of_block 56 44 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 56) 48 4 = true :=
  case4Coordinates_of_block 56 48 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 56) 52 4 = true :=
  case4Coordinates_of_block 56 52 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 56) 56 4 = true :=
  case4Coordinates_of_block 56 56 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 56) 60 4 = true :=
  case4Coordinates_of_block 56 60 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 56) 64 4 = true :=
  case4Coordinates_of_block 56 64 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 56) 68 4 = true :=
  case4Coordinates_of_block 56 68 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 56) 72 4 = true :=
  case4Coordinates_of_block 56 72 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 56) 76 4 = true :=
  case4Coordinates_of_block 56 76 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 56) 80 4 = true :=
  case4Coordinates_of_block 56 80 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 56) 84 4 = true :=
  case4Coordinates_of_block 56 84 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 56) 88 4 = true :=
  case4Coordinates_of_block 56 88 4 case4Block56FastCheck (by decide)

theorem case4Block56CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 4 4 case4Block56CoordChunk0 case4Block56CoordChunk1

theorem case4Block56CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 8 4 case4Block56CoordinatesPrefix8 case4Block56CoordChunk2

theorem case4Block56CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 12 4 case4Block56CoordinatesPrefix12 case4Block56CoordChunk3

theorem case4Block56CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 16 4 case4Block56CoordinatesPrefix16 case4Block56CoordChunk4

theorem case4Block56CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 20 4 case4Block56CoordinatesPrefix20 case4Block56CoordChunk5

theorem case4Block56CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 24 4 case4Block56CoordinatesPrefix24 case4Block56CoordChunk6

theorem case4Block56CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 28 4 case4Block56CoordinatesPrefix28 case4Block56CoordChunk7

theorem case4Block56CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 32 4 case4Block56CoordinatesPrefix32 case4Block56CoordChunk8

theorem case4Block56CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 36 4 case4Block56CoordinatesPrefix36 case4Block56CoordChunk9

theorem case4Block56CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 40 4 case4Block56CoordinatesPrefix40 case4Block56CoordChunk10

theorem case4Block56CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 44 4 case4Block56CoordinatesPrefix44 case4Block56CoordChunk11

theorem case4Block56CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 48 4 case4Block56CoordinatesPrefix48 case4Block56CoordChunk12

theorem case4Block56CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 52 4 case4Block56CoordinatesPrefix52 case4Block56CoordChunk13

theorem case4Block56CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 56 4 case4Block56CoordinatesPrefix56 case4Block56CoordChunk14

theorem case4Block56CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 60 4 case4Block56CoordinatesPrefix60 case4Block56CoordChunk15

theorem case4Block56CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 64 4 case4Block56CoordinatesPrefix64 case4Block56CoordChunk16

theorem case4Block56CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 68 4 case4Block56CoordinatesPrefix68 case4Block56CoordChunk17

theorem case4Block56CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 72 4 case4Block56CoordinatesPrefix72 case4Block56CoordChunk18

theorem case4Block56CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 76 4 case4Block56CoordinatesPrefix76 case4Block56CoordChunk19

theorem case4Block56CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 80 4 case4Block56CoordinatesPrefix80 case4Block56CoordChunk20

theorem case4Block56CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 84 4 case4Block56CoordinatesPrefix84 case4Block56CoordChunk21

theorem case4Block56Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 56) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 56) 0 88 4 case4Block56CoordinatesPrefix88 case4Block56CoordChunk22

theorem case4Block56CacheLength :
    (case4LookupBlock case4BlockCache 56).length = 92 := by decide

theorem case4BlockChunk56 : case4RangeCheck case4BlockOk 56 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 56 case4Block56CacheLength case4Block56Coordinates)

private theorem case4Block57FastCheck : case4BlockOk 57 = true :=
  case4FastBlock_sound 57 (by decide +kernel)

theorem case4Block57CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 4 = true :=
  case4Coordinates_of_block 57 0 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 57) 4 4 = true :=
  case4Coordinates_of_block 57 4 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 57) 8 4 = true :=
  case4Coordinates_of_block 57 8 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 57) 12 4 = true :=
  case4Coordinates_of_block 57 12 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 57) 16 4 = true :=
  case4Coordinates_of_block 57 16 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 57) 20 4 = true :=
  case4Coordinates_of_block 57 20 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 57) 24 4 = true :=
  case4Coordinates_of_block 57 24 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 57) 28 4 = true :=
  case4Coordinates_of_block 57 28 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 57) 32 4 = true :=
  case4Coordinates_of_block 57 32 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 57) 36 4 = true :=
  case4Coordinates_of_block 57 36 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 57) 40 4 = true :=
  case4Coordinates_of_block 57 40 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 57) 44 4 = true :=
  case4Coordinates_of_block 57 44 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 57) 48 4 = true :=
  case4Coordinates_of_block 57 48 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 57) 52 4 = true :=
  case4Coordinates_of_block 57 52 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 57) 56 4 = true :=
  case4Coordinates_of_block 57 56 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 57) 60 4 = true :=
  case4Coordinates_of_block 57 60 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 57) 64 4 = true :=
  case4Coordinates_of_block 57 64 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 57) 68 4 = true :=
  case4Coordinates_of_block 57 68 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 57) 72 4 = true :=
  case4Coordinates_of_block 57 72 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 57) 76 4 = true :=
  case4Coordinates_of_block 57 76 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 57) 80 4 = true :=
  case4Coordinates_of_block 57 80 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 57) 84 4 = true :=
  case4Coordinates_of_block 57 84 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 57) 88 4 = true :=
  case4Coordinates_of_block 57 88 4 case4Block57FastCheck (by decide)

theorem case4Block57CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 4 4 case4Block57CoordChunk0 case4Block57CoordChunk1

theorem case4Block57CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 8 4 case4Block57CoordinatesPrefix8 case4Block57CoordChunk2

theorem case4Block57CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 12 4 case4Block57CoordinatesPrefix12 case4Block57CoordChunk3

theorem case4Block57CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 16 4 case4Block57CoordinatesPrefix16 case4Block57CoordChunk4

theorem case4Block57CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 20 4 case4Block57CoordinatesPrefix20 case4Block57CoordChunk5

theorem case4Block57CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 24 4 case4Block57CoordinatesPrefix24 case4Block57CoordChunk6

theorem case4Block57CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 28 4 case4Block57CoordinatesPrefix28 case4Block57CoordChunk7

theorem case4Block57CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 32 4 case4Block57CoordinatesPrefix32 case4Block57CoordChunk8

theorem case4Block57CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 36 4 case4Block57CoordinatesPrefix36 case4Block57CoordChunk9

theorem case4Block57CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 40 4 case4Block57CoordinatesPrefix40 case4Block57CoordChunk10

theorem case4Block57CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 44 4 case4Block57CoordinatesPrefix44 case4Block57CoordChunk11

theorem case4Block57CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 48 4 case4Block57CoordinatesPrefix48 case4Block57CoordChunk12

theorem case4Block57CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 52 4 case4Block57CoordinatesPrefix52 case4Block57CoordChunk13

theorem case4Block57CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 56 4 case4Block57CoordinatesPrefix56 case4Block57CoordChunk14

theorem case4Block57CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 60 4 case4Block57CoordinatesPrefix60 case4Block57CoordChunk15

theorem case4Block57CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 64 4 case4Block57CoordinatesPrefix64 case4Block57CoordChunk16

theorem case4Block57CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 68 4 case4Block57CoordinatesPrefix68 case4Block57CoordChunk17

theorem case4Block57CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 72 4 case4Block57CoordinatesPrefix72 case4Block57CoordChunk18

theorem case4Block57CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 76 4 case4Block57CoordinatesPrefix76 case4Block57CoordChunk19

theorem case4Block57CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 80 4 case4Block57CoordinatesPrefix80 case4Block57CoordChunk20

theorem case4Block57CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 84 4 case4Block57CoordinatesPrefix84 case4Block57CoordChunk21

theorem case4Block57Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 57) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 57) 0 88 4 case4Block57CoordinatesPrefix88 case4Block57CoordChunk22

theorem case4Block57CacheLength :
    (case4LookupBlock case4BlockCache 57).length = 92 := by decide

theorem case4BlockChunk57 : case4RangeCheck case4BlockOk 57 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 57 case4Block57CacheLength case4Block57Coordinates)

private theorem case4Block58FastCheck : case4BlockOk 58 = true :=
  case4FastBlock_sound 58 (by decide +kernel)

theorem case4Block58CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 4 = true :=
  case4Coordinates_of_block 58 0 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 58) 4 4 = true :=
  case4Coordinates_of_block 58 4 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 58) 8 4 = true :=
  case4Coordinates_of_block 58 8 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 58) 12 4 = true :=
  case4Coordinates_of_block 58 12 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 58) 16 4 = true :=
  case4Coordinates_of_block 58 16 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 58) 20 4 = true :=
  case4Coordinates_of_block 58 20 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 58) 24 4 = true :=
  case4Coordinates_of_block 58 24 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 58) 28 4 = true :=
  case4Coordinates_of_block 58 28 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 58) 32 4 = true :=
  case4Coordinates_of_block 58 32 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 58) 36 4 = true :=
  case4Coordinates_of_block 58 36 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 58) 40 4 = true :=
  case4Coordinates_of_block 58 40 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 58) 44 4 = true :=
  case4Coordinates_of_block 58 44 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 58) 48 4 = true :=
  case4Coordinates_of_block 58 48 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 58) 52 4 = true :=
  case4Coordinates_of_block 58 52 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 58) 56 4 = true :=
  case4Coordinates_of_block 58 56 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 58) 60 4 = true :=
  case4Coordinates_of_block 58 60 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 58) 64 4 = true :=
  case4Coordinates_of_block 58 64 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 58) 68 4 = true :=
  case4Coordinates_of_block 58 68 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 58) 72 4 = true :=
  case4Coordinates_of_block 58 72 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 58) 76 4 = true :=
  case4Coordinates_of_block 58 76 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 58) 80 4 = true :=
  case4Coordinates_of_block 58 80 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 58) 84 4 = true :=
  case4Coordinates_of_block 58 84 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 58) 88 4 = true :=
  case4Coordinates_of_block 58 88 4 case4Block58FastCheck (by decide)

theorem case4Block58CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 4 4 case4Block58CoordChunk0 case4Block58CoordChunk1

theorem case4Block58CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 8 4 case4Block58CoordinatesPrefix8 case4Block58CoordChunk2

theorem case4Block58CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 12 4 case4Block58CoordinatesPrefix12 case4Block58CoordChunk3

theorem case4Block58CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 16 4 case4Block58CoordinatesPrefix16 case4Block58CoordChunk4

theorem case4Block58CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 20 4 case4Block58CoordinatesPrefix20 case4Block58CoordChunk5

theorem case4Block58CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 24 4 case4Block58CoordinatesPrefix24 case4Block58CoordChunk6

theorem case4Block58CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 28 4 case4Block58CoordinatesPrefix28 case4Block58CoordChunk7

theorem case4Block58CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 32 4 case4Block58CoordinatesPrefix32 case4Block58CoordChunk8

theorem case4Block58CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 36 4 case4Block58CoordinatesPrefix36 case4Block58CoordChunk9

theorem case4Block58CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 40 4 case4Block58CoordinatesPrefix40 case4Block58CoordChunk10

theorem case4Block58CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 44 4 case4Block58CoordinatesPrefix44 case4Block58CoordChunk11

theorem case4Block58CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 48 4 case4Block58CoordinatesPrefix48 case4Block58CoordChunk12

theorem case4Block58CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 52 4 case4Block58CoordinatesPrefix52 case4Block58CoordChunk13

theorem case4Block58CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 56 4 case4Block58CoordinatesPrefix56 case4Block58CoordChunk14

theorem case4Block58CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 60 4 case4Block58CoordinatesPrefix60 case4Block58CoordChunk15

theorem case4Block58CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 64 4 case4Block58CoordinatesPrefix64 case4Block58CoordChunk16

theorem case4Block58CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 68 4 case4Block58CoordinatesPrefix68 case4Block58CoordChunk17

theorem case4Block58CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 72 4 case4Block58CoordinatesPrefix72 case4Block58CoordChunk18

theorem case4Block58CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 76 4 case4Block58CoordinatesPrefix76 case4Block58CoordChunk19

theorem case4Block58CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 80 4 case4Block58CoordinatesPrefix80 case4Block58CoordChunk20

theorem case4Block58CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 84 4 case4Block58CoordinatesPrefix84 case4Block58CoordChunk21

theorem case4Block58Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 58) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 58) 0 88 4 case4Block58CoordinatesPrefix88 case4Block58CoordChunk22

theorem case4Block58CacheLength :
    (case4LookupBlock case4BlockCache 58).length = 92 := by decide

theorem case4BlockChunk58 : case4RangeCheck case4BlockOk 58 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 58 case4Block58CacheLength case4Block58Coordinates)

private theorem case4Block59FastCheck : case4BlockOk 59 = true :=
  case4FastBlock_sound 59 (by decide +kernel)

theorem case4Block59CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 4 = true :=
  case4Coordinates_of_block 59 0 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 59) 4 4 = true :=
  case4Coordinates_of_block 59 4 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 59) 8 4 = true :=
  case4Coordinates_of_block 59 8 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 59) 12 4 = true :=
  case4Coordinates_of_block 59 12 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 59) 16 4 = true :=
  case4Coordinates_of_block 59 16 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 59) 20 4 = true :=
  case4Coordinates_of_block 59 20 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 59) 24 4 = true :=
  case4Coordinates_of_block 59 24 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 59) 28 4 = true :=
  case4Coordinates_of_block 59 28 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 59) 32 4 = true :=
  case4Coordinates_of_block 59 32 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 59) 36 4 = true :=
  case4Coordinates_of_block 59 36 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 59) 40 4 = true :=
  case4Coordinates_of_block 59 40 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 59) 44 4 = true :=
  case4Coordinates_of_block 59 44 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 59) 48 4 = true :=
  case4Coordinates_of_block 59 48 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 59) 52 4 = true :=
  case4Coordinates_of_block 59 52 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 59) 56 4 = true :=
  case4Coordinates_of_block 59 56 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 59) 60 4 = true :=
  case4Coordinates_of_block 59 60 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 59) 64 4 = true :=
  case4Coordinates_of_block 59 64 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 59) 68 4 = true :=
  case4Coordinates_of_block 59 68 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 59) 72 4 = true :=
  case4Coordinates_of_block 59 72 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 59) 76 4 = true :=
  case4Coordinates_of_block 59 76 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 59) 80 4 = true :=
  case4Coordinates_of_block 59 80 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 59) 84 4 = true :=
  case4Coordinates_of_block 59 84 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 59) 88 4 = true :=
  case4Coordinates_of_block 59 88 4 case4Block59FastCheck (by decide)

theorem case4Block59CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 4 4 case4Block59CoordChunk0 case4Block59CoordChunk1

theorem case4Block59CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 8 4 case4Block59CoordinatesPrefix8 case4Block59CoordChunk2

theorem case4Block59CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 12 4 case4Block59CoordinatesPrefix12 case4Block59CoordChunk3

theorem case4Block59CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 16 4 case4Block59CoordinatesPrefix16 case4Block59CoordChunk4

theorem case4Block59CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 20 4 case4Block59CoordinatesPrefix20 case4Block59CoordChunk5

theorem case4Block59CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 24 4 case4Block59CoordinatesPrefix24 case4Block59CoordChunk6

theorem case4Block59CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 28 4 case4Block59CoordinatesPrefix28 case4Block59CoordChunk7

theorem case4Block59CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 32 4 case4Block59CoordinatesPrefix32 case4Block59CoordChunk8

theorem case4Block59CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 36 4 case4Block59CoordinatesPrefix36 case4Block59CoordChunk9

theorem case4Block59CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 40 4 case4Block59CoordinatesPrefix40 case4Block59CoordChunk10

theorem case4Block59CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 44 4 case4Block59CoordinatesPrefix44 case4Block59CoordChunk11

theorem case4Block59CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 48 4 case4Block59CoordinatesPrefix48 case4Block59CoordChunk12

theorem case4Block59CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 52 4 case4Block59CoordinatesPrefix52 case4Block59CoordChunk13

theorem case4Block59CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 56 4 case4Block59CoordinatesPrefix56 case4Block59CoordChunk14

theorem case4Block59CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 60 4 case4Block59CoordinatesPrefix60 case4Block59CoordChunk15

theorem case4Block59CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 64 4 case4Block59CoordinatesPrefix64 case4Block59CoordChunk16

theorem case4Block59CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 68 4 case4Block59CoordinatesPrefix68 case4Block59CoordChunk17

theorem case4Block59CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 72 4 case4Block59CoordinatesPrefix72 case4Block59CoordChunk18

theorem case4Block59CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 76 4 case4Block59CoordinatesPrefix76 case4Block59CoordChunk19

theorem case4Block59CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 80 4 case4Block59CoordinatesPrefix80 case4Block59CoordChunk20

theorem case4Block59CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 84 4 case4Block59CoordinatesPrefix84 case4Block59CoordChunk21

theorem case4Block59Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 59) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 59) 0 88 4 case4Block59CoordinatesPrefix88 case4Block59CoordChunk22

theorem case4Block59CacheLength :
    (case4LookupBlock case4BlockCache 59).length = 92 := by decide

theorem case4BlockChunk59 : case4RangeCheck case4BlockOk 59 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 59 case4Block59CacheLength case4Block59Coordinates)

end Conjectures.Erdos.P931.FourThree
