module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block10FastCheck : case7BlockOk 10 = true :=
  case7FastBlock_sound 10 (by decide +kernel)

theorem case7Block10CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 4 = true :=
  case7Coordinates_of_block 10 0 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 10) 4 4 = true :=
  case7Coordinates_of_block 10 4 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 10) 8 4 = true :=
  case7Coordinates_of_block 10 8 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 10) 12 4 = true :=
  case7Coordinates_of_block 10 12 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 10) 16 4 = true :=
  case7Coordinates_of_block 10 16 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 10) 20 4 = true :=
  case7Coordinates_of_block 10 20 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 10) 24 4 = true :=
  case7Coordinates_of_block 10 24 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 10) 28 4 = true :=
  case7Coordinates_of_block 10 28 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 10) 32 4 = true :=
  case7Coordinates_of_block 10 32 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 10) 36 4 = true :=
  case7Coordinates_of_block 10 36 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 10) 40 4 = true :=
  case7Coordinates_of_block 10 40 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 10) 44 4 = true :=
  case7Coordinates_of_block 10 44 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 10) 48 4 = true :=
  case7Coordinates_of_block 10 48 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 10) 52 4 = true :=
  case7Coordinates_of_block 10 52 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 10) 56 4 = true :=
  case7Coordinates_of_block 10 56 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 10) 60 4 = true :=
  case7Coordinates_of_block 10 60 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 10) 64 4 = true :=
  case7Coordinates_of_block 10 64 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 10) 68 4 = true :=
  case7Coordinates_of_block 10 68 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 10) 72 4 = true :=
  case7Coordinates_of_block 10 72 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 10) 76 4 = true :=
  case7Coordinates_of_block 10 76 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 10) 80 4 = true :=
  case7Coordinates_of_block 10 80 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 10) 84 4 = true :=
  case7Coordinates_of_block 10 84 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 10) 88 4 = true :=
  case7Coordinates_of_block 10 88 4 case7Block10FastCheck (by decide)

theorem case7Block10CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 4 4 case7Block10CoordChunk0 case7Block10CoordChunk1

theorem case7Block10CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 8 4 case7Block10CoordinatesPrefix8 case7Block10CoordChunk2

theorem case7Block10CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 12 4 case7Block10CoordinatesPrefix12 case7Block10CoordChunk3

theorem case7Block10CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 16 4 case7Block10CoordinatesPrefix16 case7Block10CoordChunk4

theorem case7Block10CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 20 4 case7Block10CoordinatesPrefix20 case7Block10CoordChunk5

theorem case7Block10CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 24 4 case7Block10CoordinatesPrefix24 case7Block10CoordChunk6

theorem case7Block10CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 28 4 case7Block10CoordinatesPrefix28 case7Block10CoordChunk7

theorem case7Block10CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 32 4 case7Block10CoordinatesPrefix32 case7Block10CoordChunk8

theorem case7Block10CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 36 4 case7Block10CoordinatesPrefix36 case7Block10CoordChunk9

theorem case7Block10CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 40 4 case7Block10CoordinatesPrefix40 case7Block10CoordChunk10

theorem case7Block10CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 44 4 case7Block10CoordinatesPrefix44 case7Block10CoordChunk11

theorem case7Block10CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 48 4 case7Block10CoordinatesPrefix48 case7Block10CoordChunk12

theorem case7Block10CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 52 4 case7Block10CoordinatesPrefix52 case7Block10CoordChunk13

theorem case7Block10CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 56 4 case7Block10CoordinatesPrefix56 case7Block10CoordChunk14

theorem case7Block10CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 60 4 case7Block10CoordinatesPrefix60 case7Block10CoordChunk15

theorem case7Block10CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 64 4 case7Block10CoordinatesPrefix64 case7Block10CoordChunk16

theorem case7Block10CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 68 4 case7Block10CoordinatesPrefix68 case7Block10CoordChunk17

theorem case7Block10CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 72 4 case7Block10CoordinatesPrefix72 case7Block10CoordChunk18

theorem case7Block10CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 76 4 case7Block10CoordinatesPrefix76 case7Block10CoordChunk19

theorem case7Block10CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 80 4 case7Block10CoordinatesPrefix80 case7Block10CoordChunk20

theorem case7Block10CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 84 4 case7Block10CoordinatesPrefix84 case7Block10CoordChunk21

theorem case7Block10Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 10) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 10) 0 88 4 case7Block10CoordinatesPrefix88 case7Block10CoordChunk22

theorem case7Block10CacheLength :
    (case7LookupBlock case7BlockCache 10).length = 92 := by decide

theorem case7BlockChunk10 : case7RangeCheck case7BlockOk 10 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 10 case7Block10CacheLength case7Block10Coordinates)

private theorem case7Block11FastCheck : case7BlockOk 11 = true :=
  case7FastBlock_sound 11 (by decide +kernel)

theorem case7Block11CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 4 = true :=
  case7Coordinates_of_block 11 0 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 11) 4 4 = true :=
  case7Coordinates_of_block 11 4 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 11) 8 4 = true :=
  case7Coordinates_of_block 11 8 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 11) 12 4 = true :=
  case7Coordinates_of_block 11 12 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 11) 16 4 = true :=
  case7Coordinates_of_block 11 16 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 11) 20 4 = true :=
  case7Coordinates_of_block 11 20 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 11) 24 4 = true :=
  case7Coordinates_of_block 11 24 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 11) 28 4 = true :=
  case7Coordinates_of_block 11 28 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 11) 32 4 = true :=
  case7Coordinates_of_block 11 32 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 11) 36 4 = true :=
  case7Coordinates_of_block 11 36 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 11) 40 4 = true :=
  case7Coordinates_of_block 11 40 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 11) 44 4 = true :=
  case7Coordinates_of_block 11 44 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 11) 48 4 = true :=
  case7Coordinates_of_block 11 48 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 11) 52 4 = true :=
  case7Coordinates_of_block 11 52 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 11) 56 4 = true :=
  case7Coordinates_of_block 11 56 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 11) 60 4 = true :=
  case7Coordinates_of_block 11 60 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 11) 64 4 = true :=
  case7Coordinates_of_block 11 64 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 11) 68 4 = true :=
  case7Coordinates_of_block 11 68 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 11) 72 4 = true :=
  case7Coordinates_of_block 11 72 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 11) 76 4 = true :=
  case7Coordinates_of_block 11 76 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 11) 80 4 = true :=
  case7Coordinates_of_block 11 80 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 11) 84 4 = true :=
  case7Coordinates_of_block 11 84 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 11) 88 4 = true :=
  case7Coordinates_of_block 11 88 4 case7Block11FastCheck (by decide)

theorem case7Block11CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 4 4 case7Block11CoordChunk0 case7Block11CoordChunk1

theorem case7Block11CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 8 4 case7Block11CoordinatesPrefix8 case7Block11CoordChunk2

theorem case7Block11CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 12 4 case7Block11CoordinatesPrefix12 case7Block11CoordChunk3

theorem case7Block11CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 16 4 case7Block11CoordinatesPrefix16 case7Block11CoordChunk4

theorem case7Block11CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 20 4 case7Block11CoordinatesPrefix20 case7Block11CoordChunk5

theorem case7Block11CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 24 4 case7Block11CoordinatesPrefix24 case7Block11CoordChunk6

theorem case7Block11CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 28 4 case7Block11CoordinatesPrefix28 case7Block11CoordChunk7

theorem case7Block11CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 32 4 case7Block11CoordinatesPrefix32 case7Block11CoordChunk8

theorem case7Block11CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 36 4 case7Block11CoordinatesPrefix36 case7Block11CoordChunk9

theorem case7Block11CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 40 4 case7Block11CoordinatesPrefix40 case7Block11CoordChunk10

theorem case7Block11CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 44 4 case7Block11CoordinatesPrefix44 case7Block11CoordChunk11

theorem case7Block11CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 48 4 case7Block11CoordinatesPrefix48 case7Block11CoordChunk12

theorem case7Block11CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 52 4 case7Block11CoordinatesPrefix52 case7Block11CoordChunk13

theorem case7Block11CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 56 4 case7Block11CoordinatesPrefix56 case7Block11CoordChunk14

theorem case7Block11CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 60 4 case7Block11CoordinatesPrefix60 case7Block11CoordChunk15

theorem case7Block11CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 64 4 case7Block11CoordinatesPrefix64 case7Block11CoordChunk16

theorem case7Block11CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 68 4 case7Block11CoordinatesPrefix68 case7Block11CoordChunk17

theorem case7Block11CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 72 4 case7Block11CoordinatesPrefix72 case7Block11CoordChunk18

theorem case7Block11CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 76 4 case7Block11CoordinatesPrefix76 case7Block11CoordChunk19

theorem case7Block11CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 80 4 case7Block11CoordinatesPrefix80 case7Block11CoordChunk20

theorem case7Block11CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 84 4 case7Block11CoordinatesPrefix84 case7Block11CoordChunk21

theorem case7Block11Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 11) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 11) 0 88 4 case7Block11CoordinatesPrefix88 case7Block11CoordChunk22

theorem case7Block11CacheLength :
    (case7LookupBlock case7BlockCache 11).length = 92 := by decide

theorem case7BlockChunk11 : case7RangeCheck case7BlockOk 11 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 11 case7Block11CacheLength case7Block11Coordinates)

private theorem case7Block12FastCheck : case7BlockOk 12 = true :=
  case7FastBlock_sound 12 (by decide +kernel)

theorem case7Block12CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 4 = true :=
  case7Coordinates_of_block 12 0 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 12) 4 4 = true :=
  case7Coordinates_of_block 12 4 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 12) 8 4 = true :=
  case7Coordinates_of_block 12 8 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 12) 12 4 = true :=
  case7Coordinates_of_block 12 12 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 12) 16 4 = true :=
  case7Coordinates_of_block 12 16 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 12) 20 4 = true :=
  case7Coordinates_of_block 12 20 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 12) 24 4 = true :=
  case7Coordinates_of_block 12 24 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 12) 28 4 = true :=
  case7Coordinates_of_block 12 28 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 12) 32 4 = true :=
  case7Coordinates_of_block 12 32 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 12) 36 4 = true :=
  case7Coordinates_of_block 12 36 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 12) 40 4 = true :=
  case7Coordinates_of_block 12 40 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 12) 44 4 = true :=
  case7Coordinates_of_block 12 44 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 12) 48 4 = true :=
  case7Coordinates_of_block 12 48 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 12) 52 4 = true :=
  case7Coordinates_of_block 12 52 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 12) 56 4 = true :=
  case7Coordinates_of_block 12 56 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 12) 60 4 = true :=
  case7Coordinates_of_block 12 60 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 12) 64 4 = true :=
  case7Coordinates_of_block 12 64 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 12) 68 4 = true :=
  case7Coordinates_of_block 12 68 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 12) 72 4 = true :=
  case7Coordinates_of_block 12 72 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 12) 76 4 = true :=
  case7Coordinates_of_block 12 76 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 12) 80 4 = true :=
  case7Coordinates_of_block 12 80 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 12) 84 4 = true :=
  case7Coordinates_of_block 12 84 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 12) 88 4 = true :=
  case7Coordinates_of_block 12 88 4 case7Block12FastCheck (by decide)

theorem case7Block12CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 4 4 case7Block12CoordChunk0 case7Block12CoordChunk1

theorem case7Block12CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 8 4 case7Block12CoordinatesPrefix8 case7Block12CoordChunk2

theorem case7Block12CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 12 4 case7Block12CoordinatesPrefix12 case7Block12CoordChunk3

theorem case7Block12CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 16 4 case7Block12CoordinatesPrefix16 case7Block12CoordChunk4

theorem case7Block12CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 20 4 case7Block12CoordinatesPrefix20 case7Block12CoordChunk5

theorem case7Block12CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 24 4 case7Block12CoordinatesPrefix24 case7Block12CoordChunk6

theorem case7Block12CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 28 4 case7Block12CoordinatesPrefix28 case7Block12CoordChunk7

theorem case7Block12CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 32 4 case7Block12CoordinatesPrefix32 case7Block12CoordChunk8

theorem case7Block12CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 36 4 case7Block12CoordinatesPrefix36 case7Block12CoordChunk9

theorem case7Block12CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 40 4 case7Block12CoordinatesPrefix40 case7Block12CoordChunk10

theorem case7Block12CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 44 4 case7Block12CoordinatesPrefix44 case7Block12CoordChunk11

theorem case7Block12CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 48 4 case7Block12CoordinatesPrefix48 case7Block12CoordChunk12

theorem case7Block12CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 52 4 case7Block12CoordinatesPrefix52 case7Block12CoordChunk13

theorem case7Block12CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 56 4 case7Block12CoordinatesPrefix56 case7Block12CoordChunk14

theorem case7Block12CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 60 4 case7Block12CoordinatesPrefix60 case7Block12CoordChunk15

theorem case7Block12CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 64 4 case7Block12CoordinatesPrefix64 case7Block12CoordChunk16

theorem case7Block12CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 68 4 case7Block12CoordinatesPrefix68 case7Block12CoordChunk17

theorem case7Block12CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 72 4 case7Block12CoordinatesPrefix72 case7Block12CoordChunk18

theorem case7Block12CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 76 4 case7Block12CoordinatesPrefix76 case7Block12CoordChunk19

theorem case7Block12CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 80 4 case7Block12CoordinatesPrefix80 case7Block12CoordChunk20

theorem case7Block12CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 84 4 case7Block12CoordinatesPrefix84 case7Block12CoordChunk21

theorem case7Block12Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 12) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 12) 0 88 4 case7Block12CoordinatesPrefix88 case7Block12CoordChunk22

theorem case7Block12CacheLength :
    (case7LookupBlock case7BlockCache 12).length = 92 := by decide

theorem case7BlockChunk12 : case7RangeCheck case7BlockOk 12 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 12 case7Block12CacheLength case7Block12Coordinates)

private theorem case7Block13FastCheck : case7BlockOk 13 = true :=
  case7FastBlock_sound 13 (by decide +kernel)

theorem case7Block13CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 4 = true :=
  case7Coordinates_of_block 13 0 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 13) 4 4 = true :=
  case7Coordinates_of_block 13 4 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 13) 8 4 = true :=
  case7Coordinates_of_block 13 8 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 13) 12 4 = true :=
  case7Coordinates_of_block 13 12 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 13) 16 4 = true :=
  case7Coordinates_of_block 13 16 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 13) 20 4 = true :=
  case7Coordinates_of_block 13 20 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 13) 24 4 = true :=
  case7Coordinates_of_block 13 24 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 13) 28 4 = true :=
  case7Coordinates_of_block 13 28 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 13) 32 4 = true :=
  case7Coordinates_of_block 13 32 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 13) 36 4 = true :=
  case7Coordinates_of_block 13 36 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 13) 40 4 = true :=
  case7Coordinates_of_block 13 40 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 13) 44 4 = true :=
  case7Coordinates_of_block 13 44 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 13) 48 4 = true :=
  case7Coordinates_of_block 13 48 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 13) 52 4 = true :=
  case7Coordinates_of_block 13 52 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 13) 56 4 = true :=
  case7Coordinates_of_block 13 56 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 13) 60 4 = true :=
  case7Coordinates_of_block 13 60 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 13) 64 4 = true :=
  case7Coordinates_of_block 13 64 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 13) 68 4 = true :=
  case7Coordinates_of_block 13 68 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 13) 72 4 = true :=
  case7Coordinates_of_block 13 72 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 13) 76 4 = true :=
  case7Coordinates_of_block 13 76 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 13) 80 4 = true :=
  case7Coordinates_of_block 13 80 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 13) 84 4 = true :=
  case7Coordinates_of_block 13 84 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 13) 88 4 = true :=
  case7Coordinates_of_block 13 88 4 case7Block13FastCheck (by decide)

theorem case7Block13CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 4 4 case7Block13CoordChunk0 case7Block13CoordChunk1

theorem case7Block13CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 8 4 case7Block13CoordinatesPrefix8 case7Block13CoordChunk2

theorem case7Block13CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 12 4 case7Block13CoordinatesPrefix12 case7Block13CoordChunk3

theorem case7Block13CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 16 4 case7Block13CoordinatesPrefix16 case7Block13CoordChunk4

theorem case7Block13CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 20 4 case7Block13CoordinatesPrefix20 case7Block13CoordChunk5

theorem case7Block13CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 24 4 case7Block13CoordinatesPrefix24 case7Block13CoordChunk6

theorem case7Block13CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 28 4 case7Block13CoordinatesPrefix28 case7Block13CoordChunk7

theorem case7Block13CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 32 4 case7Block13CoordinatesPrefix32 case7Block13CoordChunk8

theorem case7Block13CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 36 4 case7Block13CoordinatesPrefix36 case7Block13CoordChunk9

theorem case7Block13CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 40 4 case7Block13CoordinatesPrefix40 case7Block13CoordChunk10

theorem case7Block13CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 44 4 case7Block13CoordinatesPrefix44 case7Block13CoordChunk11

theorem case7Block13CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 48 4 case7Block13CoordinatesPrefix48 case7Block13CoordChunk12

theorem case7Block13CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 52 4 case7Block13CoordinatesPrefix52 case7Block13CoordChunk13

theorem case7Block13CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 56 4 case7Block13CoordinatesPrefix56 case7Block13CoordChunk14

theorem case7Block13CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 60 4 case7Block13CoordinatesPrefix60 case7Block13CoordChunk15

theorem case7Block13CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 64 4 case7Block13CoordinatesPrefix64 case7Block13CoordChunk16

theorem case7Block13CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 68 4 case7Block13CoordinatesPrefix68 case7Block13CoordChunk17

theorem case7Block13CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 72 4 case7Block13CoordinatesPrefix72 case7Block13CoordChunk18

theorem case7Block13CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 76 4 case7Block13CoordinatesPrefix76 case7Block13CoordChunk19

theorem case7Block13CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 80 4 case7Block13CoordinatesPrefix80 case7Block13CoordChunk20

theorem case7Block13CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 84 4 case7Block13CoordinatesPrefix84 case7Block13CoordChunk21

theorem case7Block13Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 13) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 13) 0 88 4 case7Block13CoordinatesPrefix88 case7Block13CoordChunk22

theorem case7Block13CacheLength :
    (case7LookupBlock case7BlockCache 13).length = 92 := by decide

theorem case7BlockChunk13 : case7RangeCheck case7BlockOk 13 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 13 case7Block13CacheLength case7Block13Coordinates)

private theorem case7Block14FastCheck : case7BlockOk 14 = true :=
  case7FastBlock_sound 14 (by decide +kernel)

theorem case7Block14CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 4 = true :=
  case7Coordinates_of_block 14 0 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 14) 4 4 = true :=
  case7Coordinates_of_block 14 4 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 14) 8 4 = true :=
  case7Coordinates_of_block 14 8 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 14) 12 4 = true :=
  case7Coordinates_of_block 14 12 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 14) 16 4 = true :=
  case7Coordinates_of_block 14 16 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 14) 20 4 = true :=
  case7Coordinates_of_block 14 20 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 14) 24 4 = true :=
  case7Coordinates_of_block 14 24 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 14) 28 4 = true :=
  case7Coordinates_of_block 14 28 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 14) 32 4 = true :=
  case7Coordinates_of_block 14 32 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 14) 36 4 = true :=
  case7Coordinates_of_block 14 36 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 14) 40 4 = true :=
  case7Coordinates_of_block 14 40 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 14) 44 4 = true :=
  case7Coordinates_of_block 14 44 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 14) 48 4 = true :=
  case7Coordinates_of_block 14 48 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 14) 52 4 = true :=
  case7Coordinates_of_block 14 52 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 14) 56 4 = true :=
  case7Coordinates_of_block 14 56 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 14) 60 4 = true :=
  case7Coordinates_of_block 14 60 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 14) 64 4 = true :=
  case7Coordinates_of_block 14 64 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 14) 68 4 = true :=
  case7Coordinates_of_block 14 68 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 14) 72 4 = true :=
  case7Coordinates_of_block 14 72 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 14) 76 4 = true :=
  case7Coordinates_of_block 14 76 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 14) 80 4 = true :=
  case7Coordinates_of_block 14 80 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 14) 84 4 = true :=
  case7Coordinates_of_block 14 84 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 14) 88 4 = true :=
  case7Coordinates_of_block 14 88 4 case7Block14FastCheck (by decide)

theorem case7Block14CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 4 4 case7Block14CoordChunk0 case7Block14CoordChunk1

theorem case7Block14CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 8 4 case7Block14CoordinatesPrefix8 case7Block14CoordChunk2

theorem case7Block14CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 12 4 case7Block14CoordinatesPrefix12 case7Block14CoordChunk3

theorem case7Block14CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 16 4 case7Block14CoordinatesPrefix16 case7Block14CoordChunk4

theorem case7Block14CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 20 4 case7Block14CoordinatesPrefix20 case7Block14CoordChunk5

theorem case7Block14CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 24 4 case7Block14CoordinatesPrefix24 case7Block14CoordChunk6

theorem case7Block14CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 28 4 case7Block14CoordinatesPrefix28 case7Block14CoordChunk7

theorem case7Block14CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 32 4 case7Block14CoordinatesPrefix32 case7Block14CoordChunk8

theorem case7Block14CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 36 4 case7Block14CoordinatesPrefix36 case7Block14CoordChunk9

theorem case7Block14CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 40 4 case7Block14CoordinatesPrefix40 case7Block14CoordChunk10

theorem case7Block14CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 44 4 case7Block14CoordinatesPrefix44 case7Block14CoordChunk11

theorem case7Block14CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 48 4 case7Block14CoordinatesPrefix48 case7Block14CoordChunk12

theorem case7Block14CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 52 4 case7Block14CoordinatesPrefix52 case7Block14CoordChunk13

theorem case7Block14CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 56 4 case7Block14CoordinatesPrefix56 case7Block14CoordChunk14

theorem case7Block14CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 60 4 case7Block14CoordinatesPrefix60 case7Block14CoordChunk15

theorem case7Block14CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 64 4 case7Block14CoordinatesPrefix64 case7Block14CoordChunk16

theorem case7Block14CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 68 4 case7Block14CoordinatesPrefix68 case7Block14CoordChunk17

theorem case7Block14CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 72 4 case7Block14CoordinatesPrefix72 case7Block14CoordChunk18

theorem case7Block14CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 76 4 case7Block14CoordinatesPrefix76 case7Block14CoordChunk19

theorem case7Block14CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 80 4 case7Block14CoordinatesPrefix80 case7Block14CoordChunk20

theorem case7Block14CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 84 4 case7Block14CoordinatesPrefix84 case7Block14CoordChunk21

theorem case7Block14Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 14) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 14) 0 88 4 case7Block14CoordinatesPrefix88 case7Block14CoordChunk22

theorem case7Block14CacheLength :
    (case7LookupBlock case7BlockCache 14).length = 92 := by decide

theorem case7BlockChunk14 : case7RangeCheck case7BlockOk 14 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 14 case7Block14CacheLength case7Block14Coordinates)

private theorem case7Block15FastCheck : case7BlockOk 15 = true :=
  case7FastBlock_sound 15 (by decide +kernel)

theorem case7Block15CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 4 = true :=
  case7Coordinates_of_block 15 0 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 15) 4 4 = true :=
  case7Coordinates_of_block 15 4 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 15) 8 4 = true :=
  case7Coordinates_of_block 15 8 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 15) 12 4 = true :=
  case7Coordinates_of_block 15 12 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 15) 16 4 = true :=
  case7Coordinates_of_block 15 16 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 15) 20 4 = true :=
  case7Coordinates_of_block 15 20 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 15) 24 4 = true :=
  case7Coordinates_of_block 15 24 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 15) 28 4 = true :=
  case7Coordinates_of_block 15 28 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 15) 32 4 = true :=
  case7Coordinates_of_block 15 32 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 15) 36 4 = true :=
  case7Coordinates_of_block 15 36 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 15) 40 4 = true :=
  case7Coordinates_of_block 15 40 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 15) 44 4 = true :=
  case7Coordinates_of_block 15 44 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 15) 48 4 = true :=
  case7Coordinates_of_block 15 48 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 15) 52 4 = true :=
  case7Coordinates_of_block 15 52 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 15) 56 4 = true :=
  case7Coordinates_of_block 15 56 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 15) 60 4 = true :=
  case7Coordinates_of_block 15 60 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 15) 64 4 = true :=
  case7Coordinates_of_block 15 64 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 15) 68 4 = true :=
  case7Coordinates_of_block 15 68 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 15) 72 4 = true :=
  case7Coordinates_of_block 15 72 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 15) 76 4 = true :=
  case7Coordinates_of_block 15 76 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 15) 80 4 = true :=
  case7Coordinates_of_block 15 80 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 15) 84 4 = true :=
  case7Coordinates_of_block 15 84 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 15) 88 4 = true :=
  case7Coordinates_of_block 15 88 4 case7Block15FastCheck (by decide)

theorem case7Block15CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 4 4 case7Block15CoordChunk0 case7Block15CoordChunk1

theorem case7Block15CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 8 4 case7Block15CoordinatesPrefix8 case7Block15CoordChunk2

theorem case7Block15CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 12 4 case7Block15CoordinatesPrefix12 case7Block15CoordChunk3

theorem case7Block15CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 16 4 case7Block15CoordinatesPrefix16 case7Block15CoordChunk4

theorem case7Block15CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 20 4 case7Block15CoordinatesPrefix20 case7Block15CoordChunk5

theorem case7Block15CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 24 4 case7Block15CoordinatesPrefix24 case7Block15CoordChunk6

theorem case7Block15CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 28 4 case7Block15CoordinatesPrefix28 case7Block15CoordChunk7

theorem case7Block15CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 32 4 case7Block15CoordinatesPrefix32 case7Block15CoordChunk8

theorem case7Block15CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 36 4 case7Block15CoordinatesPrefix36 case7Block15CoordChunk9

theorem case7Block15CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 40 4 case7Block15CoordinatesPrefix40 case7Block15CoordChunk10

theorem case7Block15CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 44 4 case7Block15CoordinatesPrefix44 case7Block15CoordChunk11

theorem case7Block15CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 48 4 case7Block15CoordinatesPrefix48 case7Block15CoordChunk12

theorem case7Block15CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 52 4 case7Block15CoordinatesPrefix52 case7Block15CoordChunk13

theorem case7Block15CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 56 4 case7Block15CoordinatesPrefix56 case7Block15CoordChunk14

theorem case7Block15CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 60 4 case7Block15CoordinatesPrefix60 case7Block15CoordChunk15

theorem case7Block15CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 64 4 case7Block15CoordinatesPrefix64 case7Block15CoordChunk16

theorem case7Block15CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 68 4 case7Block15CoordinatesPrefix68 case7Block15CoordChunk17

theorem case7Block15CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 72 4 case7Block15CoordinatesPrefix72 case7Block15CoordChunk18

theorem case7Block15CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 76 4 case7Block15CoordinatesPrefix76 case7Block15CoordChunk19

theorem case7Block15CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 80 4 case7Block15CoordinatesPrefix80 case7Block15CoordChunk20

theorem case7Block15CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 84 4 case7Block15CoordinatesPrefix84 case7Block15CoordChunk21

theorem case7Block15Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 15) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 15) 0 88 4 case7Block15CoordinatesPrefix88 case7Block15CoordChunk22

theorem case7Block15CacheLength :
    (case7LookupBlock case7BlockCache 15).length = 92 := by decide

theorem case7BlockChunk15 : case7RangeCheck case7BlockOk 15 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 15 case7Block15CacheLength case7Block15Coordinates)

private theorem case7Block16FastCheck : case7BlockOk 16 = true :=
  case7FastBlock_sound 16 (by decide +kernel)

theorem case7Block16CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 4 = true :=
  case7Coordinates_of_block 16 0 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 16) 4 4 = true :=
  case7Coordinates_of_block 16 4 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 16) 8 4 = true :=
  case7Coordinates_of_block 16 8 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 16) 12 4 = true :=
  case7Coordinates_of_block 16 12 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 16) 16 4 = true :=
  case7Coordinates_of_block 16 16 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 16) 20 4 = true :=
  case7Coordinates_of_block 16 20 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 16) 24 4 = true :=
  case7Coordinates_of_block 16 24 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 16) 28 4 = true :=
  case7Coordinates_of_block 16 28 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 16) 32 4 = true :=
  case7Coordinates_of_block 16 32 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 16) 36 4 = true :=
  case7Coordinates_of_block 16 36 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 16) 40 4 = true :=
  case7Coordinates_of_block 16 40 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 16) 44 4 = true :=
  case7Coordinates_of_block 16 44 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 16) 48 4 = true :=
  case7Coordinates_of_block 16 48 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 16) 52 4 = true :=
  case7Coordinates_of_block 16 52 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 16) 56 4 = true :=
  case7Coordinates_of_block 16 56 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 16) 60 4 = true :=
  case7Coordinates_of_block 16 60 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 16) 64 4 = true :=
  case7Coordinates_of_block 16 64 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 16) 68 4 = true :=
  case7Coordinates_of_block 16 68 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 16) 72 4 = true :=
  case7Coordinates_of_block 16 72 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 16) 76 4 = true :=
  case7Coordinates_of_block 16 76 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 16) 80 4 = true :=
  case7Coordinates_of_block 16 80 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 16) 84 4 = true :=
  case7Coordinates_of_block 16 84 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 16) 88 4 = true :=
  case7Coordinates_of_block 16 88 4 case7Block16FastCheck (by decide)

theorem case7Block16CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 4 4 case7Block16CoordChunk0 case7Block16CoordChunk1

theorem case7Block16CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 8 4 case7Block16CoordinatesPrefix8 case7Block16CoordChunk2

theorem case7Block16CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 12 4 case7Block16CoordinatesPrefix12 case7Block16CoordChunk3

theorem case7Block16CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 16 4 case7Block16CoordinatesPrefix16 case7Block16CoordChunk4

theorem case7Block16CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 20 4 case7Block16CoordinatesPrefix20 case7Block16CoordChunk5

theorem case7Block16CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 24 4 case7Block16CoordinatesPrefix24 case7Block16CoordChunk6

theorem case7Block16CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 28 4 case7Block16CoordinatesPrefix28 case7Block16CoordChunk7

theorem case7Block16CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 32 4 case7Block16CoordinatesPrefix32 case7Block16CoordChunk8

theorem case7Block16CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 36 4 case7Block16CoordinatesPrefix36 case7Block16CoordChunk9

theorem case7Block16CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 40 4 case7Block16CoordinatesPrefix40 case7Block16CoordChunk10

theorem case7Block16CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 44 4 case7Block16CoordinatesPrefix44 case7Block16CoordChunk11

theorem case7Block16CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 48 4 case7Block16CoordinatesPrefix48 case7Block16CoordChunk12

theorem case7Block16CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 52 4 case7Block16CoordinatesPrefix52 case7Block16CoordChunk13

theorem case7Block16CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 56 4 case7Block16CoordinatesPrefix56 case7Block16CoordChunk14

theorem case7Block16CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 60 4 case7Block16CoordinatesPrefix60 case7Block16CoordChunk15

theorem case7Block16CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 64 4 case7Block16CoordinatesPrefix64 case7Block16CoordChunk16

theorem case7Block16CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 68 4 case7Block16CoordinatesPrefix68 case7Block16CoordChunk17

theorem case7Block16CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 72 4 case7Block16CoordinatesPrefix72 case7Block16CoordChunk18

theorem case7Block16CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 76 4 case7Block16CoordinatesPrefix76 case7Block16CoordChunk19

theorem case7Block16CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 80 4 case7Block16CoordinatesPrefix80 case7Block16CoordChunk20

theorem case7Block16CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 84 4 case7Block16CoordinatesPrefix84 case7Block16CoordChunk21

theorem case7Block16Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 16) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 16) 0 88 4 case7Block16CoordinatesPrefix88 case7Block16CoordChunk22

theorem case7Block16CacheLength :
    (case7LookupBlock case7BlockCache 16).length = 92 := by decide

theorem case7BlockChunk16 : case7RangeCheck case7BlockOk 16 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 16 case7Block16CacheLength case7Block16Coordinates)

private theorem case7Block17FastCheck : case7BlockOk 17 = true :=
  case7FastBlock_sound 17 (by decide +kernel)

theorem case7Block17CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 4 = true :=
  case7Coordinates_of_block 17 0 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 17) 4 4 = true :=
  case7Coordinates_of_block 17 4 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 17) 8 4 = true :=
  case7Coordinates_of_block 17 8 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 17) 12 4 = true :=
  case7Coordinates_of_block 17 12 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 17) 16 4 = true :=
  case7Coordinates_of_block 17 16 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 17) 20 4 = true :=
  case7Coordinates_of_block 17 20 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 17) 24 4 = true :=
  case7Coordinates_of_block 17 24 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 17) 28 4 = true :=
  case7Coordinates_of_block 17 28 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 17) 32 4 = true :=
  case7Coordinates_of_block 17 32 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 17) 36 4 = true :=
  case7Coordinates_of_block 17 36 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 17) 40 4 = true :=
  case7Coordinates_of_block 17 40 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 17) 44 4 = true :=
  case7Coordinates_of_block 17 44 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 17) 48 4 = true :=
  case7Coordinates_of_block 17 48 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 17) 52 4 = true :=
  case7Coordinates_of_block 17 52 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 17) 56 4 = true :=
  case7Coordinates_of_block 17 56 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 17) 60 4 = true :=
  case7Coordinates_of_block 17 60 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 17) 64 4 = true :=
  case7Coordinates_of_block 17 64 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 17) 68 4 = true :=
  case7Coordinates_of_block 17 68 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 17) 72 4 = true :=
  case7Coordinates_of_block 17 72 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 17) 76 4 = true :=
  case7Coordinates_of_block 17 76 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 17) 80 4 = true :=
  case7Coordinates_of_block 17 80 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 17) 84 4 = true :=
  case7Coordinates_of_block 17 84 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 17) 88 4 = true :=
  case7Coordinates_of_block 17 88 4 case7Block17FastCheck (by decide)

theorem case7Block17CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 4 4 case7Block17CoordChunk0 case7Block17CoordChunk1

theorem case7Block17CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 8 4 case7Block17CoordinatesPrefix8 case7Block17CoordChunk2

theorem case7Block17CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 12 4 case7Block17CoordinatesPrefix12 case7Block17CoordChunk3

theorem case7Block17CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 16 4 case7Block17CoordinatesPrefix16 case7Block17CoordChunk4

theorem case7Block17CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 20 4 case7Block17CoordinatesPrefix20 case7Block17CoordChunk5

theorem case7Block17CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 24 4 case7Block17CoordinatesPrefix24 case7Block17CoordChunk6

theorem case7Block17CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 28 4 case7Block17CoordinatesPrefix28 case7Block17CoordChunk7

theorem case7Block17CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 32 4 case7Block17CoordinatesPrefix32 case7Block17CoordChunk8

theorem case7Block17CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 36 4 case7Block17CoordinatesPrefix36 case7Block17CoordChunk9

theorem case7Block17CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 40 4 case7Block17CoordinatesPrefix40 case7Block17CoordChunk10

theorem case7Block17CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 44 4 case7Block17CoordinatesPrefix44 case7Block17CoordChunk11

theorem case7Block17CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 48 4 case7Block17CoordinatesPrefix48 case7Block17CoordChunk12

theorem case7Block17CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 52 4 case7Block17CoordinatesPrefix52 case7Block17CoordChunk13

theorem case7Block17CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 56 4 case7Block17CoordinatesPrefix56 case7Block17CoordChunk14

theorem case7Block17CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 60 4 case7Block17CoordinatesPrefix60 case7Block17CoordChunk15

theorem case7Block17CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 64 4 case7Block17CoordinatesPrefix64 case7Block17CoordChunk16

theorem case7Block17CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 68 4 case7Block17CoordinatesPrefix68 case7Block17CoordChunk17

theorem case7Block17CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 72 4 case7Block17CoordinatesPrefix72 case7Block17CoordChunk18

theorem case7Block17CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 76 4 case7Block17CoordinatesPrefix76 case7Block17CoordChunk19

theorem case7Block17CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 80 4 case7Block17CoordinatesPrefix80 case7Block17CoordChunk20

theorem case7Block17CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 84 4 case7Block17CoordinatesPrefix84 case7Block17CoordChunk21

theorem case7Block17Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 17) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 17) 0 88 4 case7Block17CoordinatesPrefix88 case7Block17CoordChunk22

theorem case7Block17CacheLength :
    (case7LookupBlock case7BlockCache 17).length = 92 := by decide

theorem case7BlockChunk17 : case7RangeCheck case7BlockOk 17 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 17 case7Block17CacheLength case7Block17Coordinates)

private theorem case7Block18FastCheck : case7BlockOk 18 = true :=
  case7FastBlock_sound 18 (by decide +kernel)

theorem case7Block18CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 4 = true :=
  case7Coordinates_of_block 18 0 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 18) 4 4 = true :=
  case7Coordinates_of_block 18 4 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 18) 8 4 = true :=
  case7Coordinates_of_block 18 8 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 18) 12 4 = true :=
  case7Coordinates_of_block 18 12 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 18) 16 4 = true :=
  case7Coordinates_of_block 18 16 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 18) 20 4 = true :=
  case7Coordinates_of_block 18 20 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 18) 24 4 = true :=
  case7Coordinates_of_block 18 24 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 18) 28 4 = true :=
  case7Coordinates_of_block 18 28 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 18) 32 4 = true :=
  case7Coordinates_of_block 18 32 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 18) 36 4 = true :=
  case7Coordinates_of_block 18 36 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 18) 40 4 = true :=
  case7Coordinates_of_block 18 40 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 18) 44 4 = true :=
  case7Coordinates_of_block 18 44 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 18) 48 4 = true :=
  case7Coordinates_of_block 18 48 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 18) 52 4 = true :=
  case7Coordinates_of_block 18 52 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 18) 56 4 = true :=
  case7Coordinates_of_block 18 56 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 18) 60 4 = true :=
  case7Coordinates_of_block 18 60 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 18) 64 4 = true :=
  case7Coordinates_of_block 18 64 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 18) 68 4 = true :=
  case7Coordinates_of_block 18 68 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 18) 72 4 = true :=
  case7Coordinates_of_block 18 72 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 18) 76 4 = true :=
  case7Coordinates_of_block 18 76 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 18) 80 4 = true :=
  case7Coordinates_of_block 18 80 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 18) 84 4 = true :=
  case7Coordinates_of_block 18 84 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 18) 88 4 = true :=
  case7Coordinates_of_block 18 88 4 case7Block18FastCheck (by decide)

theorem case7Block18CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 4 4 case7Block18CoordChunk0 case7Block18CoordChunk1

theorem case7Block18CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 8 4 case7Block18CoordinatesPrefix8 case7Block18CoordChunk2

theorem case7Block18CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 12 4 case7Block18CoordinatesPrefix12 case7Block18CoordChunk3

theorem case7Block18CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 16 4 case7Block18CoordinatesPrefix16 case7Block18CoordChunk4

theorem case7Block18CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 20 4 case7Block18CoordinatesPrefix20 case7Block18CoordChunk5

theorem case7Block18CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 24 4 case7Block18CoordinatesPrefix24 case7Block18CoordChunk6

theorem case7Block18CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 28 4 case7Block18CoordinatesPrefix28 case7Block18CoordChunk7

theorem case7Block18CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 32 4 case7Block18CoordinatesPrefix32 case7Block18CoordChunk8

theorem case7Block18CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 36 4 case7Block18CoordinatesPrefix36 case7Block18CoordChunk9

theorem case7Block18CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 40 4 case7Block18CoordinatesPrefix40 case7Block18CoordChunk10

theorem case7Block18CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 44 4 case7Block18CoordinatesPrefix44 case7Block18CoordChunk11

theorem case7Block18CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 48 4 case7Block18CoordinatesPrefix48 case7Block18CoordChunk12

theorem case7Block18CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 52 4 case7Block18CoordinatesPrefix52 case7Block18CoordChunk13

theorem case7Block18CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 56 4 case7Block18CoordinatesPrefix56 case7Block18CoordChunk14

theorem case7Block18CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 60 4 case7Block18CoordinatesPrefix60 case7Block18CoordChunk15

theorem case7Block18CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 64 4 case7Block18CoordinatesPrefix64 case7Block18CoordChunk16

theorem case7Block18CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 68 4 case7Block18CoordinatesPrefix68 case7Block18CoordChunk17

theorem case7Block18CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 72 4 case7Block18CoordinatesPrefix72 case7Block18CoordChunk18

theorem case7Block18CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 76 4 case7Block18CoordinatesPrefix76 case7Block18CoordChunk19

theorem case7Block18CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 80 4 case7Block18CoordinatesPrefix80 case7Block18CoordChunk20

theorem case7Block18CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 84 4 case7Block18CoordinatesPrefix84 case7Block18CoordChunk21

theorem case7Block18Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 18) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 18) 0 88 4 case7Block18CoordinatesPrefix88 case7Block18CoordChunk22

theorem case7Block18CacheLength :
    (case7LookupBlock case7BlockCache 18).length = 92 := by decide

theorem case7BlockChunk18 : case7RangeCheck case7BlockOk 18 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 18 case7Block18CacheLength case7Block18Coordinates)

private theorem case7Block19FastCheck : case7BlockOk 19 = true :=
  case7FastBlock_sound 19 (by decide +kernel)

theorem case7Block19CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 4 = true :=
  case7Coordinates_of_block 19 0 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 19) 4 4 = true :=
  case7Coordinates_of_block 19 4 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 19) 8 4 = true :=
  case7Coordinates_of_block 19 8 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 19) 12 4 = true :=
  case7Coordinates_of_block 19 12 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 19) 16 4 = true :=
  case7Coordinates_of_block 19 16 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 19) 20 4 = true :=
  case7Coordinates_of_block 19 20 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 19) 24 4 = true :=
  case7Coordinates_of_block 19 24 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 19) 28 4 = true :=
  case7Coordinates_of_block 19 28 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 19) 32 4 = true :=
  case7Coordinates_of_block 19 32 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 19) 36 4 = true :=
  case7Coordinates_of_block 19 36 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 19) 40 4 = true :=
  case7Coordinates_of_block 19 40 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 19) 44 4 = true :=
  case7Coordinates_of_block 19 44 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 19) 48 4 = true :=
  case7Coordinates_of_block 19 48 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 19) 52 4 = true :=
  case7Coordinates_of_block 19 52 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 19) 56 4 = true :=
  case7Coordinates_of_block 19 56 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 19) 60 4 = true :=
  case7Coordinates_of_block 19 60 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 19) 64 4 = true :=
  case7Coordinates_of_block 19 64 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 19) 68 4 = true :=
  case7Coordinates_of_block 19 68 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 19) 72 4 = true :=
  case7Coordinates_of_block 19 72 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 19) 76 4 = true :=
  case7Coordinates_of_block 19 76 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 19) 80 4 = true :=
  case7Coordinates_of_block 19 80 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 19) 84 4 = true :=
  case7Coordinates_of_block 19 84 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 19) 88 4 = true :=
  case7Coordinates_of_block 19 88 4 case7Block19FastCheck (by decide)

theorem case7Block19CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 4 4 case7Block19CoordChunk0 case7Block19CoordChunk1

theorem case7Block19CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 8 4 case7Block19CoordinatesPrefix8 case7Block19CoordChunk2

theorem case7Block19CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 12 4 case7Block19CoordinatesPrefix12 case7Block19CoordChunk3

theorem case7Block19CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 16 4 case7Block19CoordinatesPrefix16 case7Block19CoordChunk4

theorem case7Block19CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 20 4 case7Block19CoordinatesPrefix20 case7Block19CoordChunk5

theorem case7Block19CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 24 4 case7Block19CoordinatesPrefix24 case7Block19CoordChunk6

theorem case7Block19CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 28 4 case7Block19CoordinatesPrefix28 case7Block19CoordChunk7

theorem case7Block19CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 32 4 case7Block19CoordinatesPrefix32 case7Block19CoordChunk8

theorem case7Block19CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 36 4 case7Block19CoordinatesPrefix36 case7Block19CoordChunk9

theorem case7Block19CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 40 4 case7Block19CoordinatesPrefix40 case7Block19CoordChunk10

theorem case7Block19CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 44 4 case7Block19CoordinatesPrefix44 case7Block19CoordChunk11

theorem case7Block19CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 48 4 case7Block19CoordinatesPrefix48 case7Block19CoordChunk12

theorem case7Block19CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 52 4 case7Block19CoordinatesPrefix52 case7Block19CoordChunk13

theorem case7Block19CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 56 4 case7Block19CoordinatesPrefix56 case7Block19CoordChunk14

theorem case7Block19CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 60 4 case7Block19CoordinatesPrefix60 case7Block19CoordChunk15

theorem case7Block19CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 64 4 case7Block19CoordinatesPrefix64 case7Block19CoordChunk16

theorem case7Block19CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 68 4 case7Block19CoordinatesPrefix68 case7Block19CoordChunk17

theorem case7Block19CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 72 4 case7Block19CoordinatesPrefix72 case7Block19CoordChunk18

theorem case7Block19CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 76 4 case7Block19CoordinatesPrefix76 case7Block19CoordChunk19

theorem case7Block19CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 80 4 case7Block19CoordinatesPrefix80 case7Block19CoordChunk20

theorem case7Block19CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 84 4 case7Block19CoordinatesPrefix84 case7Block19CoordChunk21

theorem case7Block19Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 19) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 19) 0 88 4 case7Block19CoordinatesPrefix88 case7Block19CoordChunk22

theorem case7Block19CacheLength :
    (case7LookupBlock case7BlockCache 19).length = 92 := by decide

theorem case7BlockChunk19 : case7RangeCheck case7BlockOk 19 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 19 case7Block19CacheLength case7Block19Coordinates)

end Conjectures.Erdos.P931.FourThree
