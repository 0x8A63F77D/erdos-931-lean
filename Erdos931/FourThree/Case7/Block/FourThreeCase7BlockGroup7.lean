module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block70FastCheck : case7BlockOk 70 = true :=
  case7FastBlock_sound 70 (by decide +kernel)

theorem case7Block70CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 4 = true :=
  case7Coordinates_of_block 70 0 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 70) 4 4 = true :=
  case7Coordinates_of_block 70 4 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 70) 8 4 = true :=
  case7Coordinates_of_block 70 8 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 70) 12 4 = true :=
  case7Coordinates_of_block 70 12 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 70) 16 4 = true :=
  case7Coordinates_of_block 70 16 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 70) 20 4 = true :=
  case7Coordinates_of_block 70 20 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 70) 24 4 = true :=
  case7Coordinates_of_block 70 24 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 70) 28 4 = true :=
  case7Coordinates_of_block 70 28 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 70) 32 4 = true :=
  case7Coordinates_of_block 70 32 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 70) 36 4 = true :=
  case7Coordinates_of_block 70 36 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 70) 40 4 = true :=
  case7Coordinates_of_block 70 40 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 70) 44 4 = true :=
  case7Coordinates_of_block 70 44 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 70) 48 4 = true :=
  case7Coordinates_of_block 70 48 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 70) 52 4 = true :=
  case7Coordinates_of_block 70 52 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 70) 56 4 = true :=
  case7Coordinates_of_block 70 56 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 70) 60 4 = true :=
  case7Coordinates_of_block 70 60 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 70) 64 4 = true :=
  case7Coordinates_of_block 70 64 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 70) 68 4 = true :=
  case7Coordinates_of_block 70 68 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 70) 72 4 = true :=
  case7Coordinates_of_block 70 72 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 70) 76 4 = true :=
  case7Coordinates_of_block 70 76 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 70) 80 4 = true :=
  case7Coordinates_of_block 70 80 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 70) 84 4 = true :=
  case7Coordinates_of_block 70 84 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 70) 88 4 = true :=
  case7Coordinates_of_block 70 88 4 case7Block70FastCheck (by decide)

theorem case7Block70CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 4 4 case7Block70CoordChunk0 case7Block70CoordChunk1

theorem case7Block70CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 8 4 case7Block70CoordinatesPrefix8 case7Block70CoordChunk2

theorem case7Block70CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 12 4 case7Block70CoordinatesPrefix12 case7Block70CoordChunk3

theorem case7Block70CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 16 4 case7Block70CoordinatesPrefix16 case7Block70CoordChunk4

theorem case7Block70CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 20 4 case7Block70CoordinatesPrefix20 case7Block70CoordChunk5

theorem case7Block70CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 24 4 case7Block70CoordinatesPrefix24 case7Block70CoordChunk6

theorem case7Block70CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 28 4 case7Block70CoordinatesPrefix28 case7Block70CoordChunk7

theorem case7Block70CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 32 4 case7Block70CoordinatesPrefix32 case7Block70CoordChunk8

theorem case7Block70CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 36 4 case7Block70CoordinatesPrefix36 case7Block70CoordChunk9

theorem case7Block70CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 40 4 case7Block70CoordinatesPrefix40 case7Block70CoordChunk10

theorem case7Block70CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 44 4 case7Block70CoordinatesPrefix44 case7Block70CoordChunk11

theorem case7Block70CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 48 4 case7Block70CoordinatesPrefix48 case7Block70CoordChunk12

theorem case7Block70CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 52 4 case7Block70CoordinatesPrefix52 case7Block70CoordChunk13

theorem case7Block70CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 56 4 case7Block70CoordinatesPrefix56 case7Block70CoordChunk14

theorem case7Block70CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 60 4 case7Block70CoordinatesPrefix60 case7Block70CoordChunk15

theorem case7Block70CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 64 4 case7Block70CoordinatesPrefix64 case7Block70CoordChunk16

theorem case7Block70CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 68 4 case7Block70CoordinatesPrefix68 case7Block70CoordChunk17

theorem case7Block70CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 72 4 case7Block70CoordinatesPrefix72 case7Block70CoordChunk18

theorem case7Block70CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 76 4 case7Block70CoordinatesPrefix76 case7Block70CoordChunk19

theorem case7Block70CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 80 4 case7Block70CoordinatesPrefix80 case7Block70CoordChunk20

theorem case7Block70CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 84 4 case7Block70CoordinatesPrefix84 case7Block70CoordChunk21

theorem case7Block70Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 70) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 70) 0 88 4 case7Block70CoordinatesPrefix88 case7Block70CoordChunk22

theorem case7Block70CacheLength :
    (case7LookupBlock case7BlockCache 70).length = 92 := by decide

theorem case7BlockChunk70 : case7RangeCheck case7BlockOk 70 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 70 case7Block70CacheLength case7Block70Coordinates)

private theorem case7Block71FastCheck : case7BlockOk 71 = true :=
  case7FastBlock_sound 71 (by decide +kernel)

theorem case7Block71CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 4 = true :=
  case7Coordinates_of_block 71 0 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 71) 4 4 = true :=
  case7Coordinates_of_block 71 4 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 71) 8 4 = true :=
  case7Coordinates_of_block 71 8 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 71) 12 4 = true :=
  case7Coordinates_of_block 71 12 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 71) 16 4 = true :=
  case7Coordinates_of_block 71 16 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 71) 20 4 = true :=
  case7Coordinates_of_block 71 20 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 71) 24 4 = true :=
  case7Coordinates_of_block 71 24 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 71) 28 4 = true :=
  case7Coordinates_of_block 71 28 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 71) 32 4 = true :=
  case7Coordinates_of_block 71 32 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 71) 36 4 = true :=
  case7Coordinates_of_block 71 36 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 71) 40 4 = true :=
  case7Coordinates_of_block 71 40 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 71) 44 4 = true :=
  case7Coordinates_of_block 71 44 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 71) 48 4 = true :=
  case7Coordinates_of_block 71 48 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 71) 52 4 = true :=
  case7Coordinates_of_block 71 52 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 71) 56 4 = true :=
  case7Coordinates_of_block 71 56 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 71) 60 4 = true :=
  case7Coordinates_of_block 71 60 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 71) 64 4 = true :=
  case7Coordinates_of_block 71 64 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 71) 68 4 = true :=
  case7Coordinates_of_block 71 68 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 71) 72 4 = true :=
  case7Coordinates_of_block 71 72 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 71) 76 4 = true :=
  case7Coordinates_of_block 71 76 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 71) 80 4 = true :=
  case7Coordinates_of_block 71 80 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 71) 84 4 = true :=
  case7Coordinates_of_block 71 84 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 71) 88 4 = true :=
  case7Coordinates_of_block 71 88 4 case7Block71FastCheck (by decide)

theorem case7Block71CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 4 4 case7Block71CoordChunk0 case7Block71CoordChunk1

theorem case7Block71CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 8 4 case7Block71CoordinatesPrefix8 case7Block71CoordChunk2

theorem case7Block71CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 12 4 case7Block71CoordinatesPrefix12 case7Block71CoordChunk3

theorem case7Block71CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 16 4 case7Block71CoordinatesPrefix16 case7Block71CoordChunk4

theorem case7Block71CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 20 4 case7Block71CoordinatesPrefix20 case7Block71CoordChunk5

theorem case7Block71CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 24 4 case7Block71CoordinatesPrefix24 case7Block71CoordChunk6

theorem case7Block71CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 28 4 case7Block71CoordinatesPrefix28 case7Block71CoordChunk7

theorem case7Block71CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 32 4 case7Block71CoordinatesPrefix32 case7Block71CoordChunk8

theorem case7Block71CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 36 4 case7Block71CoordinatesPrefix36 case7Block71CoordChunk9

theorem case7Block71CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 40 4 case7Block71CoordinatesPrefix40 case7Block71CoordChunk10

theorem case7Block71CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 44 4 case7Block71CoordinatesPrefix44 case7Block71CoordChunk11

theorem case7Block71CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 48 4 case7Block71CoordinatesPrefix48 case7Block71CoordChunk12

theorem case7Block71CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 52 4 case7Block71CoordinatesPrefix52 case7Block71CoordChunk13

theorem case7Block71CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 56 4 case7Block71CoordinatesPrefix56 case7Block71CoordChunk14

theorem case7Block71CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 60 4 case7Block71CoordinatesPrefix60 case7Block71CoordChunk15

theorem case7Block71CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 64 4 case7Block71CoordinatesPrefix64 case7Block71CoordChunk16

theorem case7Block71CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 68 4 case7Block71CoordinatesPrefix68 case7Block71CoordChunk17

theorem case7Block71CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 72 4 case7Block71CoordinatesPrefix72 case7Block71CoordChunk18

theorem case7Block71CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 76 4 case7Block71CoordinatesPrefix76 case7Block71CoordChunk19

theorem case7Block71CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 80 4 case7Block71CoordinatesPrefix80 case7Block71CoordChunk20

theorem case7Block71CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 84 4 case7Block71CoordinatesPrefix84 case7Block71CoordChunk21

theorem case7Block71Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 71) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 71) 0 88 4 case7Block71CoordinatesPrefix88 case7Block71CoordChunk22

theorem case7Block71CacheLength :
    (case7LookupBlock case7BlockCache 71).length = 92 := by decide

theorem case7BlockChunk71 : case7RangeCheck case7BlockOk 71 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 71 case7Block71CacheLength case7Block71Coordinates)

private theorem case7Block72FastCheck : case7BlockOk 72 = true :=
  case7FastBlock_sound 72 (by decide +kernel)

theorem case7Block72CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 4 = true :=
  case7Coordinates_of_block 72 0 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 72) 4 4 = true :=
  case7Coordinates_of_block 72 4 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 72) 8 4 = true :=
  case7Coordinates_of_block 72 8 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 72) 12 4 = true :=
  case7Coordinates_of_block 72 12 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 72) 16 4 = true :=
  case7Coordinates_of_block 72 16 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 72) 20 4 = true :=
  case7Coordinates_of_block 72 20 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 72) 24 4 = true :=
  case7Coordinates_of_block 72 24 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 72) 28 4 = true :=
  case7Coordinates_of_block 72 28 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 72) 32 4 = true :=
  case7Coordinates_of_block 72 32 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 72) 36 4 = true :=
  case7Coordinates_of_block 72 36 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 72) 40 4 = true :=
  case7Coordinates_of_block 72 40 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 72) 44 4 = true :=
  case7Coordinates_of_block 72 44 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 72) 48 4 = true :=
  case7Coordinates_of_block 72 48 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 72) 52 4 = true :=
  case7Coordinates_of_block 72 52 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 72) 56 4 = true :=
  case7Coordinates_of_block 72 56 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 72) 60 4 = true :=
  case7Coordinates_of_block 72 60 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 72) 64 4 = true :=
  case7Coordinates_of_block 72 64 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 72) 68 4 = true :=
  case7Coordinates_of_block 72 68 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 72) 72 4 = true :=
  case7Coordinates_of_block 72 72 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 72) 76 4 = true :=
  case7Coordinates_of_block 72 76 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 72) 80 4 = true :=
  case7Coordinates_of_block 72 80 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 72) 84 4 = true :=
  case7Coordinates_of_block 72 84 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 72) 88 4 = true :=
  case7Coordinates_of_block 72 88 4 case7Block72FastCheck (by decide)

theorem case7Block72CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 4 4 case7Block72CoordChunk0 case7Block72CoordChunk1

theorem case7Block72CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 8 4 case7Block72CoordinatesPrefix8 case7Block72CoordChunk2

theorem case7Block72CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 12 4 case7Block72CoordinatesPrefix12 case7Block72CoordChunk3

theorem case7Block72CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 16 4 case7Block72CoordinatesPrefix16 case7Block72CoordChunk4

theorem case7Block72CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 20 4 case7Block72CoordinatesPrefix20 case7Block72CoordChunk5

theorem case7Block72CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 24 4 case7Block72CoordinatesPrefix24 case7Block72CoordChunk6

theorem case7Block72CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 28 4 case7Block72CoordinatesPrefix28 case7Block72CoordChunk7

theorem case7Block72CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 32 4 case7Block72CoordinatesPrefix32 case7Block72CoordChunk8

theorem case7Block72CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 36 4 case7Block72CoordinatesPrefix36 case7Block72CoordChunk9

theorem case7Block72CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 40 4 case7Block72CoordinatesPrefix40 case7Block72CoordChunk10

theorem case7Block72CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 44 4 case7Block72CoordinatesPrefix44 case7Block72CoordChunk11

theorem case7Block72CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 48 4 case7Block72CoordinatesPrefix48 case7Block72CoordChunk12

theorem case7Block72CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 52 4 case7Block72CoordinatesPrefix52 case7Block72CoordChunk13

theorem case7Block72CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 56 4 case7Block72CoordinatesPrefix56 case7Block72CoordChunk14

theorem case7Block72CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 60 4 case7Block72CoordinatesPrefix60 case7Block72CoordChunk15

theorem case7Block72CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 64 4 case7Block72CoordinatesPrefix64 case7Block72CoordChunk16

theorem case7Block72CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 68 4 case7Block72CoordinatesPrefix68 case7Block72CoordChunk17

theorem case7Block72CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 72 4 case7Block72CoordinatesPrefix72 case7Block72CoordChunk18

theorem case7Block72CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 76 4 case7Block72CoordinatesPrefix76 case7Block72CoordChunk19

theorem case7Block72CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 80 4 case7Block72CoordinatesPrefix80 case7Block72CoordChunk20

theorem case7Block72CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 84 4 case7Block72CoordinatesPrefix84 case7Block72CoordChunk21

theorem case7Block72Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 72) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 72) 0 88 4 case7Block72CoordinatesPrefix88 case7Block72CoordChunk22

theorem case7Block72CacheLength :
    (case7LookupBlock case7BlockCache 72).length = 92 := by decide

theorem case7BlockChunk72 : case7RangeCheck case7BlockOk 72 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 72 case7Block72CacheLength case7Block72Coordinates)

private theorem case7Block73FastCheck : case7BlockOk 73 = true :=
  case7FastBlock_sound 73 (by decide +kernel)

theorem case7Block73CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 4 = true :=
  case7Coordinates_of_block 73 0 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 73) 4 4 = true :=
  case7Coordinates_of_block 73 4 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 73) 8 4 = true :=
  case7Coordinates_of_block 73 8 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 73) 12 4 = true :=
  case7Coordinates_of_block 73 12 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 73) 16 4 = true :=
  case7Coordinates_of_block 73 16 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 73) 20 4 = true :=
  case7Coordinates_of_block 73 20 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 73) 24 4 = true :=
  case7Coordinates_of_block 73 24 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 73) 28 4 = true :=
  case7Coordinates_of_block 73 28 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 73) 32 4 = true :=
  case7Coordinates_of_block 73 32 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 73) 36 4 = true :=
  case7Coordinates_of_block 73 36 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 73) 40 4 = true :=
  case7Coordinates_of_block 73 40 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 73) 44 4 = true :=
  case7Coordinates_of_block 73 44 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 73) 48 4 = true :=
  case7Coordinates_of_block 73 48 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 73) 52 4 = true :=
  case7Coordinates_of_block 73 52 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 73) 56 4 = true :=
  case7Coordinates_of_block 73 56 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 73) 60 4 = true :=
  case7Coordinates_of_block 73 60 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 73) 64 4 = true :=
  case7Coordinates_of_block 73 64 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 73) 68 4 = true :=
  case7Coordinates_of_block 73 68 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 73) 72 4 = true :=
  case7Coordinates_of_block 73 72 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 73) 76 4 = true :=
  case7Coordinates_of_block 73 76 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 73) 80 4 = true :=
  case7Coordinates_of_block 73 80 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 73) 84 4 = true :=
  case7Coordinates_of_block 73 84 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 73) 88 4 = true :=
  case7Coordinates_of_block 73 88 4 case7Block73FastCheck (by decide)

theorem case7Block73CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 4 4 case7Block73CoordChunk0 case7Block73CoordChunk1

theorem case7Block73CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 8 4 case7Block73CoordinatesPrefix8 case7Block73CoordChunk2

theorem case7Block73CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 12 4 case7Block73CoordinatesPrefix12 case7Block73CoordChunk3

theorem case7Block73CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 16 4 case7Block73CoordinatesPrefix16 case7Block73CoordChunk4

theorem case7Block73CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 20 4 case7Block73CoordinatesPrefix20 case7Block73CoordChunk5

theorem case7Block73CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 24 4 case7Block73CoordinatesPrefix24 case7Block73CoordChunk6

theorem case7Block73CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 28 4 case7Block73CoordinatesPrefix28 case7Block73CoordChunk7

theorem case7Block73CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 32 4 case7Block73CoordinatesPrefix32 case7Block73CoordChunk8

theorem case7Block73CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 36 4 case7Block73CoordinatesPrefix36 case7Block73CoordChunk9

theorem case7Block73CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 40 4 case7Block73CoordinatesPrefix40 case7Block73CoordChunk10

theorem case7Block73CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 44 4 case7Block73CoordinatesPrefix44 case7Block73CoordChunk11

theorem case7Block73CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 48 4 case7Block73CoordinatesPrefix48 case7Block73CoordChunk12

theorem case7Block73CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 52 4 case7Block73CoordinatesPrefix52 case7Block73CoordChunk13

theorem case7Block73CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 56 4 case7Block73CoordinatesPrefix56 case7Block73CoordChunk14

theorem case7Block73CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 60 4 case7Block73CoordinatesPrefix60 case7Block73CoordChunk15

theorem case7Block73CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 64 4 case7Block73CoordinatesPrefix64 case7Block73CoordChunk16

theorem case7Block73CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 68 4 case7Block73CoordinatesPrefix68 case7Block73CoordChunk17

theorem case7Block73CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 72 4 case7Block73CoordinatesPrefix72 case7Block73CoordChunk18

theorem case7Block73CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 76 4 case7Block73CoordinatesPrefix76 case7Block73CoordChunk19

theorem case7Block73CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 80 4 case7Block73CoordinatesPrefix80 case7Block73CoordChunk20

theorem case7Block73CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 84 4 case7Block73CoordinatesPrefix84 case7Block73CoordChunk21

theorem case7Block73Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 73) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 73) 0 88 4 case7Block73CoordinatesPrefix88 case7Block73CoordChunk22

theorem case7Block73CacheLength :
    (case7LookupBlock case7BlockCache 73).length = 92 := by decide

theorem case7BlockChunk73 : case7RangeCheck case7BlockOk 73 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 73 case7Block73CacheLength case7Block73Coordinates)

private theorem case7Block74FastCheck : case7BlockOk 74 = true :=
  case7FastBlock_sound 74 (by decide +kernel)

theorem case7Block74CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 4 = true :=
  case7Coordinates_of_block 74 0 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 74) 4 4 = true :=
  case7Coordinates_of_block 74 4 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 74) 8 4 = true :=
  case7Coordinates_of_block 74 8 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 74) 12 4 = true :=
  case7Coordinates_of_block 74 12 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 74) 16 4 = true :=
  case7Coordinates_of_block 74 16 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 74) 20 4 = true :=
  case7Coordinates_of_block 74 20 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 74) 24 4 = true :=
  case7Coordinates_of_block 74 24 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 74) 28 4 = true :=
  case7Coordinates_of_block 74 28 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 74) 32 4 = true :=
  case7Coordinates_of_block 74 32 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 74) 36 4 = true :=
  case7Coordinates_of_block 74 36 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 74) 40 4 = true :=
  case7Coordinates_of_block 74 40 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 74) 44 4 = true :=
  case7Coordinates_of_block 74 44 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 74) 48 4 = true :=
  case7Coordinates_of_block 74 48 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 74) 52 4 = true :=
  case7Coordinates_of_block 74 52 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 74) 56 4 = true :=
  case7Coordinates_of_block 74 56 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 74) 60 4 = true :=
  case7Coordinates_of_block 74 60 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 74) 64 4 = true :=
  case7Coordinates_of_block 74 64 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 74) 68 4 = true :=
  case7Coordinates_of_block 74 68 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 74) 72 4 = true :=
  case7Coordinates_of_block 74 72 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 74) 76 4 = true :=
  case7Coordinates_of_block 74 76 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 74) 80 4 = true :=
  case7Coordinates_of_block 74 80 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 74) 84 4 = true :=
  case7Coordinates_of_block 74 84 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 74) 88 4 = true :=
  case7Coordinates_of_block 74 88 4 case7Block74FastCheck (by decide)

theorem case7Block74CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 4 4 case7Block74CoordChunk0 case7Block74CoordChunk1

theorem case7Block74CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 8 4 case7Block74CoordinatesPrefix8 case7Block74CoordChunk2

theorem case7Block74CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 12 4 case7Block74CoordinatesPrefix12 case7Block74CoordChunk3

theorem case7Block74CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 16 4 case7Block74CoordinatesPrefix16 case7Block74CoordChunk4

theorem case7Block74CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 20 4 case7Block74CoordinatesPrefix20 case7Block74CoordChunk5

theorem case7Block74CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 24 4 case7Block74CoordinatesPrefix24 case7Block74CoordChunk6

theorem case7Block74CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 28 4 case7Block74CoordinatesPrefix28 case7Block74CoordChunk7

theorem case7Block74CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 32 4 case7Block74CoordinatesPrefix32 case7Block74CoordChunk8

theorem case7Block74CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 36 4 case7Block74CoordinatesPrefix36 case7Block74CoordChunk9

theorem case7Block74CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 40 4 case7Block74CoordinatesPrefix40 case7Block74CoordChunk10

theorem case7Block74CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 44 4 case7Block74CoordinatesPrefix44 case7Block74CoordChunk11

theorem case7Block74CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 48 4 case7Block74CoordinatesPrefix48 case7Block74CoordChunk12

theorem case7Block74CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 52 4 case7Block74CoordinatesPrefix52 case7Block74CoordChunk13

theorem case7Block74CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 56 4 case7Block74CoordinatesPrefix56 case7Block74CoordChunk14

theorem case7Block74CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 60 4 case7Block74CoordinatesPrefix60 case7Block74CoordChunk15

theorem case7Block74CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 64 4 case7Block74CoordinatesPrefix64 case7Block74CoordChunk16

theorem case7Block74CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 68 4 case7Block74CoordinatesPrefix68 case7Block74CoordChunk17

theorem case7Block74CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 72 4 case7Block74CoordinatesPrefix72 case7Block74CoordChunk18

theorem case7Block74CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 76 4 case7Block74CoordinatesPrefix76 case7Block74CoordChunk19

theorem case7Block74CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 80 4 case7Block74CoordinatesPrefix80 case7Block74CoordChunk20

theorem case7Block74CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 84 4 case7Block74CoordinatesPrefix84 case7Block74CoordChunk21

theorem case7Block74Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 74) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 74) 0 88 4 case7Block74CoordinatesPrefix88 case7Block74CoordChunk22

theorem case7Block74CacheLength :
    (case7LookupBlock case7BlockCache 74).length = 92 := by decide

theorem case7BlockChunk74 : case7RangeCheck case7BlockOk 74 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 74 case7Block74CacheLength case7Block74Coordinates)

private theorem case7Block75FastCheck : case7BlockOk 75 = true :=
  case7FastBlock_sound 75 (by decide +kernel)

theorem case7Block75CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 4 = true :=
  case7Coordinates_of_block 75 0 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 75) 4 4 = true :=
  case7Coordinates_of_block 75 4 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 75) 8 4 = true :=
  case7Coordinates_of_block 75 8 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 75) 12 4 = true :=
  case7Coordinates_of_block 75 12 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 75) 16 4 = true :=
  case7Coordinates_of_block 75 16 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 75) 20 4 = true :=
  case7Coordinates_of_block 75 20 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 75) 24 4 = true :=
  case7Coordinates_of_block 75 24 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 75) 28 4 = true :=
  case7Coordinates_of_block 75 28 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 75) 32 4 = true :=
  case7Coordinates_of_block 75 32 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 75) 36 4 = true :=
  case7Coordinates_of_block 75 36 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 75) 40 4 = true :=
  case7Coordinates_of_block 75 40 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 75) 44 4 = true :=
  case7Coordinates_of_block 75 44 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 75) 48 4 = true :=
  case7Coordinates_of_block 75 48 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 75) 52 4 = true :=
  case7Coordinates_of_block 75 52 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 75) 56 4 = true :=
  case7Coordinates_of_block 75 56 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 75) 60 4 = true :=
  case7Coordinates_of_block 75 60 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 75) 64 4 = true :=
  case7Coordinates_of_block 75 64 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 75) 68 4 = true :=
  case7Coordinates_of_block 75 68 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 75) 72 4 = true :=
  case7Coordinates_of_block 75 72 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 75) 76 4 = true :=
  case7Coordinates_of_block 75 76 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 75) 80 4 = true :=
  case7Coordinates_of_block 75 80 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 75) 84 4 = true :=
  case7Coordinates_of_block 75 84 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 75) 88 4 = true :=
  case7Coordinates_of_block 75 88 4 case7Block75FastCheck (by decide)

theorem case7Block75CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 4 4 case7Block75CoordChunk0 case7Block75CoordChunk1

theorem case7Block75CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 8 4 case7Block75CoordinatesPrefix8 case7Block75CoordChunk2

theorem case7Block75CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 12 4 case7Block75CoordinatesPrefix12 case7Block75CoordChunk3

theorem case7Block75CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 16 4 case7Block75CoordinatesPrefix16 case7Block75CoordChunk4

theorem case7Block75CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 20 4 case7Block75CoordinatesPrefix20 case7Block75CoordChunk5

theorem case7Block75CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 24 4 case7Block75CoordinatesPrefix24 case7Block75CoordChunk6

theorem case7Block75CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 28 4 case7Block75CoordinatesPrefix28 case7Block75CoordChunk7

theorem case7Block75CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 32 4 case7Block75CoordinatesPrefix32 case7Block75CoordChunk8

theorem case7Block75CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 36 4 case7Block75CoordinatesPrefix36 case7Block75CoordChunk9

theorem case7Block75CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 40 4 case7Block75CoordinatesPrefix40 case7Block75CoordChunk10

theorem case7Block75CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 44 4 case7Block75CoordinatesPrefix44 case7Block75CoordChunk11

theorem case7Block75CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 48 4 case7Block75CoordinatesPrefix48 case7Block75CoordChunk12

theorem case7Block75CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 52 4 case7Block75CoordinatesPrefix52 case7Block75CoordChunk13

theorem case7Block75CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 56 4 case7Block75CoordinatesPrefix56 case7Block75CoordChunk14

theorem case7Block75CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 60 4 case7Block75CoordinatesPrefix60 case7Block75CoordChunk15

theorem case7Block75CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 64 4 case7Block75CoordinatesPrefix64 case7Block75CoordChunk16

theorem case7Block75CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 68 4 case7Block75CoordinatesPrefix68 case7Block75CoordChunk17

theorem case7Block75CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 72 4 case7Block75CoordinatesPrefix72 case7Block75CoordChunk18

theorem case7Block75CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 76 4 case7Block75CoordinatesPrefix76 case7Block75CoordChunk19

theorem case7Block75CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 80 4 case7Block75CoordinatesPrefix80 case7Block75CoordChunk20

theorem case7Block75CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 84 4 case7Block75CoordinatesPrefix84 case7Block75CoordChunk21

theorem case7Block75Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 75) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 75) 0 88 4 case7Block75CoordinatesPrefix88 case7Block75CoordChunk22

theorem case7Block75CacheLength :
    (case7LookupBlock case7BlockCache 75).length = 92 := by decide

theorem case7BlockChunk75 : case7RangeCheck case7BlockOk 75 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 75 case7Block75CacheLength case7Block75Coordinates)

private theorem case7Block76FastCheck : case7BlockOk 76 = true :=
  case7FastBlock_sound 76 (by decide +kernel)

theorem case7Block76CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 4 = true :=
  case7Coordinates_of_block 76 0 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 76) 4 4 = true :=
  case7Coordinates_of_block 76 4 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 76) 8 4 = true :=
  case7Coordinates_of_block 76 8 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 76) 12 4 = true :=
  case7Coordinates_of_block 76 12 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 76) 16 4 = true :=
  case7Coordinates_of_block 76 16 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 76) 20 4 = true :=
  case7Coordinates_of_block 76 20 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 76) 24 4 = true :=
  case7Coordinates_of_block 76 24 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 76) 28 4 = true :=
  case7Coordinates_of_block 76 28 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 76) 32 4 = true :=
  case7Coordinates_of_block 76 32 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 76) 36 4 = true :=
  case7Coordinates_of_block 76 36 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 76) 40 4 = true :=
  case7Coordinates_of_block 76 40 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 76) 44 4 = true :=
  case7Coordinates_of_block 76 44 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 76) 48 4 = true :=
  case7Coordinates_of_block 76 48 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 76) 52 4 = true :=
  case7Coordinates_of_block 76 52 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 76) 56 4 = true :=
  case7Coordinates_of_block 76 56 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 76) 60 4 = true :=
  case7Coordinates_of_block 76 60 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 76) 64 4 = true :=
  case7Coordinates_of_block 76 64 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 76) 68 4 = true :=
  case7Coordinates_of_block 76 68 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 76) 72 4 = true :=
  case7Coordinates_of_block 76 72 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 76) 76 4 = true :=
  case7Coordinates_of_block 76 76 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 76) 80 4 = true :=
  case7Coordinates_of_block 76 80 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 76) 84 4 = true :=
  case7Coordinates_of_block 76 84 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 76) 88 4 = true :=
  case7Coordinates_of_block 76 88 4 case7Block76FastCheck (by decide)

theorem case7Block76CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 4 4 case7Block76CoordChunk0 case7Block76CoordChunk1

theorem case7Block76CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 8 4 case7Block76CoordinatesPrefix8 case7Block76CoordChunk2

theorem case7Block76CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 12 4 case7Block76CoordinatesPrefix12 case7Block76CoordChunk3

theorem case7Block76CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 16 4 case7Block76CoordinatesPrefix16 case7Block76CoordChunk4

theorem case7Block76CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 20 4 case7Block76CoordinatesPrefix20 case7Block76CoordChunk5

theorem case7Block76CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 24 4 case7Block76CoordinatesPrefix24 case7Block76CoordChunk6

theorem case7Block76CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 28 4 case7Block76CoordinatesPrefix28 case7Block76CoordChunk7

theorem case7Block76CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 32 4 case7Block76CoordinatesPrefix32 case7Block76CoordChunk8

theorem case7Block76CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 36 4 case7Block76CoordinatesPrefix36 case7Block76CoordChunk9

theorem case7Block76CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 40 4 case7Block76CoordinatesPrefix40 case7Block76CoordChunk10

theorem case7Block76CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 44 4 case7Block76CoordinatesPrefix44 case7Block76CoordChunk11

theorem case7Block76CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 48 4 case7Block76CoordinatesPrefix48 case7Block76CoordChunk12

theorem case7Block76CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 52 4 case7Block76CoordinatesPrefix52 case7Block76CoordChunk13

theorem case7Block76CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 56 4 case7Block76CoordinatesPrefix56 case7Block76CoordChunk14

theorem case7Block76CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 60 4 case7Block76CoordinatesPrefix60 case7Block76CoordChunk15

theorem case7Block76CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 64 4 case7Block76CoordinatesPrefix64 case7Block76CoordChunk16

theorem case7Block76CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 68 4 case7Block76CoordinatesPrefix68 case7Block76CoordChunk17

theorem case7Block76CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 72 4 case7Block76CoordinatesPrefix72 case7Block76CoordChunk18

theorem case7Block76CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 76 4 case7Block76CoordinatesPrefix76 case7Block76CoordChunk19

theorem case7Block76CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 80 4 case7Block76CoordinatesPrefix80 case7Block76CoordChunk20

theorem case7Block76CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 84 4 case7Block76CoordinatesPrefix84 case7Block76CoordChunk21

theorem case7Block76Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 76) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 76) 0 88 4 case7Block76CoordinatesPrefix88 case7Block76CoordChunk22

theorem case7Block76CacheLength :
    (case7LookupBlock case7BlockCache 76).length = 92 := by decide

theorem case7BlockChunk76 : case7RangeCheck case7BlockOk 76 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 76 case7Block76CacheLength case7Block76Coordinates)

private theorem case7Block77FastCheck : case7BlockOk 77 = true :=
  case7FastBlock_sound 77 (by decide +kernel)

theorem case7Block77CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 4 = true :=
  case7Coordinates_of_block 77 0 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 77) 4 4 = true :=
  case7Coordinates_of_block 77 4 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 77) 8 4 = true :=
  case7Coordinates_of_block 77 8 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 77) 12 4 = true :=
  case7Coordinates_of_block 77 12 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 77) 16 4 = true :=
  case7Coordinates_of_block 77 16 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 77) 20 4 = true :=
  case7Coordinates_of_block 77 20 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 77) 24 4 = true :=
  case7Coordinates_of_block 77 24 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 77) 28 4 = true :=
  case7Coordinates_of_block 77 28 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 77) 32 4 = true :=
  case7Coordinates_of_block 77 32 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 77) 36 4 = true :=
  case7Coordinates_of_block 77 36 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 77) 40 4 = true :=
  case7Coordinates_of_block 77 40 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 77) 44 4 = true :=
  case7Coordinates_of_block 77 44 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 77) 48 4 = true :=
  case7Coordinates_of_block 77 48 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 77) 52 4 = true :=
  case7Coordinates_of_block 77 52 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 77) 56 4 = true :=
  case7Coordinates_of_block 77 56 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 77) 60 4 = true :=
  case7Coordinates_of_block 77 60 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 77) 64 4 = true :=
  case7Coordinates_of_block 77 64 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 77) 68 4 = true :=
  case7Coordinates_of_block 77 68 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 77) 72 4 = true :=
  case7Coordinates_of_block 77 72 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 77) 76 4 = true :=
  case7Coordinates_of_block 77 76 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 77) 80 4 = true :=
  case7Coordinates_of_block 77 80 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 77) 84 4 = true :=
  case7Coordinates_of_block 77 84 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 77) 88 4 = true :=
  case7Coordinates_of_block 77 88 4 case7Block77FastCheck (by decide)

theorem case7Block77CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 4 4 case7Block77CoordChunk0 case7Block77CoordChunk1

theorem case7Block77CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 8 4 case7Block77CoordinatesPrefix8 case7Block77CoordChunk2

theorem case7Block77CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 12 4 case7Block77CoordinatesPrefix12 case7Block77CoordChunk3

theorem case7Block77CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 16 4 case7Block77CoordinatesPrefix16 case7Block77CoordChunk4

theorem case7Block77CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 20 4 case7Block77CoordinatesPrefix20 case7Block77CoordChunk5

theorem case7Block77CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 24 4 case7Block77CoordinatesPrefix24 case7Block77CoordChunk6

theorem case7Block77CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 28 4 case7Block77CoordinatesPrefix28 case7Block77CoordChunk7

theorem case7Block77CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 32 4 case7Block77CoordinatesPrefix32 case7Block77CoordChunk8

theorem case7Block77CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 36 4 case7Block77CoordinatesPrefix36 case7Block77CoordChunk9

theorem case7Block77CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 40 4 case7Block77CoordinatesPrefix40 case7Block77CoordChunk10

theorem case7Block77CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 44 4 case7Block77CoordinatesPrefix44 case7Block77CoordChunk11

theorem case7Block77CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 48 4 case7Block77CoordinatesPrefix48 case7Block77CoordChunk12

theorem case7Block77CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 52 4 case7Block77CoordinatesPrefix52 case7Block77CoordChunk13

theorem case7Block77CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 56 4 case7Block77CoordinatesPrefix56 case7Block77CoordChunk14

theorem case7Block77CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 60 4 case7Block77CoordinatesPrefix60 case7Block77CoordChunk15

theorem case7Block77CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 64 4 case7Block77CoordinatesPrefix64 case7Block77CoordChunk16

theorem case7Block77CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 68 4 case7Block77CoordinatesPrefix68 case7Block77CoordChunk17

theorem case7Block77CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 72 4 case7Block77CoordinatesPrefix72 case7Block77CoordChunk18

theorem case7Block77CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 76 4 case7Block77CoordinatesPrefix76 case7Block77CoordChunk19

theorem case7Block77CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 80 4 case7Block77CoordinatesPrefix80 case7Block77CoordChunk20

theorem case7Block77CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 84 4 case7Block77CoordinatesPrefix84 case7Block77CoordChunk21

theorem case7Block77Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 77) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 77) 0 88 4 case7Block77CoordinatesPrefix88 case7Block77CoordChunk22

theorem case7Block77CacheLength :
    (case7LookupBlock case7BlockCache 77).length = 92 := by decide

theorem case7BlockChunk77 : case7RangeCheck case7BlockOk 77 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 77 case7Block77CacheLength case7Block77Coordinates)

private theorem case7Block78FastCheck : case7BlockOk 78 = true :=
  case7FastBlock_sound 78 (by decide +kernel)

theorem case7Block78CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 4 = true :=
  case7Coordinates_of_block 78 0 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 78) 4 4 = true :=
  case7Coordinates_of_block 78 4 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 78) 8 4 = true :=
  case7Coordinates_of_block 78 8 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 78) 12 4 = true :=
  case7Coordinates_of_block 78 12 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 78) 16 4 = true :=
  case7Coordinates_of_block 78 16 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 78) 20 4 = true :=
  case7Coordinates_of_block 78 20 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 78) 24 4 = true :=
  case7Coordinates_of_block 78 24 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 78) 28 4 = true :=
  case7Coordinates_of_block 78 28 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 78) 32 4 = true :=
  case7Coordinates_of_block 78 32 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 78) 36 4 = true :=
  case7Coordinates_of_block 78 36 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 78) 40 4 = true :=
  case7Coordinates_of_block 78 40 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 78) 44 4 = true :=
  case7Coordinates_of_block 78 44 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 78) 48 4 = true :=
  case7Coordinates_of_block 78 48 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 78) 52 4 = true :=
  case7Coordinates_of_block 78 52 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 78) 56 4 = true :=
  case7Coordinates_of_block 78 56 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 78) 60 4 = true :=
  case7Coordinates_of_block 78 60 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 78) 64 4 = true :=
  case7Coordinates_of_block 78 64 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 78) 68 4 = true :=
  case7Coordinates_of_block 78 68 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 78) 72 4 = true :=
  case7Coordinates_of_block 78 72 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 78) 76 4 = true :=
  case7Coordinates_of_block 78 76 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 78) 80 4 = true :=
  case7Coordinates_of_block 78 80 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 78) 84 4 = true :=
  case7Coordinates_of_block 78 84 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 78) 88 4 = true :=
  case7Coordinates_of_block 78 88 4 case7Block78FastCheck (by decide)

theorem case7Block78CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 4 4 case7Block78CoordChunk0 case7Block78CoordChunk1

theorem case7Block78CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 8 4 case7Block78CoordinatesPrefix8 case7Block78CoordChunk2

theorem case7Block78CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 12 4 case7Block78CoordinatesPrefix12 case7Block78CoordChunk3

theorem case7Block78CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 16 4 case7Block78CoordinatesPrefix16 case7Block78CoordChunk4

theorem case7Block78CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 20 4 case7Block78CoordinatesPrefix20 case7Block78CoordChunk5

theorem case7Block78CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 24 4 case7Block78CoordinatesPrefix24 case7Block78CoordChunk6

theorem case7Block78CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 28 4 case7Block78CoordinatesPrefix28 case7Block78CoordChunk7

theorem case7Block78CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 32 4 case7Block78CoordinatesPrefix32 case7Block78CoordChunk8

theorem case7Block78CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 36 4 case7Block78CoordinatesPrefix36 case7Block78CoordChunk9

theorem case7Block78CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 40 4 case7Block78CoordinatesPrefix40 case7Block78CoordChunk10

theorem case7Block78CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 44 4 case7Block78CoordinatesPrefix44 case7Block78CoordChunk11

theorem case7Block78CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 48 4 case7Block78CoordinatesPrefix48 case7Block78CoordChunk12

theorem case7Block78CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 52 4 case7Block78CoordinatesPrefix52 case7Block78CoordChunk13

theorem case7Block78CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 56 4 case7Block78CoordinatesPrefix56 case7Block78CoordChunk14

theorem case7Block78CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 60 4 case7Block78CoordinatesPrefix60 case7Block78CoordChunk15

theorem case7Block78CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 64 4 case7Block78CoordinatesPrefix64 case7Block78CoordChunk16

theorem case7Block78CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 68 4 case7Block78CoordinatesPrefix68 case7Block78CoordChunk17

theorem case7Block78CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 72 4 case7Block78CoordinatesPrefix72 case7Block78CoordChunk18

theorem case7Block78CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 76 4 case7Block78CoordinatesPrefix76 case7Block78CoordChunk19

theorem case7Block78CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 80 4 case7Block78CoordinatesPrefix80 case7Block78CoordChunk20

theorem case7Block78CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 84 4 case7Block78CoordinatesPrefix84 case7Block78CoordChunk21

theorem case7Block78Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 78) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 78) 0 88 4 case7Block78CoordinatesPrefix88 case7Block78CoordChunk22

theorem case7Block78CacheLength :
    (case7LookupBlock case7BlockCache 78).length = 92 := by decide

theorem case7BlockChunk78 : case7RangeCheck case7BlockOk 78 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 78 case7Block78CacheLength case7Block78Coordinates)

private theorem case7Block79FastCheck : case7BlockOk 79 = true :=
  case7FastBlock_sound 79 (by decide +kernel)

theorem case7Block79CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 4 = true :=
  case7Coordinates_of_block 79 0 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 79) 4 4 = true :=
  case7Coordinates_of_block 79 4 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 79) 8 4 = true :=
  case7Coordinates_of_block 79 8 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 79) 12 4 = true :=
  case7Coordinates_of_block 79 12 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 79) 16 4 = true :=
  case7Coordinates_of_block 79 16 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 79) 20 4 = true :=
  case7Coordinates_of_block 79 20 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 79) 24 4 = true :=
  case7Coordinates_of_block 79 24 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 79) 28 4 = true :=
  case7Coordinates_of_block 79 28 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 79) 32 4 = true :=
  case7Coordinates_of_block 79 32 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 79) 36 4 = true :=
  case7Coordinates_of_block 79 36 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 79) 40 4 = true :=
  case7Coordinates_of_block 79 40 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 79) 44 4 = true :=
  case7Coordinates_of_block 79 44 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 79) 48 4 = true :=
  case7Coordinates_of_block 79 48 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 79) 52 4 = true :=
  case7Coordinates_of_block 79 52 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 79) 56 4 = true :=
  case7Coordinates_of_block 79 56 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 79) 60 4 = true :=
  case7Coordinates_of_block 79 60 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 79) 64 4 = true :=
  case7Coordinates_of_block 79 64 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 79) 68 4 = true :=
  case7Coordinates_of_block 79 68 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 79) 72 4 = true :=
  case7Coordinates_of_block 79 72 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 79) 76 4 = true :=
  case7Coordinates_of_block 79 76 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 79) 80 4 = true :=
  case7Coordinates_of_block 79 80 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 79) 84 4 = true :=
  case7Coordinates_of_block 79 84 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 79) 88 4 = true :=
  case7Coordinates_of_block 79 88 4 case7Block79FastCheck (by decide)

theorem case7Block79CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 4 4 case7Block79CoordChunk0 case7Block79CoordChunk1

theorem case7Block79CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 8 4 case7Block79CoordinatesPrefix8 case7Block79CoordChunk2

theorem case7Block79CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 12 4 case7Block79CoordinatesPrefix12 case7Block79CoordChunk3

theorem case7Block79CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 16 4 case7Block79CoordinatesPrefix16 case7Block79CoordChunk4

theorem case7Block79CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 20 4 case7Block79CoordinatesPrefix20 case7Block79CoordChunk5

theorem case7Block79CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 24 4 case7Block79CoordinatesPrefix24 case7Block79CoordChunk6

theorem case7Block79CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 28 4 case7Block79CoordinatesPrefix28 case7Block79CoordChunk7

theorem case7Block79CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 32 4 case7Block79CoordinatesPrefix32 case7Block79CoordChunk8

theorem case7Block79CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 36 4 case7Block79CoordinatesPrefix36 case7Block79CoordChunk9

theorem case7Block79CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 40 4 case7Block79CoordinatesPrefix40 case7Block79CoordChunk10

theorem case7Block79CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 44 4 case7Block79CoordinatesPrefix44 case7Block79CoordChunk11

theorem case7Block79CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 48 4 case7Block79CoordinatesPrefix48 case7Block79CoordChunk12

theorem case7Block79CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 52 4 case7Block79CoordinatesPrefix52 case7Block79CoordChunk13

theorem case7Block79CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 56 4 case7Block79CoordinatesPrefix56 case7Block79CoordChunk14

theorem case7Block79CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 60 4 case7Block79CoordinatesPrefix60 case7Block79CoordChunk15

theorem case7Block79CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 64 4 case7Block79CoordinatesPrefix64 case7Block79CoordChunk16

theorem case7Block79CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 68 4 case7Block79CoordinatesPrefix68 case7Block79CoordChunk17

theorem case7Block79CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 72 4 case7Block79CoordinatesPrefix72 case7Block79CoordChunk18

theorem case7Block79CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 76 4 case7Block79CoordinatesPrefix76 case7Block79CoordChunk19

theorem case7Block79CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 80 4 case7Block79CoordinatesPrefix80 case7Block79CoordChunk20

theorem case7Block79CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 84 4 case7Block79CoordinatesPrefix84 case7Block79CoordChunk21

theorem case7Block79Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 79) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 79) 0 88 4 case7Block79CoordinatesPrefix88 case7Block79CoordChunk22

theorem case7Block79CacheLength :
    (case7LookupBlock case7BlockCache 79).length = 92 := by decide

theorem case7BlockChunk79 : case7RangeCheck case7BlockOk 79 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 79 case7Block79CacheLength case7Block79Coordinates)

end Conjectures.Erdos.P931.FourThree
