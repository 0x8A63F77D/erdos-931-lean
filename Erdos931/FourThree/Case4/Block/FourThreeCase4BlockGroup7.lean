module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block70FastCheck : case4BlockOk 70 = true :=
  case4FastBlock_sound 70 (by decide +kernel)

theorem case4Block70CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 4 = true :=
  case4Coordinates_of_block 70 0 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 70) 4 4 = true :=
  case4Coordinates_of_block 70 4 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 70) 8 4 = true :=
  case4Coordinates_of_block 70 8 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 70) 12 4 = true :=
  case4Coordinates_of_block 70 12 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 70) 16 4 = true :=
  case4Coordinates_of_block 70 16 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 70) 20 4 = true :=
  case4Coordinates_of_block 70 20 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 70) 24 4 = true :=
  case4Coordinates_of_block 70 24 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 70) 28 4 = true :=
  case4Coordinates_of_block 70 28 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 70) 32 4 = true :=
  case4Coordinates_of_block 70 32 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 70) 36 4 = true :=
  case4Coordinates_of_block 70 36 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 70) 40 4 = true :=
  case4Coordinates_of_block 70 40 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 70) 44 4 = true :=
  case4Coordinates_of_block 70 44 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 70) 48 4 = true :=
  case4Coordinates_of_block 70 48 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 70) 52 4 = true :=
  case4Coordinates_of_block 70 52 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 70) 56 4 = true :=
  case4Coordinates_of_block 70 56 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 70) 60 4 = true :=
  case4Coordinates_of_block 70 60 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 70) 64 4 = true :=
  case4Coordinates_of_block 70 64 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 70) 68 4 = true :=
  case4Coordinates_of_block 70 68 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 70) 72 4 = true :=
  case4Coordinates_of_block 70 72 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 70) 76 4 = true :=
  case4Coordinates_of_block 70 76 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 70) 80 4 = true :=
  case4Coordinates_of_block 70 80 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 70) 84 4 = true :=
  case4Coordinates_of_block 70 84 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 70) 88 4 = true :=
  case4Coordinates_of_block 70 88 4 case4Block70FastCheck (by decide)

theorem case4Block70CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 4 4 case4Block70CoordChunk0 case4Block70CoordChunk1

theorem case4Block70CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 8 4 case4Block70CoordinatesPrefix8 case4Block70CoordChunk2

theorem case4Block70CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 12 4 case4Block70CoordinatesPrefix12 case4Block70CoordChunk3

theorem case4Block70CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 16 4 case4Block70CoordinatesPrefix16 case4Block70CoordChunk4

theorem case4Block70CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 20 4 case4Block70CoordinatesPrefix20 case4Block70CoordChunk5

theorem case4Block70CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 24 4 case4Block70CoordinatesPrefix24 case4Block70CoordChunk6

theorem case4Block70CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 28 4 case4Block70CoordinatesPrefix28 case4Block70CoordChunk7

theorem case4Block70CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 32 4 case4Block70CoordinatesPrefix32 case4Block70CoordChunk8

theorem case4Block70CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 36 4 case4Block70CoordinatesPrefix36 case4Block70CoordChunk9

theorem case4Block70CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 40 4 case4Block70CoordinatesPrefix40 case4Block70CoordChunk10

theorem case4Block70CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 44 4 case4Block70CoordinatesPrefix44 case4Block70CoordChunk11

theorem case4Block70CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 48 4 case4Block70CoordinatesPrefix48 case4Block70CoordChunk12

theorem case4Block70CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 52 4 case4Block70CoordinatesPrefix52 case4Block70CoordChunk13

theorem case4Block70CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 56 4 case4Block70CoordinatesPrefix56 case4Block70CoordChunk14

theorem case4Block70CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 60 4 case4Block70CoordinatesPrefix60 case4Block70CoordChunk15

theorem case4Block70CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 64 4 case4Block70CoordinatesPrefix64 case4Block70CoordChunk16

theorem case4Block70CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 68 4 case4Block70CoordinatesPrefix68 case4Block70CoordChunk17

theorem case4Block70CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 72 4 case4Block70CoordinatesPrefix72 case4Block70CoordChunk18

theorem case4Block70CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 76 4 case4Block70CoordinatesPrefix76 case4Block70CoordChunk19

theorem case4Block70CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 80 4 case4Block70CoordinatesPrefix80 case4Block70CoordChunk20

theorem case4Block70CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 84 4 case4Block70CoordinatesPrefix84 case4Block70CoordChunk21

theorem case4Block70Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 70) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 70) 0 88 4 case4Block70CoordinatesPrefix88 case4Block70CoordChunk22

theorem case4Block70CacheLength :
    (case4LookupBlock case4BlockCache 70).length = 92 := by decide

theorem case4BlockChunk70 : case4RangeCheck case4BlockOk 70 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 70 case4Block70CacheLength case4Block70Coordinates)

private theorem case4Block71FastCheck : case4BlockOk 71 = true :=
  case4FastBlock_sound 71 (by decide +kernel)

theorem case4Block71CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 4 = true :=
  case4Coordinates_of_block 71 0 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 71) 4 4 = true :=
  case4Coordinates_of_block 71 4 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 71) 8 4 = true :=
  case4Coordinates_of_block 71 8 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 71) 12 4 = true :=
  case4Coordinates_of_block 71 12 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 71) 16 4 = true :=
  case4Coordinates_of_block 71 16 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 71) 20 4 = true :=
  case4Coordinates_of_block 71 20 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 71) 24 4 = true :=
  case4Coordinates_of_block 71 24 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 71) 28 4 = true :=
  case4Coordinates_of_block 71 28 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 71) 32 4 = true :=
  case4Coordinates_of_block 71 32 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 71) 36 4 = true :=
  case4Coordinates_of_block 71 36 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 71) 40 4 = true :=
  case4Coordinates_of_block 71 40 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 71) 44 4 = true :=
  case4Coordinates_of_block 71 44 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 71) 48 4 = true :=
  case4Coordinates_of_block 71 48 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 71) 52 4 = true :=
  case4Coordinates_of_block 71 52 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 71) 56 4 = true :=
  case4Coordinates_of_block 71 56 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 71) 60 4 = true :=
  case4Coordinates_of_block 71 60 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 71) 64 4 = true :=
  case4Coordinates_of_block 71 64 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 71) 68 4 = true :=
  case4Coordinates_of_block 71 68 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 71) 72 4 = true :=
  case4Coordinates_of_block 71 72 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 71) 76 4 = true :=
  case4Coordinates_of_block 71 76 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 71) 80 4 = true :=
  case4Coordinates_of_block 71 80 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 71) 84 4 = true :=
  case4Coordinates_of_block 71 84 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 71) 88 4 = true :=
  case4Coordinates_of_block 71 88 4 case4Block71FastCheck (by decide)

theorem case4Block71CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 4 4 case4Block71CoordChunk0 case4Block71CoordChunk1

theorem case4Block71CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 8 4 case4Block71CoordinatesPrefix8 case4Block71CoordChunk2

theorem case4Block71CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 12 4 case4Block71CoordinatesPrefix12 case4Block71CoordChunk3

theorem case4Block71CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 16 4 case4Block71CoordinatesPrefix16 case4Block71CoordChunk4

theorem case4Block71CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 20 4 case4Block71CoordinatesPrefix20 case4Block71CoordChunk5

theorem case4Block71CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 24 4 case4Block71CoordinatesPrefix24 case4Block71CoordChunk6

theorem case4Block71CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 28 4 case4Block71CoordinatesPrefix28 case4Block71CoordChunk7

theorem case4Block71CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 32 4 case4Block71CoordinatesPrefix32 case4Block71CoordChunk8

theorem case4Block71CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 36 4 case4Block71CoordinatesPrefix36 case4Block71CoordChunk9

theorem case4Block71CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 40 4 case4Block71CoordinatesPrefix40 case4Block71CoordChunk10

theorem case4Block71CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 44 4 case4Block71CoordinatesPrefix44 case4Block71CoordChunk11

theorem case4Block71CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 48 4 case4Block71CoordinatesPrefix48 case4Block71CoordChunk12

theorem case4Block71CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 52 4 case4Block71CoordinatesPrefix52 case4Block71CoordChunk13

theorem case4Block71CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 56 4 case4Block71CoordinatesPrefix56 case4Block71CoordChunk14

theorem case4Block71CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 60 4 case4Block71CoordinatesPrefix60 case4Block71CoordChunk15

theorem case4Block71CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 64 4 case4Block71CoordinatesPrefix64 case4Block71CoordChunk16

theorem case4Block71CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 68 4 case4Block71CoordinatesPrefix68 case4Block71CoordChunk17

theorem case4Block71CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 72 4 case4Block71CoordinatesPrefix72 case4Block71CoordChunk18

theorem case4Block71CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 76 4 case4Block71CoordinatesPrefix76 case4Block71CoordChunk19

theorem case4Block71CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 80 4 case4Block71CoordinatesPrefix80 case4Block71CoordChunk20

theorem case4Block71CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 84 4 case4Block71CoordinatesPrefix84 case4Block71CoordChunk21

theorem case4Block71Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 71) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 71) 0 88 4 case4Block71CoordinatesPrefix88 case4Block71CoordChunk22

theorem case4Block71CacheLength :
    (case4LookupBlock case4BlockCache 71).length = 92 := by decide

theorem case4BlockChunk71 : case4RangeCheck case4BlockOk 71 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 71 case4Block71CacheLength case4Block71Coordinates)

private theorem case4Block72FastCheck : case4BlockOk 72 = true :=
  case4FastBlock_sound 72 (by decide +kernel)

theorem case4Block72CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 4 = true :=
  case4Coordinates_of_block 72 0 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 72) 4 4 = true :=
  case4Coordinates_of_block 72 4 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 72) 8 4 = true :=
  case4Coordinates_of_block 72 8 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 72) 12 4 = true :=
  case4Coordinates_of_block 72 12 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 72) 16 4 = true :=
  case4Coordinates_of_block 72 16 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 72) 20 4 = true :=
  case4Coordinates_of_block 72 20 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 72) 24 4 = true :=
  case4Coordinates_of_block 72 24 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 72) 28 4 = true :=
  case4Coordinates_of_block 72 28 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 72) 32 4 = true :=
  case4Coordinates_of_block 72 32 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 72) 36 4 = true :=
  case4Coordinates_of_block 72 36 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 72) 40 4 = true :=
  case4Coordinates_of_block 72 40 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 72) 44 4 = true :=
  case4Coordinates_of_block 72 44 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 72) 48 4 = true :=
  case4Coordinates_of_block 72 48 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 72) 52 4 = true :=
  case4Coordinates_of_block 72 52 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 72) 56 4 = true :=
  case4Coordinates_of_block 72 56 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 72) 60 4 = true :=
  case4Coordinates_of_block 72 60 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 72) 64 4 = true :=
  case4Coordinates_of_block 72 64 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 72) 68 4 = true :=
  case4Coordinates_of_block 72 68 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 72) 72 4 = true :=
  case4Coordinates_of_block 72 72 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 72) 76 4 = true :=
  case4Coordinates_of_block 72 76 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 72) 80 4 = true :=
  case4Coordinates_of_block 72 80 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 72) 84 4 = true :=
  case4Coordinates_of_block 72 84 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 72) 88 4 = true :=
  case4Coordinates_of_block 72 88 4 case4Block72FastCheck (by decide)

theorem case4Block72CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 4 4 case4Block72CoordChunk0 case4Block72CoordChunk1

theorem case4Block72CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 8 4 case4Block72CoordinatesPrefix8 case4Block72CoordChunk2

theorem case4Block72CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 12 4 case4Block72CoordinatesPrefix12 case4Block72CoordChunk3

theorem case4Block72CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 16 4 case4Block72CoordinatesPrefix16 case4Block72CoordChunk4

theorem case4Block72CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 20 4 case4Block72CoordinatesPrefix20 case4Block72CoordChunk5

theorem case4Block72CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 24 4 case4Block72CoordinatesPrefix24 case4Block72CoordChunk6

theorem case4Block72CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 28 4 case4Block72CoordinatesPrefix28 case4Block72CoordChunk7

theorem case4Block72CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 32 4 case4Block72CoordinatesPrefix32 case4Block72CoordChunk8

theorem case4Block72CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 36 4 case4Block72CoordinatesPrefix36 case4Block72CoordChunk9

theorem case4Block72CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 40 4 case4Block72CoordinatesPrefix40 case4Block72CoordChunk10

theorem case4Block72CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 44 4 case4Block72CoordinatesPrefix44 case4Block72CoordChunk11

theorem case4Block72CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 48 4 case4Block72CoordinatesPrefix48 case4Block72CoordChunk12

theorem case4Block72CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 52 4 case4Block72CoordinatesPrefix52 case4Block72CoordChunk13

theorem case4Block72CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 56 4 case4Block72CoordinatesPrefix56 case4Block72CoordChunk14

theorem case4Block72CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 60 4 case4Block72CoordinatesPrefix60 case4Block72CoordChunk15

theorem case4Block72CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 64 4 case4Block72CoordinatesPrefix64 case4Block72CoordChunk16

theorem case4Block72CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 68 4 case4Block72CoordinatesPrefix68 case4Block72CoordChunk17

theorem case4Block72CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 72 4 case4Block72CoordinatesPrefix72 case4Block72CoordChunk18

theorem case4Block72CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 76 4 case4Block72CoordinatesPrefix76 case4Block72CoordChunk19

theorem case4Block72CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 80 4 case4Block72CoordinatesPrefix80 case4Block72CoordChunk20

theorem case4Block72CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 84 4 case4Block72CoordinatesPrefix84 case4Block72CoordChunk21

theorem case4Block72Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 72) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 72) 0 88 4 case4Block72CoordinatesPrefix88 case4Block72CoordChunk22

theorem case4Block72CacheLength :
    (case4LookupBlock case4BlockCache 72).length = 92 := by decide

theorem case4BlockChunk72 : case4RangeCheck case4BlockOk 72 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 72 case4Block72CacheLength case4Block72Coordinates)

private theorem case4Block73FastCheck : case4BlockOk 73 = true :=
  case4FastBlock_sound 73 (by decide +kernel)

theorem case4Block73CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 4 = true :=
  case4Coordinates_of_block 73 0 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 73) 4 4 = true :=
  case4Coordinates_of_block 73 4 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 73) 8 4 = true :=
  case4Coordinates_of_block 73 8 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 73) 12 4 = true :=
  case4Coordinates_of_block 73 12 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 73) 16 4 = true :=
  case4Coordinates_of_block 73 16 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 73) 20 4 = true :=
  case4Coordinates_of_block 73 20 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 73) 24 4 = true :=
  case4Coordinates_of_block 73 24 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 73) 28 4 = true :=
  case4Coordinates_of_block 73 28 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 73) 32 4 = true :=
  case4Coordinates_of_block 73 32 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 73) 36 4 = true :=
  case4Coordinates_of_block 73 36 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 73) 40 4 = true :=
  case4Coordinates_of_block 73 40 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 73) 44 4 = true :=
  case4Coordinates_of_block 73 44 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 73) 48 4 = true :=
  case4Coordinates_of_block 73 48 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 73) 52 4 = true :=
  case4Coordinates_of_block 73 52 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 73) 56 4 = true :=
  case4Coordinates_of_block 73 56 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 73) 60 4 = true :=
  case4Coordinates_of_block 73 60 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 73) 64 4 = true :=
  case4Coordinates_of_block 73 64 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 73) 68 4 = true :=
  case4Coordinates_of_block 73 68 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 73) 72 4 = true :=
  case4Coordinates_of_block 73 72 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 73) 76 4 = true :=
  case4Coordinates_of_block 73 76 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 73) 80 4 = true :=
  case4Coordinates_of_block 73 80 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 73) 84 4 = true :=
  case4Coordinates_of_block 73 84 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 73) 88 4 = true :=
  case4Coordinates_of_block 73 88 4 case4Block73FastCheck (by decide)

theorem case4Block73CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 4 4 case4Block73CoordChunk0 case4Block73CoordChunk1

theorem case4Block73CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 8 4 case4Block73CoordinatesPrefix8 case4Block73CoordChunk2

theorem case4Block73CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 12 4 case4Block73CoordinatesPrefix12 case4Block73CoordChunk3

theorem case4Block73CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 16 4 case4Block73CoordinatesPrefix16 case4Block73CoordChunk4

theorem case4Block73CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 20 4 case4Block73CoordinatesPrefix20 case4Block73CoordChunk5

theorem case4Block73CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 24 4 case4Block73CoordinatesPrefix24 case4Block73CoordChunk6

theorem case4Block73CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 28 4 case4Block73CoordinatesPrefix28 case4Block73CoordChunk7

theorem case4Block73CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 32 4 case4Block73CoordinatesPrefix32 case4Block73CoordChunk8

theorem case4Block73CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 36 4 case4Block73CoordinatesPrefix36 case4Block73CoordChunk9

theorem case4Block73CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 40 4 case4Block73CoordinatesPrefix40 case4Block73CoordChunk10

theorem case4Block73CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 44 4 case4Block73CoordinatesPrefix44 case4Block73CoordChunk11

theorem case4Block73CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 48 4 case4Block73CoordinatesPrefix48 case4Block73CoordChunk12

theorem case4Block73CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 52 4 case4Block73CoordinatesPrefix52 case4Block73CoordChunk13

theorem case4Block73CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 56 4 case4Block73CoordinatesPrefix56 case4Block73CoordChunk14

theorem case4Block73CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 60 4 case4Block73CoordinatesPrefix60 case4Block73CoordChunk15

theorem case4Block73CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 64 4 case4Block73CoordinatesPrefix64 case4Block73CoordChunk16

theorem case4Block73CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 68 4 case4Block73CoordinatesPrefix68 case4Block73CoordChunk17

theorem case4Block73CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 72 4 case4Block73CoordinatesPrefix72 case4Block73CoordChunk18

theorem case4Block73CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 76 4 case4Block73CoordinatesPrefix76 case4Block73CoordChunk19

theorem case4Block73CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 80 4 case4Block73CoordinatesPrefix80 case4Block73CoordChunk20

theorem case4Block73CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 84 4 case4Block73CoordinatesPrefix84 case4Block73CoordChunk21

theorem case4Block73Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 73) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 73) 0 88 4 case4Block73CoordinatesPrefix88 case4Block73CoordChunk22

theorem case4Block73CacheLength :
    (case4LookupBlock case4BlockCache 73).length = 92 := by decide

theorem case4BlockChunk73 : case4RangeCheck case4BlockOk 73 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 73 case4Block73CacheLength case4Block73Coordinates)

private theorem case4Block74FastCheck : case4BlockOk 74 = true :=
  case4FastBlock_sound 74 (by decide +kernel)

theorem case4Block74CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 4 = true :=
  case4Coordinates_of_block 74 0 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 74) 4 4 = true :=
  case4Coordinates_of_block 74 4 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 74) 8 4 = true :=
  case4Coordinates_of_block 74 8 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 74) 12 4 = true :=
  case4Coordinates_of_block 74 12 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 74) 16 4 = true :=
  case4Coordinates_of_block 74 16 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 74) 20 4 = true :=
  case4Coordinates_of_block 74 20 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 74) 24 4 = true :=
  case4Coordinates_of_block 74 24 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 74) 28 4 = true :=
  case4Coordinates_of_block 74 28 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 74) 32 4 = true :=
  case4Coordinates_of_block 74 32 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 74) 36 4 = true :=
  case4Coordinates_of_block 74 36 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 74) 40 4 = true :=
  case4Coordinates_of_block 74 40 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 74) 44 4 = true :=
  case4Coordinates_of_block 74 44 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 74) 48 4 = true :=
  case4Coordinates_of_block 74 48 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 74) 52 4 = true :=
  case4Coordinates_of_block 74 52 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 74) 56 4 = true :=
  case4Coordinates_of_block 74 56 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 74) 60 4 = true :=
  case4Coordinates_of_block 74 60 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 74) 64 4 = true :=
  case4Coordinates_of_block 74 64 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 74) 68 4 = true :=
  case4Coordinates_of_block 74 68 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 74) 72 4 = true :=
  case4Coordinates_of_block 74 72 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 74) 76 4 = true :=
  case4Coordinates_of_block 74 76 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 74) 80 4 = true :=
  case4Coordinates_of_block 74 80 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 74) 84 4 = true :=
  case4Coordinates_of_block 74 84 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 74) 88 4 = true :=
  case4Coordinates_of_block 74 88 4 case4Block74FastCheck (by decide)

theorem case4Block74CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 4 4 case4Block74CoordChunk0 case4Block74CoordChunk1

theorem case4Block74CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 8 4 case4Block74CoordinatesPrefix8 case4Block74CoordChunk2

theorem case4Block74CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 12 4 case4Block74CoordinatesPrefix12 case4Block74CoordChunk3

theorem case4Block74CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 16 4 case4Block74CoordinatesPrefix16 case4Block74CoordChunk4

theorem case4Block74CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 20 4 case4Block74CoordinatesPrefix20 case4Block74CoordChunk5

theorem case4Block74CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 24 4 case4Block74CoordinatesPrefix24 case4Block74CoordChunk6

theorem case4Block74CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 28 4 case4Block74CoordinatesPrefix28 case4Block74CoordChunk7

theorem case4Block74CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 32 4 case4Block74CoordinatesPrefix32 case4Block74CoordChunk8

theorem case4Block74CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 36 4 case4Block74CoordinatesPrefix36 case4Block74CoordChunk9

theorem case4Block74CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 40 4 case4Block74CoordinatesPrefix40 case4Block74CoordChunk10

theorem case4Block74CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 44 4 case4Block74CoordinatesPrefix44 case4Block74CoordChunk11

theorem case4Block74CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 48 4 case4Block74CoordinatesPrefix48 case4Block74CoordChunk12

theorem case4Block74CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 52 4 case4Block74CoordinatesPrefix52 case4Block74CoordChunk13

theorem case4Block74CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 56 4 case4Block74CoordinatesPrefix56 case4Block74CoordChunk14

theorem case4Block74CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 60 4 case4Block74CoordinatesPrefix60 case4Block74CoordChunk15

theorem case4Block74CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 64 4 case4Block74CoordinatesPrefix64 case4Block74CoordChunk16

theorem case4Block74CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 68 4 case4Block74CoordinatesPrefix68 case4Block74CoordChunk17

theorem case4Block74CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 72 4 case4Block74CoordinatesPrefix72 case4Block74CoordChunk18

theorem case4Block74CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 76 4 case4Block74CoordinatesPrefix76 case4Block74CoordChunk19

theorem case4Block74CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 80 4 case4Block74CoordinatesPrefix80 case4Block74CoordChunk20

theorem case4Block74CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 84 4 case4Block74CoordinatesPrefix84 case4Block74CoordChunk21

theorem case4Block74Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 74) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 74) 0 88 4 case4Block74CoordinatesPrefix88 case4Block74CoordChunk22

theorem case4Block74CacheLength :
    (case4LookupBlock case4BlockCache 74).length = 92 := by decide

theorem case4BlockChunk74 : case4RangeCheck case4BlockOk 74 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 74 case4Block74CacheLength case4Block74Coordinates)

private theorem case4Block75FastCheck : case4BlockOk 75 = true :=
  case4FastBlock_sound 75 (by decide +kernel)

theorem case4Block75CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 4 = true :=
  case4Coordinates_of_block 75 0 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 75) 4 4 = true :=
  case4Coordinates_of_block 75 4 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 75) 8 4 = true :=
  case4Coordinates_of_block 75 8 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 75) 12 4 = true :=
  case4Coordinates_of_block 75 12 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 75) 16 4 = true :=
  case4Coordinates_of_block 75 16 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 75) 20 4 = true :=
  case4Coordinates_of_block 75 20 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 75) 24 4 = true :=
  case4Coordinates_of_block 75 24 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 75) 28 4 = true :=
  case4Coordinates_of_block 75 28 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 75) 32 4 = true :=
  case4Coordinates_of_block 75 32 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 75) 36 4 = true :=
  case4Coordinates_of_block 75 36 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 75) 40 4 = true :=
  case4Coordinates_of_block 75 40 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 75) 44 4 = true :=
  case4Coordinates_of_block 75 44 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 75) 48 4 = true :=
  case4Coordinates_of_block 75 48 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 75) 52 4 = true :=
  case4Coordinates_of_block 75 52 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 75) 56 4 = true :=
  case4Coordinates_of_block 75 56 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 75) 60 4 = true :=
  case4Coordinates_of_block 75 60 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 75) 64 4 = true :=
  case4Coordinates_of_block 75 64 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 75) 68 4 = true :=
  case4Coordinates_of_block 75 68 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 75) 72 4 = true :=
  case4Coordinates_of_block 75 72 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 75) 76 4 = true :=
  case4Coordinates_of_block 75 76 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 75) 80 4 = true :=
  case4Coordinates_of_block 75 80 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 75) 84 4 = true :=
  case4Coordinates_of_block 75 84 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 75) 88 4 = true :=
  case4Coordinates_of_block 75 88 4 case4Block75FastCheck (by decide)

theorem case4Block75CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 4 4 case4Block75CoordChunk0 case4Block75CoordChunk1

theorem case4Block75CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 8 4 case4Block75CoordinatesPrefix8 case4Block75CoordChunk2

theorem case4Block75CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 12 4 case4Block75CoordinatesPrefix12 case4Block75CoordChunk3

theorem case4Block75CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 16 4 case4Block75CoordinatesPrefix16 case4Block75CoordChunk4

theorem case4Block75CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 20 4 case4Block75CoordinatesPrefix20 case4Block75CoordChunk5

theorem case4Block75CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 24 4 case4Block75CoordinatesPrefix24 case4Block75CoordChunk6

theorem case4Block75CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 28 4 case4Block75CoordinatesPrefix28 case4Block75CoordChunk7

theorem case4Block75CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 32 4 case4Block75CoordinatesPrefix32 case4Block75CoordChunk8

theorem case4Block75CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 36 4 case4Block75CoordinatesPrefix36 case4Block75CoordChunk9

theorem case4Block75CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 40 4 case4Block75CoordinatesPrefix40 case4Block75CoordChunk10

theorem case4Block75CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 44 4 case4Block75CoordinatesPrefix44 case4Block75CoordChunk11

theorem case4Block75CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 48 4 case4Block75CoordinatesPrefix48 case4Block75CoordChunk12

theorem case4Block75CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 52 4 case4Block75CoordinatesPrefix52 case4Block75CoordChunk13

theorem case4Block75CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 56 4 case4Block75CoordinatesPrefix56 case4Block75CoordChunk14

theorem case4Block75CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 60 4 case4Block75CoordinatesPrefix60 case4Block75CoordChunk15

theorem case4Block75CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 64 4 case4Block75CoordinatesPrefix64 case4Block75CoordChunk16

theorem case4Block75CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 68 4 case4Block75CoordinatesPrefix68 case4Block75CoordChunk17

theorem case4Block75CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 72 4 case4Block75CoordinatesPrefix72 case4Block75CoordChunk18

theorem case4Block75CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 76 4 case4Block75CoordinatesPrefix76 case4Block75CoordChunk19

theorem case4Block75CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 80 4 case4Block75CoordinatesPrefix80 case4Block75CoordChunk20

theorem case4Block75CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 84 4 case4Block75CoordinatesPrefix84 case4Block75CoordChunk21

theorem case4Block75Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 75) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 75) 0 88 4 case4Block75CoordinatesPrefix88 case4Block75CoordChunk22

theorem case4Block75CacheLength :
    (case4LookupBlock case4BlockCache 75).length = 92 := by decide

theorem case4BlockChunk75 : case4RangeCheck case4BlockOk 75 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 75 case4Block75CacheLength case4Block75Coordinates)

private theorem case4Block76FastCheck : case4BlockOk 76 = true :=
  case4FastBlock_sound 76 (by decide +kernel)

theorem case4Block76CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 4 = true :=
  case4Coordinates_of_block 76 0 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 76) 4 4 = true :=
  case4Coordinates_of_block 76 4 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 76) 8 4 = true :=
  case4Coordinates_of_block 76 8 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 76) 12 4 = true :=
  case4Coordinates_of_block 76 12 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 76) 16 4 = true :=
  case4Coordinates_of_block 76 16 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 76) 20 4 = true :=
  case4Coordinates_of_block 76 20 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 76) 24 4 = true :=
  case4Coordinates_of_block 76 24 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 76) 28 4 = true :=
  case4Coordinates_of_block 76 28 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 76) 32 4 = true :=
  case4Coordinates_of_block 76 32 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 76) 36 4 = true :=
  case4Coordinates_of_block 76 36 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 76) 40 4 = true :=
  case4Coordinates_of_block 76 40 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 76) 44 4 = true :=
  case4Coordinates_of_block 76 44 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 76) 48 4 = true :=
  case4Coordinates_of_block 76 48 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 76) 52 4 = true :=
  case4Coordinates_of_block 76 52 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 76) 56 4 = true :=
  case4Coordinates_of_block 76 56 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 76) 60 4 = true :=
  case4Coordinates_of_block 76 60 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 76) 64 4 = true :=
  case4Coordinates_of_block 76 64 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 76) 68 4 = true :=
  case4Coordinates_of_block 76 68 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 76) 72 4 = true :=
  case4Coordinates_of_block 76 72 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 76) 76 4 = true :=
  case4Coordinates_of_block 76 76 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 76) 80 4 = true :=
  case4Coordinates_of_block 76 80 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 76) 84 4 = true :=
  case4Coordinates_of_block 76 84 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 76) 88 4 = true :=
  case4Coordinates_of_block 76 88 4 case4Block76FastCheck (by decide)

theorem case4Block76CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 4 4 case4Block76CoordChunk0 case4Block76CoordChunk1

theorem case4Block76CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 8 4 case4Block76CoordinatesPrefix8 case4Block76CoordChunk2

theorem case4Block76CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 12 4 case4Block76CoordinatesPrefix12 case4Block76CoordChunk3

theorem case4Block76CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 16 4 case4Block76CoordinatesPrefix16 case4Block76CoordChunk4

theorem case4Block76CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 20 4 case4Block76CoordinatesPrefix20 case4Block76CoordChunk5

theorem case4Block76CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 24 4 case4Block76CoordinatesPrefix24 case4Block76CoordChunk6

theorem case4Block76CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 28 4 case4Block76CoordinatesPrefix28 case4Block76CoordChunk7

theorem case4Block76CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 32 4 case4Block76CoordinatesPrefix32 case4Block76CoordChunk8

theorem case4Block76CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 36 4 case4Block76CoordinatesPrefix36 case4Block76CoordChunk9

theorem case4Block76CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 40 4 case4Block76CoordinatesPrefix40 case4Block76CoordChunk10

theorem case4Block76CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 44 4 case4Block76CoordinatesPrefix44 case4Block76CoordChunk11

theorem case4Block76CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 48 4 case4Block76CoordinatesPrefix48 case4Block76CoordChunk12

theorem case4Block76CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 52 4 case4Block76CoordinatesPrefix52 case4Block76CoordChunk13

theorem case4Block76CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 56 4 case4Block76CoordinatesPrefix56 case4Block76CoordChunk14

theorem case4Block76CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 60 4 case4Block76CoordinatesPrefix60 case4Block76CoordChunk15

theorem case4Block76CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 64 4 case4Block76CoordinatesPrefix64 case4Block76CoordChunk16

theorem case4Block76CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 68 4 case4Block76CoordinatesPrefix68 case4Block76CoordChunk17

theorem case4Block76CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 72 4 case4Block76CoordinatesPrefix72 case4Block76CoordChunk18

theorem case4Block76CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 76 4 case4Block76CoordinatesPrefix76 case4Block76CoordChunk19

theorem case4Block76CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 80 4 case4Block76CoordinatesPrefix80 case4Block76CoordChunk20

theorem case4Block76CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 84 4 case4Block76CoordinatesPrefix84 case4Block76CoordChunk21

theorem case4Block76Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 76) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 76) 0 88 4 case4Block76CoordinatesPrefix88 case4Block76CoordChunk22

theorem case4Block76CacheLength :
    (case4LookupBlock case4BlockCache 76).length = 92 := by decide

theorem case4BlockChunk76 : case4RangeCheck case4BlockOk 76 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 76 case4Block76CacheLength case4Block76Coordinates)

private theorem case4Block77FastCheck : case4BlockOk 77 = true :=
  case4FastBlock_sound 77 (by decide +kernel)

theorem case4Block77CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 4 = true :=
  case4Coordinates_of_block 77 0 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 77) 4 4 = true :=
  case4Coordinates_of_block 77 4 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 77) 8 4 = true :=
  case4Coordinates_of_block 77 8 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 77) 12 4 = true :=
  case4Coordinates_of_block 77 12 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 77) 16 4 = true :=
  case4Coordinates_of_block 77 16 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 77) 20 4 = true :=
  case4Coordinates_of_block 77 20 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 77) 24 4 = true :=
  case4Coordinates_of_block 77 24 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 77) 28 4 = true :=
  case4Coordinates_of_block 77 28 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 77) 32 4 = true :=
  case4Coordinates_of_block 77 32 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 77) 36 4 = true :=
  case4Coordinates_of_block 77 36 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 77) 40 4 = true :=
  case4Coordinates_of_block 77 40 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 77) 44 4 = true :=
  case4Coordinates_of_block 77 44 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 77) 48 4 = true :=
  case4Coordinates_of_block 77 48 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 77) 52 4 = true :=
  case4Coordinates_of_block 77 52 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 77) 56 4 = true :=
  case4Coordinates_of_block 77 56 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 77) 60 4 = true :=
  case4Coordinates_of_block 77 60 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 77) 64 4 = true :=
  case4Coordinates_of_block 77 64 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 77) 68 4 = true :=
  case4Coordinates_of_block 77 68 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 77) 72 4 = true :=
  case4Coordinates_of_block 77 72 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 77) 76 4 = true :=
  case4Coordinates_of_block 77 76 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 77) 80 4 = true :=
  case4Coordinates_of_block 77 80 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 77) 84 4 = true :=
  case4Coordinates_of_block 77 84 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 77) 88 4 = true :=
  case4Coordinates_of_block 77 88 4 case4Block77FastCheck (by decide)

theorem case4Block77CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 4 4 case4Block77CoordChunk0 case4Block77CoordChunk1

theorem case4Block77CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 8 4 case4Block77CoordinatesPrefix8 case4Block77CoordChunk2

theorem case4Block77CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 12 4 case4Block77CoordinatesPrefix12 case4Block77CoordChunk3

theorem case4Block77CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 16 4 case4Block77CoordinatesPrefix16 case4Block77CoordChunk4

theorem case4Block77CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 20 4 case4Block77CoordinatesPrefix20 case4Block77CoordChunk5

theorem case4Block77CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 24 4 case4Block77CoordinatesPrefix24 case4Block77CoordChunk6

theorem case4Block77CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 28 4 case4Block77CoordinatesPrefix28 case4Block77CoordChunk7

theorem case4Block77CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 32 4 case4Block77CoordinatesPrefix32 case4Block77CoordChunk8

theorem case4Block77CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 36 4 case4Block77CoordinatesPrefix36 case4Block77CoordChunk9

theorem case4Block77CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 40 4 case4Block77CoordinatesPrefix40 case4Block77CoordChunk10

theorem case4Block77CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 44 4 case4Block77CoordinatesPrefix44 case4Block77CoordChunk11

theorem case4Block77CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 48 4 case4Block77CoordinatesPrefix48 case4Block77CoordChunk12

theorem case4Block77CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 52 4 case4Block77CoordinatesPrefix52 case4Block77CoordChunk13

theorem case4Block77CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 56 4 case4Block77CoordinatesPrefix56 case4Block77CoordChunk14

theorem case4Block77CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 60 4 case4Block77CoordinatesPrefix60 case4Block77CoordChunk15

theorem case4Block77CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 64 4 case4Block77CoordinatesPrefix64 case4Block77CoordChunk16

theorem case4Block77CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 68 4 case4Block77CoordinatesPrefix68 case4Block77CoordChunk17

theorem case4Block77CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 72 4 case4Block77CoordinatesPrefix72 case4Block77CoordChunk18

theorem case4Block77CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 76 4 case4Block77CoordinatesPrefix76 case4Block77CoordChunk19

theorem case4Block77CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 80 4 case4Block77CoordinatesPrefix80 case4Block77CoordChunk20

theorem case4Block77CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 84 4 case4Block77CoordinatesPrefix84 case4Block77CoordChunk21

theorem case4Block77Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 77) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 77) 0 88 4 case4Block77CoordinatesPrefix88 case4Block77CoordChunk22

theorem case4Block77CacheLength :
    (case4LookupBlock case4BlockCache 77).length = 92 := by decide

theorem case4BlockChunk77 : case4RangeCheck case4BlockOk 77 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 77 case4Block77CacheLength case4Block77Coordinates)

private theorem case4Block78FastCheck : case4BlockOk 78 = true :=
  case4FastBlock_sound 78 (by decide +kernel)

theorem case4Block78CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 4 = true :=
  case4Coordinates_of_block 78 0 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 78) 4 4 = true :=
  case4Coordinates_of_block 78 4 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 78) 8 4 = true :=
  case4Coordinates_of_block 78 8 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 78) 12 4 = true :=
  case4Coordinates_of_block 78 12 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 78) 16 4 = true :=
  case4Coordinates_of_block 78 16 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 78) 20 4 = true :=
  case4Coordinates_of_block 78 20 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 78) 24 4 = true :=
  case4Coordinates_of_block 78 24 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 78) 28 4 = true :=
  case4Coordinates_of_block 78 28 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 78) 32 4 = true :=
  case4Coordinates_of_block 78 32 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 78) 36 4 = true :=
  case4Coordinates_of_block 78 36 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 78) 40 4 = true :=
  case4Coordinates_of_block 78 40 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 78) 44 4 = true :=
  case4Coordinates_of_block 78 44 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 78) 48 4 = true :=
  case4Coordinates_of_block 78 48 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 78) 52 4 = true :=
  case4Coordinates_of_block 78 52 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 78) 56 4 = true :=
  case4Coordinates_of_block 78 56 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 78) 60 4 = true :=
  case4Coordinates_of_block 78 60 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 78) 64 4 = true :=
  case4Coordinates_of_block 78 64 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 78) 68 4 = true :=
  case4Coordinates_of_block 78 68 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 78) 72 4 = true :=
  case4Coordinates_of_block 78 72 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 78) 76 4 = true :=
  case4Coordinates_of_block 78 76 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 78) 80 4 = true :=
  case4Coordinates_of_block 78 80 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 78) 84 4 = true :=
  case4Coordinates_of_block 78 84 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 78) 88 4 = true :=
  case4Coordinates_of_block 78 88 4 case4Block78FastCheck (by decide)

theorem case4Block78CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 4 4 case4Block78CoordChunk0 case4Block78CoordChunk1

theorem case4Block78CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 8 4 case4Block78CoordinatesPrefix8 case4Block78CoordChunk2

theorem case4Block78CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 12 4 case4Block78CoordinatesPrefix12 case4Block78CoordChunk3

theorem case4Block78CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 16 4 case4Block78CoordinatesPrefix16 case4Block78CoordChunk4

theorem case4Block78CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 20 4 case4Block78CoordinatesPrefix20 case4Block78CoordChunk5

theorem case4Block78CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 24 4 case4Block78CoordinatesPrefix24 case4Block78CoordChunk6

theorem case4Block78CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 28 4 case4Block78CoordinatesPrefix28 case4Block78CoordChunk7

theorem case4Block78CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 32 4 case4Block78CoordinatesPrefix32 case4Block78CoordChunk8

theorem case4Block78CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 36 4 case4Block78CoordinatesPrefix36 case4Block78CoordChunk9

theorem case4Block78CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 40 4 case4Block78CoordinatesPrefix40 case4Block78CoordChunk10

theorem case4Block78CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 44 4 case4Block78CoordinatesPrefix44 case4Block78CoordChunk11

theorem case4Block78CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 48 4 case4Block78CoordinatesPrefix48 case4Block78CoordChunk12

theorem case4Block78CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 52 4 case4Block78CoordinatesPrefix52 case4Block78CoordChunk13

theorem case4Block78CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 56 4 case4Block78CoordinatesPrefix56 case4Block78CoordChunk14

theorem case4Block78CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 60 4 case4Block78CoordinatesPrefix60 case4Block78CoordChunk15

theorem case4Block78CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 64 4 case4Block78CoordinatesPrefix64 case4Block78CoordChunk16

theorem case4Block78CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 68 4 case4Block78CoordinatesPrefix68 case4Block78CoordChunk17

theorem case4Block78CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 72 4 case4Block78CoordinatesPrefix72 case4Block78CoordChunk18

theorem case4Block78CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 76 4 case4Block78CoordinatesPrefix76 case4Block78CoordChunk19

theorem case4Block78CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 80 4 case4Block78CoordinatesPrefix80 case4Block78CoordChunk20

theorem case4Block78CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 84 4 case4Block78CoordinatesPrefix84 case4Block78CoordChunk21

theorem case4Block78Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 78) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 78) 0 88 4 case4Block78CoordinatesPrefix88 case4Block78CoordChunk22

theorem case4Block78CacheLength :
    (case4LookupBlock case4BlockCache 78).length = 92 := by decide

theorem case4BlockChunk78 : case4RangeCheck case4BlockOk 78 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 78 case4Block78CacheLength case4Block78Coordinates)

private theorem case4Block79FastCheck : case4BlockOk 79 = true :=
  case4FastBlock_sound 79 (by decide +kernel)

theorem case4Block79CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 4 = true :=
  case4Coordinates_of_block 79 0 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 79) 4 4 = true :=
  case4Coordinates_of_block 79 4 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 79) 8 4 = true :=
  case4Coordinates_of_block 79 8 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 79) 12 4 = true :=
  case4Coordinates_of_block 79 12 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 79) 16 4 = true :=
  case4Coordinates_of_block 79 16 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 79) 20 4 = true :=
  case4Coordinates_of_block 79 20 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 79) 24 4 = true :=
  case4Coordinates_of_block 79 24 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 79) 28 4 = true :=
  case4Coordinates_of_block 79 28 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 79) 32 4 = true :=
  case4Coordinates_of_block 79 32 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 79) 36 4 = true :=
  case4Coordinates_of_block 79 36 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 79) 40 4 = true :=
  case4Coordinates_of_block 79 40 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 79) 44 4 = true :=
  case4Coordinates_of_block 79 44 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 79) 48 4 = true :=
  case4Coordinates_of_block 79 48 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 79) 52 4 = true :=
  case4Coordinates_of_block 79 52 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 79) 56 4 = true :=
  case4Coordinates_of_block 79 56 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 79) 60 4 = true :=
  case4Coordinates_of_block 79 60 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 79) 64 4 = true :=
  case4Coordinates_of_block 79 64 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 79) 68 4 = true :=
  case4Coordinates_of_block 79 68 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 79) 72 4 = true :=
  case4Coordinates_of_block 79 72 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 79) 76 4 = true :=
  case4Coordinates_of_block 79 76 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 79) 80 4 = true :=
  case4Coordinates_of_block 79 80 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 79) 84 4 = true :=
  case4Coordinates_of_block 79 84 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 79) 88 4 = true :=
  case4Coordinates_of_block 79 88 4 case4Block79FastCheck (by decide)

theorem case4Block79CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 4 4 case4Block79CoordChunk0 case4Block79CoordChunk1

theorem case4Block79CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 8 4 case4Block79CoordinatesPrefix8 case4Block79CoordChunk2

theorem case4Block79CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 12 4 case4Block79CoordinatesPrefix12 case4Block79CoordChunk3

theorem case4Block79CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 16 4 case4Block79CoordinatesPrefix16 case4Block79CoordChunk4

theorem case4Block79CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 20 4 case4Block79CoordinatesPrefix20 case4Block79CoordChunk5

theorem case4Block79CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 24 4 case4Block79CoordinatesPrefix24 case4Block79CoordChunk6

theorem case4Block79CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 28 4 case4Block79CoordinatesPrefix28 case4Block79CoordChunk7

theorem case4Block79CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 32 4 case4Block79CoordinatesPrefix32 case4Block79CoordChunk8

theorem case4Block79CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 36 4 case4Block79CoordinatesPrefix36 case4Block79CoordChunk9

theorem case4Block79CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 40 4 case4Block79CoordinatesPrefix40 case4Block79CoordChunk10

theorem case4Block79CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 44 4 case4Block79CoordinatesPrefix44 case4Block79CoordChunk11

theorem case4Block79CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 48 4 case4Block79CoordinatesPrefix48 case4Block79CoordChunk12

theorem case4Block79CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 52 4 case4Block79CoordinatesPrefix52 case4Block79CoordChunk13

theorem case4Block79CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 56 4 case4Block79CoordinatesPrefix56 case4Block79CoordChunk14

theorem case4Block79CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 60 4 case4Block79CoordinatesPrefix60 case4Block79CoordChunk15

theorem case4Block79CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 64 4 case4Block79CoordinatesPrefix64 case4Block79CoordChunk16

theorem case4Block79CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 68 4 case4Block79CoordinatesPrefix68 case4Block79CoordChunk17

theorem case4Block79CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 72 4 case4Block79CoordinatesPrefix72 case4Block79CoordChunk18

theorem case4Block79CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 76 4 case4Block79CoordinatesPrefix76 case4Block79CoordChunk19

theorem case4Block79CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 80 4 case4Block79CoordinatesPrefix80 case4Block79CoordChunk20

theorem case4Block79CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 84 4 case4Block79CoordinatesPrefix84 case4Block79CoordChunk21

theorem case4Block79Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 79) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 79) 0 88 4 case4Block79CoordinatesPrefix88 case4Block79CoordChunk22

theorem case4Block79CacheLength :
    (case4LookupBlock case4BlockCache 79).length = 92 := by decide

theorem case4BlockChunk79 : case4RangeCheck case4BlockOk 79 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 79 case4Block79CacheLength case4Block79Coordinates)

end Conjectures.Erdos.P931.FourThree
