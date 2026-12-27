module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block20FastCheck : case7BlockOk 20 = true :=
  case7FastBlock_sound 20 (by decide +kernel)

theorem case7Block20CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 4 = true :=
  case7Coordinates_of_block 20 0 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 20) 4 4 = true :=
  case7Coordinates_of_block 20 4 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 20) 8 4 = true :=
  case7Coordinates_of_block 20 8 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 20) 12 4 = true :=
  case7Coordinates_of_block 20 12 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 20) 16 4 = true :=
  case7Coordinates_of_block 20 16 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 20) 20 4 = true :=
  case7Coordinates_of_block 20 20 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 20) 24 4 = true :=
  case7Coordinates_of_block 20 24 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 20) 28 4 = true :=
  case7Coordinates_of_block 20 28 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 20) 32 4 = true :=
  case7Coordinates_of_block 20 32 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 20) 36 4 = true :=
  case7Coordinates_of_block 20 36 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 20) 40 4 = true :=
  case7Coordinates_of_block 20 40 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 20) 44 4 = true :=
  case7Coordinates_of_block 20 44 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 20) 48 4 = true :=
  case7Coordinates_of_block 20 48 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 20) 52 4 = true :=
  case7Coordinates_of_block 20 52 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 20) 56 4 = true :=
  case7Coordinates_of_block 20 56 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 20) 60 4 = true :=
  case7Coordinates_of_block 20 60 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 20) 64 4 = true :=
  case7Coordinates_of_block 20 64 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 20) 68 4 = true :=
  case7Coordinates_of_block 20 68 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 20) 72 4 = true :=
  case7Coordinates_of_block 20 72 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 20) 76 4 = true :=
  case7Coordinates_of_block 20 76 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 20) 80 4 = true :=
  case7Coordinates_of_block 20 80 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 20) 84 4 = true :=
  case7Coordinates_of_block 20 84 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 20) 88 4 = true :=
  case7Coordinates_of_block 20 88 4 case7Block20FastCheck (by decide)

theorem case7Block20CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 4 4 case7Block20CoordChunk0 case7Block20CoordChunk1

theorem case7Block20CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 8 4 case7Block20CoordinatesPrefix8 case7Block20CoordChunk2

theorem case7Block20CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 12 4 case7Block20CoordinatesPrefix12 case7Block20CoordChunk3

theorem case7Block20CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 16 4 case7Block20CoordinatesPrefix16 case7Block20CoordChunk4

theorem case7Block20CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 20 4 case7Block20CoordinatesPrefix20 case7Block20CoordChunk5

theorem case7Block20CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 24 4 case7Block20CoordinatesPrefix24 case7Block20CoordChunk6

theorem case7Block20CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 28 4 case7Block20CoordinatesPrefix28 case7Block20CoordChunk7

theorem case7Block20CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 32 4 case7Block20CoordinatesPrefix32 case7Block20CoordChunk8

theorem case7Block20CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 36 4 case7Block20CoordinatesPrefix36 case7Block20CoordChunk9

theorem case7Block20CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 40 4 case7Block20CoordinatesPrefix40 case7Block20CoordChunk10

theorem case7Block20CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 44 4 case7Block20CoordinatesPrefix44 case7Block20CoordChunk11

theorem case7Block20CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 48 4 case7Block20CoordinatesPrefix48 case7Block20CoordChunk12

theorem case7Block20CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 52 4 case7Block20CoordinatesPrefix52 case7Block20CoordChunk13

theorem case7Block20CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 56 4 case7Block20CoordinatesPrefix56 case7Block20CoordChunk14

theorem case7Block20CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 60 4 case7Block20CoordinatesPrefix60 case7Block20CoordChunk15

theorem case7Block20CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 64 4 case7Block20CoordinatesPrefix64 case7Block20CoordChunk16

theorem case7Block20CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 68 4 case7Block20CoordinatesPrefix68 case7Block20CoordChunk17

theorem case7Block20CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 72 4 case7Block20CoordinatesPrefix72 case7Block20CoordChunk18

theorem case7Block20CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 76 4 case7Block20CoordinatesPrefix76 case7Block20CoordChunk19

theorem case7Block20CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 80 4 case7Block20CoordinatesPrefix80 case7Block20CoordChunk20

theorem case7Block20CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 84 4 case7Block20CoordinatesPrefix84 case7Block20CoordChunk21

theorem case7Block20Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 20) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 20) 0 88 4 case7Block20CoordinatesPrefix88 case7Block20CoordChunk22

theorem case7Block20CacheLength :
    (case7LookupBlock case7BlockCache 20).length = 92 := by decide

theorem case7BlockChunk20 : case7RangeCheck case7BlockOk 20 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 20 case7Block20CacheLength case7Block20Coordinates)

private theorem case7Block21FastCheck : case7BlockOk 21 = true :=
  case7FastBlock_sound 21 (by decide +kernel)

theorem case7Block21CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 4 = true :=
  case7Coordinates_of_block 21 0 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 21) 4 4 = true :=
  case7Coordinates_of_block 21 4 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 21) 8 4 = true :=
  case7Coordinates_of_block 21 8 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 21) 12 4 = true :=
  case7Coordinates_of_block 21 12 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 21) 16 4 = true :=
  case7Coordinates_of_block 21 16 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 21) 20 4 = true :=
  case7Coordinates_of_block 21 20 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 21) 24 4 = true :=
  case7Coordinates_of_block 21 24 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 21) 28 4 = true :=
  case7Coordinates_of_block 21 28 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 21) 32 4 = true :=
  case7Coordinates_of_block 21 32 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 21) 36 4 = true :=
  case7Coordinates_of_block 21 36 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 21) 40 4 = true :=
  case7Coordinates_of_block 21 40 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 21) 44 4 = true :=
  case7Coordinates_of_block 21 44 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 21) 48 4 = true :=
  case7Coordinates_of_block 21 48 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 21) 52 4 = true :=
  case7Coordinates_of_block 21 52 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 21) 56 4 = true :=
  case7Coordinates_of_block 21 56 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 21) 60 4 = true :=
  case7Coordinates_of_block 21 60 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 21) 64 4 = true :=
  case7Coordinates_of_block 21 64 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 21) 68 4 = true :=
  case7Coordinates_of_block 21 68 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 21) 72 4 = true :=
  case7Coordinates_of_block 21 72 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 21) 76 4 = true :=
  case7Coordinates_of_block 21 76 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 21) 80 4 = true :=
  case7Coordinates_of_block 21 80 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 21) 84 4 = true :=
  case7Coordinates_of_block 21 84 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 21) 88 4 = true :=
  case7Coordinates_of_block 21 88 4 case7Block21FastCheck (by decide)

theorem case7Block21CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 4 4 case7Block21CoordChunk0 case7Block21CoordChunk1

theorem case7Block21CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 8 4 case7Block21CoordinatesPrefix8 case7Block21CoordChunk2

theorem case7Block21CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 12 4 case7Block21CoordinatesPrefix12 case7Block21CoordChunk3

theorem case7Block21CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 16 4 case7Block21CoordinatesPrefix16 case7Block21CoordChunk4

theorem case7Block21CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 20 4 case7Block21CoordinatesPrefix20 case7Block21CoordChunk5

theorem case7Block21CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 24 4 case7Block21CoordinatesPrefix24 case7Block21CoordChunk6

theorem case7Block21CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 28 4 case7Block21CoordinatesPrefix28 case7Block21CoordChunk7

theorem case7Block21CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 32 4 case7Block21CoordinatesPrefix32 case7Block21CoordChunk8

theorem case7Block21CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 36 4 case7Block21CoordinatesPrefix36 case7Block21CoordChunk9

theorem case7Block21CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 40 4 case7Block21CoordinatesPrefix40 case7Block21CoordChunk10

theorem case7Block21CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 44 4 case7Block21CoordinatesPrefix44 case7Block21CoordChunk11

theorem case7Block21CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 48 4 case7Block21CoordinatesPrefix48 case7Block21CoordChunk12

theorem case7Block21CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 52 4 case7Block21CoordinatesPrefix52 case7Block21CoordChunk13

theorem case7Block21CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 56 4 case7Block21CoordinatesPrefix56 case7Block21CoordChunk14

theorem case7Block21CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 60 4 case7Block21CoordinatesPrefix60 case7Block21CoordChunk15

theorem case7Block21CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 64 4 case7Block21CoordinatesPrefix64 case7Block21CoordChunk16

theorem case7Block21CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 68 4 case7Block21CoordinatesPrefix68 case7Block21CoordChunk17

theorem case7Block21CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 72 4 case7Block21CoordinatesPrefix72 case7Block21CoordChunk18

theorem case7Block21CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 76 4 case7Block21CoordinatesPrefix76 case7Block21CoordChunk19

theorem case7Block21CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 80 4 case7Block21CoordinatesPrefix80 case7Block21CoordChunk20

theorem case7Block21CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 84 4 case7Block21CoordinatesPrefix84 case7Block21CoordChunk21

theorem case7Block21Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 21) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 21) 0 88 4 case7Block21CoordinatesPrefix88 case7Block21CoordChunk22

theorem case7Block21CacheLength :
    (case7LookupBlock case7BlockCache 21).length = 92 := by decide

theorem case7BlockChunk21 : case7RangeCheck case7BlockOk 21 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 21 case7Block21CacheLength case7Block21Coordinates)

private theorem case7Block22FastCheck : case7BlockOk 22 = true :=
  case7FastBlock_sound 22 (by decide +kernel)

theorem case7Block22CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 4 = true :=
  case7Coordinates_of_block 22 0 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 22) 4 4 = true :=
  case7Coordinates_of_block 22 4 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 22) 8 4 = true :=
  case7Coordinates_of_block 22 8 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 22) 12 4 = true :=
  case7Coordinates_of_block 22 12 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 22) 16 4 = true :=
  case7Coordinates_of_block 22 16 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 22) 20 4 = true :=
  case7Coordinates_of_block 22 20 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 22) 24 4 = true :=
  case7Coordinates_of_block 22 24 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 22) 28 4 = true :=
  case7Coordinates_of_block 22 28 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 22) 32 4 = true :=
  case7Coordinates_of_block 22 32 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 22) 36 4 = true :=
  case7Coordinates_of_block 22 36 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 22) 40 4 = true :=
  case7Coordinates_of_block 22 40 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 22) 44 4 = true :=
  case7Coordinates_of_block 22 44 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 22) 48 4 = true :=
  case7Coordinates_of_block 22 48 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 22) 52 4 = true :=
  case7Coordinates_of_block 22 52 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 22) 56 4 = true :=
  case7Coordinates_of_block 22 56 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 22) 60 4 = true :=
  case7Coordinates_of_block 22 60 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 22) 64 4 = true :=
  case7Coordinates_of_block 22 64 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 22) 68 4 = true :=
  case7Coordinates_of_block 22 68 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 22) 72 4 = true :=
  case7Coordinates_of_block 22 72 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 22) 76 4 = true :=
  case7Coordinates_of_block 22 76 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 22) 80 4 = true :=
  case7Coordinates_of_block 22 80 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 22) 84 4 = true :=
  case7Coordinates_of_block 22 84 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 22) 88 4 = true :=
  case7Coordinates_of_block 22 88 4 case7Block22FastCheck (by decide)

theorem case7Block22CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 4 4 case7Block22CoordChunk0 case7Block22CoordChunk1

theorem case7Block22CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 8 4 case7Block22CoordinatesPrefix8 case7Block22CoordChunk2

theorem case7Block22CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 12 4 case7Block22CoordinatesPrefix12 case7Block22CoordChunk3

theorem case7Block22CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 16 4 case7Block22CoordinatesPrefix16 case7Block22CoordChunk4

theorem case7Block22CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 20 4 case7Block22CoordinatesPrefix20 case7Block22CoordChunk5

theorem case7Block22CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 24 4 case7Block22CoordinatesPrefix24 case7Block22CoordChunk6

theorem case7Block22CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 28 4 case7Block22CoordinatesPrefix28 case7Block22CoordChunk7

theorem case7Block22CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 32 4 case7Block22CoordinatesPrefix32 case7Block22CoordChunk8

theorem case7Block22CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 36 4 case7Block22CoordinatesPrefix36 case7Block22CoordChunk9

theorem case7Block22CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 40 4 case7Block22CoordinatesPrefix40 case7Block22CoordChunk10

theorem case7Block22CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 44 4 case7Block22CoordinatesPrefix44 case7Block22CoordChunk11

theorem case7Block22CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 48 4 case7Block22CoordinatesPrefix48 case7Block22CoordChunk12

theorem case7Block22CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 52 4 case7Block22CoordinatesPrefix52 case7Block22CoordChunk13

theorem case7Block22CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 56 4 case7Block22CoordinatesPrefix56 case7Block22CoordChunk14

theorem case7Block22CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 60 4 case7Block22CoordinatesPrefix60 case7Block22CoordChunk15

theorem case7Block22CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 64 4 case7Block22CoordinatesPrefix64 case7Block22CoordChunk16

theorem case7Block22CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 68 4 case7Block22CoordinatesPrefix68 case7Block22CoordChunk17

theorem case7Block22CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 72 4 case7Block22CoordinatesPrefix72 case7Block22CoordChunk18

theorem case7Block22CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 76 4 case7Block22CoordinatesPrefix76 case7Block22CoordChunk19

theorem case7Block22CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 80 4 case7Block22CoordinatesPrefix80 case7Block22CoordChunk20

theorem case7Block22CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 84 4 case7Block22CoordinatesPrefix84 case7Block22CoordChunk21

theorem case7Block22Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 22) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 22) 0 88 4 case7Block22CoordinatesPrefix88 case7Block22CoordChunk22

theorem case7Block22CacheLength :
    (case7LookupBlock case7BlockCache 22).length = 92 := by decide

theorem case7BlockChunk22 : case7RangeCheck case7BlockOk 22 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 22 case7Block22CacheLength case7Block22Coordinates)

private theorem case7Block23FastCheck : case7BlockOk 23 = true :=
  case7FastBlock_sound 23 (by decide +kernel)

theorem case7Block23CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 4 = true :=
  case7Coordinates_of_block 23 0 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 23) 4 4 = true :=
  case7Coordinates_of_block 23 4 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 23) 8 4 = true :=
  case7Coordinates_of_block 23 8 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 23) 12 4 = true :=
  case7Coordinates_of_block 23 12 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 23) 16 4 = true :=
  case7Coordinates_of_block 23 16 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 23) 20 4 = true :=
  case7Coordinates_of_block 23 20 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 23) 24 4 = true :=
  case7Coordinates_of_block 23 24 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 23) 28 4 = true :=
  case7Coordinates_of_block 23 28 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 23) 32 4 = true :=
  case7Coordinates_of_block 23 32 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 23) 36 4 = true :=
  case7Coordinates_of_block 23 36 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 23) 40 4 = true :=
  case7Coordinates_of_block 23 40 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 23) 44 4 = true :=
  case7Coordinates_of_block 23 44 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 23) 48 4 = true :=
  case7Coordinates_of_block 23 48 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 23) 52 4 = true :=
  case7Coordinates_of_block 23 52 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 23) 56 4 = true :=
  case7Coordinates_of_block 23 56 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 23) 60 4 = true :=
  case7Coordinates_of_block 23 60 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 23) 64 4 = true :=
  case7Coordinates_of_block 23 64 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 23) 68 4 = true :=
  case7Coordinates_of_block 23 68 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 23) 72 4 = true :=
  case7Coordinates_of_block 23 72 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 23) 76 4 = true :=
  case7Coordinates_of_block 23 76 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 23) 80 4 = true :=
  case7Coordinates_of_block 23 80 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 23) 84 4 = true :=
  case7Coordinates_of_block 23 84 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 23) 88 4 = true :=
  case7Coordinates_of_block 23 88 4 case7Block23FastCheck (by decide)

theorem case7Block23CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 4 4 case7Block23CoordChunk0 case7Block23CoordChunk1

theorem case7Block23CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 8 4 case7Block23CoordinatesPrefix8 case7Block23CoordChunk2

theorem case7Block23CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 12 4 case7Block23CoordinatesPrefix12 case7Block23CoordChunk3

theorem case7Block23CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 16 4 case7Block23CoordinatesPrefix16 case7Block23CoordChunk4

theorem case7Block23CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 20 4 case7Block23CoordinatesPrefix20 case7Block23CoordChunk5

theorem case7Block23CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 24 4 case7Block23CoordinatesPrefix24 case7Block23CoordChunk6

theorem case7Block23CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 28 4 case7Block23CoordinatesPrefix28 case7Block23CoordChunk7

theorem case7Block23CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 32 4 case7Block23CoordinatesPrefix32 case7Block23CoordChunk8

theorem case7Block23CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 36 4 case7Block23CoordinatesPrefix36 case7Block23CoordChunk9

theorem case7Block23CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 40 4 case7Block23CoordinatesPrefix40 case7Block23CoordChunk10

theorem case7Block23CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 44 4 case7Block23CoordinatesPrefix44 case7Block23CoordChunk11

theorem case7Block23CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 48 4 case7Block23CoordinatesPrefix48 case7Block23CoordChunk12

theorem case7Block23CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 52 4 case7Block23CoordinatesPrefix52 case7Block23CoordChunk13

theorem case7Block23CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 56 4 case7Block23CoordinatesPrefix56 case7Block23CoordChunk14

theorem case7Block23CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 60 4 case7Block23CoordinatesPrefix60 case7Block23CoordChunk15

theorem case7Block23CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 64 4 case7Block23CoordinatesPrefix64 case7Block23CoordChunk16

theorem case7Block23CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 68 4 case7Block23CoordinatesPrefix68 case7Block23CoordChunk17

theorem case7Block23CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 72 4 case7Block23CoordinatesPrefix72 case7Block23CoordChunk18

theorem case7Block23CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 76 4 case7Block23CoordinatesPrefix76 case7Block23CoordChunk19

theorem case7Block23CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 80 4 case7Block23CoordinatesPrefix80 case7Block23CoordChunk20

theorem case7Block23CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 84 4 case7Block23CoordinatesPrefix84 case7Block23CoordChunk21

theorem case7Block23Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 23) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 23) 0 88 4 case7Block23CoordinatesPrefix88 case7Block23CoordChunk22

theorem case7Block23CacheLength :
    (case7LookupBlock case7BlockCache 23).length = 92 := by decide

theorem case7BlockChunk23 : case7RangeCheck case7BlockOk 23 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 23 case7Block23CacheLength case7Block23Coordinates)

private theorem case7Block24FastCheck : case7BlockOk 24 = true :=
  case7FastBlock_sound 24 (by decide +kernel)

theorem case7Block24CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 4 = true :=
  case7Coordinates_of_block 24 0 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 24) 4 4 = true :=
  case7Coordinates_of_block 24 4 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 24) 8 4 = true :=
  case7Coordinates_of_block 24 8 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 24) 12 4 = true :=
  case7Coordinates_of_block 24 12 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 24) 16 4 = true :=
  case7Coordinates_of_block 24 16 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 24) 20 4 = true :=
  case7Coordinates_of_block 24 20 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 24) 24 4 = true :=
  case7Coordinates_of_block 24 24 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 24) 28 4 = true :=
  case7Coordinates_of_block 24 28 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 24) 32 4 = true :=
  case7Coordinates_of_block 24 32 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 24) 36 4 = true :=
  case7Coordinates_of_block 24 36 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 24) 40 4 = true :=
  case7Coordinates_of_block 24 40 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 24) 44 4 = true :=
  case7Coordinates_of_block 24 44 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 24) 48 4 = true :=
  case7Coordinates_of_block 24 48 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 24) 52 4 = true :=
  case7Coordinates_of_block 24 52 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 24) 56 4 = true :=
  case7Coordinates_of_block 24 56 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 24) 60 4 = true :=
  case7Coordinates_of_block 24 60 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 24) 64 4 = true :=
  case7Coordinates_of_block 24 64 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 24) 68 4 = true :=
  case7Coordinates_of_block 24 68 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 24) 72 4 = true :=
  case7Coordinates_of_block 24 72 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 24) 76 4 = true :=
  case7Coordinates_of_block 24 76 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 24) 80 4 = true :=
  case7Coordinates_of_block 24 80 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 24) 84 4 = true :=
  case7Coordinates_of_block 24 84 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 24) 88 4 = true :=
  case7Coordinates_of_block 24 88 4 case7Block24FastCheck (by decide)

theorem case7Block24CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 4 4 case7Block24CoordChunk0 case7Block24CoordChunk1

theorem case7Block24CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 8 4 case7Block24CoordinatesPrefix8 case7Block24CoordChunk2

theorem case7Block24CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 12 4 case7Block24CoordinatesPrefix12 case7Block24CoordChunk3

theorem case7Block24CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 16 4 case7Block24CoordinatesPrefix16 case7Block24CoordChunk4

theorem case7Block24CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 20 4 case7Block24CoordinatesPrefix20 case7Block24CoordChunk5

theorem case7Block24CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 24 4 case7Block24CoordinatesPrefix24 case7Block24CoordChunk6

theorem case7Block24CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 28 4 case7Block24CoordinatesPrefix28 case7Block24CoordChunk7

theorem case7Block24CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 32 4 case7Block24CoordinatesPrefix32 case7Block24CoordChunk8

theorem case7Block24CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 36 4 case7Block24CoordinatesPrefix36 case7Block24CoordChunk9

theorem case7Block24CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 40 4 case7Block24CoordinatesPrefix40 case7Block24CoordChunk10

theorem case7Block24CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 44 4 case7Block24CoordinatesPrefix44 case7Block24CoordChunk11

theorem case7Block24CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 48 4 case7Block24CoordinatesPrefix48 case7Block24CoordChunk12

theorem case7Block24CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 52 4 case7Block24CoordinatesPrefix52 case7Block24CoordChunk13

theorem case7Block24CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 56 4 case7Block24CoordinatesPrefix56 case7Block24CoordChunk14

theorem case7Block24CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 60 4 case7Block24CoordinatesPrefix60 case7Block24CoordChunk15

theorem case7Block24CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 64 4 case7Block24CoordinatesPrefix64 case7Block24CoordChunk16

theorem case7Block24CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 68 4 case7Block24CoordinatesPrefix68 case7Block24CoordChunk17

theorem case7Block24CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 72 4 case7Block24CoordinatesPrefix72 case7Block24CoordChunk18

theorem case7Block24CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 76 4 case7Block24CoordinatesPrefix76 case7Block24CoordChunk19

theorem case7Block24CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 80 4 case7Block24CoordinatesPrefix80 case7Block24CoordChunk20

theorem case7Block24CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 84 4 case7Block24CoordinatesPrefix84 case7Block24CoordChunk21

theorem case7Block24Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 24) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 24) 0 88 4 case7Block24CoordinatesPrefix88 case7Block24CoordChunk22

theorem case7Block24CacheLength :
    (case7LookupBlock case7BlockCache 24).length = 92 := by decide

theorem case7BlockChunk24 : case7RangeCheck case7BlockOk 24 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 24 case7Block24CacheLength case7Block24Coordinates)

private theorem case7Block25FastCheck : case7BlockOk 25 = true :=
  case7FastBlock_sound 25 (by decide +kernel)

theorem case7Block25CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 4 = true :=
  case7Coordinates_of_block 25 0 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 25) 4 4 = true :=
  case7Coordinates_of_block 25 4 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 25) 8 4 = true :=
  case7Coordinates_of_block 25 8 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 25) 12 4 = true :=
  case7Coordinates_of_block 25 12 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 25) 16 4 = true :=
  case7Coordinates_of_block 25 16 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 25) 20 4 = true :=
  case7Coordinates_of_block 25 20 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 25) 24 4 = true :=
  case7Coordinates_of_block 25 24 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 25) 28 4 = true :=
  case7Coordinates_of_block 25 28 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 25) 32 4 = true :=
  case7Coordinates_of_block 25 32 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 25) 36 4 = true :=
  case7Coordinates_of_block 25 36 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 25) 40 4 = true :=
  case7Coordinates_of_block 25 40 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 25) 44 4 = true :=
  case7Coordinates_of_block 25 44 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 25) 48 4 = true :=
  case7Coordinates_of_block 25 48 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 25) 52 4 = true :=
  case7Coordinates_of_block 25 52 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 25) 56 4 = true :=
  case7Coordinates_of_block 25 56 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 25) 60 4 = true :=
  case7Coordinates_of_block 25 60 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 25) 64 4 = true :=
  case7Coordinates_of_block 25 64 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 25) 68 4 = true :=
  case7Coordinates_of_block 25 68 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 25) 72 4 = true :=
  case7Coordinates_of_block 25 72 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 25) 76 4 = true :=
  case7Coordinates_of_block 25 76 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 25) 80 4 = true :=
  case7Coordinates_of_block 25 80 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 25) 84 4 = true :=
  case7Coordinates_of_block 25 84 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 25) 88 4 = true :=
  case7Coordinates_of_block 25 88 4 case7Block25FastCheck (by decide)

theorem case7Block25CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 4 4 case7Block25CoordChunk0 case7Block25CoordChunk1

theorem case7Block25CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 8 4 case7Block25CoordinatesPrefix8 case7Block25CoordChunk2

theorem case7Block25CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 12 4 case7Block25CoordinatesPrefix12 case7Block25CoordChunk3

theorem case7Block25CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 16 4 case7Block25CoordinatesPrefix16 case7Block25CoordChunk4

theorem case7Block25CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 20 4 case7Block25CoordinatesPrefix20 case7Block25CoordChunk5

theorem case7Block25CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 24 4 case7Block25CoordinatesPrefix24 case7Block25CoordChunk6

theorem case7Block25CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 28 4 case7Block25CoordinatesPrefix28 case7Block25CoordChunk7

theorem case7Block25CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 32 4 case7Block25CoordinatesPrefix32 case7Block25CoordChunk8

theorem case7Block25CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 36 4 case7Block25CoordinatesPrefix36 case7Block25CoordChunk9

theorem case7Block25CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 40 4 case7Block25CoordinatesPrefix40 case7Block25CoordChunk10

theorem case7Block25CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 44 4 case7Block25CoordinatesPrefix44 case7Block25CoordChunk11

theorem case7Block25CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 48 4 case7Block25CoordinatesPrefix48 case7Block25CoordChunk12

theorem case7Block25CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 52 4 case7Block25CoordinatesPrefix52 case7Block25CoordChunk13

theorem case7Block25CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 56 4 case7Block25CoordinatesPrefix56 case7Block25CoordChunk14

theorem case7Block25CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 60 4 case7Block25CoordinatesPrefix60 case7Block25CoordChunk15

theorem case7Block25CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 64 4 case7Block25CoordinatesPrefix64 case7Block25CoordChunk16

theorem case7Block25CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 68 4 case7Block25CoordinatesPrefix68 case7Block25CoordChunk17

theorem case7Block25CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 72 4 case7Block25CoordinatesPrefix72 case7Block25CoordChunk18

theorem case7Block25CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 76 4 case7Block25CoordinatesPrefix76 case7Block25CoordChunk19

theorem case7Block25CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 80 4 case7Block25CoordinatesPrefix80 case7Block25CoordChunk20

theorem case7Block25CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 84 4 case7Block25CoordinatesPrefix84 case7Block25CoordChunk21

theorem case7Block25Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 25) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 25) 0 88 4 case7Block25CoordinatesPrefix88 case7Block25CoordChunk22

theorem case7Block25CacheLength :
    (case7LookupBlock case7BlockCache 25).length = 92 := by decide

theorem case7BlockChunk25 : case7RangeCheck case7BlockOk 25 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 25 case7Block25CacheLength case7Block25Coordinates)

private theorem case7Block26FastCheck : case7BlockOk 26 = true :=
  case7FastBlock_sound 26 (by decide +kernel)

theorem case7Block26CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 4 = true :=
  case7Coordinates_of_block 26 0 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 26) 4 4 = true :=
  case7Coordinates_of_block 26 4 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 26) 8 4 = true :=
  case7Coordinates_of_block 26 8 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 26) 12 4 = true :=
  case7Coordinates_of_block 26 12 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 26) 16 4 = true :=
  case7Coordinates_of_block 26 16 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 26) 20 4 = true :=
  case7Coordinates_of_block 26 20 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 26) 24 4 = true :=
  case7Coordinates_of_block 26 24 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 26) 28 4 = true :=
  case7Coordinates_of_block 26 28 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 26) 32 4 = true :=
  case7Coordinates_of_block 26 32 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 26) 36 4 = true :=
  case7Coordinates_of_block 26 36 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 26) 40 4 = true :=
  case7Coordinates_of_block 26 40 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 26) 44 4 = true :=
  case7Coordinates_of_block 26 44 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 26) 48 4 = true :=
  case7Coordinates_of_block 26 48 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 26) 52 4 = true :=
  case7Coordinates_of_block 26 52 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 26) 56 4 = true :=
  case7Coordinates_of_block 26 56 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 26) 60 4 = true :=
  case7Coordinates_of_block 26 60 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 26) 64 4 = true :=
  case7Coordinates_of_block 26 64 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 26) 68 4 = true :=
  case7Coordinates_of_block 26 68 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 26) 72 4 = true :=
  case7Coordinates_of_block 26 72 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 26) 76 4 = true :=
  case7Coordinates_of_block 26 76 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 26) 80 4 = true :=
  case7Coordinates_of_block 26 80 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 26) 84 4 = true :=
  case7Coordinates_of_block 26 84 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 26) 88 4 = true :=
  case7Coordinates_of_block 26 88 4 case7Block26FastCheck (by decide)

theorem case7Block26CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 4 4 case7Block26CoordChunk0 case7Block26CoordChunk1

theorem case7Block26CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 8 4 case7Block26CoordinatesPrefix8 case7Block26CoordChunk2

theorem case7Block26CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 12 4 case7Block26CoordinatesPrefix12 case7Block26CoordChunk3

theorem case7Block26CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 16 4 case7Block26CoordinatesPrefix16 case7Block26CoordChunk4

theorem case7Block26CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 20 4 case7Block26CoordinatesPrefix20 case7Block26CoordChunk5

theorem case7Block26CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 24 4 case7Block26CoordinatesPrefix24 case7Block26CoordChunk6

theorem case7Block26CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 28 4 case7Block26CoordinatesPrefix28 case7Block26CoordChunk7

theorem case7Block26CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 32 4 case7Block26CoordinatesPrefix32 case7Block26CoordChunk8

theorem case7Block26CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 36 4 case7Block26CoordinatesPrefix36 case7Block26CoordChunk9

theorem case7Block26CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 40 4 case7Block26CoordinatesPrefix40 case7Block26CoordChunk10

theorem case7Block26CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 44 4 case7Block26CoordinatesPrefix44 case7Block26CoordChunk11

theorem case7Block26CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 48 4 case7Block26CoordinatesPrefix48 case7Block26CoordChunk12

theorem case7Block26CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 52 4 case7Block26CoordinatesPrefix52 case7Block26CoordChunk13

theorem case7Block26CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 56 4 case7Block26CoordinatesPrefix56 case7Block26CoordChunk14

theorem case7Block26CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 60 4 case7Block26CoordinatesPrefix60 case7Block26CoordChunk15

theorem case7Block26CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 64 4 case7Block26CoordinatesPrefix64 case7Block26CoordChunk16

theorem case7Block26CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 68 4 case7Block26CoordinatesPrefix68 case7Block26CoordChunk17

theorem case7Block26CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 72 4 case7Block26CoordinatesPrefix72 case7Block26CoordChunk18

theorem case7Block26CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 76 4 case7Block26CoordinatesPrefix76 case7Block26CoordChunk19

theorem case7Block26CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 80 4 case7Block26CoordinatesPrefix80 case7Block26CoordChunk20

theorem case7Block26CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 84 4 case7Block26CoordinatesPrefix84 case7Block26CoordChunk21

theorem case7Block26Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 26) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 26) 0 88 4 case7Block26CoordinatesPrefix88 case7Block26CoordChunk22

theorem case7Block26CacheLength :
    (case7LookupBlock case7BlockCache 26).length = 92 := by decide

theorem case7BlockChunk26 : case7RangeCheck case7BlockOk 26 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 26 case7Block26CacheLength case7Block26Coordinates)

private theorem case7Block27FastCheck : case7BlockOk 27 = true :=
  case7FastBlock_sound 27 (by decide +kernel)

theorem case7Block27CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 4 = true :=
  case7Coordinates_of_block 27 0 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 27) 4 4 = true :=
  case7Coordinates_of_block 27 4 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 27) 8 4 = true :=
  case7Coordinates_of_block 27 8 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 27) 12 4 = true :=
  case7Coordinates_of_block 27 12 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 27) 16 4 = true :=
  case7Coordinates_of_block 27 16 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 27) 20 4 = true :=
  case7Coordinates_of_block 27 20 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 27) 24 4 = true :=
  case7Coordinates_of_block 27 24 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 27) 28 4 = true :=
  case7Coordinates_of_block 27 28 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 27) 32 4 = true :=
  case7Coordinates_of_block 27 32 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 27) 36 4 = true :=
  case7Coordinates_of_block 27 36 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 27) 40 4 = true :=
  case7Coordinates_of_block 27 40 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 27) 44 4 = true :=
  case7Coordinates_of_block 27 44 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 27) 48 4 = true :=
  case7Coordinates_of_block 27 48 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 27) 52 4 = true :=
  case7Coordinates_of_block 27 52 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 27) 56 4 = true :=
  case7Coordinates_of_block 27 56 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 27) 60 4 = true :=
  case7Coordinates_of_block 27 60 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 27) 64 4 = true :=
  case7Coordinates_of_block 27 64 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 27) 68 4 = true :=
  case7Coordinates_of_block 27 68 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 27) 72 4 = true :=
  case7Coordinates_of_block 27 72 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 27) 76 4 = true :=
  case7Coordinates_of_block 27 76 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 27) 80 4 = true :=
  case7Coordinates_of_block 27 80 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 27) 84 4 = true :=
  case7Coordinates_of_block 27 84 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 27) 88 4 = true :=
  case7Coordinates_of_block 27 88 4 case7Block27FastCheck (by decide)

theorem case7Block27CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 4 4 case7Block27CoordChunk0 case7Block27CoordChunk1

theorem case7Block27CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 8 4 case7Block27CoordinatesPrefix8 case7Block27CoordChunk2

theorem case7Block27CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 12 4 case7Block27CoordinatesPrefix12 case7Block27CoordChunk3

theorem case7Block27CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 16 4 case7Block27CoordinatesPrefix16 case7Block27CoordChunk4

theorem case7Block27CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 20 4 case7Block27CoordinatesPrefix20 case7Block27CoordChunk5

theorem case7Block27CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 24 4 case7Block27CoordinatesPrefix24 case7Block27CoordChunk6

theorem case7Block27CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 28 4 case7Block27CoordinatesPrefix28 case7Block27CoordChunk7

theorem case7Block27CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 32 4 case7Block27CoordinatesPrefix32 case7Block27CoordChunk8

theorem case7Block27CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 36 4 case7Block27CoordinatesPrefix36 case7Block27CoordChunk9

theorem case7Block27CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 40 4 case7Block27CoordinatesPrefix40 case7Block27CoordChunk10

theorem case7Block27CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 44 4 case7Block27CoordinatesPrefix44 case7Block27CoordChunk11

theorem case7Block27CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 48 4 case7Block27CoordinatesPrefix48 case7Block27CoordChunk12

theorem case7Block27CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 52 4 case7Block27CoordinatesPrefix52 case7Block27CoordChunk13

theorem case7Block27CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 56 4 case7Block27CoordinatesPrefix56 case7Block27CoordChunk14

theorem case7Block27CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 60 4 case7Block27CoordinatesPrefix60 case7Block27CoordChunk15

theorem case7Block27CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 64 4 case7Block27CoordinatesPrefix64 case7Block27CoordChunk16

theorem case7Block27CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 68 4 case7Block27CoordinatesPrefix68 case7Block27CoordChunk17

theorem case7Block27CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 72 4 case7Block27CoordinatesPrefix72 case7Block27CoordChunk18

theorem case7Block27CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 76 4 case7Block27CoordinatesPrefix76 case7Block27CoordChunk19

theorem case7Block27CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 80 4 case7Block27CoordinatesPrefix80 case7Block27CoordChunk20

theorem case7Block27CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 84 4 case7Block27CoordinatesPrefix84 case7Block27CoordChunk21

theorem case7Block27Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 27) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 27) 0 88 4 case7Block27CoordinatesPrefix88 case7Block27CoordChunk22

theorem case7Block27CacheLength :
    (case7LookupBlock case7BlockCache 27).length = 92 := by decide

theorem case7BlockChunk27 : case7RangeCheck case7BlockOk 27 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 27 case7Block27CacheLength case7Block27Coordinates)

private theorem case7Block28FastCheck : case7BlockOk 28 = true :=
  case7FastBlock_sound 28 (by decide +kernel)

theorem case7Block28CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 4 = true :=
  case7Coordinates_of_block 28 0 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 28) 4 4 = true :=
  case7Coordinates_of_block 28 4 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 28) 8 4 = true :=
  case7Coordinates_of_block 28 8 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 28) 12 4 = true :=
  case7Coordinates_of_block 28 12 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 28) 16 4 = true :=
  case7Coordinates_of_block 28 16 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 28) 20 4 = true :=
  case7Coordinates_of_block 28 20 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 28) 24 4 = true :=
  case7Coordinates_of_block 28 24 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 28) 28 4 = true :=
  case7Coordinates_of_block 28 28 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 28) 32 4 = true :=
  case7Coordinates_of_block 28 32 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 28) 36 4 = true :=
  case7Coordinates_of_block 28 36 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 28) 40 4 = true :=
  case7Coordinates_of_block 28 40 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 28) 44 4 = true :=
  case7Coordinates_of_block 28 44 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 28) 48 4 = true :=
  case7Coordinates_of_block 28 48 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 28) 52 4 = true :=
  case7Coordinates_of_block 28 52 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 28) 56 4 = true :=
  case7Coordinates_of_block 28 56 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 28) 60 4 = true :=
  case7Coordinates_of_block 28 60 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 28) 64 4 = true :=
  case7Coordinates_of_block 28 64 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 28) 68 4 = true :=
  case7Coordinates_of_block 28 68 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 28) 72 4 = true :=
  case7Coordinates_of_block 28 72 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 28) 76 4 = true :=
  case7Coordinates_of_block 28 76 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 28) 80 4 = true :=
  case7Coordinates_of_block 28 80 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 28) 84 4 = true :=
  case7Coordinates_of_block 28 84 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 28) 88 4 = true :=
  case7Coordinates_of_block 28 88 4 case7Block28FastCheck (by decide)

theorem case7Block28CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 4 4 case7Block28CoordChunk0 case7Block28CoordChunk1

theorem case7Block28CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 8 4 case7Block28CoordinatesPrefix8 case7Block28CoordChunk2

theorem case7Block28CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 12 4 case7Block28CoordinatesPrefix12 case7Block28CoordChunk3

theorem case7Block28CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 16 4 case7Block28CoordinatesPrefix16 case7Block28CoordChunk4

theorem case7Block28CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 20 4 case7Block28CoordinatesPrefix20 case7Block28CoordChunk5

theorem case7Block28CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 24 4 case7Block28CoordinatesPrefix24 case7Block28CoordChunk6

theorem case7Block28CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 28 4 case7Block28CoordinatesPrefix28 case7Block28CoordChunk7

theorem case7Block28CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 32 4 case7Block28CoordinatesPrefix32 case7Block28CoordChunk8

theorem case7Block28CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 36 4 case7Block28CoordinatesPrefix36 case7Block28CoordChunk9

theorem case7Block28CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 40 4 case7Block28CoordinatesPrefix40 case7Block28CoordChunk10

theorem case7Block28CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 44 4 case7Block28CoordinatesPrefix44 case7Block28CoordChunk11

theorem case7Block28CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 48 4 case7Block28CoordinatesPrefix48 case7Block28CoordChunk12

theorem case7Block28CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 52 4 case7Block28CoordinatesPrefix52 case7Block28CoordChunk13

theorem case7Block28CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 56 4 case7Block28CoordinatesPrefix56 case7Block28CoordChunk14

theorem case7Block28CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 60 4 case7Block28CoordinatesPrefix60 case7Block28CoordChunk15

theorem case7Block28CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 64 4 case7Block28CoordinatesPrefix64 case7Block28CoordChunk16

theorem case7Block28CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 68 4 case7Block28CoordinatesPrefix68 case7Block28CoordChunk17

theorem case7Block28CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 72 4 case7Block28CoordinatesPrefix72 case7Block28CoordChunk18

theorem case7Block28CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 76 4 case7Block28CoordinatesPrefix76 case7Block28CoordChunk19

theorem case7Block28CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 80 4 case7Block28CoordinatesPrefix80 case7Block28CoordChunk20

theorem case7Block28CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 84 4 case7Block28CoordinatesPrefix84 case7Block28CoordChunk21

theorem case7Block28Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 28) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 28) 0 88 4 case7Block28CoordinatesPrefix88 case7Block28CoordChunk22

theorem case7Block28CacheLength :
    (case7LookupBlock case7BlockCache 28).length = 92 := by decide

theorem case7BlockChunk28 : case7RangeCheck case7BlockOk 28 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 28 case7Block28CacheLength case7Block28Coordinates)

private theorem case7Block29FastCheck : case7BlockOk 29 = true :=
  case7FastBlock_sound 29 (by decide +kernel)

theorem case7Block29CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 4 = true :=
  case7Coordinates_of_block 29 0 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 29) 4 4 = true :=
  case7Coordinates_of_block 29 4 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 29) 8 4 = true :=
  case7Coordinates_of_block 29 8 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 29) 12 4 = true :=
  case7Coordinates_of_block 29 12 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 29) 16 4 = true :=
  case7Coordinates_of_block 29 16 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 29) 20 4 = true :=
  case7Coordinates_of_block 29 20 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 29) 24 4 = true :=
  case7Coordinates_of_block 29 24 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 29) 28 4 = true :=
  case7Coordinates_of_block 29 28 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 29) 32 4 = true :=
  case7Coordinates_of_block 29 32 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 29) 36 4 = true :=
  case7Coordinates_of_block 29 36 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 29) 40 4 = true :=
  case7Coordinates_of_block 29 40 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 29) 44 4 = true :=
  case7Coordinates_of_block 29 44 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 29) 48 4 = true :=
  case7Coordinates_of_block 29 48 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 29) 52 4 = true :=
  case7Coordinates_of_block 29 52 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 29) 56 4 = true :=
  case7Coordinates_of_block 29 56 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 29) 60 4 = true :=
  case7Coordinates_of_block 29 60 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 29) 64 4 = true :=
  case7Coordinates_of_block 29 64 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 29) 68 4 = true :=
  case7Coordinates_of_block 29 68 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 29) 72 4 = true :=
  case7Coordinates_of_block 29 72 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 29) 76 4 = true :=
  case7Coordinates_of_block 29 76 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 29) 80 4 = true :=
  case7Coordinates_of_block 29 80 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 29) 84 4 = true :=
  case7Coordinates_of_block 29 84 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 29) 88 4 = true :=
  case7Coordinates_of_block 29 88 4 case7Block29FastCheck (by decide)

theorem case7Block29CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 4 4 case7Block29CoordChunk0 case7Block29CoordChunk1

theorem case7Block29CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 8 4 case7Block29CoordinatesPrefix8 case7Block29CoordChunk2

theorem case7Block29CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 12 4 case7Block29CoordinatesPrefix12 case7Block29CoordChunk3

theorem case7Block29CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 16 4 case7Block29CoordinatesPrefix16 case7Block29CoordChunk4

theorem case7Block29CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 20 4 case7Block29CoordinatesPrefix20 case7Block29CoordChunk5

theorem case7Block29CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 24 4 case7Block29CoordinatesPrefix24 case7Block29CoordChunk6

theorem case7Block29CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 28 4 case7Block29CoordinatesPrefix28 case7Block29CoordChunk7

theorem case7Block29CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 32 4 case7Block29CoordinatesPrefix32 case7Block29CoordChunk8

theorem case7Block29CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 36 4 case7Block29CoordinatesPrefix36 case7Block29CoordChunk9

theorem case7Block29CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 40 4 case7Block29CoordinatesPrefix40 case7Block29CoordChunk10

theorem case7Block29CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 44 4 case7Block29CoordinatesPrefix44 case7Block29CoordChunk11

theorem case7Block29CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 48 4 case7Block29CoordinatesPrefix48 case7Block29CoordChunk12

theorem case7Block29CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 52 4 case7Block29CoordinatesPrefix52 case7Block29CoordChunk13

theorem case7Block29CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 56 4 case7Block29CoordinatesPrefix56 case7Block29CoordChunk14

theorem case7Block29CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 60 4 case7Block29CoordinatesPrefix60 case7Block29CoordChunk15

theorem case7Block29CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 64 4 case7Block29CoordinatesPrefix64 case7Block29CoordChunk16

theorem case7Block29CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 68 4 case7Block29CoordinatesPrefix68 case7Block29CoordChunk17

theorem case7Block29CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 72 4 case7Block29CoordinatesPrefix72 case7Block29CoordChunk18

theorem case7Block29CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 76 4 case7Block29CoordinatesPrefix76 case7Block29CoordChunk19

theorem case7Block29CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 80 4 case7Block29CoordinatesPrefix80 case7Block29CoordChunk20

theorem case7Block29CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 84 4 case7Block29CoordinatesPrefix84 case7Block29CoordChunk21

theorem case7Block29Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 29) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 29) 0 88 4 case7Block29CoordinatesPrefix88 case7Block29CoordChunk22

theorem case7Block29CacheLength :
    (case7LookupBlock case7BlockCache 29).length = 92 := by decide

theorem case7BlockChunk29 : case7RangeCheck case7BlockOk 29 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 29 case7Block29CacheLength case7Block29Coordinates)

end Conjectures.Erdos.P931.FourThree
