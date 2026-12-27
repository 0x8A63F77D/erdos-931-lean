module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block20FastCheck : case4BlockOk 20 = true :=
  case4FastBlock_sound 20 (by decide +kernel)

theorem case4Block20CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 4 = true :=
  case4Coordinates_of_block 20 0 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 20) 4 4 = true :=
  case4Coordinates_of_block 20 4 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 20) 8 4 = true :=
  case4Coordinates_of_block 20 8 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 20) 12 4 = true :=
  case4Coordinates_of_block 20 12 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 20) 16 4 = true :=
  case4Coordinates_of_block 20 16 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 20) 20 4 = true :=
  case4Coordinates_of_block 20 20 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 20) 24 4 = true :=
  case4Coordinates_of_block 20 24 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 20) 28 4 = true :=
  case4Coordinates_of_block 20 28 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 20) 32 4 = true :=
  case4Coordinates_of_block 20 32 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 20) 36 4 = true :=
  case4Coordinates_of_block 20 36 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 20) 40 4 = true :=
  case4Coordinates_of_block 20 40 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 20) 44 4 = true :=
  case4Coordinates_of_block 20 44 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 20) 48 4 = true :=
  case4Coordinates_of_block 20 48 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 20) 52 4 = true :=
  case4Coordinates_of_block 20 52 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 20) 56 4 = true :=
  case4Coordinates_of_block 20 56 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 20) 60 4 = true :=
  case4Coordinates_of_block 20 60 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 20) 64 4 = true :=
  case4Coordinates_of_block 20 64 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 20) 68 4 = true :=
  case4Coordinates_of_block 20 68 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 20) 72 4 = true :=
  case4Coordinates_of_block 20 72 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 20) 76 4 = true :=
  case4Coordinates_of_block 20 76 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 20) 80 4 = true :=
  case4Coordinates_of_block 20 80 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 20) 84 4 = true :=
  case4Coordinates_of_block 20 84 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 20) 88 4 = true :=
  case4Coordinates_of_block 20 88 4 case4Block20FastCheck (by decide)

theorem case4Block20CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 4 4 case4Block20CoordChunk0 case4Block20CoordChunk1

theorem case4Block20CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 8 4 case4Block20CoordinatesPrefix8 case4Block20CoordChunk2

theorem case4Block20CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 12 4 case4Block20CoordinatesPrefix12 case4Block20CoordChunk3

theorem case4Block20CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 16 4 case4Block20CoordinatesPrefix16 case4Block20CoordChunk4

theorem case4Block20CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 20 4 case4Block20CoordinatesPrefix20 case4Block20CoordChunk5

theorem case4Block20CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 24 4 case4Block20CoordinatesPrefix24 case4Block20CoordChunk6

theorem case4Block20CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 28 4 case4Block20CoordinatesPrefix28 case4Block20CoordChunk7

theorem case4Block20CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 32 4 case4Block20CoordinatesPrefix32 case4Block20CoordChunk8

theorem case4Block20CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 36 4 case4Block20CoordinatesPrefix36 case4Block20CoordChunk9

theorem case4Block20CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 40 4 case4Block20CoordinatesPrefix40 case4Block20CoordChunk10

theorem case4Block20CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 44 4 case4Block20CoordinatesPrefix44 case4Block20CoordChunk11

theorem case4Block20CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 48 4 case4Block20CoordinatesPrefix48 case4Block20CoordChunk12

theorem case4Block20CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 52 4 case4Block20CoordinatesPrefix52 case4Block20CoordChunk13

theorem case4Block20CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 56 4 case4Block20CoordinatesPrefix56 case4Block20CoordChunk14

theorem case4Block20CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 60 4 case4Block20CoordinatesPrefix60 case4Block20CoordChunk15

theorem case4Block20CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 64 4 case4Block20CoordinatesPrefix64 case4Block20CoordChunk16

theorem case4Block20CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 68 4 case4Block20CoordinatesPrefix68 case4Block20CoordChunk17

theorem case4Block20CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 72 4 case4Block20CoordinatesPrefix72 case4Block20CoordChunk18

theorem case4Block20CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 76 4 case4Block20CoordinatesPrefix76 case4Block20CoordChunk19

theorem case4Block20CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 80 4 case4Block20CoordinatesPrefix80 case4Block20CoordChunk20

theorem case4Block20CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 84 4 case4Block20CoordinatesPrefix84 case4Block20CoordChunk21

theorem case4Block20Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 20) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 20) 0 88 4 case4Block20CoordinatesPrefix88 case4Block20CoordChunk22

theorem case4Block20CacheLength :
    (case4LookupBlock case4BlockCache 20).length = 92 := by decide

theorem case4BlockChunk20 : case4RangeCheck case4BlockOk 20 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 20 case4Block20CacheLength case4Block20Coordinates)

private theorem case4Block21FastCheck : case4BlockOk 21 = true :=
  case4FastBlock_sound 21 (by decide +kernel)

theorem case4Block21CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 4 = true :=
  case4Coordinates_of_block 21 0 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 21) 4 4 = true :=
  case4Coordinates_of_block 21 4 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 21) 8 4 = true :=
  case4Coordinates_of_block 21 8 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 21) 12 4 = true :=
  case4Coordinates_of_block 21 12 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 21) 16 4 = true :=
  case4Coordinates_of_block 21 16 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 21) 20 4 = true :=
  case4Coordinates_of_block 21 20 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 21) 24 4 = true :=
  case4Coordinates_of_block 21 24 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 21) 28 4 = true :=
  case4Coordinates_of_block 21 28 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 21) 32 4 = true :=
  case4Coordinates_of_block 21 32 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 21) 36 4 = true :=
  case4Coordinates_of_block 21 36 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 21) 40 4 = true :=
  case4Coordinates_of_block 21 40 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 21) 44 4 = true :=
  case4Coordinates_of_block 21 44 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 21) 48 4 = true :=
  case4Coordinates_of_block 21 48 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 21) 52 4 = true :=
  case4Coordinates_of_block 21 52 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 21) 56 4 = true :=
  case4Coordinates_of_block 21 56 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 21) 60 4 = true :=
  case4Coordinates_of_block 21 60 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 21) 64 4 = true :=
  case4Coordinates_of_block 21 64 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 21) 68 4 = true :=
  case4Coordinates_of_block 21 68 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 21) 72 4 = true :=
  case4Coordinates_of_block 21 72 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 21) 76 4 = true :=
  case4Coordinates_of_block 21 76 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 21) 80 4 = true :=
  case4Coordinates_of_block 21 80 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 21) 84 4 = true :=
  case4Coordinates_of_block 21 84 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 21) 88 4 = true :=
  case4Coordinates_of_block 21 88 4 case4Block21FastCheck (by decide)

theorem case4Block21CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 4 4 case4Block21CoordChunk0 case4Block21CoordChunk1

theorem case4Block21CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 8 4 case4Block21CoordinatesPrefix8 case4Block21CoordChunk2

theorem case4Block21CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 12 4 case4Block21CoordinatesPrefix12 case4Block21CoordChunk3

theorem case4Block21CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 16 4 case4Block21CoordinatesPrefix16 case4Block21CoordChunk4

theorem case4Block21CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 20 4 case4Block21CoordinatesPrefix20 case4Block21CoordChunk5

theorem case4Block21CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 24 4 case4Block21CoordinatesPrefix24 case4Block21CoordChunk6

theorem case4Block21CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 28 4 case4Block21CoordinatesPrefix28 case4Block21CoordChunk7

theorem case4Block21CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 32 4 case4Block21CoordinatesPrefix32 case4Block21CoordChunk8

theorem case4Block21CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 36 4 case4Block21CoordinatesPrefix36 case4Block21CoordChunk9

theorem case4Block21CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 40 4 case4Block21CoordinatesPrefix40 case4Block21CoordChunk10

theorem case4Block21CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 44 4 case4Block21CoordinatesPrefix44 case4Block21CoordChunk11

theorem case4Block21CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 48 4 case4Block21CoordinatesPrefix48 case4Block21CoordChunk12

theorem case4Block21CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 52 4 case4Block21CoordinatesPrefix52 case4Block21CoordChunk13

theorem case4Block21CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 56 4 case4Block21CoordinatesPrefix56 case4Block21CoordChunk14

theorem case4Block21CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 60 4 case4Block21CoordinatesPrefix60 case4Block21CoordChunk15

theorem case4Block21CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 64 4 case4Block21CoordinatesPrefix64 case4Block21CoordChunk16

theorem case4Block21CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 68 4 case4Block21CoordinatesPrefix68 case4Block21CoordChunk17

theorem case4Block21CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 72 4 case4Block21CoordinatesPrefix72 case4Block21CoordChunk18

theorem case4Block21CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 76 4 case4Block21CoordinatesPrefix76 case4Block21CoordChunk19

theorem case4Block21CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 80 4 case4Block21CoordinatesPrefix80 case4Block21CoordChunk20

theorem case4Block21CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 84 4 case4Block21CoordinatesPrefix84 case4Block21CoordChunk21

theorem case4Block21Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 21) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 21) 0 88 4 case4Block21CoordinatesPrefix88 case4Block21CoordChunk22

theorem case4Block21CacheLength :
    (case4LookupBlock case4BlockCache 21).length = 92 := by decide

theorem case4BlockChunk21 : case4RangeCheck case4BlockOk 21 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 21 case4Block21CacheLength case4Block21Coordinates)

private theorem case4Block22FastCheck : case4BlockOk 22 = true :=
  case4FastBlock_sound 22 (by decide +kernel)

theorem case4Block22CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 4 = true :=
  case4Coordinates_of_block 22 0 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 22) 4 4 = true :=
  case4Coordinates_of_block 22 4 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 22) 8 4 = true :=
  case4Coordinates_of_block 22 8 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 22) 12 4 = true :=
  case4Coordinates_of_block 22 12 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 22) 16 4 = true :=
  case4Coordinates_of_block 22 16 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 22) 20 4 = true :=
  case4Coordinates_of_block 22 20 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 22) 24 4 = true :=
  case4Coordinates_of_block 22 24 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 22) 28 4 = true :=
  case4Coordinates_of_block 22 28 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 22) 32 4 = true :=
  case4Coordinates_of_block 22 32 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 22) 36 4 = true :=
  case4Coordinates_of_block 22 36 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 22) 40 4 = true :=
  case4Coordinates_of_block 22 40 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 22) 44 4 = true :=
  case4Coordinates_of_block 22 44 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 22) 48 4 = true :=
  case4Coordinates_of_block 22 48 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 22) 52 4 = true :=
  case4Coordinates_of_block 22 52 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 22) 56 4 = true :=
  case4Coordinates_of_block 22 56 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 22) 60 4 = true :=
  case4Coordinates_of_block 22 60 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 22) 64 4 = true :=
  case4Coordinates_of_block 22 64 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 22) 68 4 = true :=
  case4Coordinates_of_block 22 68 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 22) 72 4 = true :=
  case4Coordinates_of_block 22 72 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 22) 76 4 = true :=
  case4Coordinates_of_block 22 76 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 22) 80 4 = true :=
  case4Coordinates_of_block 22 80 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 22) 84 4 = true :=
  case4Coordinates_of_block 22 84 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 22) 88 4 = true :=
  case4Coordinates_of_block 22 88 4 case4Block22FastCheck (by decide)

theorem case4Block22CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 4 4 case4Block22CoordChunk0 case4Block22CoordChunk1

theorem case4Block22CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 8 4 case4Block22CoordinatesPrefix8 case4Block22CoordChunk2

theorem case4Block22CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 12 4 case4Block22CoordinatesPrefix12 case4Block22CoordChunk3

theorem case4Block22CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 16 4 case4Block22CoordinatesPrefix16 case4Block22CoordChunk4

theorem case4Block22CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 20 4 case4Block22CoordinatesPrefix20 case4Block22CoordChunk5

theorem case4Block22CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 24 4 case4Block22CoordinatesPrefix24 case4Block22CoordChunk6

theorem case4Block22CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 28 4 case4Block22CoordinatesPrefix28 case4Block22CoordChunk7

theorem case4Block22CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 32 4 case4Block22CoordinatesPrefix32 case4Block22CoordChunk8

theorem case4Block22CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 36 4 case4Block22CoordinatesPrefix36 case4Block22CoordChunk9

theorem case4Block22CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 40 4 case4Block22CoordinatesPrefix40 case4Block22CoordChunk10

theorem case4Block22CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 44 4 case4Block22CoordinatesPrefix44 case4Block22CoordChunk11

theorem case4Block22CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 48 4 case4Block22CoordinatesPrefix48 case4Block22CoordChunk12

theorem case4Block22CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 52 4 case4Block22CoordinatesPrefix52 case4Block22CoordChunk13

theorem case4Block22CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 56 4 case4Block22CoordinatesPrefix56 case4Block22CoordChunk14

theorem case4Block22CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 60 4 case4Block22CoordinatesPrefix60 case4Block22CoordChunk15

theorem case4Block22CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 64 4 case4Block22CoordinatesPrefix64 case4Block22CoordChunk16

theorem case4Block22CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 68 4 case4Block22CoordinatesPrefix68 case4Block22CoordChunk17

theorem case4Block22CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 72 4 case4Block22CoordinatesPrefix72 case4Block22CoordChunk18

theorem case4Block22CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 76 4 case4Block22CoordinatesPrefix76 case4Block22CoordChunk19

theorem case4Block22CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 80 4 case4Block22CoordinatesPrefix80 case4Block22CoordChunk20

theorem case4Block22CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 84 4 case4Block22CoordinatesPrefix84 case4Block22CoordChunk21

theorem case4Block22Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 22) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 22) 0 88 4 case4Block22CoordinatesPrefix88 case4Block22CoordChunk22

theorem case4Block22CacheLength :
    (case4LookupBlock case4BlockCache 22).length = 92 := by decide

theorem case4BlockChunk22 : case4RangeCheck case4BlockOk 22 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 22 case4Block22CacheLength case4Block22Coordinates)

private theorem case4Block23FastCheck : case4BlockOk 23 = true :=
  case4FastBlock_sound 23 (by decide +kernel)

theorem case4Block23CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 4 = true :=
  case4Coordinates_of_block 23 0 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 23) 4 4 = true :=
  case4Coordinates_of_block 23 4 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 23) 8 4 = true :=
  case4Coordinates_of_block 23 8 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 23) 12 4 = true :=
  case4Coordinates_of_block 23 12 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 23) 16 4 = true :=
  case4Coordinates_of_block 23 16 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 23) 20 4 = true :=
  case4Coordinates_of_block 23 20 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 23) 24 4 = true :=
  case4Coordinates_of_block 23 24 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 23) 28 4 = true :=
  case4Coordinates_of_block 23 28 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 23) 32 4 = true :=
  case4Coordinates_of_block 23 32 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 23) 36 4 = true :=
  case4Coordinates_of_block 23 36 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 23) 40 4 = true :=
  case4Coordinates_of_block 23 40 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 23) 44 4 = true :=
  case4Coordinates_of_block 23 44 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 23) 48 4 = true :=
  case4Coordinates_of_block 23 48 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 23) 52 4 = true :=
  case4Coordinates_of_block 23 52 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 23) 56 4 = true :=
  case4Coordinates_of_block 23 56 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 23) 60 4 = true :=
  case4Coordinates_of_block 23 60 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 23) 64 4 = true :=
  case4Coordinates_of_block 23 64 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 23) 68 4 = true :=
  case4Coordinates_of_block 23 68 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 23) 72 4 = true :=
  case4Coordinates_of_block 23 72 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 23) 76 4 = true :=
  case4Coordinates_of_block 23 76 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 23) 80 4 = true :=
  case4Coordinates_of_block 23 80 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 23) 84 4 = true :=
  case4Coordinates_of_block 23 84 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 23) 88 4 = true :=
  case4Coordinates_of_block 23 88 4 case4Block23FastCheck (by decide)

theorem case4Block23CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 4 4 case4Block23CoordChunk0 case4Block23CoordChunk1

theorem case4Block23CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 8 4 case4Block23CoordinatesPrefix8 case4Block23CoordChunk2

theorem case4Block23CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 12 4 case4Block23CoordinatesPrefix12 case4Block23CoordChunk3

theorem case4Block23CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 16 4 case4Block23CoordinatesPrefix16 case4Block23CoordChunk4

theorem case4Block23CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 20 4 case4Block23CoordinatesPrefix20 case4Block23CoordChunk5

theorem case4Block23CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 24 4 case4Block23CoordinatesPrefix24 case4Block23CoordChunk6

theorem case4Block23CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 28 4 case4Block23CoordinatesPrefix28 case4Block23CoordChunk7

theorem case4Block23CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 32 4 case4Block23CoordinatesPrefix32 case4Block23CoordChunk8

theorem case4Block23CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 36 4 case4Block23CoordinatesPrefix36 case4Block23CoordChunk9

theorem case4Block23CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 40 4 case4Block23CoordinatesPrefix40 case4Block23CoordChunk10

theorem case4Block23CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 44 4 case4Block23CoordinatesPrefix44 case4Block23CoordChunk11

theorem case4Block23CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 48 4 case4Block23CoordinatesPrefix48 case4Block23CoordChunk12

theorem case4Block23CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 52 4 case4Block23CoordinatesPrefix52 case4Block23CoordChunk13

theorem case4Block23CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 56 4 case4Block23CoordinatesPrefix56 case4Block23CoordChunk14

theorem case4Block23CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 60 4 case4Block23CoordinatesPrefix60 case4Block23CoordChunk15

theorem case4Block23CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 64 4 case4Block23CoordinatesPrefix64 case4Block23CoordChunk16

theorem case4Block23CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 68 4 case4Block23CoordinatesPrefix68 case4Block23CoordChunk17

theorem case4Block23CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 72 4 case4Block23CoordinatesPrefix72 case4Block23CoordChunk18

theorem case4Block23CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 76 4 case4Block23CoordinatesPrefix76 case4Block23CoordChunk19

theorem case4Block23CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 80 4 case4Block23CoordinatesPrefix80 case4Block23CoordChunk20

theorem case4Block23CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 84 4 case4Block23CoordinatesPrefix84 case4Block23CoordChunk21

theorem case4Block23Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 23) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 23) 0 88 4 case4Block23CoordinatesPrefix88 case4Block23CoordChunk22

theorem case4Block23CacheLength :
    (case4LookupBlock case4BlockCache 23).length = 92 := by decide

theorem case4BlockChunk23 : case4RangeCheck case4BlockOk 23 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 23 case4Block23CacheLength case4Block23Coordinates)

private theorem case4Block24FastCheck : case4BlockOk 24 = true :=
  case4FastBlock_sound 24 (by decide +kernel)

theorem case4Block24CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 4 = true :=
  case4Coordinates_of_block 24 0 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 24) 4 4 = true :=
  case4Coordinates_of_block 24 4 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 24) 8 4 = true :=
  case4Coordinates_of_block 24 8 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 24) 12 4 = true :=
  case4Coordinates_of_block 24 12 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 24) 16 4 = true :=
  case4Coordinates_of_block 24 16 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 24) 20 4 = true :=
  case4Coordinates_of_block 24 20 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 24) 24 4 = true :=
  case4Coordinates_of_block 24 24 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 24) 28 4 = true :=
  case4Coordinates_of_block 24 28 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 24) 32 4 = true :=
  case4Coordinates_of_block 24 32 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 24) 36 4 = true :=
  case4Coordinates_of_block 24 36 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 24) 40 4 = true :=
  case4Coordinates_of_block 24 40 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 24) 44 4 = true :=
  case4Coordinates_of_block 24 44 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 24) 48 4 = true :=
  case4Coordinates_of_block 24 48 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 24) 52 4 = true :=
  case4Coordinates_of_block 24 52 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 24) 56 4 = true :=
  case4Coordinates_of_block 24 56 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 24) 60 4 = true :=
  case4Coordinates_of_block 24 60 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 24) 64 4 = true :=
  case4Coordinates_of_block 24 64 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 24) 68 4 = true :=
  case4Coordinates_of_block 24 68 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 24) 72 4 = true :=
  case4Coordinates_of_block 24 72 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 24) 76 4 = true :=
  case4Coordinates_of_block 24 76 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 24) 80 4 = true :=
  case4Coordinates_of_block 24 80 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 24) 84 4 = true :=
  case4Coordinates_of_block 24 84 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 24) 88 4 = true :=
  case4Coordinates_of_block 24 88 4 case4Block24FastCheck (by decide)

theorem case4Block24CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 4 4 case4Block24CoordChunk0 case4Block24CoordChunk1

theorem case4Block24CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 8 4 case4Block24CoordinatesPrefix8 case4Block24CoordChunk2

theorem case4Block24CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 12 4 case4Block24CoordinatesPrefix12 case4Block24CoordChunk3

theorem case4Block24CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 16 4 case4Block24CoordinatesPrefix16 case4Block24CoordChunk4

theorem case4Block24CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 20 4 case4Block24CoordinatesPrefix20 case4Block24CoordChunk5

theorem case4Block24CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 24 4 case4Block24CoordinatesPrefix24 case4Block24CoordChunk6

theorem case4Block24CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 28 4 case4Block24CoordinatesPrefix28 case4Block24CoordChunk7

theorem case4Block24CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 32 4 case4Block24CoordinatesPrefix32 case4Block24CoordChunk8

theorem case4Block24CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 36 4 case4Block24CoordinatesPrefix36 case4Block24CoordChunk9

theorem case4Block24CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 40 4 case4Block24CoordinatesPrefix40 case4Block24CoordChunk10

theorem case4Block24CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 44 4 case4Block24CoordinatesPrefix44 case4Block24CoordChunk11

theorem case4Block24CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 48 4 case4Block24CoordinatesPrefix48 case4Block24CoordChunk12

theorem case4Block24CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 52 4 case4Block24CoordinatesPrefix52 case4Block24CoordChunk13

theorem case4Block24CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 56 4 case4Block24CoordinatesPrefix56 case4Block24CoordChunk14

theorem case4Block24CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 60 4 case4Block24CoordinatesPrefix60 case4Block24CoordChunk15

theorem case4Block24CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 64 4 case4Block24CoordinatesPrefix64 case4Block24CoordChunk16

theorem case4Block24CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 68 4 case4Block24CoordinatesPrefix68 case4Block24CoordChunk17

theorem case4Block24CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 72 4 case4Block24CoordinatesPrefix72 case4Block24CoordChunk18

theorem case4Block24CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 76 4 case4Block24CoordinatesPrefix76 case4Block24CoordChunk19

theorem case4Block24CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 80 4 case4Block24CoordinatesPrefix80 case4Block24CoordChunk20

theorem case4Block24CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 84 4 case4Block24CoordinatesPrefix84 case4Block24CoordChunk21

theorem case4Block24Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 24) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 24) 0 88 4 case4Block24CoordinatesPrefix88 case4Block24CoordChunk22

theorem case4Block24CacheLength :
    (case4LookupBlock case4BlockCache 24).length = 92 := by decide

theorem case4BlockChunk24 : case4RangeCheck case4BlockOk 24 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 24 case4Block24CacheLength case4Block24Coordinates)

private theorem case4Block25FastCheck : case4BlockOk 25 = true :=
  case4FastBlock_sound 25 (by decide +kernel)

theorem case4Block25CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 4 = true :=
  case4Coordinates_of_block 25 0 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 25) 4 4 = true :=
  case4Coordinates_of_block 25 4 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 25) 8 4 = true :=
  case4Coordinates_of_block 25 8 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 25) 12 4 = true :=
  case4Coordinates_of_block 25 12 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 25) 16 4 = true :=
  case4Coordinates_of_block 25 16 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 25) 20 4 = true :=
  case4Coordinates_of_block 25 20 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 25) 24 4 = true :=
  case4Coordinates_of_block 25 24 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 25) 28 4 = true :=
  case4Coordinates_of_block 25 28 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 25) 32 4 = true :=
  case4Coordinates_of_block 25 32 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 25) 36 4 = true :=
  case4Coordinates_of_block 25 36 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 25) 40 4 = true :=
  case4Coordinates_of_block 25 40 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 25) 44 4 = true :=
  case4Coordinates_of_block 25 44 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 25) 48 4 = true :=
  case4Coordinates_of_block 25 48 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 25) 52 4 = true :=
  case4Coordinates_of_block 25 52 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 25) 56 4 = true :=
  case4Coordinates_of_block 25 56 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 25) 60 4 = true :=
  case4Coordinates_of_block 25 60 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 25) 64 4 = true :=
  case4Coordinates_of_block 25 64 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 25) 68 4 = true :=
  case4Coordinates_of_block 25 68 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 25) 72 4 = true :=
  case4Coordinates_of_block 25 72 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 25) 76 4 = true :=
  case4Coordinates_of_block 25 76 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 25) 80 4 = true :=
  case4Coordinates_of_block 25 80 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 25) 84 4 = true :=
  case4Coordinates_of_block 25 84 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 25) 88 4 = true :=
  case4Coordinates_of_block 25 88 4 case4Block25FastCheck (by decide)

theorem case4Block25CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 4 4 case4Block25CoordChunk0 case4Block25CoordChunk1

theorem case4Block25CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 8 4 case4Block25CoordinatesPrefix8 case4Block25CoordChunk2

theorem case4Block25CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 12 4 case4Block25CoordinatesPrefix12 case4Block25CoordChunk3

theorem case4Block25CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 16 4 case4Block25CoordinatesPrefix16 case4Block25CoordChunk4

theorem case4Block25CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 20 4 case4Block25CoordinatesPrefix20 case4Block25CoordChunk5

theorem case4Block25CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 24 4 case4Block25CoordinatesPrefix24 case4Block25CoordChunk6

theorem case4Block25CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 28 4 case4Block25CoordinatesPrefix28 case4Block25CoordChunk7

theorem case4Block25CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 32 4 case4Block25CoordinatesPrefix32 case4Block25CoordChunk8

theorem case4Block25CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 36 4 case4Block25CoordinatesPrefix36 case4Block25CoordChunk9

theorem case4Block25CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 40 4 case4Block25CoordinatesPrefix40 case4Block25CoordChunk10

theorem case4Block25CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 44 4 case4Block25CoordinatesPrefix44 case4Block25CoordChunk11

theorem case4Block25CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 48 4 case4Block25CoordinatesPrefix48 case4Block25CoordChunk12

theorem case4Block25CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 52 4 case4Block25CoordinatesPrefix52 case4Block25CoordChunk13

theorem case4Block25CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 56 4 case4Block25CoordinatesPrefix56 case4Block25CoordChunk14

theorem case4Block25CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 60 4 case4Block25CoordinatesPrefix60 case4Block25CoordChunk15

theorem case4Block25CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 64 4 case4Block25CoordinatesPrefix64 case4Block25CoordChunk16

theorem case4Block25CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 68 4 case4Block25CoordinatesPrefix68 case4Block25CoordChunk17

theorem case4Block25CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 72 4 case4Block25CoordinatesPrefix72 case4Block25CoordChunk18

theorem case4Block25CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 76 4 case4Block25CoordinatesPrefix76 case4Block25CoordChunk19

theorem case4Block25CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 80 4 case4Block25CoordinatesPrefix80 case4Block25CoordChunk20

theorem case4Block25CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 84 4 case4Block25CoordinatesPrefix84 case4Block25CoordChunk21

theorem case4Block25Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 25) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 25) 0 88 4 case4Block25CoordinatesPrefix88 case4Block25CoordChunk22

theorem case4Block25CacheLength :
    (case4LookupBlock case4BlockCache 25).length = 92 := by decide

theorem case4BlockChunk25 : case4RangeCheck case4BlockOk 25 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 25 case4Block25CacheLength case4Block25Coordinates)

private theorem case4Block26FastCheck : case4BlockOk 26 = true :=
  case4FastBlock_sound 26 (by decide +kernel)

theorem case4Block26CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 4 = true :=
  case4Coordinates_of_block 26 0 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 26) 4 4 = true :=
  case4Coordinates_of_block 26 4 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 26) 8 4 = true :=
  case4Coordinates_of_block 26 8 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 26) 12 4 = true :=
  case4Coordinates_of_block 26 12 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 26) 16 4 = true :=
  case4Coordinates_of_block 26 16 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 26) 20 4 = true :=
  case4Coordinates_of_block 26 20 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 26) 24 4 = true :=
  case4Coordinates_of_block 26 24 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 26) 28 4 = true :=
  case4Coordinates_of_block 26 28 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 26) 32 4 = true :=
  case4Coordinates_of_block 26 32 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 26) 36 4 = true :=
  case4Coordinates_of_block 26 36 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 26) 40 4 = true :=
  case4Coordinates_of_block 26 40 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 26) 44 4 = true :=
  case4Coordinates_of_block 26 44 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 26) 48 4 = true :=
  case4Coordinates_of_block 26 48 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 26) 52 4 = true :=
  case4Coordinates_of_block 26 52 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 26) 56 4 = true :=
  case4Coordinates_of_block 26 56 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 26) 60 4 = true :=
  case4Coordinates_of_block 26 60 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 26) 64 4 = true :=
  case4Coordinates_of_block 26 64 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 26) 68 4 = true :=
  case4Coordinates_of_block 26 68 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 26) 72 4 = true :=
  case4Coordinates_of_block 26 72 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 26) 76 4 = true :=
  case4Coordinates_of_block 26 76 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 26) 80 4 = true :=
  case4Coordinates_of_block 26 80 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 26) 84 4 = true :=
  case4Coordinates_of_block 26 84 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 26) 88 4 = true :=
  case4Coordinates_of_block 26 88 4 case4Block26FastCheck (by decide)

theorem case4Block26CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 4 4 case4Block26CoordChunk0 case4Block26CoordChunk1

theorem case4Block26CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 8 4 case4Block26CoordinatesPrefix8 case4Block26CoordChunk2

theorem case4Block26CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 12 4 case4Block26CoordinatesPrefix12 case4Block26CoordChunk3

theorem case4Block26CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 16 4 case4Block26CoordinatesPrefix16 case4Block26CoordChunk4

theorem case4Block26CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 20 4 case4Block26CoordinatesPrefix20 case4Block26CoordChunk5

theorem case4Block26CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 24 4 case4Block26CoordinatesPrefix24 case4Block26CoordChunk6

theorem case4Block26CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 28 4 case4Block26CoordinatesPrefix28 case4Block26CoordChunk7

theorem case4Block26CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 32 4 case4Block26CoordinatesPrefix32 case4Block26CoordChunk8

theorem case4Block26CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 36 4 case4Block26CoordinatesPrefix36 case4Block26CoordChunk9

theorem case4Block26CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 40 4 case4Block26CoordinatesPrefix40 case4Block26CoordChunk10

theorem case4Block26CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 44 4 case4Block26CoordinatesPrefix44 case4Block26CoordChunk11

theorem case4Block26CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 48 4 case4Block26CoordinatesPrefix48 case4Block26CoordChunk12

theorem case4Block26CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 52 4 case4Block26CoordinatesPrefix52 case4Block26CoordChunk13

theorem case4Block26CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 56 4 case4Block26CoordinatesPrefix56 case4Block26CoordChunk14

theorem case4Block26CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 60 4 case4Block26CoordinatesPrefix60 case4Block26CoordChunk15

theorem case4Block26CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 64 4 case4Block26CoordinatesPrefix64 case4Block26CoordChunk16

theorem case4Block26CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 68 4 case4Block26CoordinatesPrefix68 case4Block26CoordChunk17

theorem case4Block26CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 72 4 case4Block26CoordinatesPrefix72 case4Block26CoordChunk18

theorem case4Block26CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 76 4 case4Block26CoordinatesPrefix76 case4Block26CoordChunk19

theorem case4Block26CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 80 4 case4Block26CoordinatesPrefix80 case4Block26CoordChunk20

theorem case4Block26CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 84 4 case4Block26CoordinatesPrefix84 case4Block26CoordChunk21

theorem case4Block26Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 26) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 26) 0 88 4 case4Block26CoordinatesPrefix88 case4Block26CoordChunk22

theorem case4Block26CacheLength :
    (case4LookupBlock case4BlockCache 26).length = 92 := by decide

theorem case4BlockChunk26 : case4RangeCheck case4BlockOk 26 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 26 case4Block26CacheLength case4Block26Coordinates)

private theorem case4Block27FastCheck : case4BlockOk 27 = true :=
  case4FastBlock_sound 27 (by decide +kernel)

theorem case4Block27CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 4 = true :=
  case4Coordinates_of_block 27 0 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 27) 4 4 = true :=
  case4Coordinates_of_block 27 4 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 27) 8 4 = true :=
  case4Coordinates_of_block 27 8 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 27) 12 4 = true :=
  case4Coordinates_of_block 27 12 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 27) 16 4 = true :=
  case4Coordinates_of_block 27 16 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 27) 20 4 = true :=
  case4Coordinates_of_block 27 20 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 27) 24 4 = true :=
  case4Coordinates_of_block 27 24 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 27) 28 4 = true :=
  case4Coordinates_of_block 27 28 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 27) 32 4 = true :=
  case4Coordinates_of_block 27 32 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 27) 36 4 = true :=
  case4Coordinates_of_block 27 36 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 27) 40 4 = true :=
  case4Coordinates_of_block 27 40 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 27) 44 4 = true :=
  case4Coordinates_of_block 27 44 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 27) 48 4 = true :=
  case4Coordinates_of_block 27 48 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 27) 52 4 = true :=
  case4Coordinates_of_block 27 52 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 27) 56 4 = true :=
  case4Coordinates_of_block 27 56 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 27) 60 4 = true :=
  case4Coordinates_of_block 27 60 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 27) 64 4 = true :=
  case4Coordinates_of_block 27 64 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 27) 68 4 = true :=
  case4Coordinates_of_block 27 68 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 27) 72 4 = true :=
  case4Coordinates_of_block 27 72 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 27) 76 4 = true :=
  case4Coordinates_of_block 27 76 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 27) 80 4 = true :=
  case4Coordinates_of_block 27 80 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 27) 84 4 = true :=
  case4Coordinates_of_block 27 84 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 27) 88 4 = true :=
  case4Coordinates_of_block 27 88 4 case4Block27FastCheck (by decide)

theorem case4Block27CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 4 4 case4Block27CoordChunk0 case4Block27CoordChunk1

theorem case4Block27CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 8 4 case4Block27CoordinatesPrefix8 case4Block27CoordChunk2

theorem case4Block27CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 12 4 case4Block27CoordinatesPrefix12 case4Block27CoordChunk3

theorem case4Block27CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 16 4 case4Block27CoordinatesPrefix16 case4Block27CoordChunk4

theorem case4Block27CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 20 4 case4Block27CoordinatesPrefix20 case4Block27CoordChunk5

theorem case4Block27CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 24 4 case4Block27CoordinatesPrefix24 case4Block27CoordChunk6

theorem case4Block27CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 28 4 case4Block27CoordinatesPrefix28 case4Block27CoordChunk7

theorem case4Block27CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 32 4 case4Block27CoordinatesPrefix32 case4Block27CoordChunk8

theorem case4Block27CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 36 4 case4Block27CoordinatesPrefix36 case4Block27CoordChunk9

theorem case4Block27CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 40 4 case4Block27CoordinatesPrefix40 case4Block27CoordChunk10

theorem case4Block27CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 44 4 case4Block27CoordinatesPrefix44 case4Block27CoordChunk11

theorem case4Block27CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 48 4 case4Block27CoordinatesPrefix48 case4Block27CoordChunk12

theorem case4Block27CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 52 4 case4Block27CoordinatesPrefix52 case4Block27CoordChunk13

theorem case4Block27CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 56 4 case4Block27CoordinatesPrefix56 case4Block27CoordChunk14

theorem case4Block27CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 60 4 case4Block27CoordinatesPrefix60 case4Block27CoordChunk15

theorem case4Block27CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 64 4 case4Block27CoordinatesPrefix64 case4Block27CoordChunk16

theorem case4Block27CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 68 4 case4Block27CoordinatesPrefix68 case4Block27CoordChunk17

theorem case4Block27CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 72 4 case4Block27CoordinatesPrefix72 case4Block27CoordChunk18

theorem case4Block27CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 76 4 case4Block27CoordinatesPrefix76 case4Block27CoordChunk19

theorem case4Block27CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 80 4 case4Block27CoordinatesPrefix80 case4Block27CoordChunk20

theorem case4Block27CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 84 4 case4Block27CoordinatesPrefix84 case4Block27CoordChunk21

theorem case4Block27Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 27) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 27) 0 88 4 case4Block27CoordinatesPrefix88 case4Block27CoordChunk22

theorem case4Block27CacheLength :
    (case4LookupBlock case4BlockCache 27).length = 92 := by decide

theorem case4BlockChunk27 : case4RangeCheck case4BlockOk 27 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 27 case4Block27CacheLength case4Block27Coordinates)

private theorem case4Block28FastCheck : case4BlockOk 28 = true :=
  case4FastBlock_sound 28 (by decide +kernel)

theorem case4Block28CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 4 = true :=
  case4Coordinates_of_block 28 0 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 28) 4 4 = true :=
  case4Coordinates_of_block 28 4 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 28) 8 4 = true :=
  case4Coordinates_of_block 28 8 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 28) 12 4 = true :=
  case4Coordinates_of_block 28 12 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 28) 16 4 = true :=
  case4Coordinates_of_block 28 16 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 28) 20 4 = true :=
  case4Coordinates_of_block 28 20 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 28) 24 4 = true :=
  case4Coordinates_of_block 28 24 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 28) 28 4 = true :=
  case4Coordinates_of_block 28 28 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 28) 32 4 = true :=
  case4Coordinates_of_block 28 32 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 28) 36 4 = true :=
  case4Coordinates_of_block 28 36 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 28) 40 4 = true :=
  case4Coordinates_of_block 28 40 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 28) 44 4 = true :=
  case4Coordinates_of_block 28 44 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 28) 48 4 = true :=
  case4Coordinates_of_block 28 48 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 28) 52 4 = true :=
  case4Coordinates_of_block 28 52 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 28) 56 4 = true :=
  case4Coordinates_of_block 28 56 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 28) 60 4 = true :=
  case4Coordinates_of_block 28 60 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 28) 64 4 = true :=
  case4Coordinates_of_block 28 64 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 28) 68 4 = true :=
  case4Coordinates_of_block 28 68 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 28) 72 4 = true :=
  case4Coordinates_of_block 28 72 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 28) 76 4 = true :=
  case4Coordinates_of_block 28 76 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 28) 80 4 = true :=
  case4Coordinates_of_block 28 80 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 28) 84 4 = true :=
  case4Coordinates_of_block 28 84 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 28) 88 4 = true :=
  case4Coordinates_of_block 28 88 4 case4Block28FastCheck (by decide)

theorem case4Block28CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 4 4 case4Block28CoordChunk0 case4Block28CoordChunk1

theorem case4Block28CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 8 4 case4Block28CoordinatesPrefix8 case4Block28CoordChunk2

theorem case4Block28CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 12 4 case4Block28CoordinatesPrefix12 case4Block28CoordChunk3

theorem case4Block28CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 16 4 case4Block28CoordinatesPrefix16 case4Block28CoordChunk4

theorem case4Block28CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 20 4 case4Block28CoordinatesPrefix20 case4Block28CoordChunk5

theorem case4Block28CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 24 4 case4Block28CoordinatesPrefix24 case4Block28CoordChunk6

theorem case4Block28CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 28 4 case4Block28CoordinatesPrefix28 case4Block28CoordChunk7

theorem case4Block28CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 32 4 case4Block28CoordinatesPrefix32 case4Block28CoordChunk8

theorem case4Block28CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 36 4 case4Block28CoordinatesPrefix36 case4Block28CoordChunk9

theorem case4Block28CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 40 4 case4Block28CoordinatesPrefix40 case4Block28CoordChunk10

theorem case4Block28CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 44 4 case4Block28CoordinatesPrefix44 case4Block28CoordChunk11

theorem case4Block28CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 48 4 case4Block28CoordinatesPrefix48 case4Block28CoordChunk12

theorem case4Block28CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 52 4 case4Block28CoordinatesPrefix52 case4Block28CoordChunk13

theorem case4Block28CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 56 4 case4Block28CoordinatesPrefix56 case4Block28CoordChunk14

theorem case4Block28CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 60 4 case4Block28CoordinatesPrefix60 case4Block28CoordChunk15

theorem case4Block28CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 64 4 case4Block28CoordinatesPrefix64 case4Block28CoordChunk16

theorem case4Block28CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 68 4 case4Block28CoordinatesPrefix68 case4Block28CoordChunk17

theorem case4Block28CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 72 4 case4Block28CoordinatesPrefix72 case4Block28CoordChunk18

theorem case4Block28CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 76 4 case4Block28CoordinatesPrefix76 case4Block28CoordChunk19

theorem case4Block28CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 80 4 case4Block28CoordinatesPrefix80 case4Block28CoordChunk20

theorem case4Block28CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 84 4 case4Block28CoordinatesPrefix84 case4Block28CoordChunk21

theorem case4Block28Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 28) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 28) 0 88 4 case4Block28CoordinatesPrefix88 case4Block28CoordChunk22

theorem case4Block28CacheLength :
    (case4LookupBlock case4BlockCache 28).length = 92 := by decide

theorem case4BlockChunk28 : case4RangeCheck case4BlockOk 28 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 28 case4Block28CacheLength case4Block28Coordinates)

private theorem case4Block29FastCheck : case4BlockOk 29 = true :=
  case4FastBlock_sound 29 (by decide +kernel)

theorem case4Block29CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 4 = true :=
  case4Coordinates_of_block 29 0 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 29) 4 4 = true :=
  case4Coordinates_of_block 29 4 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 29) 8 4 = true :=
  case4Coordinates_of_block 29 8 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 29) 12 4 = true :=
  case4Coordinates_of_block 29 12 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 29) 16 4 = true :=
  case4Coordinates_of_block 29 16 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 29) 20 4 = true :=
  case4Coordinates_of_block 29 20 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 29) 24 4 = true :=
  case4Coordinates_of_block 29 24 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 29) 28 4 = true :=
  case4Coordinates_of_block 29 28 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 29) 32 4 = true :=
  case4Coordinates_of_block 29 32 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 29) 36 4 = true :=
  case4Coordinates_of_block 29 36 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 29) 40 4 = true :=
  case4Coordinates_of_block 29 40 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 29) 44 4 = true :=
  case4Coordinates_of_block 29 44 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 29) 48 4 = true :=
  case4Coordinates_of_block 29 48 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 29) 52 4 = true :=
  case4Coordinates_of_block 29 52 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 29) 56 4 = true :=
  case4Coordinates_of_block 29 56 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 29) 60 4 = true :=
  case4Coordinates_of_block 29 60 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 29) 64 4 = true :=
  case4Coordinates_of_block 29 64 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 29) 68 4 = true :=
  case4Coordinates_of_block 29 68 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 29) 72 4 = true :=
  case4Coordinates_of_block 29 72 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 29) 76 4 = true :=
  case4Coordinates_of_block 29 76 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 29) 80 4 = true :=
  case4Coordinates_of_block 29 80 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 29) 84 4 = true :=
  case4Coordinates_of_block 29 84 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 29) 88 4 = true :=
  case4Coordinates_of_block 29 88 4 case4Block29FastCheck (by decide)

theorem case4Block29CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 4 4 case4Block29CoordChunk0 case4Block29CoordChunk1

theorem case4Block29CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 8 4 case4Block29CoordinatesPrefix8 case4Block29CoordChunk2

theorem case4Block29CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 12 4 case4Block29CoordinatesPrefix12 case4Block29CoordChunk3

theorem case4Block29CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 16 4 case4Block29CoordinatesPrefix16 case4Block29CoordChunk4

theorem case4Block29CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 20 4 case4Block29CoordinatesPrefix20 case4Block29CoordChunk5

theorem case4Block29CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 24 4 case4Block29CoordinatesPrefix24 case4Block29CoordChunk6

theorem case4Block29CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 28 4 case4Block29CoordinatesPrefix28 case4Block29CoordChunk7

theorem case4Block29CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 32 4 case4Block29CoordinatesPrefix32 case4Block29CoordChunk8

theorem case4Block29CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 36 4 case4Block29CoordinatesPrefix36 case4Block29CoordChunk9

theorem case4Block29CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 40 4 case4Block29CoordinatesPrefix40 case4Block29CoordChunk10

theorem case4Block29CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 44 4 case4Block29CoordinatesPrefix44 case4Block29CoordChunk11

theorem case4Block29CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 48 4 case4Block29CoordinatesPrefix48 case4Block29CoordChunk12

theorem case4Block29CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 52 4 case4Block29CoordinatesPrefix52 case4Block29CoordChunk13

theorem case4Block29CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 56 4 case4Block29CoordinatesPrefix56 case4Block29CoordChunk14

theorem case4Block29CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 60 4 case4Block29CoordinatesPrefix60 case4Block29CoordChunk15

theorem case4Block29CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 64 4 case4Block29CoordinatesPrefix64 case4Block29CoordChunk16

theorem case4Block29CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 68 4 case4Block29CoordinatesPrefix68 case4Block29CoordChunk17

theorem case4Block29CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 72 4 case4Block29CoordinatesPrefix72 case4Block29CoordChunk18

theorem case4Block29CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 76 4 case4Block29CoordinatesPrefix76 case4Block29CoordChunk19

theorem case4Block29CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 80 4 case4Block29CoordinatesPrefix80 case4Block29CoordChunk20

theorem case4Block29CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 84 4 case4Block29CoordinatesPrefix84 case4Block29CoordChunk21

theorem case4Block29Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 29) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 29) 0 88 4 case4Block29CoordinatesPrefix88 case4Block29CoordChunk22

theorem case4Block29CacheLength :
    (case4LookupBlock case4BlockCache 29).length = 92 := by decide

theorem case4BlockChunk29 : case4RangeCheck case4BlockOk 29 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 29 case4Block29CacheLength case4Block29Coordinates)

end Conjectures.Erdos.P931.FourThree
