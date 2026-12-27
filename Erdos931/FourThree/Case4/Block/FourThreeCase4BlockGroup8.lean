module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block80FastCheck : case4BlockOk 80 = true :=
  case4FastBlock_sound 80 (by decide +kernel)

theorem case4Block80CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 4 = true :=
  case4Coordinates_of_block 80 0 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 80) 4 4 = true :=
  case4Coordinates_of_block 80 4 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 80) 8 4 = true :=
  case4Coordinates_of_block 80 8 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 80) 12 4 = true :=
  case4Coordinates_of_block 80 12 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 80) 16 4 = true :=
  case4Coordinates_of_block 80 16 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 80) 20 4 = true :=
  case4Coordinates_of_block 80 20 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 80) 24 4 = true :=
  case4Coordinates_of_block 80 24 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 80) 28 4 = true :=
  case4Coordinates_of_block 80 28 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 80) 32 4 = true :=
  case4Coordinates_of_block 80 32 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 80) 36 4 = true :=
  case4Coordinates_of_block 80 36 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 80) 40 4 = true :=
  case4Coordinates_of_block 80 40 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 80) 44 4 = true :=
  case4Coordinates_of_block 80 44 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 80) 48 4 = true :=
  case4Coordinates_of_block 80 48 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 80) 52 4 = true :=
  case4Coordinates_of_block 80 52 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 80) 56 4 = true :=
  case4Coordinates_of_block 80 56 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 80) 60 4 = true :=
  case4Coordinates_of_block 80 60 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 80) 64 4 = true :=
  case4Coordinates_of_block 80 64 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 80) 68 4 = true :=
  case4Coordinates_of_block 80 68 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 80) 72 4 = true :=
  case4Coordinates_of_block 80 72 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 80) 76 4 = true :=
  case4Coordinates_of_block 80 76 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 80) 80 4 = true :=
  case4Coordinates_of_block 80 80 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 80) 84 4 = true :=
  case4Coordinates_of_block 80 84 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 80) 88 4 = true :=
  case4Coordinates_of_block 80 88 4 case4Block80FastCheck (by decide)

theorem case4Block80CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 4 4 case4Block80CoordChunk0 case4Block80CoordChunk1

theorem case4Block80CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 8 4 case4Block80CoordinatesPrefix8 case4Block80CoordChunk2

theorem case4Block80CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 12 4 case4Block80CoordinatesPrefix12 case4Block80CoordChunk3

theorem case4Block80CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 16 4 case4Block80CoordinatesPrefix16 case4Block80CoordChunk4

theorem case4Block80CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 20 4 case4Block80CoordinatesPrefix20 case4Block80CoordChunk5

theorem case4Block80CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 24 4 case4Block80CoordinatesPrefix24 case4Block80CoordChunk6

theorem case4Block80CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 28 4 case4Block80CoordinatesPrefix28 case4Block80CoordChunk7

theorem case4Block80CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 32 4 case4Block80CoordinatesPrefix32 case4Block80CoordChunk8

theorem case4Block80CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 36 4 case4Block80CoordinatesPrefix36 case4Block80CoordChunk9

theorem case4Block80CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 40 4 case4Block80CoordinatesPrefix40 case4Block80CoordChunk10

theorem case4Block80CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 44 4 case4Block80CoordinatesPrefix44 case4Block80CoordChunk11

theorem case4Block80CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 48 4 case4Block80CoordinatesPrefix48 case4Block80CoordChunk12

theorem case4Block80CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 52 4 case4Block80CoordinatesPrefix52 case4Block80CoordChunk13

theorem case4Block80CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 56 4 case4Block80CoordinatesPrefix56 case4Block80CoordChunk14

theorem case4Block80CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 60 4 case4Block80CoordinatesPrefix60 case4Block80CoordChunk15

theorem case4Block80CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 64 4 case4Block80CoordinatesPrefix64 case4Block80CoordChunk16

theorem case4Block80CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 68 4 case4Block80CoordinatesPrefix68 case4Block80CoordChunk17

theorem case4Block80CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 72 4 case4Block80CoordinatesPrefix72 case4Block80CoordChunk18

theorem case4Block80CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 76 4 case4Block80CoordinatesPrefix76 case4Block80CoordChunk19

theorem case4Block80CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 80 4 case4Block80CoordinatesPrefix80 case4Block80CoordChunk20

theorem case4Block80CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 84 4 case4Block80CoordinatesPrefix84 case4Block80CoordChunk21

theorem case4Block80Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 80) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 80) 0 88 4 case4Block80CoordinatesPrefix88 case4Block80CoordChunk22

theorem case4Block80CacheLength :
    (case4LookupBlock case4BlockCache 80).length = 92 := by decide

theorem case4BlockChunk80 : case4RangeCheck case4BlockOk 80 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 80 case4Block80CacheLength case4Block80Coordinates)

private theorem case4Block81FastCheck : case4BlockOk 81 = true :=
  case4FastBlock_sound 81 (by decide +kernel)

theorem case4Block81CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 4 = true :=
  case4Coordinates_of_block 81 0 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 81) 4 4 = true :=
  case4Coordinates_of_block 81 4 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 81) 8 4 = true :=
  case4Coordinates_of_block 81 8 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 81) 12 4 = true :=
  case4Coordinates_of_block 81 12 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 81) 16 4 = true :=
  case4Coordinates_of_block 81 16 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 81) 20 4 = true :=
  case4Coordinates_of_block 81 20 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 81) 24 4 = true :=
  case4Coordinates_of_block 81 24 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 81) 28 4 = true :=
  case4Coordinates_of_block 81 28 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 81) 32 4 = true :=
  case4Coordinates_of_block 81 32 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 81) 36 4 = true :=
  case4Coordinates_of_block 81 36 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 81) 40 4 = true :=
  case4Coordinates_of_block 81 40 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 81) 44 4 = true :=
  case4Coordinates_of_block 81 44 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 81) 48 4 = true :=
  case4Coordinates_of_block 81 48 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 81) 52 4 = true :=
  case4Coordinates_of_block 81 52 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 81) 56 4 = true :=
  case4Coordinates_of_block 81 56 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 81) 60 4 = true :=
  case4Coordinates_of_block 81 60 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 81) 64 4 = true :=
  case4Coordinates_of_block 81 64 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 81) 68 4 = true :=
  case4Coordinates_of_block 81 68 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 81) 72 4 = true :=
  case4Coordinates_of_block 81 72 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 81) 76 4 = true :=
  case4Coordinates_of_block 81 76 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 81) 80 4 = true :=
  case4Coordinates_of_block 81 80 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 81) 84 4 = true :=
  case4Coordinates_of_block 81 84 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 81) 88 4 = true :=
  case4Coordinates_of_block 81 88 4 case4Block81FastCheck (by decide)

theorem case4Block81CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 4 4 case4Block81CoordChunk0 case4Block81CoordChunk1

theorem case4Block81CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 8 4 case4Block81CoordinatesPrefix8 case4Block81CoordChunk2

theorem case4Block81CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 12 4 case4Block81CoordinatesPrefix12 case4Block81CoordChunk3

theorem case4Block81CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 16 4 case4Block81CoordinatesPrefix16 case4Block81CoordChunk4

theorem case4Block81CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 20 4 case4Block81CoordinatesPrefix20 case4Block81CoordChunk5

theorem case4Block81CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 24 4 case4Block81CoordinatesPrefix24 case4Block81CoordChunk6

theorem case4Block81CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 28 4 case4Block81CoordinatesPrefix28 case4Block81CoordChunk7

theorem case4Block81CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 32 4 case4Block81CoordinatesPrefix32 case4Block81CoordChunk8

theorem case4Block81CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 36 4 case4Block81CoordinatesPrefix36 case4Block81CoordChunk9

theorem case4Block81CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 40 4 case4Block81CoordinatesPrefix40 case4Block81CoordChunk10

theorem case4Block81CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 44 4 case4Block81CoordinatesPrefix44 case4Block81CoordChunk11

theorem case4Block81CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 48 4 case4Block81CoordinatesPrefix48 case4Block81CoordChunk12

theorem case4Block81CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 52 4 case4Block81CoordinatesPrefix52 case4Block81CoordChunk13

theorem case4Block81CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 56 4 case4Block81CoordinatesPrefix56 case4Block81CoordChunk14

theorem case4Block81CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 60 4 case4Block81CoordinatesPrefix60 case4Block81CoordChunk15

theorem case4Block81CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 64 4 case4Block81CoordinatesPrefix64 case4Block81CoordChunk16

theorem case4Block81CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 68 4 case4Block81CoordinatesPrefix68 case4Block81CoordChunk17

theorem case4Block81CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 72 4 case4Block81CoordinatesPrefix72 case4Block81CoordChunk18

theorem case4Block81CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 76 4 case4Block81CoordinatesPrefix76 case4Block81CoordChunk19

theorem case4Block81CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 80 4 case4Block81CoordinatesPrefix80 case4Block81CoordChunk20

theorem case4Block81CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 84 4 case4Block81CoordinatesPrefix84 case4Block81CoordChunk21

theorem case4Block81Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 81) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 81) 0 88 4 case4Block81CoordinatesPrefix88 case4Block81CoordChunk22

theorem case4Block81CacheLength :
    (case4LookupBlock case4BlockCache 81).length = 92 := by decide

theorem case4BlockChunk81 : case4RangeCheck case4BlockOk 81 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 81 case4Block81CacheLength case4Block81Coordinates)

private theorem case4Block82FastCheck : case4BlockOk 82 = true :=
  case4FastBlock_sound 82 (by decide +kernel)

theorem case4Block82CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 4 = true :=
  case4Coordinates_of_block 82 0 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 82) 4 4 = true :=
  case4Coordinates_of_block 82 4 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 82) 8 4 = true :=
  case4Coordinates_of_block 82 8 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 82) 12 4 = true :=
  case4Coordinates_of_block 82 12 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 82) 16 4 = true :=
  case4Coordinates_of_block 82 16 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 82) 20 4 = true :=
  case4Coordinates_of_block 82 20 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 82) 24 4 = true :=
  case4Coordinates_of_block 82 24 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 82) 28 4 = true :=
  case4Coordinates_of_block 82 28 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 82) 32 4 = true :=
  case4Coordinates_of_block 82 32 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 82) 36 4 = true :=
  case4Coordinates_of_block 82 36 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 82) 40 4 = true :=
  case4Coordinates_of_block 82 40 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 82) 44 4 = true :=
  case4Coordinates_of_block 82 44 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 82) 48 4 = true :=
  case4Coordinates_of_block 82 48 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 82) 52 4 = true :=
  case4Coordinates_of_block 82 52 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 82) 56 4 = true :=
  case4Coordinates_of_block 82 56 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 82) 60 4 = true :=
  case4Coordinates_of_block 82 60 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 82) 64 4 = true :=
  case4Coordinates_of_block 82 64 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 82) 68 4 = true :=
  case4Coordinates_of_block 82 68 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 82) 72 4 = true :=
  case4Coordinates_of_block 82 72 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 82) 76 4 = true :=
  case4Coordinates_of_block 82 76 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 82) 80 4 = true :=
  case4Coordinates_of_block 82 80 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 82) 84 4 = true :=
  case4Coordinates_of_block 82 84 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 82) 88 4 = true :=
  case4Coordinates_of_block 82 88 4 case4Block82FastCheck (by decide)

theorem case4Block82CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 4 4 case4Block82CoordChunk0 case4Block82CoordChunk1

theorem case4Block82CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 8 4 case4Block82CoordinatesPrefix8 case4Block82CoordChunk2

theorem case4Block82CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 12 4 case4Block82CoordinatesPrefix12 case4Block82CoordChunk3

theorem case4Block82CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 16 4 case4Block82CoordinatesPrefix16 case4Block82CoordChunk4

theorem case4Block82CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 20 4 case4Block82CoordinatesPrefix20 case4Block82CoordChunk5

theorem case4Block82CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 24 4 case4Block82CoordinatesPrefix24 case4Block82CoordChunk6

theorem case4Block82CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 28 4 case4Block82CoordinatesPrefix28 case4Block82CoordChunk7

theorem case4Block82CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 32 4 case4Block82CoordinatesPrefix32 case4Block82CoordChunk8

theorem case4Block82CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 36 4 case4Block82CoordinatesPrefix36 case4Block82CoordChunk9

theorem case4Block82CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 40 4 case4Block82CoordinatesPrefix40 case4Block82CoordChunk10

theorem case4Block82CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 44 4 case4Block82CoordinatesPrefix44 case4Block82CoordChunk11

theorem case4Block82CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 48 4 case4Block82CoordinatesPrefix48 case4Block82CoordChunk12

theorem case4Block82CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 52 4 case4Block82CoordinatesPrefix52 case4Block82CoordChunk13

theorem case4Block82CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 56 4 case4Block82CoordinatesPrefix56 case4Block82CoordChunk14

theorem case4Block82CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 60 4 case4Block82CoordinatesPrefix60 case4Block82CoordChunk15

theorem case4Block82CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 64 4 case4Block82CoordinatesPrefix64 case4Block82CoordChunk16

theorem case4Block82CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 68 4 case4Block82CoordinatesPrefix68 case4Block82CoordChunk17

theorem case4Block82CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 72 4 case4Block82CoordinatesPrefix72 case4Block82CoordChunk18

theorem case4Block82CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 76 4 case4Block82CoordinatesPrefix76 case4Block82CoordChunk19

theorem case4Block82CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 80 4 case4Block82CoordinatesPrefix80 case4Block82CoordChunk20

theorem case4Block82CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 84 4 case4Block82CoordinatesPrefix84 case4Block82CoordChunk21

theorem case4Block82Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 82) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 82) 0 88 4 case4Block82CoordinatesPrefix88 case4Block82CoordChunk22

theorem case4Block82CacheLength :
    (case4LookupBlock case4BlockCache 82).length = 92 := by decide

theorem case4BlockChunk82 : case4RangeCheck case4BlockOk 82 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 82 case4Block82CacheLength case4Block82Coordinates)

private theorem case4Block83FastCheck : case4BlockOk 83 = true :=
  case4FastBlock_sound 83 (by decide +kernel)

theorem case4Block83CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 4 = true :=
  case4Coordinates_of_block 83 0 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 83) 4 4 = true :=
  case4Coordinates_of_block 83 4 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 83) 8 4 = true :=
  case4Coordinates_of_block 83 8 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 83) 12 4 = true :=
  case4Coordinates_of_block 83 12 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 83) 16 4 = true :=
  case4Coordinates_of_block 83 16 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 83) 20 4 = true :=
  case4Coordinates_of_block 83 20 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 83) 24 4 = true :=
  case4Coordinates_of_block 83 24 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 83) 28 4 = true :=
  case4Coordinates_of_block 83 28 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 83) 32 4 = true :=
  case4Coordinates_of_block 83 32 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 83) 36 4 = true :=
  case4Coordinates_of_block 83 36 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 83) 40 4 = true :=
  case4Coordinates_of_block 83 40 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 83) 44 4 = true :=
  case4Coordinates_of_block 83 44 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 83) 48 4 = true :=
  case4Coordinates_of_block 83 48 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 83) 52 4 = true :=
  case4Coordinates_of_block 83 52 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 83) 56 4 = true :=
  case4Coordinates_of_block 83 56 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 83) 60 4 = true :=
  case4Coordinates_of_block 83 60 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 83) 64 4 = true :=
  case4Coordinates_of_block 83 64 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 83) 68 4 = true :=
  case4Coordinates_of_block 83 68 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 83) 72 4 = true :=
  case4Coordinates_of_block 83 72 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 83) 76 4 = true :=
  case4Coordinates_of_block 83 76 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 83) 80 4 = true :=
  case4Coordinates_of_block 83 80 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 83) 84 4 = true :=
  case4Coordinates_of_block 83 84 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 83) 88 4 = true :=
  case4Coordinates_of_block 83 88 4 case4Block83FastCheck (by decide)

theorem case4Block83CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 4 4 case4Block83CoordChunk0 case4Block83CoordChunk1

theorem case4Block83CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 8 4 case4Block83CoordinatesPrefix8 case4Block83CoordChunk2

theorem case4Block83CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 12 4 case4Block83CoordinatesPrefix12 case4Block83CoordChunk3

theorem case4Block83CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 16 4 case4Block83CoordinatesPrefix16 case4Block83CoordChunk4

theorem case4Block83CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 20 4 case4Block83CoordinatesPrefix20 case4Block83CoordChunk5

theorem case4Block83CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 24 4 case4Block83CoordinatesPrefix24 case4Block83CoordChunk6

theorem case4Block83CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 28 4 case4Block83CoordinatesPrefix28 case4Block83CoordChunk7

theorem case4Block83CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 32 4 case4Block83CoordinatesPrefix32 case4Block83CoordChunk8

theorem case4Block83CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 36 4 case4Block83CoordinatesPrefix36 case4Block83CoordChunk9

theorem case4Block83CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 40 4 case4Block83CoordinatesPrefix40 case4Block83CoordChunk10

theorem case4Block83CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 44 4 case4Block83CoordinatesPrefix44 case4Block83CoordChunk11

theorem case4Block83CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 48 4 case4Block83CoordinatesPrefix48 case4Block83CoordChunk12

theorem case4Block83CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 52 4 case4Block83CoordinatesPrefix52 case4Block83CoordChunk13

theorem case4Block83CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 56 4 case4Block83CoordinatesPrefix56 case4Block83CoordChunk14

theorem case4Block83CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 60 4 case4Block83CoordinatesPrefix60 case4Block83CoordChunk15

theorem case4Block83CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 64 4 case4Block83CoordinatesPrefix64 case4Block83CoordChunk16

theorem case4Block83CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 68 4 case4Block83CoordinatesPrefix68 case4Block83CoordChunk17

theorem case4Block83CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 72 4 case4Block83CoordinatesPrefix72 case4Block83CoordChunk18

theorem case4Block83CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 76 4 case4Block83CoordinatesPrefix76 case4Block83CoordChunk19

theorem case4Block83CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 80 4 case4Block83CoordinatesPrefix80 case4Block83CoordChunk20

theorem case4Block83CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 84 4 case4Block83CoordinatesPrefix84 case4Block83CoordChunk21

theorem case4Block83Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 83) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 83) 0 88 4 case4Block83CoordinatesPrefix88 case4Block83CoordChunk22

theorem case4Block83CacheLength :
    (case4LookupBlock case4BlockCache 83).length = 92 := by decide

theorem case4BlockChunk83 : case4RangeCheck case4BlockOk 83 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 83 case4Block83CacheLength case4Block83Coordinates)

private theorem case4Block84FastCheck : case4BlockOk 84 = true :=
  case4FastBlock_sound 84 (by decide +kernel)

theorem case4Block84CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 4 = true :=
  case4Coordinates_of_block 84 0 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 84) 4 4 = true :=
  case4Coordinates_of_block 84 4 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 84) 8 4 = true :=
  case4Coordinates_of_block 84 8 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 84) 12 4 = true :=
  case4Coordinates_of_block 84 12 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 84) 16 4 = true :=
  case4Coordinates_of_block 84 16 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 84) 20 4 = true :=
  case4Coordinates_of_block 84 20 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 84) 24 4 = true :=
  case4Coordinates_of_block 84 24 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 84) 28 4 = true :=
  case4Coordinates_of_block 84 28 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 84) 32 4 = true :=
  case4Coordinates_of_block 84 32 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 84) 36 4 = true :=
  case4Coordinates_of_block 84 36 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 84) 40 4 = true :=
  case4Coordinates_of_block 84 40 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 84) 44 4 = true :=
  case4Coordinates_of_block 84 44 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 84) 48 4 = true :=
  case4Coordinates_of_block 84 48 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 84) 52 4 = true :=
  case4Coordinates_of_block 84 52 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 84) 56 4 = true :=
  case4Coordinates_of_block 84 56 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 84) 60 4 = true :=
  case4Coordinates_of_block 84 60 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 84) 64 4 = true :=
  case4Coordinates_of_block 84 64 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 84) 68 4 = true :=
  case4Coordinates_of_block 84 68 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 84) 72 4 = true :=
  case4Coordinates_of_block 84 72 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 84) 76 4 = true :=
  case4Coordinates_of_block 84 76 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 84) 80 4 = true :=
  case4Coordinates_of_block 84 80 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 84) 84 4 = true :=
  case4Coordinates_of_block 84 84 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 84) 88 4 = true :=
  case4Coordinates_of_block 84 88 4 case4Block84FastCheck (by decide)

theorem case4Block84CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 4 4 case4Block84CoordChunk0 case4Block84CoordChunk1

theorem case4Block84CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 8 4 case4Block84CoordinatesPrefix8 case4Block84CoordChunk2

theorem case4Block84CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 12 4 case4Block84CoordinatesPrefix12 case4Block84CoordChunk3

theorem case4Block84CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 16 4 case4Block84CoordinatesPrefix16 case4Block84CoordChunk4

theorem case4Block84CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 20 4 case4Block84CoordinatesPrefix20 case4Block84CoordChunk5

theorem case4Block84CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 24 4 case4Block84CoordinatesPrefix24 case4Block84CoordChunk6

theorem case4Block84CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 28 4 case4Block84CoordinatesPrefix28 case4Block84CoordChunk7

theorem case4Block84CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 32 4 case4Block84CoordinatesPrefix32 case4Block84CoordChunk8

theorem case4Block84CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 36 4 case4Block84CoordinatesPrefix36 case4Block84CoordChunk9

theorem case4Block84CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 40 4 case4Block84CoordinatesPrefix40 case4Block84CoordChunk10

theorem case4Block84CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 44 4 case4Block84CoordinatesPrefix44 case4Block84CoordChunk11

theorem case4Block84CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 48 4 case4Block84CoordinatesPrefix48 case4Block84CoordChunk12

theorem case4Block84CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 52 4 case4Block84CoordinatesPrefix52 case4Block84CoordChunk13

theorem case4Block84CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 56 4 case4Block84CoordinatesPrefix56 case4Block84CoordChunk14

theorem case4Block84CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 60 4 case4Block84CoordinatesPrefix60 case4Block84CoordChunk15

theorem case4Block84CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 64 4 case4Block84CoordinatesPrefix64 case4Block84CoordChunk16

theorem case4Block84CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 68 4 case4Block84CoordinatesPrefix68 case4Block84CoordChunk17

theorem case4Block84CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 72 4 case4Block84CoordinatesPrefix72 case4Block84CoordChunk18

theorem case4Block84CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 76 4 case4Block84CoordinatesPrefix76 case4Block84CoordChunk19

theorem case4Block84CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 80 4 case4Block84CoordinatesPrefix80 case4Block84CoordChunk20

theorem case4Block84CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 84 4 case4Block84CoordinatesPrefix84 case4Block84CoordChunk21

theorem case4Block84Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 84) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 84) 0 88 4 case4Block84CoordinatesPrefix88 case4Block84CoordChunk22

theorem case4Block84CacheLength :
    (case4LookupBlock case4BlockCache 84).length = 92 := by decide

theorem case4BlockChunk84 : case4RangeCheck case4BlockOk 84 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 84 case4Block84CacheLength case4Block84Coordinates)

private theorem case4Block85FastCheck : case4BlockOk 85 = true :=
  case4FastBlock_sound 85 (by decide +kernel)

theorem case4Block85CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 4 = true :=
  case4Coordinates_of_block 85 0 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 85) 4 4 = true :=
  case4Coordinates_of_block 85 4 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 85) 8 4 = true :=
  case4Coordinates_of_block 85 8 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 85) 12 4 = true :=
  case4Coordinates_of_block 85 12 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 85) 16 4 = true :=
  case4Coordinates_of_block 85 16 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 85) 20 4 = true :=
  case4Coordinates_of_block 85 20 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 85) 24 4 = true :=
  case4Coordinates_of_block 85 24 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 85) 28 4 = true :=
  case4Coordinates_of_block 85 28 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 85) 32 4 = true :=
  case4Coordinates_of_block 85 32 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 85) 36 4 = true :=
  case4Coordinates_of_block 85 36 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 85) 40 4 = true :=
  case4Coordinates_of_block 85 40 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 85) 44 4 = true :=
  case4Coordinates_of_block 85 44 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 85) 48 4 = true :=
  case4Coordinates_of_block 85 48 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 85) 52 4 = true :=
  case4Coordinates_of_block 85 52 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 85) 56 4 = true :=
  case4Coordinates_of_block 85 56 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 85) 60 4 = true :=
  case4Coordinates_of_block 85 60 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 85) 64 4 = true :=
  case4Coordinates_of_block 85 64 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 85) 68 4 = true :=
  case4Coordinates_of_block 85 68 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 85) 72 4 = true :=
  case4Coordinates_of_block 85 72 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 85) 76 4 = true :=
  case4Coordinates_of_block 85 76 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 85) 80 4 = true :=
  case4Coordinates_of_block 85 80 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 85) 84 4 = true :=
  case4Coordinates_of_block 85 84 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 85) 88 4 = true :=
  case4Coordinates_of_block 85 88 4 case4Block85FastCheck (by decide)

theorem case4Block85CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 4 4 case4Block85CoordChunk0 case4Block85CoordChunk1

theorem case4Block85CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 8 4 case4Block85CoordinatesPrefix8 case4Block85CoordChunk2

theorem case4Block85CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 12 4 case4Block85CoordinatesPrefix12 case4Block85CoordChunk3

theorem case4Block85CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 16 4 case4Block85CoordinatesPrefix16 case4Block85CoordChunk4

theorem case4Block85CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 20 4 case4Block85CoordinatesPrefix20 case4Block85CoordChunk5

theorem case4Block85CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 24 4 case4Block85CoordinatesPrefix24 case4Block85CoordChunk6

theorem case4Block85CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 28 4 case4Block85CoordinatesPrefix28 case4Block85CoordChunk7

theorem case4Block85CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 32 4 case4Block85CoordinatesPrefix32 case4Block85CoordChunk8

theorem case4Block85CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 36 4 case4Block85CoordinatesPrefix36 case4Block85CoordChunk9

theorem case4Block85CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 40 4 case4Block85CoordinatesPrefix40 case4Block85CoordChunk10

theorem case4Block85CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 44 4 case4Block85CoordinatesPrefix44 case4Block85CoordChunk11

theorem case4Block85CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 48 4 case4Block85CoordinatesPrefix48 case4Block85CoordChunk12

theorem case4Block85CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 52 4 case4Block85CoordinatesPrefix52 case4Block85CoordChunk13

theorem case4Block85CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 56 4 case4Block85CoordinatesPrefix56 case4Block85CoordChunk14

theorem case4Block85CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 60 4 case4Block85CoordinatesPrefix60 case4Block85CoordChunk15

theorem case4Block85CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 64 4 case4Block85CoordinatesPrefix64 case4Block85CoordChunk16

theorem case4Block85CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 68 4 case4Block85CoordinatesPrefix68 case4Block85CoordChunk17

theorem case4Block85CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 72 4 case4Block85CoordinatesPrefix72 case4Block85CoordChunk18

theorem case4Block85CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 76 4 case4Block85CoordinatesPrefix76 case4Block85CoordChunk19

theorem case4Block85CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 80 4 case4Block85CoordinatesPrefix80 case4Block85CoordChunk20

theorem case4Block85CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 84 4 case4Block85CoordinatesPrefix84 case4Block85CoordChunk21

theorem case4Block85Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 85) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 85) 0 88 4 case4Block85CoordinatesPrefix88 case4Block85CoordChunk22

theorem case4Block85CacheLength :
    (case4LookupBlock case4BlockCache 85).length = 92 := by decide

theorem case4BlockChunk85 : case4RangeCheck case4BlockOk 85 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 85 case4Block85CacheLength case4Block85Coordinates)

private theorem case4Block86FastCheck : case4BlockOk 86 = true :=
  case4FastBlock_sound 86 (by decide +kernel)

theorem case4Block86CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 4 = true :=
  case4Coordinates_of_block 86 0 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 86) 4 4 = true :=
  case4Coordinates_of_block 86 4 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 86) 8 4 = true :=
  case4Coordinates_of_block 86 8 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 86) 12 4 = true :=
  case4Coordinates_of_block 86 12 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 86) 16 4 = true :=
  case4Coordinates_of_block 86 16 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 86) 20 4 = true :=
  case4Coordinates_of_block 86 20 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 86) 24 4 = true :=
  case4Coordinates_of_block 86 24 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 86) 28 4 = true :=
  case4Coordinates_of_block 86 28 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 86) 32 4 = true :=
  case4Coordinates_of_block 86 32 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 86) 36 4 = true :=
  case4Coordinates_of_block 86 36 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 86) 40 4 = true :=
  case4Coordinates_of_block 86 40 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 86) 44 4 = true :=
  case4Coordinates_of_block 86 44 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 86) 48 4 = true :=
  case4Coordinates_of_block 86 48 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 86) 52 4 = true :=
  case4Coordinates_of_block 86 52 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 86) 56 4 = true :=
  case4Coordinates_of_block 86 56 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 86) 60 4 = true :=
  case4Coordinates_of_block 86 60 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 86) 64 4 = true :=
  case4Coordinates_of_block 86 64 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 86) 68 4 = true :=
  case4Coordinates_of_block 86 68 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 86) 72 4 = true :=
  case4Coordinates_of_block 86 72 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 86) 76 4 = true :=
  case4Coordinates_of_block 86 76 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 86) 80 4 = true :=
  case4Coordinates_of_block 86 80 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 86) 84 4 = true :=
  case4Coordinates_of_block 86 84 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 86) 88 4 = true :=
  case4Coordinates_of_block 86 88 4 case4Block86FastCheck (by decide)

theorem case4Block86CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 4 4 case4Block86CoordChunk0 case4Block86CoordChunk1

theorem case4Block86CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 8 4 case4Block86CoordinatesPrefix8 case4Block86CoordChunk2

theorem case4Block86CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 12 4 case4Block86CoordinatesPrefix12 case4Block86CoordChunk3

theorem case4Block86CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 16 4 case4Block86CoordinatesPrefix16 case4Block86CoordChunk4

theorem case4Block86CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 20 4 case4Block86CoordinatesPrefix20 case4Block86CoordChunk5

theorem case4Block86CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 24 4 case4Block86CoordinatesPrefix24 case4Block86CoordChunk6

theorem case4Block86CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 28 4 case4Block86CoordinatesPrefix28 case4Block86CoordChunk7

theorem case4Block86CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 32 4 case4Block86CoordinatesPrefix32 case4Block86CoordChunk8

theorem case4Block86CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 36 4 case4Block86CoordinatesPrefix36 case4Block86CoordChunk9

theorem case4Block86CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 40 4 case4Block86CoordinatesPrefix40 case4Block86CoordChunk10

theorem case4Block86CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 44 4 case4Block86CoordinatesPrefix44 case4Block86CoordChunk11

theorem case4Block86CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 48 4 case4Block86CoordinatesPrefix48 case4Block86CoordChunk12

theorem case4Block86CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 52 4 case4Block86CoordinatesPrefix52 case4Block86CoordChunk13

theorem case4Block86CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 56 4 case4Block86CoordinatesPrefix56 case4Block86CoordChunk14

theorem case4Block86CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 60 4 case4Block86CoordinatesPrefix60 case4Block86CoordChunk15

theorem case4Block86CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 64 4 case4Block86CoordinatesPrefix64 case4Block86CoordChunk16

theorem case4Block86CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 68 4 case4Block86CoordinatesPrefix68 case4Block86CoordChunk17

theorem case4Block86CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 72 4 case4Block86CoordinatesPrefix72 case4Block86CoordChunk18

theorem case4Block86CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 76 4 case4Block86CoordinatesPrefix76 case4Block86CoordChunk19

theorem case4Block86CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 80 4 case4Block86CoordinatesPrefix80 case4Block86CoordChunk20

theorem case4Block86CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 84 4 case4Block86CoordinatesPrefix84 case4Block86CoordChunk21

theorem case4Block86Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 86) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 86) 0 88 4 case4Block86CoordinatesPrefix88 case4Block86CoordChunk22

theorem case4Block86CacheLength :
    (case4LookupBlock case4BlockCache 86).length = 92 := by decide

theorem case4BlockChunk86 : case4RangeCheck case4BlockOk 86 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 86 case4Block86CacheLength case4Block86Coordinates)

private theorem case4Block87FastCheck : case4BlockOk 87 = true :=
  case4FastBlock_sound 87 (by decide +kernel)

theorem case4Block87CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 4 = true :=
  case4Coordinates_of_block 87 0 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 87) 4 4 = true :=
  case4Coordinates_of_block 87 4 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 87) 8 4 = true :=
  case4Coordinates_of_block 87 8 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 87) 12 4 = true :=
  case4Coordinates_of_block 87 12 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 87) 16 4 = true :=
  case4Coordinates_of_block 87 16 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 87) 20 4 = true :=
  case4Coordinates_of_block 87 20 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 87) 24 4 = true :=
  case4Coordinates_of_block 87 24 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 87) 28 4 = true :=
  case4Coordinates_of_block 87 28 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 87) 32 4 = true :=
  case4Coordinates_of_block 87 32 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 87) 36 4 = true :=
  case4Coordinates_of_block 87 36 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 87) 40 4 = true :=
  case4Coordinates_of_block 87 40 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 87) 44 4 = true :=
  case4Coordinates_of_block 87 44 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 87) 48 4 = true :=
  case4Coordinates_of_block 87 48 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 87) 52 4 = true :=
  case4Coordinates_of_block 87 52 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 87) 56 4 = true :=
  case4Coordinates_of_block 87 56 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 87) 60 4 = true :=
  case4Coordinates_of_block 87 60 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 87) 64 4 = true :=
  case4Coordinates_of_block 87 64 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 87) 68 4 = true :=
  case4Coordinates_of_block 87 68 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 87) 72 4 = true :=
  case4Coordinates_of_block 87 72 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 87) 76 4 = true :=
  case4Coordinates_of_block 87 76 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 87) 80 4 = true :=
  case4Coordinates_of_block 87 80 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 87) 84 4 = true :=
  case4Coordinates_of_block 87 84 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 87) 88 4 = true :=
  case4Coordinates_of_block 87 88 4 case4Block87FastCheck (by decide)

theorem case4Block87CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 4 4 case4Block87CoordChunk0 case4Block87CoordChunk1

theorem case4Block87CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 8 4 case4Block87CoordinatesPrefix8 case4Block87CoordChunk2

theorem case4Block87CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 12 4 case4Block87CoordinatesPrefix12 case4Block87CoordChunk3

theorem case4Block87CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 16 4 case4Block87CoordinatesPrefix16 case4Block87CoordChunk4

theorem case4Block87CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 20 4 case4Block87CoordinatesPrefix20 case4Block87CoordChunk5

theorem case4Block87CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 24 4 case4Block87CoordinatesPrefix24 case4Block87CoordChunk6

theorem case4Block87CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 28 4 case4Block87CoordinatesPrefix28 case4Block87CoordChunk7

theorem case4Block87CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 32 4 case4Block87CoordinatesPrefix32 case4Block87CoordChunk8

theorem case4Block87CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 36 4 case4Block87CoordinatesPrefix36 case4Block87CoordChunk9

theorem case4Block87CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 40 4 case4Block87CoordinatesPrefix40 case4Block87CoordChunk10

theorem case4Block87CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 44 4 case4Block87CoordinatesPrefix44 case4Block87CoordChunk11

theorem case4Block87CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 48 4 case4Block87CoordinatesPrefix48 case4Block87CoordChunk12

theorem case4Block87CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 52 4 case4Block87CoordinatesPrefix52 case4Block87CoordChunk13

theorem case4Block87CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 56 4 case4Block87CoordinatesPrefix56 case4Block87CoordChunk14

theorem case4Block87CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 60 4 case4Block87CoordinatesPrefix60 case4Block87CoordChunk15

theorem case4Block87CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 64 4 case4Block87CoordinatesPrefix64 case4Block87CoordChunk16

theorem case4Block87CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 68 4 case4Block87CoordinatesPrefix68 case4Block87CoordChunk17

theorem case4Block87CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 72 4 case4Block87CoordinatesPrefix72 case4Block87CoordChunk18

theorem case4Block87CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 76 4 case4Block87CoordinatesPrefix76 case4Block87CoordChunk19

theorem case4Block87CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 80 4 case4Block87CoordinatesPrefix80 case4Block87CoordChunk20

theorem case4Block87CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 84 4 case4Block87CoordinatesPrefix84 case4Block87CoordChunk21

theorem case4Block87Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 87) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 87) 0 88 4 case4Block87CoordinatesPrefix88 case4Block87CoordChunk22

theorem case4Block87CacheLength :
    (case4LookupBlock case4BlockCache 87).length = 92 := by decide

theorem case4BlockChunk87 : case4RangeCheck case4BlockOk 87 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 87 case4Block87CacheLength case4Block87Coordinates)

private theorem case4Block88FastCheck : case4BlockOk 88 = true :=
  case4FastBlock_sound 88 (by decide +kernel)

theorem case4Block88CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 4 = true :=
  case4Coordinates_of_block 88 0 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 88) 4 4 = true :=
  case4Coordinates_of_block 88 4 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 88) 8 4 = true :=
  case4Coordinates_of_block 88 8 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 88) 12 4 = true :=
  case4Coordinates_of_block 88 12 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 88) 16 4 = true :=
  case4Coordinates_of_block 88 16 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 88) 20 4 = true :=
  case4Coordinates_of_block 88 20 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 88) 24 4 = true :=
  case4Coordinates_of_block 88 24 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 88) 28 4 = true :=
  case4Coordinates_of_block 88 28 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 88) 32 4 = true :=
  case4Coordinates_of_block 88 32 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 88) 36 4 = true :=
  case4Coordinates_of_block 88 36 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 88) 40 4 = true :=
  case4Coordinates_of_block 88 40 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 88) 44 4 = true :=
  case4Coordinates_of_block 88 44 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 88) 48 4 = true :=
  case4Coordinates_of_block 88 48 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 88) 52 4 = true :=
  case4Coordinates_of_block 88 52 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 88) 56 4 = true :=
  case4Coordinates_of_block 88 56 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 88) 60 4 = true :=
  case4Coordinates_of_block 88 60 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 88) 64 4 = true :=
  case4Coordinates_of_block 88 64 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 88) 68 4 = true :=
  case4Coordinates_of_block 88 68 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 88) 72 4 = true :=
  case4Coordinates_of_block 88 72 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 88) 76 4 = true :=
  case4Coordinates_of_block 88 76 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 88) 80 4 = true :=
  case4Coordinates_of_block 88 80 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 88) 84 4 = true :=
  case4Coordinates_of_block 88 84 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 88) 88 4 = true :=
  case4Coordinates_of_block 88 88 4 case4Block88FastCheck (by decide)

theorem case4Block88CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 4 4 case4Block88CoordChunk0 case4Block88CoordChunk1

theorem case4Block88CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 8 4 case4Block88CoordinatesPrefix8 case4Block88CoordChunk2

theorem case4Block88CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 12 4 case4Block88CoordinatesPrefix12 case4Block88CoordChunk3

theorem case4Block88CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 16 4 case4Block88CoordinatesPrefix16 case4Block88CoordChunk4

theorem case4Block88CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 20 4 case4Block88CoordinatesPrefix20 case4Block88CoordChunk5

theorem case4Block88CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 24 4 case4Block88CoordinatesPrefix24 case4Block88CoordChunk6

theorem case4Block88CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 28 4 case4Block88CoordinatesPrefix28 case4Block88CoordChunk7

theorem case4Block88CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 32 4 case4Block88CoordinatesPrefix32 case4Block88CoordChunk8

theorem case4Block88CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 36 4 case4Block88CoordinatesPrefix36 case4Block88CoordChunk9

theorem case4Block88CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 40 4 case4Block88CoordinatesPrefix40 case4Block88CoordChunk10

theorem case4Block88CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 44 4 case4Block88CoordinatesPrefix44 case4Block88CoordChunk11

theorem case4Block88CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 48 4 case4Block88CoordinatesPrefix48 case4Block88CoordChunk12

theorem case4Block88CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 52 4 case4Block88CoordinatesPrefix52 case4Block88CoordChunk13

theorem case4Block88CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 56 4 case4Block88CoordinatesPrefix56 case4Block88CoordChunk14

theorem case4Block88CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 60 4 case4Block88CoordinatesPrefix60 case4Block88CoordChunk15

theorem case4Block88CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 64 4 case4Block88CoordinatesPrefix64 case4Block88CoordChunk16

theorem case4Block88CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 68 4 case4Block88CoordinatesPrefix68 case4Block88CoordChunk17

theorem case4Block88CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 72 4 case4Block88CoordinatesPrefix72 case4Block88CoordChunk18

theorem case4Block88CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 76 4 case4Block88CoordinatesPrefix76 case4Block88CoordChunk19

theorem case4Block88CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 80 4 case4Block88CoordinatesPrefix80 case4Block88CoordChunk20

theorem case4Block88CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 84 4 case4Block88CoordinatesPrefix84 case4Block88CoordChunk21

theorem case4Block88Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 88) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 88) 0 88 4 case4Block88CoordinatesPrefix88 case4Block88CoordChunk22

theorem case4Block88CacheLength :
    (case4LookupBlock case4BlockCache 88).length = 92 := by decide

theorem case4BlockChunk88 : case4RangeCheck case4BlockOk 88 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 88 case4Block88CacheLength case4Block88Coordinates)

private theorem case4Block89FastCheck : case4BlockOk 89 = true :=
  case4FastBlock_sound 89 (by decide +kernel)

theorem case4Block89CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 4 = true :=
  case4Coordinates_of_block 89 0 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 89) 4 4 = true :=
  case4Coordinates_of_block 89 4 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 89) 8 4 = true :=
  case4Coordinates_of_block 89 8 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 89) 12 4 = true :=
  case4Coordinates_of_block 89 12 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 89) 16 4 = true :=
  case4Coordinates_of_block 89 16 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 89) 20 4 = true :=
  case4Coordinates_of_block 89 20 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 89) 24 4 = true :=
  case4Coordinates_of_block 89 24 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 89) 28 4 = true :=
  case4Coordinates_of_block 89 28 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 89) 32 4 = true :=
  case4Coordinates_of_block 89 32 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 89) 36 4 = true :=
  case4Coordinates_of_block 89 36 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 89) 40 4 = true :=
  case4Coordinates_of_block 89 40 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 89) 44 4 = true :=
  case4Coordinates_of_block 89 44 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 89) 48 4 = true :=
  case4Coordinates_of_block 89 48 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 89) 52 4 = true :=
  case4Coordinates_of_block 89 52 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 89) 56 4 = true :=
  case4Coordinates_of_block 89 56 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 89) 60 4 = true :=
  case4Coordinates_of_block 89 60 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 89) 64 4 = true :=
  case4Coordinates_of_block 89 64 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 89) 68 4 = true :=
  case4Coordinates_of_block 89 68 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 89) 72 4 = true :=
  case4Coordinates_of_block 89 72 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 89) 76 4 = true :=
  case4Coordinates_of_block 89 76 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 89) 80 4 = true :=
  case4Coordinates_of_block 89 80 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 89) 84 4 = true :=
  case4Coordinates_of_block 89 84 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 89) 88 4 = true :=
  case4Coordinates_of_block 89 88 4 case4Block89FastCheck (by decide)

theorem case4Block89CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 4 4 case4Block89CoordChunk0 case4Block89CoordChunk1

theorem case4Block89CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 8 4 case4Block89CoordinatesPrefix8 case4Block89CoordChunk2

theorem case4Block89CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 12 4 case4Block89CoordinatesPrefix12 case4Block89CoordChunk3

theorem case4Block89CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 16 4 case4Block89CoordinatesPrefix16 case4Block89CoordChunk4

theorem case4Block89CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 20 4 case4Block89CoordinatesPrefix20 case4Block89CoordChunk5

theorem case4Block89CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 24 4 case4Block89CoordinatesPrefix24 case4Block89CoordChunk6

theorem case4Block89CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 28 4 case4Block89CoordinatesPrefix28 case4Block89CoordChunk7

theorem case4Block89CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 32 4 case4Block89CoordinatesPrefix32 case4Block89CoordChunk8

theorem case4Block89CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 36 4 case4Block89CoordinatesPrefix36 case4Block89CoordChunk9

theorem case4Block89CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 40 4 case4Block89CoordinatesPrefix40 case4Block89CoordChunk10

theorem case4Block89CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 44 4 case4Block89CoordinatesPrefix44 case4Block89CoordChunk11

theorem case4Block89CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 48 4 case4Block89CoordinatesPrefix48 case4Block89CoordChunk12

theorem case4Block89CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 52 4 case4Block89CoordinatesPrefix52 case4Block89CoordChunk13

theorem case4Block89CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 56 4 case4Block89CoordinatesPrefix56 case4Block89CoordChunk14

theorem case4Block89CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 60 4 case4Block89CoordinatesPrefix60 case4Block89CoordChunk15

theorem case4Block89CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 64 4 case4Block89CoordinatesPrefix64 case4Block89CoordChunk16

theorem case4Block89CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 68 4 case4Block89CoordinatesPrefix68 case4Block89CoordChunk17

theorem case4Block89CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 72 4 case4Block89CoordinatesPrefix72 case4Block89CoordChunk18

theorem case4Block89CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 76 4 case4Block89CoordinatesPrefix76 case4Block89CoordChunk19

theorem case4Block89CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 80 4 case4Block89CoordinatesPrefix80 case4Block89CoordChunk20

theorem case4Block89CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 84 4 case4Block89CoordinatesPrefix84 case4Block89CoordChunk21

theorem case4Block89Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 89) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 89) 0 88 4 case4Block89CoordinatesPrefix88 case4Block89CoordChunk22

theorem case4Block89CacheLength :
    (case4LookupBlock case4BlockCache 89).length = 92 := by decide

theorem case4BlockChunk89 : case4RangeCheck case4BlockOk 89 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 89 case4Block89CacheLength case4Block89Coordinates)

end Conjectures.Erdos.P931.FourThree
