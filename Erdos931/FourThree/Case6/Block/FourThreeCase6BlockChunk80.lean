module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block80FastCheck : case6BlockOk 80 = true :=
  case6FastBlock_sound 80 (by decide +kernel)

theorem case6Block80CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 4 = true :=
  case6Coordinates_of_block 80 0 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 80) 4 4 = true :=
  case6Coordinates_of_block 80 4 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 80) 8 4 = true :=
  case6Coordinates_of_block 80 8 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 80) 12 4 = true :=
  case6Coordinates_of_block 80 12 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 80) 16 4 = true :=
  case6Coordinates_of_block 80 16 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 80) 20 4 = true :=
  case6Coordinates_of_block 80 20 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 80) 24 4 = true :=
  case6Coordinates_of_block 80 24 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 80) 28 4 = true :=
  case6Coordinates_of_block 80 28 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 80) 32 4 = true :=
  case6Coordinates_of_block 80 32 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 80) 36 4 = true :=
  case6Coordinates_of_block 80 36 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 80) 40 4 = true :=
  case6Coordinates_of_block 80 40 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 80) 44 4 = true :=
  case6Coordinates_of_block 80 44 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 80) 48 4 = true :=
  case6Coordinates_of_block 80 48 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 80) 52 4 = true :=
  case6Coordinates_of_block 80 52 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 80) 56 4 = true :=
  case6Coordinates_of_block 80 56 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 80) 60 4 = true :=
  case6Coordinates_of_block 80 60 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 80) 64 4 = true :=
  case6Coordinates_of_block 80 64 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 80) 68 4 = true :=
  case6Coordinates_of_block 80 68 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 80) 72 4 = true :=
  case6Coordinates_of_block 80 72 4 case6Block80FastCheck (by decide)

theorem case6Block80CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 80) 76 1 = true :=
  case6Coordinates_of_block 80 76 1 case6Block80FastCheck (by decide)

theorem case6Block80CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 4 4 case6Block80CoordChunk0 case6Block80CoordChunk1

theorem case6Block80CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 8 4 case6Block80CoordinatesPrefix8 case6Block80CoordChunk2

theorem case6Block80CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 12 4 case6Block80CoordinatesPrefix12 case6Block80CoordChunk3

theorem case6Block80CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 16 4 case6Block80CoordinatesPrefix16 case6Block80CoordChunk4

theorem case6Block80CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 20 4 case6Block80CoordinatesPrefix20 case6Block80CoordChunk5

theorem case6Block80CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 24 4 case6Block80CoordinatesPrefix24 case6Block80CoordChunk6

theorem case6Block80CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 28 4 case6Block80CoordinatesPrefix28 case6Block80CoordChunk7

theorem case6Block80CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 32 4 case6Block80CoordinatesPrefix32 case6Block80CoordChunk8

theorem case6Block80CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 36 4 case6Block80CoordinatesPrefix36 case6Block80CoordChunk9

theorem case6Block80CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 40 4 case6Block80CoordinatesPrefix40 case6Block80CoordChunk10

theorem case6Block80CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 44 4 case6Block80CoordinatesPrefix44 case6Block80CoordChunk11

theorem case6Block80CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 48 4 case6Block80CoordinatesPrefix48 case6Block80CoordChunk12

theorem case6Block80CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 52 4 case6Block80CoordinatesPrefix52 case6Block80CoordChunk13

theorem case6Block80CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 56 4 case6Block80CoordinatesPrefix56 case6Block80CoordChunk14

theorem case6Block80CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 60 4 case6Block80CoordinatesPrefix60 case6Block80CoordChunk15

theorem case6Block80CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 64 4 case6Block80CoordinatesPrefix64 case6Block80CoordChunk16

theorem case6Block80CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 68 4 case6Block80CoordinatesPrefix68 case6Block80CoordChunk17

theorem case6Block80CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 72 4 case6Block80CoordinatesPrefix72 case6Block80CoordChunk18

theorem case6Block80Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 76 1 case6Block80CoordinatesPrefix76 case6Block80CoordChunk19

theorem case6Block80CacheLength :
    (case6LookupBlock case6BlockCache 80).length = 77 := by decide

theorem case6BlockChunk80 : case6RangeCheck case6BlockOk 80 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 80 case6Block80CacheLength case6Block80Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block81FastCheck : case6BlockOk 81 = true :=
  case6FastBlock_sound 81 (by decide +kernel)

theorem case6Block81CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 4 = true :=
  case6Coordinates_of_block 81 0 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 81) 4 4 = true :=
  case6Coordinates_of_block 81 4 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 81) 8 4 = true :=
  case6Coordinates_of_block 81 8 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 81) 12 4 = true :=
  case6Coordinates_of_block 81 12 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 81) 16 4 = true :=
  case6Coordinates_of_block 81 16 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 81) 20 4 = true :=
  case6Coordinates_of_block 81 20 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 81) 24 4 = true :=
  case6Coordinates_of_block 81 24 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 81) 28 4 = true :=
  case6Coordinates_of_block 81 28 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 81) 32 4 = true :=
  case6Coordinates_of_block 81 32 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 81) 36 4 = true :=
  case6Coordinates_of_block 81 36 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 81) 40 4 = true :=
  case6Coordinates_of_block 81 40 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 81) 44 4 = true :=
  case6Coordinates_of_block 81 44 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 81) 48 4 = true :=
  case6Coordinates_of_block 81 48 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 81) 52 4 = true :=
  case6Coordinates_of_block 81 52 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 81) 56 4 = true :=
  case6Coordinates_of_block 81 56 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 81) 60 4 = true :=
  case6Coordinates_of_block 81 60 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 81) 64 4 = true :=
  case6Coordinates_of_block 81 64 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 81) 68 4 = true :=
  case6Coordinates_of_block 81 68 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 81) 72 4 = true :=
  case6Coordinates_of_block 81 72 4 case6Block81FastCheck (by decide)

theorem case6Block81CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 81) 76 1 = true :=
  case6Coordinates_of_block 81 76 1 case6Block81FastCheck (by decide)

theorem case6Block81CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 4 4 case6Block81CoordChunk0 case6Block81CoordChunk1

theorem case6Block81CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 8 4 case6Block81CoordinatesPrefix8 case6Block81CoordChunk2

theorem case6Block81CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 12 4 case6Block81CoordinatesPrefix12 case6Block81CoordChunk3

theorem case6Block81CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 16 4 case6Block81CoordinatesPrefix16 case6Block81CoordChunk4

theorem case6Block81CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 20 4 case6Block81CoordinatesPrefix20 case6Block81CoordChunk5

theorem case6Block81CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 24 4 case6Block81CoordinatesPrefix24 case6Block81CoordChunk6

theorem case6Block81CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 28 4 case6Block81CoordinatesPrefix28 case6Block81CoordChunk7

theorem case6Block81CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 32 4 case6Block81CoordinatesPrefix32 case6Block81CoordChunk8

theorem case6Block81CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 36 4 case6Block81CoordinatesPrefix36 case6Block81CoordChunk9

theorem case6Block81CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 40 4 case6Block81CoordinatesPrefix40 case6Block81CoordChunk10

theorem case6Block81CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 44 4 case6Block81CoordinatesPrefix44 case6Block81CoordChunk11

theorem case6Block81CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 48 4 case6Block81CoordinatesPrefix48 case6Block81CoordChunk12

theorem case6Block81CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 52 4 case6Block81CoordinatesPrefix52 case6Block81CoordChunk13

theorem case6Block81CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 56 4 case6Block81CoordinatesPrefix56 case6Block81CoordChunk14

theorem case6Block81CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 60 4 case6Block81CoordinatesPrefix60 case6Block81CoordChunk15

theorem case6Block81CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 64 4 case6Block81CoordinatesPrefix64 case6Block81CoordChunk16

theorem case6Block81CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 68 4 case6Block81CoordinatesPrefix68 case6Block81CoordChunk17

theorem case6Block81CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 72 4 case6Block81CoordinatesPrefix72 case6Block81CoordChunk18

theorem case6Block81Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 81) 0 76 1 case6Block81CoordinatesPrefix76 case6Block81CoordChunk19

theorem case6Block81CacheLength :
    (case6LookupBlock case6BlockCache 81).length = 77 := by decide

theorem case6BlockChunk81 : case6RangeCheck case6BlockOk 81 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 81 case6Block81CacheLength case6Block81Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block82FastCheck : case6BlockOk 82 = true :=
  case6FastBlock_sound 82 (by decide +kernel)

theorem case6Block82CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 4 = true :=
  case6Coordinates_of_block 82 0 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 82) 4 4 = true :=
  case6Coordinates_of_block 82 4 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 82) 8 4 = true :=
  case6Coordinates_of_block 82 8 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 82) 12 4 = true :=
  case6Coordinates_of_block 82 12 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 82) 16 4 = true :=
  case6Coordinates_of_block 82 16 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 82) 20 4 = true :=
  case6Coordinates_of_block 82 20 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 82) 24 4 = true :=
  case6Coordinates_of_block 82 24 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 82) 28 4 = true :=
  case6Coordinates_of_block 82 28 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 82) 32 4 = true :=
  case6Coordinates_of_block 82 32 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 82) 36 4 = true :=
  case6Coordinates_of_block 82 36 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 82) 40 4 = true :=
  case6Coordinates_of_block 82 40 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 82) 44 4 = true :=
  case6Coordinates_of_block 82 44 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 82) 48 4 = true :=
  case6Coordinates_of_block 82 48 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 82) 52 4 = true :=
  case6Coordinates_of_block 82 52 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 82) 56 4 = true :=
  case6Coordinates_of_block 82 56 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 82) 60 4 = true :=
  case6Coordinates_of_block 82 60 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 82) 64 4 = true :=
  case6Coordinates_of_block 82 64 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 82) 68 4 = true :=
  case6Coordinates_of_block 82 68 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 82) 72 4 = true :=
  case6Coordinates_of_block 82 72 4 case6Block82FastCheck (by decide)

theorem case6Block82CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 82) 76 1 = true :=
  case6Coordinates_of_block 82 76 1 case6Block82FastCheck (by decide)

theorem case6Block82CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 4 4 case6Block82CoordChunk0 case6Block82CoordChunk1

theorem case6Block82CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 8 4 case6Block82CoordinatesPrefix8 case6Block82CoordChunk2

theorem case6Block82CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 12 4 case6Block82CoordinatesPrefix12 case6Block82CoordChunk3

theorem case6Block82CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 16 4 case6Block82CoordinatesPrefix16 case6Block82CoordChunk4

theorem case6Block82CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 20 4 case6Block82CoordinatesPrefix20 case6Block82CoordChunk5

theorem case6Block82CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 24 4 case6Block82CoordinatesPrefix24 case6Block82CoordChunk6

theorem case6Block82CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 28 4 case6Block82CoordinatesPrefix28 case6Block82CoordChunk7

theorem case6Block82CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 32 4 case6Block82CoordinatesPrefix32 case6Block82CoordChunk8

theorem case6Block82CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 36 4 case6Block82CoordinatesPrefix36 case6Block82CoordChunk9

theorem case6Block82CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 40 4 case6Block82CoordinatesPrefix40 case6Block82CoordChunk10

theorem case6Block82CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 44 4 case6Block82CoordinatesPrefix44 case6Block82CoordChunk11

theorem case6Block82CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 48 4 case6Block82CoordinatesPrefix48 case6Block82CoordChunk12

theorem case6Block82CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 52 4 case6Block82CoordinatesPrefix52 case6Block82CoordChunk13

theorem case6Block82CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 56 4 case6Block82CoordinatesPrefix56 case6Block82CoordChunk14

theorem case6Block82CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 60 4 case6Block82CoordinatesPrefix60 case6Block82CoordChunk15

theorem case6Block82CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 64 4 case6Block82CoordinatesPrefix64 case6Block82CoordChunk16

theorem case6Block82CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 68 4 case6Block82CoordinatesPrefix68 case6Block82CoordChunk17

theorem case6Block82CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 72 4 case6Block82CoordinatesPrefix72 case6Block82CoordChunk18

theorem case6Block82Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 82) 0 76 1 case6Block82CoordinatesPrefix76 case6Block82CoordChunk19

theorem case6Block82CacheLength :
    (case6LookupBlock case6BlockCache 82).length = 77 := by decide

theorem case6BlockChunk82 : case6RangeCheck case6BlockOk 82 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 82 case6Block82CacheLength case6Block82Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block83FastCheck : case6BlockOk 83 = true :=
  case6FastBlock_sound 83 (by decide +kernel)

theorem case6Block83CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 4 = true :=
  case6Coordinates_of_block 83 0 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 83) 4 4 = true :=
  case6Coordinates_of_block 83 4 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 83) 8 4 = true :=
  case6Coordinates_of_block 83 8 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 83) 12 4 = true :=
  case6Coordinates_of_block 83 12 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 83) 16 4 = true :=
  case6Coordinates_of_block 83 16 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 83) 20 4 = true :=
  case6Coordinates_of_block 83 20 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 83) 24 4 = true :=
  case6Coordinates_of_block 83 24 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 83) 28 4 = true :=
  case6Coordinates_of_block 83 28 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 83) 32 4 = true :=
  case6Coordinates_of_block 83 32 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 83) 36 4 = true :=
  case6Coordinates_of_block 83 36 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 83) 40 4 = true :=
  case6Coordinates_of_block 83 40 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 83) 44 4 = true :=
  case6Coordinates_of_block 83 44 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 83) 48 4 = true :=
  case6Coordinates_of_block 83 48 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 83) 52 4 = true :=
  case6Coordinates_of_block 83 52 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 83) 56 4 = true :=
  case6Coordinates_of_block 83 56 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 83) 60 4 = true :=
  case6Coordinates_of_block 83 60 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 83) 64 4 = true :=
  case6Coordinates_of_block 83 64 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 83) 68 4 = true :=
  case6Coordinates_of_block 83 68 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 83) 72 4 = true :=
  case6Coordinates_of_block 83 72 4 case6Block83FastCheck (by decide)

theorem case6Block83CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 83) 76 1 = true :=
  case6Coordinates_of_block 83 76 1 case6Block83FastCheck (by decide)

theorem case6Block83CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 4 4 case6Block83CoordChunk0 case6Block83CoordChunk1

theorem case6Block83CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 8 4 case6Block83CoordinatesPrefix8 case6Block83CoordChunk2

theorem case6Block83CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 12 4 case6Block83CoordinatesPrefix12 case6Block83CoordChunk3

theorem case6Block83CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 16 4 case6Block83CoordinatesPrefix16 case6Block83CoordChunk4

theorem case6Block83CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 20 4 case6Block83CoordinatesPrefix20 case6Block83CoordChunk5

theorem case6Block83CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 24 4 case6Block83CoordinatesPrefix24 case6Block83CoordChunk6

theorem case6Block83CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 28 4 case6Block83CoordinatesPrefix28 case6Block83CoordChunk7

theorem case6Block83CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 32 4 case6Block83CoordinatesPrefix32 case6Block83CoordChunk8

theorem case6Block83CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 36 4 case6Block83CoordinatesPrefix36 case6Block83CoordChunk9

theorem case6Block83CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 40 4 case6Block83CoordinatesPrefix40 case6Block83CoordChunk10

theorem case6Block83CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 44 4 case6Block83CoordinatesPrefix44 case6Block83CoordChunk11

theorem case6Block83CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 48 4 case6Block83CoordinatesPrefix48 case6Block83CoordChunk12

theorem case6Block83CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 52 4 case6Block83CoordinatesPrefix52 case6Block83CoordChunk13

theorem case6Block83CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 56 4 case6Block83CoordinatesPrefix56 case6Block83CoordChunk14

theorem case6Block83CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 60 4 case6Block83CoordinatesPrefix60 case6Block83CoordChunk15

theorem case6Block83CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 64 4 case6Block83CoordinatesPrefix64 case6Block83CoordChunk16

theorem case6Block83CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 68 4 case6Block83CoordinatesPrefix68 case6Block83CoordChunk17

theorem case6Block83CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 72 4 case6Block83CoordinatesPrefix72 case6Block83CoordChunk18

theorem case6Block83Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 76 1 case6Block83CoordinatesPrefix76 case6Block83CoordChunk19

theorem case6Block83CacheLength :
    (case6LookupBlock case6BlockCache 83).length = 77 := by decide

theorem case6BlockChunk83 : case6RangeCheck case6BlockOk 83 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 83 case6Block83CacheLength case6Block83Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block84FastCheck : case6BlockOk 84 = true :=
  case6FastBlock_sound 84 (by decide +kernel)

theorem case6Block84CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 4 = true :=
  case6Coordinates_of_block 84 0 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 84) 4 4 = true :=
  case6Coordinates_of_block 84 4 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 84) 8 4 = true :=
  case6Coordinates_of_block 84 8 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 84) 12 4 = true :=
  case6Coordinates_of_block 84 12 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 84) 16 4 = true :=
  case6Coordinates_of_block 84 16 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 84) 20 4 = true :=
  case6Coordinates_of_block 84 20 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 84) 24 4 = true :=
  case6Coordinates_of_block 84 24 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 84) 28 4 = true :=
  case6Coordinates_of_block 84 28 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 84) 32 4 = true :=
  case6Coordinates_of_block 84 32 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 84) 36 4 = true :=
  case6Coordinates_of_block 84 36 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 84) 40 4 = true :=
  case6Coordinates_of_block 84 40 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 84) 44 4 = true :=
  case6Coordinates_of_block 84 44 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 84) 48 4 = true :=
  case6Coordinates_of_block 84 48 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 84) 52 4 = true :=
  case6Coordinates_of_block 84 52 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 84) 56 4 = true :=
  case6Coordinates_of_block 84 56 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 84) 60 4 = true :=
  case6Coordinates_of_block 84 60 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 84) 64 4 = true :=
  case6Coordinates_of_block 84 64 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 84) 68 4 = true :=
  case6Coordinates_of_block 84 68 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 84) 72 4 = true :=
  case6Coordinates_of_block 84 72 4 case6Block84FastCheck (by decide)

theorem case6Block84CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 84) 76 1 = true :=
  case6Coordinates_of_block 84 76 1 case6Block84FastCheck (by decide)

theorem case6Block84CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 4 4 case6Block84CoordChunk0 case6Block84CoordChunk1

theorem case6Block84CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 8 4 case6Block84CoordinatesPrefix8 case6Block84CoordChunk2

theorem case6Block84CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 12 4 case6Block84CoordinatesPrefix12 case6Block84CoordChunk3

theorem case6Block84CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 16 4 case6Block84CoordinatesPrefix16 case6Block84CoordChunk4

theorem case6Block84CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 20 4 case6Block84CoordinatesPrefix20 case6Block84CoordChunk5

theorem case6Block84CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 24 4 case6Block84CoordinatesPrefix24 case6Block84CoordChunk6

theorem case6Block84CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 28 4 case6Block84CoordinatesPrefix28 case6Block84CoordChunk7

theorem case6Block84CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 32 4 case6Block84CoordinatesPrefix32 case6Block84CoordChunk8

theorem case6Block84CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 36 4 case6Block84CoordinatesPrefix36 case6Block84CoordChunk9

theorem case6Block84CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 40 4 case6Block84CoordinatesPrefix40 case6Block84CoordChunk10

theorem case6Block84CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 44 4 case6Block84CoordinatesPrefix44 case6Block84CoordChunk11

theorem case6Block84CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 48 4 case6Block84CoordinatesPrefix48 case6Block84CoordChunk12

theorem case6Block84CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 52 4 case6Block84CoordinatesPrefix52 case6Block84CoordChunk13

theorem case6Block84CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 56 4 case6Block84CoordinatesPrefix56 case6Block84CoordChunk14

theorem case6Block84CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 60 4 case6Block84CoordinatesPrefix60 case6Block84CoordChunk15

theorem case6Block84CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 64 4 case6Block84CoordinatesPrefix64 case6Block84CoordChunk16

theorem case6Block84CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 68 4 case6Block84CoordinatesPrefix68 case6Block84CoordChunk17

theorem case6Block84CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 72 4 case6Block84CoordinatesPrefix72 case6Block84CoordChunk18

theorem case6Block84Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 76 1 case6Block84CoordinatesPrefix76 case6Block84CoordChunk19

theorem case6Block84CacheLength :
    (case6LookupBlock case6BlockCache 84).length = 77 := by decide

theorem case6BlockChunk84 : case6RangeCheck case6BlockOk 84 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 84 case6Block84CacheLength case6Block84Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block85FastCheck : case6BlockOk 85 = true :=
  case6FastBlock_sound 85 (by decide +kernel)

theorem case6Block85CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 4 = true :=
  case6Coordinates_of_block 85 0 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 85) 4 4 = true :=
  case6Coordinates_of_block 85 4 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 85) 8 4 = true :=
  case6Coordinates_of_block 85 8 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 85) 12 4 = true :=
  case6Coordinates_of_block 85 12 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 85) 16 4 = true :=
  case6Coordinates_of_block 85 16 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 85) 20 4 = true :=
  case6Coordinates_of_block 85 20 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 85) 24 4 = true :=
  case6Coordinates_of_block 85 24 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 85) 28 4 = true :=
  case6Coordinates_of_block 85 28 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 85) 32 4 = true :=
  case6Coordinates_of_block 85 32 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 85) 36 4 = true :=
  case6Coordinates_of_block 85 36 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 85) 40 4 = true :=
  case6Coordinates_of_block 85 40 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 85) 44 4 = true :=
  case6Coordinates_of_block 85 44 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 85) 48 4 = true :=
  case6Coordinates_of_block 85 48 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 85) 52 4 = true :=
  case6Coordinates_of_block 85 52 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 85) 56 4 = true :=
  case6Coordinates_of_block 85 56 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 85) 60 4 = true :=
  case6Coordinates_of_block 85 60 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 85) 64 4 = true :=
  case6Coordinates_of_block 85 64 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 85) 68 4 = true :=
  case6Coordinates_of_block 85 68 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 85) 72 4 = true :=
  case6Coordinates_of_block 85 72 4 case6Block85FastCheck (by decide)

theorem case6Block85CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 85) 76 1 = true :=
  case6Coordinates_of_block 85 76 1 case6Block85FastCheck (by decide)

theorem case6Block85CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 4 4 case6Block85CoordChunk0 case6Block85CoordChunk1

theorem case6Block85CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 8 4 case6Block85CoordinatesPrefix8 case6Block85CoordChunk2

theorem case6Block85CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 12 4 case6Block85CoordinatesPrefix12 case6Block85CoordChunk3

theorem case6Block85CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 16 4 case6Block85CoordinatesPrefix16 case6Block85CoordChunk4

theorem case6Block85CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 20 4 case6Block85CoordinatesPrefix20 case6Block85CoordChunk5

theorem case6Block85CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 24 4 case6Block85CoordinatesPrefix24 case6Block85CoordChunk6

theorem case6Block85CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 28 4 case6Block85CoordinatesPrefix28 case6Block85CoordChunk7

theorem case6Block85CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 32 4 case6Block85CoordinatesPrefix32 case6Block85CoordChunk8

theorem case6Block85CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 36 4 case6Block85CoordinatesPrefix36 case6Block85CoordChunk9

theorem case6Block85CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 40 4 case6Block85CoordinatesPrefix40 case6Block85CoordChunk10

theorem case6Block85CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 44 4 case6Block85CoordinatesPrefix44 case6Block85CoordChunk11

theorem case6Block85CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 48 4 case6Block85CoordinatesPrefix48 case6Block85CoordChunk12

theorem case6Block85CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 52 4 case6Block85CoordinatesPrefix52 case6Block85CoordChunk13

theorem case6Block85CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 56 4 case6Block85CoordinatesPrefix56 case6Block85CoordChunk14

theorem case6Block85CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 60 4 case6Block85CoordinatesPrefix60 case6Block85CoordChunk15

theorem case6Block85CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 64 4 case6Block85CoordinatesPrefix64 case6Block85CoordChunk16

theorem case6Block85CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 68 4 case6Block85CoordinatesPrefix68 case6Block85CoordChunk17

theorem case6Block85CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 72 4 case6Block85CoordinatesPrefix72 case6Block85CoordChunk18

theorem case6Block85Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 76 1 case6Block85CoordinatesPrefix76 case6Block85CoordChunk19

theorem case6Block85CacheLength :
    (case6LookupBlock case6BlockCache 85).length = 77 := by decide

theorem case6BlockChunk85 : case6RangeCheck case6BlockOk 85 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 85 case6Block85CacheLength case6Block85Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block86FastCheck : case6BlockOk 86 = true :=
  case6FastBlock_sound 86 (by decide +kernel)

theorem case6Block86CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 4 = true :=
  case6Coordinates_of_block 86 0 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 86) 4 4 = true :=
  case6Coordinates_of_block 86 4 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 86) 8 4 = true :=
  case6Coordinates_of_block 86 8 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 86) 12 4 = true :=
  case6Coordinates_of_block 86 12 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 86) 16 4 = true :=
  case6Coordinates_of_block 86 16 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 86) 20 4 = true :=
  case6Coordinates_of_block 86 20 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 86) 24 4 = true :=
  case6Coordinates_of_block 86 24 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 86) 28 4 = true :=
  case6Coordinates_of_block 86 28 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 86) 32 4 = true :=
  case6Coordinates_of_block 86 32 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 86) 36 4 = true :=
  case6Coordinates_of_block 86 36 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 86) 40 4 = true :=
  case6Coordinates_of_block 86 40 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 86) 44 4 = true :=
  case6Coordinates_of_block 86 44 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 86) 48 4 = true :=
  case6Coordinates_of_block 86 48 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 86) 52 4 = true :=
  case6Coordinates_of_block 86 52 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 86) 56 4 = true :=
  case6Coordinates_of_block 86 56 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 86) 60 4 = true :=
  case6Coordinates_of_block 86 60 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 86) 64 4 = true :=
  case6Coordinates_of_block 86 64 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 86) 68 4 = true :=
  case6Coordinates_of_block 86 68 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 86) 72 4 = true :=
  case6Coordinates_of_block 86 72 4 case6Block86FastCheck (by decide)

theorem case6Block86CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 86) 76 1 = true :=
  case6Coordinates_of_block 86 76 1 case6Block86FastCheck (by decide)

theorem case6Block86CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 4 4 case6Block86CoordChunk0 case6Block86CoordChunk1

theorem case6Block86CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 8 4 case6Block86CoordinatesPrefix8 case6Block86CoordChunk2

theorem case6Block86CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 12 4 case6Block86CoordinatesPrefix12 case6Block86CoordChunk3

theorem case6Block86CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 16 4 case6Block86CoordinatesPrefix16 case6Block86CoordChunk4

theorem case6Block86CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 20 4 case6Block86CoordinatesPrefix20 case6Block86CoordChunk5

theorem case6Block86CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 24 4 case6Block86CoordinatesPrefix24 case6Block86CoordChunk6

theorem case6Block86CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 28 4 case6Block86CoordinatesPrefix28 case6Block86CoordChunk7

theorem case6Block86CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 32 4 case6Block86CoordinatesPrefix32 case6Block86CoordChunk8

theorem case6Block86CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 36 4 case6Block86CoordinatesPrefix36 case6Block86CoordChunk9

theorem case6Block86CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 40 4 case6Block86CoordinatesPrefix40 case6Block86CoordChunk10

theorem case6Block86CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 44 4 case6Block86CoordinatesPrefix44 case6Block86CoordChunk11

theorem case6Block86CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 48 4 case6Block86CoordinatesPrefix48 case6Block86CoordChunk12

theorem case6Block86CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 52 4 case6Block86CoordinatesPrefix52 case6Block86CoordChunk13

theorem case6Block86CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 56 4 case6Block86CoordinatesPrefix56 case6Block86CoordChunk14

theorem case6Block86CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 60 4 case6Block86CoordinatesPrefix60 case6Block86CoordChunk15

theorem case6Block86CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 64 4 case6Block86CoordinatesPrefix64 case6Block86CoordChunk16

theorem case6Block86CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 68 4 case6Block86CoordinatesPrefix68 case6Block86CoordChunk17

theorem case6Block86CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 72 4 case6Block86CoordinatesPrefix72 case6Block86CoordChunk18

theorem case6Block86Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 76 1 case6Block86CoordinatesPrefix76 case6Block86CoordChunk19

theorem case6Block86CacheLength :
    (case6LookupBlock case6BlockCache 86).length = 77 := by decide

theorem case6BlockChunk86 : case6RangeCheck case6BlockOk 86 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 86 case6Block86CacheLength case6Block86Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block87FastCheck : case6BlockOk 87 = true :=
  case6FastBlock_sound 87 (by decide +kernel)

theorem case6Block87CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 4 = true :=
  case6Coordinates_of_block 87 0 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 87) 4 4 = true :=
  case6Coordinates_of_block 87 4 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 87) 8 4 = true :=
  case6Coordinates_of_block 87 8 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 87) 12 4 = true :=
  case6Coordinates_of_block 87 12 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 87) 16 4 = true :=
  case6Coordinates_of_block 87 16 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 87) 20 4 = true :=
  case6Coordinates_of_block 87 20 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 87) 24 4 = true :=
  case6Coordinates_of_block 87 24 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 87) 28 4 = true :=
  case6Coordinates_of_block 87 28 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 87) 32 4 = true :=
  case6Coordinates_of_block 87 32 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 87) 36 4 = true :=
  case6Coordinates_of_block 87 36 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 87) 40 4 = true :=
  case6Coordinates_of_block 87 40 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 87) 44 4 = true :=
  case6Coordinates_of_block 87 44 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 87) 48 4 = true :=
  case6Coordinates_of_block 87 48 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 87) 52 4 = true :=
  case6Coordinates_of_block 87 52 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 87) 56 4 = true :=
  case6Coordinates_of_block 87 56 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 87) 60 4 = true :=
  case6Coordinates_of_block 87 60 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 87) 64 4 = true :=
  case6Coordinates_of_block 87 64 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 87) 68 4 = true :=
  case6Coordinates_of_block 87 68 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 87) 72 4 = true :=
  case6Coordinates_of_block 87 72 4 case6Block87FastCheck (by decide)

theorem case6Block87CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 87) 76 1 = true :=
  case6Coordinates_of_block 87 76 1 case6Block87FastCheck (by decide)

theorem case6Block87CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 4 4 case6Block87CoordChunk0 case6Block87CoordChunk1

theorem case6Block87CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 8 4 case6Block87CoordinatesPrefix8 case6Block87CoordChunk2

theorem case6Block87CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 12 4 case6Block87CoordinatesPrefix12 case6Block87CoordChunk3

theorem case6Block87CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 16 4 case6Block87CoordinatesPrefix16 case6Block87CoordChunk4

theorem case6Block87CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 20 4 case6Block87CoordinatesPrefix20 case6Block87CoordChunk5

theorem case6Block87CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 24 4 case6Block87CoordinatesPrefix24 case6Block87CoordChunk6

theorem case6Block87CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 28 4 case6Block87CoordinatesPrefix28 case6Block87CoordChunk7

theorem case6Block87CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 32 4 case6Block87CoordinatesPrefix32 case6Block87CoordChunk8

theorem case6Block87CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 36 4 case6Block87CoordinatesPrefix36 case6Block87CoordChunk9

theorem case6Block87CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 40 4 case6Block87CoordinatesPrefix40 case6Block87CoordChunk10

theorem case6Block87CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 44 4 case6Block87CoordinatesPrefix44 case6Block87CoordChunk11

theorem case6Block87CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 48 4 case6Block87CoordinatesPrefix48 case6Block87CoordChunk12

theorem case6Block87CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 52 4 case6Block87CoordinatesPrefix52 case6Block87CoordChunk13

theorem case6Block87CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 56 4 case6Block87CoordinatesPrefix56 case6Block87CoordChunk14

theorem case6Block87CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 60 4 case6Block87CoordinatesPrefix60 case6Block87CoordChunk15

theorem case6Block87CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 64 4 case6Block87CoordinatesPrefix64 case6Block87CoordChunk16

theorem case6Block87CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 68 4 case6Block87CoordinatesPrefix68 case6Block87CoordChunk17

theorem case6Block87CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 72 4 case6Block87CoordinatesPrefix72 case6Block87CoordChunk18

theorem case6Block87Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 76 1 case6Block87CoordinatesPrefix76 case6Block87CoordChunk19

theorem case6Block87CacheLength :
    (case6LookupBlock case6BlockCache 87).length = 77 := by decide

theorem case6BlockChunk87 : case6RangeCheck case6BlockOk 87 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 87 case6Block87CacheLength case6Block87Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block88FastCheck : case6BlockOk 88 = true :=
  case6FastBlock_sound 88 (by decide +kernel)

theorem case6Block88CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 4 = true :=
  case6Coordinates_of_block 88 0 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 88) 4 4 = true :=
  case6Coordinates_of_block 88 4 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 88) 8 4 = true :=
  case6Coordinates_of_block 88 8 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 88) 12 4 = true :=
  case6Coordinates_of_block 88 12 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 88) 16 4 = true :=
  case6Coordinates_of_block 88 16 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 88) 20 4 = true :=
  case6Coordinates_of_block 88 20 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 88) 24 4 = true :=
  case6Coordinates_of_block 88 24 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 88) 28 4 = true :=
  case6Coordinates_of_block 88 28 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 88) 32 4 = true :=
  case6Coordinates_of_block 88 32 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 88) 36 4 = true :=
  case6Coordinates_of_block 88 36 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 88) 40 4 = true :=
  case6Coordinates_of_block 88 40 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 88) 44 4 = true :=
  case6Coordinates_of_block 88 44 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 88) 48 4 = true :=
  case6Coordinates_of_block 88 48 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 88) 52 4 = true :=
  case6Coordinates_of_block 88 52 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 88) 56 4 = true :=
  case6Coordinates_of_block 88 56 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 88) 60 4 = true :=
  case6Coordinates_of_block 88 60 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 88) 64 4 = true :=
  case6Coordinates_of_block 88 64 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 88) 68 4 = true :=
  case6Coordinates_of_block 88 68 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 88) 72 4 = true :=
  case6Coordinates_of_block 88 72 4 case6Block88FastCheck (by decide)

theorem case6Block88CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 88) 76 1 = true :=
  case6Coordinates_of_block 88 76 1 case6Block88FastCheck (by decide)

theorem case6Block88CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 4 4 case6Block88CoordChunk0 case6Block88CoordChunk1

theorem case6Block88CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 8 4 case6Block88CoordinatesPrefix8 case6Block88CoordChunk2

theorem case6Block88CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 12 4 case6Block88CoordinatesPrefix12 case6Block88CoordChunk3

theorem case6Block88CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 16 4 case6Block88CoordinatesPrefix16 case6Block88CoordChunk4

theorem case6Block88CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 20 4 case6Block88CoordinatesPrefix20 case6Block88CoordChunk5

theorem case6Block88CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 24 4 case6Block88CoordinatesPrefix24 case6Block88CoordChunk6

theorem case6Block88CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 28 4 case6Block88CoordinatesPrefix28 case6Block88CoordChunk7

theorem case6Block88CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 32 4 case6Block88CoordinatesPrefix32 case6Block88CoordChunk8

theorem case6Block88CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 36 4 case6Block88CoordinatesPrefix36 case6Block88CoordChunk9

theorem case6Block88CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 40 4 case6Block88CoordinatesPrefix40 case6Block88CoordChunk10

theorem case6Block88CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 44 4 case6Block88CoordinatesPrefix44 case6Block88CoordChunk11

theorem case6Block88CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 48 4 case6Block88CoordinatesPrefix48 case6Block88CoordChunk12

theorem case6Block88CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 52 4 case6Block88CoordinatesPrefix52 case6Block88CoordChunk13

theorem case6Block88CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 56 4 case6Block88CoordinatesPrefix56 case6Block88CoordChunk14

theorem case6Block88CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 60 4 case6Block88CoordinatesPrefix60 case6Block88CoordChunk15

theorem case6Block88CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 64 4 case6Block88CoordinatesPrefix64 case6Block88CoordChunk16

theorem case6Block88CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 68 4 case6Block88CoordinatesPrefix68 case6Block88CoordChunk17

theorem case6Block88CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 72 4 case6Block88CoordinatesPrefix72 case6Block88CoordChunk18

theorem case6Block88Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 88) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 88) 0 76 1 case6Block88CoordinatesPrefix76 case6Block88CoordChunk19

theorem case6Block88CacheLength :
    (case6LookupBlock case6BlockCache 88).length = 77 := by decide

theorem case6BlockChunk88 : case6RangeCheck case6BlockOk 88 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 88 case6Block88CacheLength case6Block88Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block89FastCheck : case6BlockOk 89 = true :=
  case6FastBlock_sound 89 (by decide +kernel)

theorem case6Block89CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 4 = true :=
  case6Coordinates_of_block 89 0 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 89) 4 4 = true :=
  case6Coordinates_of_block 89 4 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 89) 8 4 = true :=
  case6Coordinates_of_block 89 8 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 89) 12 4 = true :=
  case6Coordinates_of_block 89 12 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 89) 16 4 = true :=
  case6Coordinates_of_block 89 16 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 89) 20 4 = true :=
  case6Coordinates_of_block 89 20 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 89) 24 4 = true :=
  case6Coordinates_of_block 89 24 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 89) 28 4 = true :=
  case6Coordinates_of_block 89 28 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 89) 32 4 = true :=
  case6Coordinates_of_block 89 32 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 89) 36 4 = true :=
  case6Coordinates_of_block 89 36 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 89) 40 4 = true :=
  case6Coordinates_of_block 89 40 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 89) 44 4 = true :=
  case6Coordinates_of_block 89 44 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 89) 48 4 = true :=
  case6Coordinates_of_block 89 48 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 89) 52 4 = true :=
  case6Coordinates_of_block 89 52 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 89) 56 4 = true :=
  case6Coordinates_of_block 89 56 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 89) 60 4 = true :=
  case6Coordinates_of_block 89 60 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 89) 64 4 = true :=
  case6Coordinates_of_block 89 64 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 89) 68 4 = true :=
  case6Coordinates_of_block 89 68 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 89) 72 4 = true :=
  case6Coordinates_of_block 89 72 4 case6Block89FastCheck (by decide)

theorem case6Block89CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 89) 76 1 = true :=
  case6Coordinates_of_block 89 76 1 case6Block89FastCheck (by decide)

theorem case6Block89CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 4 4 case6Block89CoordChunk0 case6Block89CoordChunk1

theorem case6Block89CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 8 4 case6Block89CoordinatesPrefix8 case6Block89CoordChunk2

theorem case6Block89CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 12 4 case6Block89CoordinatesPrefix12 case6Block89CoordChunk3

theorem case6Block89CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 16 4 case6Block89CoordinatesPrefix16 case6Block89CoordChunk4

theorem case6Block89CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 20 4 case6Block89CoordinatesPrefix20 case6Block89CoordChunk5

theorem case6Block89CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 24 4 case6Block89CoordinatesPrefix24 case6Block89CoordChunk6

theorem case6Block89CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 28 4 case6Block89CoordinatesPrefix28 case6Block89CoordChunk7

theorem case6Block89CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 32 4 case6Block89CoordinatesPrefix32 case6Block89CoordChunk8

theorem case6Block89CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 36 4 case6Block89CoordinatesPrefix36 case6Block89CoordChunk9

theorem case6Block89CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 40 4 case6Block89CoordinatesPrefix40 case6Block89CoordChunk10

theorem case6Block89CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 44 4 case6Block89CoordinatesPrefix44 case6Block89CoordChunk11

theorem case6Block89CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 48 4 case6Block89CoordinatesPrefix48 case6Block89CoordChunk12

theorem case6Block89CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 52 4 case6Block89CoordinatesPrefix52 case6Block89CoordChunk13

theorem case6Block89CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 56 4 case6Block89CoordinatesPrefix56 case6Block89CoordChunk14

theorem case6Block89CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 60 4 case6Block89CoordinatesPrefix60 case6Block89CoordChunk15

theorem case6Block89CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 64 4 case6Block89CoordinatesPrefix64 case6Block89CoordChunk16

theorem case6Block89CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 68 4 case6Block89CoordinatesPrefix68 case6Block89CoordChunk17

theorem case6Block89CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 72 4 case6Block89CoordinatesPrefix72 case6Block89CoordChunk18

theorem case6Block89Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 76 1 case6Block89CoordinatesPrefix76 case6Block89CoordChunk19

theorem case6Block89CacheLength :
    (case6LookupBlock case6BlockCache 89).length = 77 := by decide

theorem case6BlockChunk89 : case6RangeCheck case6BlockOk 89 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 89 case6Block89CacheLength case6Block89Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block90FastCheck : case6BlockOk 90 = true :=
  case6FastBlock_sound 90 (by decide +kernel)

theorem case6Block90CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 4 = true :=
  case6Coordinates_of_block 90 0 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 90) 4 4 = true :=
  case6Coordinates_of_block 90 4 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 90) 8 4 = true :=
  case6Coordinates_of_block 90 8 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 90) 12 4 = true :=
  case6Coordinates_of_block 90 12 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 90) 16 4 = true :=
  case6Coordinates_of_block 90 16 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 90) 20 4 = true :=
  case6Coordinates_of_block 90 20 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 90) 24 4 = true :=
  case6Coordinates_of_block 90 24 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 90) 28 4 = true :=
  case6Coordinates_of_block 90 28 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 90) 32 4 = true :=
  case6Coordinates_of_block 90 32 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 90) 36 4 = true :=
  case6Coordinates_of_block 90 36 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 90) 40 4 = true :=
  case6Coordinates_of_block 90 40 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 90) 44 4 = true :=
  case6Coordinates_of_block 90 44 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 90) 48 4 = true :=
  case6Coordinates_of_block 90 48 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 90) 52 4 = true :=
  case6Coordinates_of_block 90 52 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 90) 56 4 = true :=
  case6Coordinates_of_block 90 56 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 90) 60 4 = true :=
  case6Coordinates_of_block 90 60 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 90) 64 4 = true :=
  case6Coordinates_of_block 90 64 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 90) 68 4 = true :=
  case6Coordinates_of_block 90 68 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 90) 72 4 = true :=
  case6Coordinates_of_block 90 72 4 case6Block90FastCheck (by decide)

theorem case6Block90CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 90) 76 1 = true :=
  case6Coordinates_of_block 90 76 1 case6Block90FastCheck (by decide)

theorem case6Block90CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 4 4 case6Block90CoordChunk0 case6Block90CoordChunk1

theorem case6Block90CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 8 4 case6Block90CoordinatesPrefix8 case6Block90CoordChunk2

theorem case6Block90CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 12 4 case6Block90CoordinatesPrefix12 case6Block90CoordChunk3

theorem case6Block90CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 16 4 case6Block90CoordinatesPrefix16 case6Block90CoordChunk4

theorem case6Block90CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 20 4 case6Block90CoordinatesPrefix20 case6Block90CoordChunk5

theorem case6Block90CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 24 4 case6Block90CoordinatesPrefix24 case6Block90CoordChunk6

theorem case6Block90CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 28 4 case6Block90CoordinatesPrefix28 case6Block90CoordChunk7

theorem case6Block90CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 32 4 case6Block90CoordinatesPrefix32 case6Block90CoordChunk8

theorem case6Block90CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 36 4 case6Block90CoordinatesPrefix36 case6Block90CoordChunk9

theorem case6Block90CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 40 4 case6Block90CoordinatesPrefix40 case6Block90CoordChunk10

theorem case6Block90CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 44 4 case6Block90CoordinatesPrefix44 case6Block90CoordChunk11

theorem case6Block90CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 48 4 case6Block90CoordinatesPrefix48 case6Block90CoordChunk12

theorem case6Block90CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 52 4 case6Block90CoordinatesPrefix52 case6Block90CoordChunk13

theorem case6Block90CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 56 4 case6Block90CoordinatesPrefix56 case6Block90CoordChunk14

theorem case6Block90CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 60 4 case6Block90CoordinatesPrefix60 case6Block90CoordChunk15

theorem case6Block90CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 64 4 case6Block90CoordinatesPrefix64 case6Block90CoordChunk16

theorem case6Block90CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 68 4 case6Block90CoordinatesPrefix68 case6Block90CoordChunk17

theorem case6Block90CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 72 4 case6Block90CoordinatesPrefix72 case6Block90CoordChunk18

theorem case6Block90Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 90) 0 76 1 case6Block90CoordinatesPrefix76 case6Block90CoordChunk19

theorem case6Block90CacheLength :
    (case6LookupBlock case6BlockCache 90).length = 77 := by decide

theorem case6BlockChunk90 : case6RangeCheck case6BlockOk 90 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 90 case6Block90CacheLength case6Block90Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block91FastCheck : case6BlockOk 91 = true :=
  case6FastBlock_sound 91 (by decide +kernel)

theorem case6Block91CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 4 = true :=
  case6Coordinates_of_block 91 0 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 91) 4 4 = true :=
  case6Coordinates_of_block 91 4 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 91) 8 4 = true :=
  case6Coordinates_of_block 91 8 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 91) 12 4 = true :=
  case6Coordinates_of_block 91 12 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 91) 16 4 = true :=
  case6Coordinates_of_block 91 16 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 91) 20 4 = true :=
  case6Coordinates_of_block 91 20 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 91) 24 4 = true :=
  case6Coordinates_of_block 91 24 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 91) 28 4 = true :=
  case6Coordinates_of_block 91 28 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 91) 32 4 = true :=
  case6Coordinates_of_block 91 32 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 91) 36 4 = true :=
  case6Coordinates_of_block 91 36 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 91) 40 4 = true :=
  case6Coordinates_of_block 91 40 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 91) 44 4 = true :=
  case6Coordinates_of_block 91 44 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 91) 48 4 = true :=
  case6Coordinates_of_block 91 48 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 91) 52 4 = true :=
  case6Coordinates_of_block 91 52 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 91) 56 4 = true :=
  case6Coordinates_of_block 91 56 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 91) 60 4 = true :=
  case6Coordinates_of_block 91 60 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 91) 64 4 = true :=
  case6Coordinates_of_block 91 64 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 91) 68 4 = true :=
  case6Coordinates_of_block 91 68 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 91) 72 4 = true :=
  case6Coordinates_of_block 91 72 4 case6Block91FastCheck (by decide)

theorem case6Block91CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 91) 76 1 = true :=
  case6Coordinates_of_block 91 76 1 case6Block91FastCheck (by decide)

theorem case6Block91CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 4 4 case6Block91CoordChunk0 case6Block91CoordChunk1

theorem case6Block91CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 8 4 case6Block91CoordinatesPrefix8 case6Block91CoordChunk2

theorem case6Block91CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 12 4 case6Block91CoordinatesPrefix12 case6Block91CoordChunk3

theorem case6Block91CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 16 4 case6Block91CoordinatesPrefix16 case6Block91CoordChunk4

theorem case6Block91CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 20 4 case6Block91CoordinatesPrefix20 case6Block91CoordChunk5

theorem case6Block91CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 24 4 case6Block91CoordinatesPrefix24 case6Block91CoordChunk6

theorem case6Block91CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 28 4 case6Block91CoordinatesPrefix28 case6Block91CoordChunk7

theorem case6Block91CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 32 4 case6Block91CoordinatesPrefix32 case6Block91CoordChunk8

theorem case6Block91CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 36 4 case6Block91CoordinatesPrefix36 case6Block91CoordChunk9

theorem case6Block91CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 40 4 case6Block91CoordinatesPrefix40 case6Block91CoordChunk10

theorem case6Block91CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 44 4 case6Block91CoordinatesPrefix44 case6Block91CoordChunk11

theorem case6Block91CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 48 4 case6Block91CoordinatesPrefix48 case6Block91CoordChunk12

theorem case6Block91CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 52 4 case6Block91CoordinatesPrefix52 case6Block91CoordChunk13

theorem case6Block91CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 56 4 case6Block91CoordinatesPrefix56 case6Block91CoordChunk14

theorem case6Block91CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 60 4 case6Block91CoordinatesPrefix60 case6Block91CoordChunk15

theorem case6Block91CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 64 4 case6Block91CoordinatesPrefix64 case6Block91CoordChunk16

theorem case6Block91CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 68 4 case6Block91CoordinatesPrefix68 case6Block91CoordChunk17

theorem case6Block91CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 72 4 case6Block91CoordinatesPrefix72 case6Block91CoordChunk18

theorem case6Block91Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 76 1 case6Block91CoordinatesPrefix76 case6Block91CoordChunk19

theorem case6Block91CacheLength :
    (case6LookupBlock case6BlockCache 91).length = 77 := by decide

theorem case6BlockChunk91 : case6RangeCheck case6BlockOk 91 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 91 case6Block91CacheLength case6Block91Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block92FastCheck : case6BlockOk 92 = true :=
  case6FastBlock_sound 92 (by decide +kernel)

theorem case6Block92CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 4 = true :=
  case6Coordinates_of_block 92 0 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 92) 4 4 = true :=
  case6Coordinates_of_block 92 4 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 92) 8 4 = true :=
  case6Coordinates_of_block 92 8 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 92) 12 4 = true :=
  case6Coordinates_of_block 92 12 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 92) 16 4 = true :=
  case6Coordinates_of_block 92 16 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 92) 20 4 = true :=
  case6Coordinates_of_block 92 20 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 92) 24 4 = true :=
  case6Coordinates_of_block 92 24 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 92) 28 4 = true :=
  case6Coordinates_of_block 92 28 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 92) 32 4 = true :=
  case6Coordinates_of_block 92 32 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 92) 36 4 = true :=
  case6Coordinates_of_block 92 36 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 92) 40 4 = true :=
  case6Coordinates_of_block 92 40 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 92) 44 4 = true :=
  case6Coordinates_of_block 92 44 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 92) 48 4 = true :=
  case6Coordinates_of_block 92 48 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 92) 52 4 = true :=
  case6Coordinates_of_block 92 52 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 92) 56 4 = true :=
  case6Coordinates_of_block 92 56 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 92) 60 4 = true :=
  case6Coordinates_of_block 92 60 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 92) 64 4 = true :=
  case6Coordinates_of_block 92 64 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 92) 68 4 = true :=
  case6Coordinates_of_block 92 68 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 92) 72 4 = true :=
  case6Coordinates_of_block 92 72 4 case6Block92FastCheck (by decide)

theorem case6Block92CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 92) 76 1 = true :=
  case6Coordinates_of_block 92 76 1 case6Block92FastCheck (by decide)

theorem case6Block92CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 4 4 case6Block92CoordChunk0 case6Block92CoordChunk1

theorem case6Block92CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 8 4 case6Block92CoordinatesPrefix8 case6Block92CoordChunk2

theorem case6Block92CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 12 4 case6Block92CoordinatesPrefix12 case6Block92CoordChunk3

theorem case6Block92CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 16 4 case6Block92CoordinatesPrefix16 case6Block92CoordChunk4

theorem case6Block92CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 20 4 case6Block92CoordinatesPrefix20 case6Block92CoordChunk5

theorem case6Block92CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 24 4 case6Block92CoordinatesPrefix24 case6Block92CoordChunk6

theorem case6Block92CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 28 4 case6Block92CoordinatesPrefix28 case6Block92CoordChunk7

theorem case6Block92CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 32 4 case6Block92CoordinatesPrefix32 case6Block92CoordChunk8

theorem case6Block92CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 36 4 case6Block92CoordinatesPrefix36 case6Block92CoordChunk9

theorem case6Block92CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 40 4 case6Block92CoordinatesPrefix40 case6Block92CoordChunk10

theorem case6Block92CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 44 4 case6Block92CoordinatesPrefix44 case6Block92CoordChunk11

theorem case6Block92CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 48 4 case6Block92CoordinatesPrefix48 case6Block92CoordChunk12

theorem case6Block92CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 52 4 case6Block92CoordinatesPrefix52 case6Block92CoordChunk13

theorem case6Block92CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 56 4 case6Block92CoordinatesPrefix56 case6Block92CoordChunk14

theorem case6Block92CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 60 4 case6Block92CoordinatesPrefix60 case6Block92CoordChunk15

theorem case6Block92CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 64 4 case6Block92CoordinatesPrefix64 case6Block92CoordChunk16

theorem case6Block92CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 68 4 case6Block92CoordinatesPrefix68 case6Block92CoordChunk17

theorem case6Block92CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 72 4 case6Block92CoordinatesPrefix72 case6Block92CoordChunk18

theorem case6Block92Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 76 1 case6Block92CoordinatesPrefix76 case6Block92CoordChunk19

theorem case6Block92CacheLength :
    (case6LookupBlock case6BlockCache 92).length = 77 := by decide

theorem case6BlockChunk92 : case6RangeCheck case6BlockOk 92 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 92 case6Block92CacheLength case6Block92Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block93FastCheck : case6BlockOk 93 = true :=
  case6FastBlock_sound 93 (by decide +kernel)

theorem case6Block93CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 4 = true :=
  case6Coordinates_of_block 93 0 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 93) 4 4 = true :=
  case6Coordinates_of_block 93 4 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 93) 8 4 = true :=
  case6Coordinates_of_block 93 8 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 93) 12 4 = true :=
  case6Coordinates_of_block 93 12 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 93) 16 4 = true :=
  case6Coordinates_of_block 93 16 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 93) 20 4 = true :=
  case6Coordinates_of_block 93 20 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 93) 24 4 = true :=
  case6Coordinates_of_block 93 24 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 93) 28 4 = true :=
  case6Coordinates_of_block 93 28 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 93) 32 4 = true :=
  case6Coordinates_of_block 93 32 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 93) 36 4 = true :=
  case6Coordinates_of_block 93 36 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 93) 40 4 = true :=
  case6Coordinates_of_block 93 40 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 93) 44 4 = true :=
  case6Coordinates_of_block 93 44 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 93) 48 4 = true :=
  case6Coordinates_of_block 93 48 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 93) 52 4 = true :=
  case6Coordinates_of_block 93 52 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 93) 56 4 = true :=
  case6Coordinates_of_block 93 56 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 93) 60 4 = true :=
  case6Coordinates_of_block 93 60 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 93) 64 4 = true :=
  case6Coordinates_of_block 93 64 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 93) 68 4 = true :=
  case6Coordinates_of_block 93 68 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 93) 72 4 = true :=
  case6Coordinates_of_block 93 72 4 case6Block93FastCheck (by decide)

theorem case6Block93CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 93) 76 1 = true :=
  case6Coordinates_of_block 93 76 1 case6Block93FastCheck (by decide)

theorem case6Block93CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 4 4 case6Block93CoordChunk0 case6Block93CoordChunk1

theorem case6Block93CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 8 4 case6Block93CoordinatesPrefix8 case6Block93CoordChunk2

theorem case6Block93CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 12 4 case6Block93CoordinatesPrefix12 case6Block93CoordChunk3

theorem case6Block93CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 16 4 case6Block93CoordinatesPrefix16 case6Block93CoordChunk4

theorem case6Block93CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 20 4 case6Block93CoordinatesPrefix20 case6Block93CoordChunk5

theorem case6Block93CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 24 4 case6Block93CoordinatesPrefix24 case6Block93CoordChunk6

theorem case6Block93CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 28 4 case6Block93CoordinatesPrefix28 case6Block93CoordChunk7

theorem case6Block93CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 32 4 case6Block93CoordinatesPrefix32 case6Block93CoordChunk8

theorem case6Block93CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 36 4 case6Block93CoordinatesPrefix36 case6Block93CoordChunk9

theorem case6Block93CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 40 4 case6Block93CoordinatesPrefix40 case6Block93CoordChunk10

theorem case6Block93CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 44 4 case6Block93CoordinatesPrefix44 case6Block93CoordChunk11

theorem case6Block93CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 48 4 case6Block93CoordinatesPrefix48 case6Block93CoordChunk12

theorem case6Block93CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 52 4 case6Block93CoordinatesPrefix52 case6Block93CoordChunk13

theorem case6Block93CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 56 4 case6Block93CoordinatesPrefix56 case6Block93CoordChunk14

theorem case6Block93CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 60 4 case6Block93CoordinatesPrefix60 case6Block93CoordChunk15

theorem case6Block93CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 64 4 case6Block93CoordinatesPrefix64 case6Block93CoordChunk16

theorem case6Block93CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 68 4 case6Block93CoordinatesPrefix68 case6Block93CoordChunk17

theorem case6Block93CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 72 4 case6Block93CoordinatesPrefix72 case6Block93CoordChunk18

theorem case6Block93Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 76 1 case6Block93CoordinatesPrefix76 case6Block93CoordChunk19

theorem case6Block93CacheLength :
    (case6LookupBlock case6BlockCache 93).length = 77 := by decide

theorem case6BlockChunk93 : case6RangeCheck case6BlockOk 93 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 93 case6Block93CacheLength case6Block93Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block94FastCheck : case6BlockOk 94 = true :=
  case6FastBlock_sound 94 (by decide +kernel)

theorem case6Block94CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 4 = true :=
  case6Coordinates_of_block 94 0 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 94) 4 4 = true :=
  case6Coordinates_of_block 94 4 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 94) 8 4 = true :=
  case6Coordinates_of_block 94 8 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 94) 12 4 = true :=
  case6Coordinates_of_block 94 12 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 94) 16 4 = true :=
  case6Coordinates_of_block 94 16 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 94) 20 4 = true :=
  case6Coordinates_of_block 94 20 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 94) 24 4 = true :=
  case6Coordinates_of_block 94 24 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 94) 28 4 = true :=
  case6Coordinates_of_block 94 28 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 94) 32 4 = true :=
  case6Coordinates_of_block 94 32 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 94) 36 4 = true :=
  case6Coordinates_of_block 94 36 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 94) 40 4 = true :=
  case6Coordinates_of_block 94 40 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 94) 44 4 = true :=
  case6Coordinates_of_block 94 44 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 94) 48 4 = true :=
  case6Coordinates_of_block 94 48 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 94) 52 4 = true :=
  case6Coordinates_of_block 94 52 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 94) 56 4 = true :=
  case6Coordinates_of_block 94 56 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 94) 60 4 = true :=
  case6Coordinates_of_block 94 60 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 94) 64 4 = true :=
  case6Coordinates_of_block 94 64 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 94) 68 4 = true :=
  case6Coordinates_of_block 94 68 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 94) 72 4 = true :=
  case6Coordinates_of_block 94 72 4 case6Block94FastCheck (by decide)

theorem case6Block94CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 94) 76 1 = true :=
  case6Coordinates_of_block 94 76 1 case6Block94FastCheck (by decide)

theorem case6Block94CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 4 4 case6Block94CoordChunk0 case6Block94CoordChunk1

theorem case6Block94CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 8 4 case6Block94CoordinatesPrefix8 case6Block94CoordChunk2

theorem case6Block94CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 12 4 case6Block94CoordinatesPrefix12 case6Block94CoordChunk3

theorem case6Block94CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 16 4 case6Block94CoordinatesPrefix16 case6Block94CoordChunk4

theorem case6Block94CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 20 4 case6Block94CoordinatesPrefix20 case6Block94CoordChunk5

theorem case6Block94CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 24 4 case6Block94CoordinatesPrefix24 case6Block94CoordChunk6

theorem case6Block94CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 28 4 case6Block94CoordinatesPrefix28 case6Block94CoordChunk7

theorem case6Block94CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 32 4 case6Block94CoordinatesPrefix32 case6Block94CoordChunk8

theorem case6Block94CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 36 4 case6Block94CoordinatesPrefix36 case6Block94CoordChunk9

theorem case6Block94CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 40 4 case6Block94CoordinatesPrefix40 case6Block94CoordChunk10

theorem case6Block94CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 44 4 case6Block94CoordinatesPrefix44 case6Block94CoordChunk11

theorem case6Block94CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 48 4 case6Block94CoordinatesPrefix48 case6Block94CoordChunk12

theorem case6Block94CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 52 4 case6Block94CoordinatesPrefix52 case6Block94CoordChunk13

theorem case6Block94CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 56 4 case6Block94CoordinatesPrefix56 case6Block94CoordChunk14

theorem case6Block94CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 60 4 case6Block94CoordinatesPrefix60 case6Block94CoordChunk15

theorem case6Block94CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 64 4 case6Block94CoordinatesPrefix64 case6Block94CoordChunk16

theorem case6Block94CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 68 4 case6Block94CoordinatesPrefix68 case6Block94CoordChunk17

theorem case6Block94CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 72 4 case6Block94CoordinatesPrefix72 case6Block94CoordChunk18

theorem case6Block94Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 76 1 case6Block94CoordinatesPrefix76 case6Block94CoordChunk19

theorem case6Block94CacheLength :
    (case6LookupBlock case6BlockCache 94).length = 77 := by decide

theorem case6BlockChunk94 : case6RangeCheck case6BlockOk 94 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 94 case6Block94CacheLength case6Block94Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block95FastCheck : case6BlockOk 95 = true :=
  case6FastBlock_sound 95 (by decide +kernel)

theorem case6Block95CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 4 = true :=
  case6Coordinates_of_block 95 0 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 95) 4 4 = true :=
  case6Coordinates_of_block 95 4 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 95) 8 4 = true :=
  case6Coordinates_of_block 95 8 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 95) 12 4 = true :=
  case6Coordinates_of_block 95 12 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 95) 16 4 = true :=
  case6Coordinates_of_block 95 16 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 95) 20 4 = true :=
  case6Coordinates_of_block 95 20 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 95) 24 4 = true :=
  case6Coordinates_of_block 95 24 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 95) 28 4 = true :=
  case6Coordinates_of_block 95 28 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 95) 32 4 = true :=
  case6Coordinates_of_block 95 32 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 95) 36 4 = true :=
  case6Coordinates_of_block 95 36 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 95) 40 4 = true :=
  case6Coordinates_of_block 95 40 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 95) 44 4 = true :=
  case6Coordinates_of_block 95 44 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 95) 48 4 = true :=
  case6Coordinates_of_block 95 48 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 95) 52 4 = true :=
  case6Coordinates_of_block 95 52 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 95) 56 4 = true :=
  case6Coordinates_of_block 95 56 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 95) 60 4 = true :=
  case6Coordinates_of_block 95 60 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 95) 64 4 = true :=
  case6Coordinates_of_block 95 64 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 95) 68 4 = true :=
  case6Coordinates_of_block 95 68 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 95) 72 4 = true :=
  case6Coordinates_of_block 95 72 4 case6Block95FastCheck (by decide)

theorem case6Block95CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 95) 76 1 = true :=
  case6Coordinates_of_block 95 76 1 case6Block95FastCheck (by decide)

theorem case6Block95CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 4 4 case6Block95CoordChunk0 case6Block95CoordChunk1

theorem case6Block95CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 8 4 case6Block95CoordinatesPrefix8 case6Block95CoordChunk2

theorem case6Block95CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 12 4 case6Block95CoordinatesPrefix12 case6Block95CoordChunk3

theorem case6Block95CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 16 4 case6Block95CoordinatesPrefix16 case6Block95CoordChunk4

theorem case6Block95CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 20 4 case6Block95CoordinatesPrefix20 case6Block95CoordChunk5

theorem case6Block95CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 24 4 case6Block95CoordinatesPrefix24 case6Block95CoordChunk6

theorem case6Block95CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 28 4 case6Block95CoordinatesPrefix28 case6Block95CoordChunk7

theorem case6Block95CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 32 4 case6Block95CoordinatesPrefix32 case6Block95CoordChunk8

theorem case6Block95CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 36 4 case6Block95CoordinatesPrefix36 case6Block95CoordChunk9

theorem case6Block95CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 40 4 case6Block95CoordinatesPrefix40 case6Block95CoordChunk10

theorem case6Block95CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 44 4 case6Block95CoordinatesPrefix44 case6Block95CoordChunk11

theorem case6Block95CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 48 4 case6Block95CoordinatesPrefix48 case6Block95CoordChunk12

theorem case6Block95CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 52 4 case6Block95CoordinatesPrefix52 case6Block95CoordChunk13

theorem case6Block95CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 56 4 case6Block95CoordinatesPrefix56 case6Block95CoordChunk14

theorem case6Block95CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 60 4 case6Block95CoordinatesPrefix60 case6Block95CoordChunk15

theorem case6Block95CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 64 4 case6Block95CoordinatesPrefix64 case6Block95CoordChunk16

theorem case6Block95CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 68 4 case6Block95CoordinatesPrefix68 case6Block95CoordChunk17

theorem case6Block95CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 72 4 case6Block95CoordinatesPrefix72 case6Block95CoordChunk18

theorem case6Block95Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 95) 0 76 1 case6Block95CoordinatesPrefix76 case6Block95CoordChunk19

theorem case6Block95CacheLength :
    (case6LookupBlock case6BlockCache 95).length = 77 := by decide

theorem case6BlockChunk95 : case6RangeCheck case6BlockOk 95 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 95 case6Block95CacheLength case6Block95Coordinates)

end Conjectures.Erdos.P931.FourThree
