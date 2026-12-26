module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block82CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 82) 0 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 82) 4 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 82) 8 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 82) 12 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 82) 16 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 82) 20 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 82) 24 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 82) 28 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 82) 32 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 82) 36 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 82) 40 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 82) 44 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 82) 48 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 82) 52 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 82) 56 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 82) 60 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 82) 64 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 82) 68 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 82) 72 4 = true := by
  decide +kernel

theorem case6Block82CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 82) 76 1 = true := by
  decide +kernel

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
