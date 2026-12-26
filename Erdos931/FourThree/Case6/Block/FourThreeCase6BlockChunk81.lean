module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block81CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 81) 0 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 81) 4 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 81) 8 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 81) 12 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 81) 16 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 81) 20 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 81) 24 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 81) 28 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 81) 32 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 81) 36 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 81) 40 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 81) 44 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 81) 48 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 81) 52 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 81) 56 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 81) 60 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 81) 64 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 81) 68 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 81) 72 4 = true := by
  decide +kernel

theorem case6Block81CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 81) 76 1 = true := by
  decide +kernel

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
