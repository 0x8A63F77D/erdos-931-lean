module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block37CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 37) 4 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 37) 8 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 37) 12 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 37) 16 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 37) 20 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 37) 24 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 37) 28 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 37) 32 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 37) 36 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 37) 40 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 37) 44 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 37) 48 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 37) 52 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 37) 56 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 37) 60 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 37) 64 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 37) 68 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 37) 72 4 = true := by
  decide +kernel

theorem case6Block37CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 37) 76 1 = true := by
  decide +kernel

theorem case6Block37CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 4 4 case6Block37CoordChunk0 case6Block37CoordChunk1

theorem case6Block37CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 8 4 case6Block37CoordinatesPrefix8 case6Block37CoordChunk2

theorem case6Block37CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 12 4 case6Block37CoordinatesPrefix12 case6Block37CoordChunk3

theorem case6Block37CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 16 4 case6Block37CoordinatesPrefix16 case6Block37CoordChunk4

theorem case6Block37CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 20 4 case6Block37CoordinatesPrefix20 case6Block37CoordChunk5

theorem case6Block37CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 24 4 case6Block37CoordinatesPrefix24 case6Block37CoordChunk6

theorem case6Block37CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 28 4 case6Block37CoordinatesPrefix28 case6Block37CoordChunk7

theorem case6Block37CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 32 4 case6Block37CoordinatesPrefix32 case6Block37CoordChunk8

theorem case6Block37CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 36 4 case6Block37CoordinatesPrefix36 case6Block37CoordChunk9

theorem case6Block37CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 40 4 case6Block37CoordinatesPrefix40 case6Block37CoordChunk10

theorem case6Block37CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 44 4 case6Block37CoordinatesPrefix44 case6Block37CoordChunk11

theorem case6Block37CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 48 4 case6Block37CoordinatesPrefix48 case6Block37CoordChunk12

theorem case6Block37CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 52 4 case6Block37CoordinatesPrefix52 case6Block37CoordChunk13

theorem case6Block37CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 56 4 case6Block37CoordinatesPrefix56 case6Block37CoordChunk14

theorem case6Block37CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 60 4 case6Block37CoordinatesPrefix60 case6Block37CoordChunk15

theorem case6Block37CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 64 4 case6Block37CoordinatesPrefix64 case6Block37CoordChunk16

theorem case6Block37CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 68 4 case6Block37CoordinatesPrefix68 case6Block37CoordChunk17

theorem case6Block37CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 72 4 case6Block37CoordinatesPrefix72 case6Block37CoordChunk18

theorem case6Block37Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 76 1 case6Block37CoordinatesPrefix76 case6Block37CoordChunk19

theorem case6Block37CacheLength :
    (case6LookupBlock case6BlockCache 37).length = 77 := by decide

theorem case6BlockChunk37 : case6RangeCheck case6BlockOk 37 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 37 case6Block37CacheLength case6Block37Coordinates)

end Conjectures.Erdos.P931.FourThree
