module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block39CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 39) 4 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 39) 8 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 39) 12 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 39) 16 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 39) 20 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 39) 24 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 39) 28 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 39) 32 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 39) 36 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 39) 40 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 39) 44 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 39) 48 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 39) 52 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 39) 56 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 39) 60 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 39) 64 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 39) 68 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 39) 72 4 = true := by
  decide +kernel

theorem case6Block39CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 39) 76 1 = true := by
  decide +kernel

theorem case6Block39CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 4 4 case6Block39CoordChunk0 case6Block39CoordChunk1

theorem case6Block39CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 8 4 case6Block39CoordinatesPrefix8 case6Block39CoordChunk2

theorem case6Block39CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 12 4 case6Block39CoordinatesPrefix12 case6Block39CoordChunk3

theorem case6Block39CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 16 4 case6Block39CoordinatesPrefix16 case6Block39CoordChunk4

theorem case6Block39CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 20 4 case6Block39CoordinatesPrefix20 case6Block39CoordChunk5

theorem case6Block39CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 24 4 case6Block39CoordinatesPrefix24 case6Block39CoordChunk6

theorem case6Block39CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 28 4 case6Block39CoordinatesPrefix28 case6Block39CoordChunk7

theorem case6Block39CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 32 4 case6Block39CoordinatesPrefix32 case6Block39CoordChunk8

theorem case6Block39CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 36 4 case6Block39CoordinatesPrefix36 case6Block39CoordChunk9

theorem case6Block39CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 40 4 case6Block39CoordinatesPrefix40 case6Block39CoordChunk10

theorem case6Block39CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 44 4 case6Block39CoordinatesPrefix44 case6Block39CoordChunk11

theorem case6Block39CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 48 4 case6Block39CoordinatesPrefix48 case6Block39CoordChunk12

theorem case6Block39CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 52 4 case6Block39CoordinatesPrefix52 case6Block39CoordChunk13

theorem case6Block39CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 56 4 case6Block39CoordinatesPrefix56 case6Block39CoordChunk14

theorem case6Block39CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 60 4 case6Block39CoordinatesPrefix60 case6Block39CoordChunk15

theorem case6Block39CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 64 4 case6Block39CoordinatesPrefix64 case6Block39CoordChunk16

theorem case6Block39CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 68 4 case6Block39CoordinatesPrefix68 case6Block39CoordChunk17

theorem case6Block39CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 72 4 case6Block39CoordinatesPrefix72 case6Block39CoordChunk18

theorem case6Block39Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 76 1 case6Block39CoordinatesPrefix76 case6Block39CoordChunk19

theorem case6Block39CacheLength :
    (case6LookupBlock case6BlockCache 39).length = 77 := by decide

theorem case6BlockChunk39 : case6RangeCheck case6BlockOk 39 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 39 case6Block39CacheLength case6Block39Coordinates)

end Conjectures.Erdos.P931.FourThree
