module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block95CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 95) 0 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 95) 4 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 95) 8 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 95) 12 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 95) 16 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 95) 20 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 95) 24 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 95) 28 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 95) 32 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 95) 36 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 95) 40 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 95) 44 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 95) 48 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 95) 52 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 95) 56 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 95) 60 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 95) 64 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 95) 68 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 95) 72 4 = true := by
  decide +kernel

theorem case6Block95CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 95) 76 1 = true := by
  decide +kernel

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
