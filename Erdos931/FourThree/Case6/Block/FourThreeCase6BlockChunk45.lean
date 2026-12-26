module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block45CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 45) 4 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 45) 8 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 45) 12 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 45) 16 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 45) 20 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 45) 24 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 45) 28 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 45) 32 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 45) 36 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 45) 40 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 45) 44 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 45) 48 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 45) 52 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 45) 56 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 45) 60 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 45) 64 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 45) 68 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 45) 72 4 = true := by
  decide +kernel

theorem case6Block45CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 45) 76 1 = true := by
  decide +kernel

theorem case6Block45CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 4 4 case6Block45CoordChunk0 case6Block45CoordChunk1

theorem case6Block45CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 8 4 case6Block45CoordinatesPrefix8 case6Block45CoordChunk2

theorem case6Block45CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 12 4 case6Block45CoordinatesPrefix12 case6Block45CoordChunk3

theorem case6Block45CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 16 4 case6Block45CoordinatesPrefix16 case6Block45CoordChunk4

theorem case6Block45CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 20 4 case6Block45CoordinatesPrefix20 case6Block45CoordChunk5

theorem case6Block45CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 24 4 case6Block45CoordinatesPrefix24 case6Block45CoordChunk6

theorem case6Block45CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 28 4 case6Block45CoordinatesPrefix28 case6Block45CoordChunk7

theorem case6Block45CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 32 4 case6Block45CoordinatesPrefix32 case6Block45CoordChunk8

theorem case6Block45CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 36 4 case6Block45CoordinatesPrefix36 case6Block45CoordChunk9

theorem case6Block45CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 40 4 case6Block45CoordinatesPrefix40 case6Block45CoordChunk10

theorem case6Block45CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 44 4 case6Block45CoordinatesPrefix44 case6Block45CoordChunk11

theorem case6Block45CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 48 4 case6Block45CoordinatesPrefix48 case6Block45CoordChunk12

theorem case6Block45CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 52 4 case6Block45CoordinatesPrefix52 case6Block45CoordChunk13

theorem case6Block45CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 56 4 case6Block45CoordinatesPrefix56 case6Block45CoordChunk14

theorem case6Block45CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 60 4 case6Block45CoordinatesPrefix60 case6Block45CoordChunk15

theorem case6Block45CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 64 4 case6Block45CoordinatesPrefix64 case6Block45CoordChunk16

theorem case6Block45CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 68 4 case6Block45CoordinatesPrefix68 case6Block45CoordChunk17

theorem case6Block45CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 72 4 case6Block45CoordinatesPrefix72 case6Block45CoordChunk18

theorem case6Block45Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 76 1 case6Block45CoordinatesPrefix76 case6Block45CoordChunk19

theorem case6Block45CacheLength :
    (case6LookupBlock case6BlockCache 45).length = 77 := by decide

theorem case6BlockChunk45 : case6RangeCheck case6BlockOk 45 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 45 case6Block45CacheLength case6Block45Coordinates)

end Conjectures.Erdos.P931.FourThree
