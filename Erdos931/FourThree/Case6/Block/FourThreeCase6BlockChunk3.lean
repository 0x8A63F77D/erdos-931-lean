module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block3CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 3) 4 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 3) 8 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 3) 12 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 3) 16 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 3) 20 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 3) 24 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 3) 28 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 3) 32 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 3) 36 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 3) 40 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 3) 44 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 3) 48 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 3) 52 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 3) 56 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 3) 60 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 3) 64 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 3) 68 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 3) 72 4 = true := by
  decide +kernel

theorem case6Block3CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 3) 76 1 = true := by
  decide +kernel

theorem case6Block3CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 4 4 case6Block3CoordChunk0 case6Block3CoordChunk1

theorem case6Block3CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 8 4 case6Block3CoordinatesPrefix8 case6Block3CoordChunk2

theorem case6Block3CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 12 4 case6Block3CoordinatesPrefix12 case6Block3CoordChunk3

theorem case6Block3CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 16 4 case6Block3CoordinatesPrefix16 case6Block3CoordChunk4

theorem case6Block3CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 20 4 case6Block3CoordinatesPrefix20 case6Block3CoordChunk5

theorem case6Block3CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 24 4 case6Block3CoordinatesPrefix24 case6Block3CoordChunk6

theorem case6Block3CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 28 4 case6Block3CoordinatesPrefix28 case6Block3CoordChunk7

theorem case6Block3CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 32 4 case6Block3CoordinatesPrefix32 case6Block3CoordChunk8

theorem case6Block3CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 36 4 case6Block3CoordinatesPrefix36 case6Block3CoordChunk9

theorem case6Block3CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 40 4 case6Block3CoordinatesPrefix40 case6Block3CoordChunk10

theorem case6Block3CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 44 4 case6Block3CoordinatesPrefix44 case6Block3CoordChunk11

theorem case6Block3CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 48 4 case6Block3CoordinatesPrefix48 case6Block3CoordChunk12

theorem case6Block3CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 52 4 case6Block3CoordinatesPrefix52 case6Block3CoordChunk13

theorem case6Block3CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 56 4 case6Block3CoordinatesPrefix56 case6Block3CoordChunk14

theorem case6Block3CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 60 4 case6Block3CoordinatesPrefix60 case6Block3CoordChunk15

theorem case6Block3CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 64 4 case6Block3CoordinatesPrefix64 case6Block3CoordChunk16

theorem case6Block3CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 68 4 case6Block3CoordinatesPrefix68 case6Block3CoordChunk17

theorem case6Block3CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 72 4 case6Block3CoordinatesPrefix72 case6Block3CoordChunk18

theorem case6Block3Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 3) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 3) 0 76 1 case6Block3CoordinatesPrefix76 case6Block3CoordChunk19

theorem case6Block3CacheLength :
    (case6LookupBlock case6BlockCache 3).length = 77 := by decide

theorem case6BlockChunk3 : case6RangeCheck case6BlockOk 3 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 3 case6Block3CacheLength case6Block3Coordinates)

end Conjectures.Erdos.P931.FourThree
