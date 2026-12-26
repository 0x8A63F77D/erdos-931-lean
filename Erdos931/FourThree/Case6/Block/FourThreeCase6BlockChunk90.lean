module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block90CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 90) 0 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 90) 4 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 90) 8 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 90) 12 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 90) 16 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 90) 20 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 90) 24 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 90) 28 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 90) 32 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 90) 36 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 90) 40 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 90) 44 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 90) 48 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 90) 52 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 90) 56 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 90) 60 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 90) 64 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 90) 68 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 90) 72 4 = true := by
  decide +kernel

theorem case6Block90CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 90) 76 1 = true := by
  decide +kernel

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
