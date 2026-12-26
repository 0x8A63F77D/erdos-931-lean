module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block71CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 71) 4 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 71) 8 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 71) 12 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 71) 16 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 71) 20 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 71) 24 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 71) 28 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 71) 32 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 71) 36 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 71) 40 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 71) 44 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 71) 48 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 71) 52 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 71) 56 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 71) 60 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 71) 64 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 71) 68 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 71) 72 4 = true := by
  decide +kernel

theorem case6Block71CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 71) 76 1 = true := by
  decide +kernel

theorem case6Block71CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 4 4 case6Block71CoordChunk0 case6Block71CoordChunk1

theorem case6Block71CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 8 4 case6Block71CoordinatesPrefix8 case6Block71CoordChunk2

theorem case6Block71CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 12 4 case6Block71CoordinatesPrefix12 case6Block71CoordChunk3

theorem case6Block71CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 16 4 case6Block71CoordinatesPrefix16 case6Block71CoordChunk4

theorem case6Block71CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 20 4 case6Block71CoordinatesPrefix20 case6Block71CoordChunk5

theorem case6Block71CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 24 4 case6Block71CoordinatesPrefix24 case6Block71CoordChunk6

theorem case6Block71CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 28 4 case6Block71CoordinatesPrefix28 case6Block71CoordChunk7

theorem case6Block71CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 32 4 case6Block71CoordinatesPrefix32 case6Block71CoordChunk8

theorem case6Block71CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 36 4 case6Block71CoordinatesPrefix36 case6Block71CoordChunk9

theorem case6Block71CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 40 4 case6Block71CoordinatesPrefix40 case6Block71CoordChunk10

theorem case6Block71CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 44 4 case6Block71CoordinatesPrefix44 case6Block71CoordChunk11

theorem case6Block71CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 48 4 case6Block71CoordinatesPrefix48 case6Block71CoordChunk12

theorem case6Block71CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 52 4 case6Block71CoordinatesPrefix52 case6Block71CoordChunk13

theorem case6Block71CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 56 4 case6Block71CoordinatesPrefix56 case6Block71CoordChunk14

theorem case6Block71CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 60 4 case6Block71CoordinatesPrefix60 case6Block71CoordChunk15

theorem case6Block71CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 64 4 case6Block71CoordinatesPrefix64 case6Block71CoordChunk16

theorem case6Block71CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 68 4 case6Block71CoordinatesPrefix68 case6Block71CoordChunk17

theorem case6Block71CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 72 4 case6Block71CoordinatesPrefix72 case6Block71CoordChunk18

theorem case6Block71Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 76 1 case6Block71CoordinatesPrefix76 case6Block71CoordChunk19

theorem case6Block71CacheLength :
    (case6LookupBlock case6BlockCache 71).length = 77 := by decide

theorem case6BlockChunk71 : case6RangeCheck case6BlockOk 71 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 71 case6Block71CacheLength case6Block71Coordinates)

end Conjectures.Erdos.P931.FourThree
