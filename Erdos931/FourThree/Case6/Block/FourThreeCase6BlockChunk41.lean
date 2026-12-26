module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block41CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 41) 4 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 41) 8 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 41) 12 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 41) 16 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 41) 20 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 41) 24 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 41) 28 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 41) 32 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 41) 36 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 41) 40 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 41) 44 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 41) 48 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 41) 52 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 41) 56 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 41) 60 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 41) 64 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 41) 68 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 41) 72 4 = true := by
  decide +kernel

theorem case6Block41CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 41) 76 1 = true := by
  decide +kernel

theorem case6Block41CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 4 4 case6Block41CoordChunk0 case6Block41CoordChunk1

theorem case6Block41CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 8 4 case6Block41CoordinatesPrefix8 case6Block41CoordChunk2

theorem case6Block41CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 12 4 case6Block41CoordinatesPrefix12 case6Block41CoordChunk3

theorem case6Block41CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 16 4 case6Block41CoordinatesPrefix16 case6Block41CoordChunk4

theorem case6Block41CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 20 4 case6Block41CoordinatesPrefix20 case6Block41CoordChunk5

theorem case6Block41CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 24 4 case6Block41CoordinatesPrefix24 case6Block41CoordChunk6

theorem case6Block41CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 28 4 case6Block41CoordinatesPrefix28 case6Block41CoordChunk7

theorem case6Block41CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 32 4 case6Block41CoordinatesPrefix32 case6Block41CoordChunk8

theorem case6Block41CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 36 4 case6Block41CoordinatesPrefix36 case6Block41CoordChunk9

theorem case6Block41CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 40 4 case6Block41CoordinatesPrefix40 case6Block41CoordChunk10

theorem case6Block41CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 44 4 case6Block41CoordinatesPrefix44 case6Block41CoordChunk11

theorem case6Block41CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 48 4 case6Block41CoordinatesPrefix48 case6Block41CoordChunk12

theorem case6Block41CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 52 4 case6Block41CoordinatesPrefix52 case6Block41CoordChunk13

theorem case6Block41CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 56 4 case6Block41CoordinatesPrefix56 case6Block41CoordChunk14

theorem case6Block41CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 60 4 case6Block41CoordinatesPrefix60 case6Block41CoordChunk15

theorem case6Block41CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 64 4 case6Block41CoordinatesPrefix64 case6Block41CoordChunk16

theorem case6Block41CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 68 4 case6Block41CoordinatesPrefix68 case6Block41CoordChunk17

theorem case6Block41CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 72 4 case6Block41CoordinatesPrefix72 case6Block41CoordChunk18

theorem case6Block41Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 76 1 case6Block41CoordinatesPrefix76 case6Block41CoordChunk19

theorem case6Block41CacheLength :
    (case6LookupBlock case6BlockCache 41).length = 77 := by decide

theorem case6BlockChunk41 : case6RangeCheck case6BlockOk 41 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 41 case6Block41CacheLength case6Block41Coordinates)

end Conjectures.Erdos.P931.FourThree
