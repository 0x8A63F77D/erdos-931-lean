module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block57CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 57) 4 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 57) 8 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 57) 12 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 57) 16 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 57) 20 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 57) 24 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 57) 28 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 57) 32 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 57) 36 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 57) 40 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 57) 44 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 57) 48 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 57) 52 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 57) 56 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 57) 60 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 57) 64 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 57) 68 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 57) 72 4 = true := by
  decide +kernel

theorem case6Block57CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 57) 76 1 = true := by
  decide +kernel

theorem case6Block57CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 4 4 case6Block57CoordChunk0 case6Block57CoordChunk1

theorem case6Block57CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 8 4 case6Block57CoordinatesPrefix8 case6Block57CoordChunk2

theorem case6Block57CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 12 4 case6Block57CoordinatesPrefix12 case6Block57CoordChunk3

theorem case6Block57CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 16 4 case6Block57CoordinatesPrefix16 case6Block57CoordChunk4

theorem case6Block57CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 20 4 case6Block57CoordinatesPrefix20 case6Block57CoordChunk5

theorem case6Block57CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 24 4 case6Block57CoordinatesPrefix24 case6Block57CoordChunk6

theorem case6Block57CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 28 4 case6Block57CoordinatesPrefix28 case6Block57CoordChunk7

theorem case6Block57CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 32 4 case6Block57CoordinatesPrefix32 case6Block57CoordChunk8

theorem case6Block57CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 36 4 case6Block57CoordinatesPrefix36 case6Block57CoordChunk9

theorem case6Block57CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 40 4 case6Block57CoordinatesPrefix40 case6Block57CoordChunk10

theorem case6Block57CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 44 4 case6Block57CoordinatesPrefix44 case6Block57CoordChunk11

theorem case6Block57CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 48 4 case6Block57CoordinatesPrefix48 case6Block57CoordChunk12

theorem case6Block57CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 52 4 case6Block57CoordinatesPrefix52 case6Block57CoordChunk13

theorem case6Block57CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 56 4 case6Block57CoordinatesPrefix56 case6Block57CoordChunk14

theorem case6Block57CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 60 4 case6Block57CoordinatesPrefix60 case6Block57CoordChunk15

theorem case6Block57CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 64 4 case6Block57CoordinatesPrefix64 case6Block57CoordChunk16

theorem case6Block57CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 68 4 case6Block57CoordinatesPrefix68 case6Block57CoordChunk17

theorem case6Block57CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 72 4 case6Block57CoordinatesPrefix72 case6Block57CoordChunk18

theorem case6Block57Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 57) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 57) 0 76 1 case6Block57CoordinatesPrefix76 case6Block57CoordChunk19

theorem case6Block57CacheLength :
    (case6LookupBlock case6BlockCache 57).length = 77 := by decide

theorem case6BlockChunk57 : case6RangeCheck case6BlockOk 57 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 57 case6Block57CacheLength case6Block57Coordinates)

end Conjectures.Erdos.P931.FourThree
