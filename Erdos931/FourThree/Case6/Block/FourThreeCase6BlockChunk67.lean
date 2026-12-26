module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block67CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 67) 4 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 67) 8 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 67) 12 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 67) 16 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 67) 20 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 67) 24 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 67) 28 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 67) 32 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 67) 36 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 67) 40 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 67) 44 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 67) 48 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 67) 52 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 67) 56 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 67) 60 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 67) 64 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 67) 68 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 67) 72 4 = true := by
  decide +kernel

theorem case6Block67CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 67) 76 1 = true := by
  decide +kernel

theorem case6Block67CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 4 4 case6Block67CoordChunk0 case6Block67CoordChunk1

theorem case6Block67CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 8 4 case6Block67CoordinatesPrefix8 case6Block67CoordChunk2

theorem case6Block67CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 12 4 case6Block67CoordinatesPrefix12 case6Block67CoordChunk3

theorem case6Block67CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 16 4 case6Block67CoordinatesPrefix16 case6Block67CoordChunk4

theorem case6Block67CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 20 4 case6Block67CoordinatesPrefix20 case6Block67CoordChunk5

theorem case6Block67CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 24 4 case6Block67CoordinatesPrefix24 case6Block67CoordChunk6

theorem case6Block67CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 28 4 case6Block67CoordinatesPrefix28 case6Block67CoordChunk7

theorem case6Block67CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 32 4 case6Block67CoordinatesPrefix32 case6Block67CoordChunk8

theorem case6Block67CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 36 4 case6Block67CoordinatesPrefix36 case6Block67CoordChunk9

theorem case6Block67CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 40 4 case6Block67CoordinatesPrefix40 case6Block67CoordChunk10

theorem case6Block67CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 44 4 case6Block67CoordinatesPrefix44 case6Block67CoordChunk11

theorem case6Block67CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 48 4 case6Block67CoordinatesPrefix48 case6Block67CoordChunk12

theorem case6Block67CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 52 4 case6Block67CoordinatesPrefix52 case6Block67CoordChunk13

theorem case6Block67CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 56 4 case6Block67CoordinatesPrefix56 case6Block67CoordChunk14

theorem case6Block67CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 60 4 case6Block67CoordinatesPrefix60 case6Block67CoordChunk15

theorem case6Block67CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 64 4 case6Block67CoordinatesPrefix64 case6Block67CoordChunk16

theorem case6Block67CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 68 4 case6Block67CoordinatesPrefix68 case6Block67CoordChunk17

theorem case6Block67CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 72 4 case6Block67CoordinatesPrefix72 case6Block67CoordChunk18

theorem case6Block67Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 76 1 case6Block67CoordinatesPrefix76 case6Block67CoordChunk19

theorem case6Block67CacheLength :
    (case6LookupBlock case6BlockCache 67).length = 77 := by decide

theorem case6BlockChunk67 : case6RangeCheck case6BlockOk 67 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 67 case6Block67CacheLength case6Block67Coordinates)

end Conjectures.Erdos.P931.FourThree
