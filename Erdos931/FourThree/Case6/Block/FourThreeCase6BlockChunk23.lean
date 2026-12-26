module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block23CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 23) 4 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 23) 8 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 23) 12 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 23) 16 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 23) 20 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 23) 24 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 23) 28 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 23) 32 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 23) 36 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 23) 40 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 23) 44 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 23) 48 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 23) 52 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 23) 56 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 23) 60 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 23) 64 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 23) 68 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 23) 72 4 = true := by
  decide +kernel

theorem case6Block23CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 23) 76 1 = true := by
  decide +kernel

theorem case6Block23CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 4 4 case6Block23CoordChunk0 case6Block23CoordChunk1

theorem case6Block23CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 8 4 case6Block23CoordinatesPrefix8 case6Block23CoordChunk2

theorem case6Block23CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 12 4 case6Block23CoordinatesPrefix12 case6Block23CoordChunk3

theorem case6Block23CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 16 4 case6Block23CoordinatesPrefix16 case6Block23CoordChunk4

theorem case6Block23CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 20 4 case6Block23CoordinatesPrefix20 case6Block23CoordChunk5

theorem case6Block23CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 24 4 case6Block23CoordinatesPrefix24 case6Block23CoordChunk6

theorem case6Block23CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 28 4 case6Block23CoordinatesPrefix28 case6Block23CoordChunk7

theorem case6Block23CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 32 4 case6Block23CoordinatesPrefix32 case6Block23CoordChunk8

theorem case6Block23CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 36 4 case6Block23CoordinatesPrefix36 case6Block23CoordChunk9

theorem case6Block23CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 40 4 case6Block23CoordinatesPrefix40 case6Block23CoordChunk10

theorem case6Block23CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 44 4 case6Block23CoordinatesPrefix44 case6Block23CoordChunk11

theorem case6Block23CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 48 4 case6Block23CoordinatesPrefix48 case6Block23CoordChunk12

theorem case6Block23CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 52 4 case6Block23CoordinatesPrefix52 case6Block23CoordChunk13

theorem case6Block23CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 56 4 case6Block23CoordinatesPrefix56 case6Block23CoordChunk14

theorem case6Block23CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 60 4 case6Block23CoordinatesPrefix60 case6Block23CoordChunk15

theorem case6Block23CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 64 4 case6Block23CoordinatesPrefix64 case6Block23CoordChunk16

theorem case6Block23CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 68 4 case6Block23CoordinatesPrefix68 case6Block23CoordChunk17

theorem case6Block23CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 72 4 case6Block23CoordinatesPrefix72 case6Block23CoordChunk18

theorem case6Block23Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 76 1 case6Block23CoordinatesPrefix76 case6Block23CoordChunk19

theorem case6Block23CacheLength :
    (case6LookupBlock case6BlockCache 23).length = 77 := by decide

theorem case6BlockChunk23 : case6RangeCheck case6BlockOk 23 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 23 case6Block23CacheLength case6Block23Coordinates)

end Conjectures.Erdos.P931.FourThree
