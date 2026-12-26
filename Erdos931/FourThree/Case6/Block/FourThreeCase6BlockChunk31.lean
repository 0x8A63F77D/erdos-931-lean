module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block31CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 31) 4 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 31) 8 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 31) 12 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 31) 16 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 31) 20 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 31) 24 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 31) 28 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 31) 32 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 31) 36 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 31) 40 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 31) 44 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 31) 48 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 31) 52 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 31) 56 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 31) 60 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 31) 64 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 31) 68 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 31) 72 4 = true := by
  decide +kernel

theorem case6Block31CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 31) 76 1 = true := by
  decide +kernel

theorem case6Block31CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 4 4 case6Block31CoordChunk0 case6Block31CoordChunk1

theorem case6Block31CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 8 4 case6Block31CoordinatesPrefix8 case6Block31CoordChunk2

theorem case6Block31CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 12 4 case6Block31CoordinatesPrefix12 case6Block31CoordChunk3

theorem case6Block31CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 16 4 case6Block31CoordinatesPrefix16 case6Block31CoordChunk4

theorem case6Block31CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 20 4 case6Block31CoordinatesPrefix20 case6Block31CoordChunk5

theorem case6Block31CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 24 4 case6Block31CoordinatesPrefix24 case6Block31CoordChunk6

theorem case6Block31CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 28 4 case6Block31CoordinatesPrefix28 case6Block31CoordChunk7

theorem case6Block31CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 32 4 case6Block31CoordinatesPrefix32 case6Block31CoordChunk8

theorem case6Block31CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 36 4 case6Block31CoordinatesPrefix36 case6Block31CoordChunk9

theorem case6Block31CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 40 4 case6Block31CoordinatesPrefix40 case6Block31CoordChunk10

theorem case6Block31CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 44 4 case6Block31CoordinatesPrefix44 case6Block31CoordChunk11

theorem case6Block31CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 48 4 case6Block31CoordinatesPrefix48 case6Block31CoordChunk12

theorem case6Block31CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 52 4 case6Block31CoordinatesPrefix52 case6Block31CoordChunk13

theorem case6Block31CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 56 4 case6Block31CoordinatesPrefix56 case6Block31CoordChunk14

theorem case6Block31CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 60 4 case6Block31CoordinatesPrefix60 case6Block31CoordChunk15

theorem case6Block31CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 64 4 case6Block31CoordinatesPrefix64 case6Block31CoordChunk16

theorem case6Block31CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 68 4 case6Block31CoordinatesPrefix68 case6Block31CoordChunk17

theorem case6Block31CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 72 4 case6Block31CoordinatesPrefix72 case6Block31CoordChunk18

theorem case6Block31Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 76 1 case6Block31CoordinatesPrefix76 case6Block31CoordChunk19

theorem case6Block31CacheLength :
    (case6LookupBlock case6BlockCache 31).length = 77 := by decide

theorem case6BlockChunk31 : case6RangeCheck case6BlockOk 31 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 31 case6Block31CacheLength case6Block31Coordinates)

end Conjectures.Erdos.P931.FourThree
