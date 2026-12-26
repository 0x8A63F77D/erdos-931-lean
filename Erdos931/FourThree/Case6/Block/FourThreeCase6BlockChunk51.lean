module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block51CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 51) 4 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 51) 8 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 51) 12 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 51) 16 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 51) 20 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 51) 24 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 51) 28 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 51) 32 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 51) 36 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 51) 40 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 51) 44 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 51) 48 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 51) 52 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 51) 56 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 51) 60 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 51) 64 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 51) 68 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 51) 72 4 = true := by
  decide +kernel

theorem case6Block51CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 51) 76 1 = true := by
  decide +kernel

theorem case6Block51CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 4 4 case6Block51CoordChunk0 case6Block51CoordChunk1

theorem case6Block51CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 8 4 case6Block51CoordinatesPrefix8 case6Block51CoordChunk2

theorem case6Block51CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 12 4 case6Block51CoordinatesPrefix12 case6Block51CoordChunk3

theorem case6Block51CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 16 4 case6Block51CoordinatesPrefix16 case6Block51CoordChunk4

theorem case6Block51CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 20 4 case6Block51CoordinatesPrefix20 case6Block51CoordChunk5

theorem case6Block51CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 24 4 case6Block51CoordinatesPrefix24 case6Block51CoordChunk6

theorem case6Block51CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 28 4 case6Block51CoordinatesPrefix28 case6Block51CoordChunk7

theorem case6Block51CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 32 4 case6Block51CoordinatesPrefix32 case6Block51CoordChunk8

theorem case6Block51CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 36 4 case6Block51CoordinatesPrefix36 case6Block51CoordChunk9

theorem case6Block51CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 40 4 case6Block51CoordinatesPrefix40 case6Block51CoordChunk10

theorem case6Block51CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 44 4 case6Block51CoordinatesPrefix44 case6Block51CoordChunk11

theorem case6Block51CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 48 4 case6Block51CoordinatesPrefix48 case6Block51CoordChunk12

theorem case6Block51CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 52 4 case6Block51CoordinatesPrefix52 case6Block51CoordChunk13

theorem case6Block51CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 56 4 case6Block51CoordinatesPrefix56 case6Block51CoordChunk14

theorem case6Block51CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 60 4 case6Block51CoordinatesPrefix60 case6Block51CoordChunk15

theorem case6Block51CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 64 4 case6Block51CoordinatesPrefix64 case6Block51CoordChunk16

theorem case6Block51CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 68 4 case6Block51CoordinatesPrefix68 case6Block51CoordChunk17

theorem case6Block51CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 72 4 case6Block51CoordinatesPrefix72 case6Block51CoordChunk18

theorem case6Block51Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 51) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 51) 0 76 1 case6Block51CoordinatesPrefix76 case6Block51CoordChunk19

theorem case6Block51CacheLength :
    (case6LookupBlock case6BlockCache 51).length = 77 := by decide

theorem case6BlockChunk51 : case6RangeCheck case6BlockOk 51 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 51 case6Block51CacheLength case6Block51Coordinates)

end Conjectures.Erdos.P931.FourThree
