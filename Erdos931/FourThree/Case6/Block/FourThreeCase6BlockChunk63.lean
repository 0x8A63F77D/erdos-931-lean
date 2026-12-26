module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block63CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 63) 4 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 63) 8 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 63) 12 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 63) 16 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 63) 20 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 63) 24 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 63) 28 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 63) 32 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 63) 36 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 63) 40 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 63) 44 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 63) 48 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 63) 52 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 63) 56 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 63) 60 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 63) 64 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 63) 68 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 63) 72 4 = true := by
  decide +kernel

theorem case6Block63CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 63) 76 1 = true := by
  decide +kernel

theorem case6Block63CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 4 4 case6Block63CoordChunk0 case6Block63CoordChunk1

theorem case6Block63CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 8 4 case6Block63CoordinatesPrefix8 case6Block63CoordChunk2

theorem case6Block63CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 12 4 case6Block63CoordinatesPrefix12 case6Block63CoordChunk3

theorem case6Block63CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 16 4 case6Block63CoordinatesPrefix16 case6Block63CoordChunk4

theorem case6Block63CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 20 4 case6Block63CoordinatesPrefix20 case6Block63CoordChunk5

theorem case6Block63CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 24 4 case6Block63CoordinatesPrefix24 case6Block63CoordChunk6

theorem case6Block63CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 28 4 case6Block63CoordinatesPrefix28 case6Block63CoordChunk7

theorem case6Block63CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 32 4 case6Block63CoordinatesPrefix32 case6Block63CoordChunk8

theorem case6Block63CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 36 4 case6Block63CoordinatesPrefix36 case6Block63CoordChunk9

theorem case6Block63CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 40 4 case6Block63CoordinatesPrefix40 case6Block63CoordChunk10

theorem case6Block63CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 44 4 case6Block63CoordinatesPrefix44 case6Block63CoordChunk11

theorem case6Block63CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 48 4 case6Block63CoordinatesPrefix48 case6Block63CoordChunk12

theorem case6Block63CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 52 4 case6Block63CoordinatesPrefix52 case6Block63CoordChunk13

theorem case6Block63CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 56 4 case6Block63CoordinatesPrefix56 case6Block63CoordChunk14

theorem case6Block63CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 60 4 case6Block63CoordinatesPrefix60 case6Block63CoordChunk15

theorem case6Block63CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 64 4 case6Block63CoordinatesPrefix64 case6Block63CoordChunk16

theorem case6Block63CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 68 4 case6Block63CoordinatesPrefix68 case6Block63CoordChunk17

theorem case6Block63CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 72 4 case6Block63CoordinatesPrefix72 case6Block63CoordChunk18

theorem case6Block63Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 63) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 63) 0 76 1 case6Block63CoordinatesPrefix76 case6Block63CoordChunk19

theorem case6Block63CacheLength :
    (case6LookupBlock case6BlockCache 63).length = 77 := by decide

theorem case6BlockChunk63 : case6RangeCheck case6BlockOk 63 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 63 case6Block63CacheLength case6Block63Coordinates)

end Conjectures.Erdos.P931.FourThree
