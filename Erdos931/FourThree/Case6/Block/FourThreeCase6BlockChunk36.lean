module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block36CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 36) 4 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 36) 8 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 36) 12 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 36) 16 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 36) 20 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 36) 24 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 36) 28 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 36) 32 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 36) 36 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 36) 40 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 36) 44 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 36) 48 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 36) 52 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 36) 56 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 36) 60 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 36) 64 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 36) 68 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 36) 72 4 = true := by
  decide +kernel

theorem case6Block36CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 36) 76 1 = true := by
  decide +kernel

theorem case6Block36CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 4 4 case6Block36CoordChunk0 case6Block36CoordChunk1

theorem case6Block36CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 8 4 case6Block36CoordinatesPrefix8 case6Block36CoordChunk2

theorem case6Block36CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 12 4 case6Block36CoordinatesPrefix12 case6Block36CoordChunk3

theorem case6Block36CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 16 4 case6Block36CoordinatesPrefix16 case6Block36CoordChunk4

theorem case6Block36CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 20 4 case6Block36CoordinatesPrefix20 case6Block36CoordChunk5

theorem case6Block36CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 24 4 case6Block36CoordinatesPrefix24 case6Block36CoordChunk6

theorem case6Block36CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 28 4 case6Block36CoordinatesPrefix28 case6Block36CoordChunk7

theorem case6Block36CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 32 4 case6Block36CoordinatesPrefix32 case6Block36CoordChunk8

theorem case6Block36CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 36 4 case6Block36CoordinatesPrefix36 case6Block36CoordChunk9

theorem case6Block36CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 40 4 case6Block36CoordinatesPrefix40 case6Block36CoordChunk10

theorem case6Block36CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 44 4 case6Block36CoordinatesPrefix44 case6Block36CoordChunk11

theorem case6Block36CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 48 4 case6Block36CoordinatesPrefix48 case6Block36CoordChunk12

theorem case6Block36CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 52 4 case6Block36CoordinatesPrefix52 case6Block36CoordChunk13

theorem case6Block36CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 56 4 case6Block36CoordinatesPrefix56 case6Block36CoordChunk14

theorem case6Block36CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 60 4 case6Block36CoordinatesPrefix60 case6Block36CoordChunk15

theorem case6Block36CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 64 4 case6Block36CoordinatesPrefix64 case6Block36CoordChunk16

theorem case6Block36CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 68 4 case6Block36CoordinatesPrefix68 case6Block36CoordChunk17

theorem case6Block36CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 72 4 case6Block36CoordinatesPrefix72 case6Block36CoordChunk18

theorem case6Block36Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 76 1 case6Block36CoordinatesPrefix76 case6Block36CoordChunk19

theorem case6Block36CacheLength :
    (case6LookupBlock case6BlockCache 36).length = 77 := by decide

theorem case6BlockChunk36 : case6RangeCheck case6BlockOk 36 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 36 case6Block36CacheLength case6Block36Coordinates)

end Conjectures.Erdos.P931.FourThree
