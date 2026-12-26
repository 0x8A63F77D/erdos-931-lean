module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block52CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 52) 4 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 52) 8 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 52) 12 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 52) 16 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 52) 20 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 52) 24 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 52) 28 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 52) 32 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 52) 36 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 52) 40 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 52) 44 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 52) 48 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 52) 52 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 52) 56 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 52) 60 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 52) 64 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 52) 68 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 52) 72 4 = true := by
  decide +kernel

theorem case6Block52CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 52) 76 1 = true := by
  decide +kernel

theorem case6Block52CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 4 4 case6Block52CoordChunk0 case6Block52CoordChunk1

theorem case6Block52CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 8 4 case6Block52CoordinatesPrefix8 case6Block52CoordChunk2

theorem case6Block52CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 12 4 case6Block52CoordinatesPrefix12 case6Block52CoordChunk3

theorem case6Block52CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 16 4 case6Block52CoordinatesPrefix16 case6Block52CoordChunk4

theorem case6Block52CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 20 4 case6Block52CoordinatesPrefix20 case6Block52CoordChunk5

theorem case6Block52CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 24 4 case6Block52CoordinatesPrefix24 case6Block52CoordChunk6

theorem case6Block52CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 28 4 case6Block52CoordinatesPrefix28 case6Block52CoordChunk7

theorem case6Block52CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 32 4 case6Block52CoordinatesPrefix32 case6Block52CoordChunk8

theorem case6Block52CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 36 4 case6Block52CoordinatesPrefix36 case6Block52CoordChunk9

theorem case6Block52CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 40 4 case6Block52CoordinatesPrefix40 case6Block52CoordChunk10

theorem case6Block52CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 44 4 case6Block52CoordinatesPrefix44 case6Block52CoordChunk11

theorem case6Block52CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 48 4 case6Block52CoordinatesPrefix48 case6Block52CoordChunk12

theorem case6Block52CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 52 4 case6Block52CoordinatesPrefix52 case6Block52CoordChunk13

theorem case6Block52CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 56 4 case6Block52CoordinatesPrefix56 case6Block52CoordChunk14

theorem case6Block52CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 60 4 case6Block52CoordinatesPrefix60 case6Block52CoordChunk15

theorem case6Block52CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 64 4 case6Block52CoordinatesPrefix64 case6Block52CoordChunk16

theorem case6Block52CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 68 4 case6Block52CoordinatesPrefix68 case6Block52CoordChunk17

theorem case6Block52CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 72 4 case6Block52CoordinatesPrefix72 case6Block52CoordChunk18

theorem case6Block52Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 52) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 52) 0 76 1 case6Block52CoordinatesPrefix76 case6Block52CoordChunk19

theorem case6Block52CacheLength :
    (case6LookupBlock case6BlockCache 52).length = 77 := by decide

theorem case6BlockChunk52 : case6RangeCheck case6BlockOk 52 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 52 case6Block52CacheLength case6Block52Coordinates)

end Conjectures.Erdos.P931.FourThree
