module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block61CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 61) 4 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 61) 8 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 61) 12 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 61) 16 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 61) 20 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 61) 24 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 61) 28 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 61) 32 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 61) 36 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 61) 40 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 61) 44 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 61) 48 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 61) 52 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 61) 56 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 61) 60 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 61) 64 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 61) 68 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 61) 72 4 = true := by
  decide +kernel

theorem case6Block61CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 61) 76 1 = true := by
  decide +kernel

theorem case6Block61CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 4 4 case6Block61CoordChunk0 case6Block61CoordChunk1

theorem case6Block61CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 8 4 case6Block61CoordinatesPrefix8 case6Block61CoordChunk2

theorem case6Block61CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 12 4 case6Block61CoordinatesPrefix12 case6Block61CoordChunk3

theorem case6Block61CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 16 4 case6Block61CoordinatesPrefix16 case6Block61CoordChunk4

theorem case6Block61CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 20 4 case6Block61CoordinatesPrefix20 case6Block61CoordChunk5

theorem case6Block61CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 24 4 case6Block61CoordinatesPrefix24 case6Block61CoordChunk6

theorem case6Block61CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 28 4 case6Block61CoordinatesPrefix28 case6Block61CoordChunk7

theorem case6Block61CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 32 4 case6Block61CoordinatesPrefix32 case6Block61CoordChunk8

theorem case6Block61CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 36 4 case6Block61CoordinatesPrefix36 case6Block61CoordChunk9

theorem case6Block61CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 40 4 case6Block61CoordinatesPrefix40 case6Block61CoordChunk10

theorem case6Block61CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 44 4 case6Block61CoordinatesPrefix44 case6Block61CoordChunk11

theorem case6Block61CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 48 4 case6Block61CoordinatesPrefix48 case6Block61CoordChunk12

theorem case6Block61CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 52 4 case6Block61CoordinatesPrefix52 case6Block61CoordChunk13

theorem case6Block61CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 56 4 case6Block61CoordinatesPrefix56 case6Block61CoordChunk14

theorem case6Block61CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 60 4 case6Block61CoordinatesPrefix60 case6Block61CoordChunk15

theorem case6Block61CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 64 4 case6Block61CoordinatesPrefix64 case6Block61CoordChunk16

theorem case6Block61CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 68 4 case6Block61CoordinatesPrefix68 case6Block61CoordChunk17

theorem case6Block61CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 72 4 case6Block61CoordinatesPrefix72 case6Block61CoordChunk18

theorem case6Block61Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 61) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 61) 0 76 1 case6Block61CoordinatesPrefix76 case6Block61CoordChunk19

theorem case6Block61CacheLength :
    (case6LookupBlock case6BlockCache 61).length = 77 := by decide

theorem case6BlockChunk61 : case6RangeCheck case6BlockOk 61 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 61 case6Block61CacheLength case6Block61Coordinates)

end Conjectures.Erdos.P931.FourThree
