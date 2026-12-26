module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block49CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 49) 4 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 49) 8 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 49) 12 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 49) 16 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 49) 20 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 49) 24 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 49) 28 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 49) 32 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 49) 36 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 49) 40 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 49) 44 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 49) 48 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 49) 52 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 49) 56 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 49) 60 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 49) 64 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 49) 68 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 49) 72 4 = true := by
  decide +kernel

theorem case6Block49CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 49) 76 1 = true := by
  decide +kernel

theorem case6Block49CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 4 4 case6Block49CoordChunk0 case6Block49CoordChunk1

theorem case6Block49CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 8 4 case6Block49CoordinatesPrefix8 case6Block49CoordChunk2

theorem case6Block49CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 12 4 case6Block49CoordinatesPrefix12 case6Block49CoordChunk3

theorem case6Block49CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 16 4 case6Block49CoordinatesPrefix16 case6Block49CoordChunk4

theorem case6Block49CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 20 4 case6Block49CoordinatesPrefix20 case6Block49CoordChunk5

theorem case6Block49CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 24 4 case6Block49CoordinatesPrefix24 case6Block49CoordChunk6

theorem case6Block49CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 28 4 case6Block49CoordinatesPrefix28 case6Block49CoordChunk7

theorem case6Block49CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 32 4 case6Block49CoordinatesPrefix32 case6Block49CoordChunk8

theorem case6Block49CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 36 4 case6Block49CoordinatesPrefix36 case6Block49CoordChunk9

theorem case6Block49CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 40 4 case6Block49CoordinatesPrefix40 case6Block49CoordChunk10

theorem case6Block49CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 44 4 case6Block49CoordinatesPrefix44 case6Block49CoordChunk11

theorem case6Block49CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 48 4 case6Block49CoordinatesPrefix48 case6Block49CoordChunk12

theorem case6Block49CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 52 4 case6Block49CoordinatesPrefix52 case6Block49CoordChunk13

theorem case6Block49CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 56 4 case6Block49CoordinatesPrefix56 case6Block49CoordChunk14

theorem case6Block49CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 60 4 case6Block49CoordinatesPrefix60 case6Block49CoordChunk15

theorem case6Block49CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 64 4 case6Block49CoordinatesPrefix64 case6Block49CoordChunk16

theorem case6Block49CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 68 4 case6Block49CoordinatesPrefix68 case6Block49CoordChunk17

theorem case6Block49CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 72 4 case6Block49CoordinatesPrefix72 case6Block49CoordChunk18

theorem case6Block49Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 49) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 49) 0 76 1 case6Block49CoordinatesPrefix76 case6Block49CoordChunk19

theorem case6Block49CacheLength :
    (case6LookupBlock case6BlockCache 49).length = 77 := by decide

theorem case6BlockChunk49 : case6RangeCheck case6BlockOk 49 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 49 case6Block49CacheLength case6Block49Coordinates)

end Conjectures.Erdos.P931.FourThree
