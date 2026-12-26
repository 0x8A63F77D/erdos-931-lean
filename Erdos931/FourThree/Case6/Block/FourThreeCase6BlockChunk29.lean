module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block29CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 29) 4 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 29) 8 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 29) 12 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 29) 16 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 29) 20 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 29) 24 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 29) 28 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 29) 32 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 29) 36 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 29) 40 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 29) 44 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 29) 48 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 29) 52 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 29) 56 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 29) 60 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 29) 64 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 29) 68 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 29) 72 4 = true := by
  decide +kernel

theorem case6Block29CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 29) 76 1 = true := by
  decide +kernel

theorem case6Block29CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 4 4 case6Block29CoordChunk0 case6Block29CoordChunk1

theorem case6Block29CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 8 4 case6Block29CoordinatesPrefix8 case6Block29CoordChunk2

theorem case6Block29CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 12 4 case6Block29CoordinatesPrefix12 case6Block29CoordChunk3

theorem case6Block29CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 16 4 case6Block29CoordinatesPrefix16 case6Block29CoordChunk4

theorem case6Block29CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 20 4 case6Block29CoordinatesPrefix20 case6Block29CoordChunk5

theorem case6Block29CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 24 4 case6Block29CoordinatesPrefix24 case6Block29CoordChunk6

theorem case6Block29CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 28 4 case6Block29CoordinatesPrefix28 case6Block29CoordChunk7

theorem case6Block29CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 32 4 case6Block29CoordinatesPrefix32 case6Block29CoordChunk8

theorem case6Block29CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 36 4 case6Block29CoordinatesPrefix36 case6Block29CoordChunk9

theorem case6Block29CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 40 4 case6Block29CoordinatesPrefix40 case6Block29CoordChunk10

theorem case6Block29CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 44 4 case6Block29CoordinatesPrefix44 case6Block29CoordChunk11

theorem case6Block29CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 48 4 case6Block29CoordinatesPrefix48 case6Block29CoordChunk12

theorem case6Block29CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 52 4 case6Block29CoordinatesPrefix52 case6Block29CoordChunk13

theorem case6Block29CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 56 4 case6Block29CoordinatesPrefix56 case6Block29CoordChunk14

theorem case6Block29CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 60 4 case6Block29CoordinatesPrefix60 case6Block29CoordChunk15

theorem case6Block29CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 64 4 case6Block29CoordinatesPrefix64 case6Block29CoordChunk16

theorem case6Block29CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 68 4 case6Block29CoordinatesPrefix68 case6Block29CoordChunk17

theorem case6Block29CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 72 4 case6Block29CoordinatesPrefix72 case6Block29CoordChunk18

theorem case6Block29Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 76 1 case6Block29CoordinatesPrefix76 case6Block29CoordChunk19

theorem case6Block29CacheLength :
    (case6LookupBlock case6BlockCache 29).length = 77 := by decide

theorem case6BlockChunk29 : case6RangeCheck case6BlockOk 29 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 29 case6Block29CacheLength case6Block29Coordinates)

end Conjectures.Erdos.P931.FourThree
