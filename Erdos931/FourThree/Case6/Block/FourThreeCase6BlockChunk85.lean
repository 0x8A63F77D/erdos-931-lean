module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block85CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 85) 4 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 85) 8 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 85) 12 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 85) 16 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 85) 20 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 85) 24 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 85) 28 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 85) 32 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 85) 36 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 85) 40 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 85) 44 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 85) 48 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 85) 52 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 85) 56 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 85) 60 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 85) 64 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 85) 68 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 85) 72 4 = true := by
  decide +kernel

theorem case6Block85CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 85) 76 1 = true := by
  decide +kernel

theorem case6Block85CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 4 4 case6Block85CoordChunk0 case6Block85CoordChunk1

theorem case6Block85CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 8 4 case6Block85CoordinatesPrefix8 case6Block85CoordChunk2

theorem case6Block85CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 12 4 case6Block85CoordinatesPrefix12 case6Block85CoordChunk3

theorem case6Block85CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 16 4 case6Block85CoordinatesPrefix16 case6Block85CoordChunk4

theorem case6Block85CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 20 4 case6Block85CoordinatesPrefix20 case6Block85CoordChunk5

theorem case6Block85CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 24 4 case6Block85CoordinatesPrefix24 case6Block85CoordChunk6

theorem case6Block85CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 28 4 case6Block85CoordinatesPrefix28 case6Block85CoordChunk7

theorem case6Block85CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 32 4 case6Block85CoordinatesPrefix32 case6Block85CoordChunk8

theorem case6Block85CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 36 4 case6Block85CoordinatesPrefix36 case6Block85CoordChunk9

theorem case6Block85CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 40 4 case6Block85CoordinatesPrefix40 case6Block85CoordChunk10

theorem case6Block85CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 44 4 case6Block85CoordinatesPrefix44 case6Block85CoordChunk11

theorem case6Block85CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 48 4 case6Block85CoordinatesPrefix48 case6Block85CoordChunk12

theorem case6Block85CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 52 4 case6Block85CoordinatesPrefix52 case6Block85CoordChunk13

theorem case6Block85CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 56 4 case6Block85CoordinatesPrefix56 case6Block85CoordChunk14

theorem case6Block85CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 60 4 case6Block85CoordinatesPrefix60 case6Block85CoordChunk15

theorem case6Block85CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 64 4 case6Block85CoordinatesPrefix64 case6Block85CoordChunk16

theorem case6Block85CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 68 4 case6Block85CoordinatesPrefix68 case6Block85CoordChunk17

theorem case6Block85CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 72 4 case6Block85CoordinatesPrefix72 case6Block85CoordChunk18

theorem case6Block85Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 85) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 85) 0 76 1 case6Block85CoordinatesPrefix76 case6Block85CoordChunk19

theorem case6Block85CacheLength :
    (case6LookupBlock case6BlockCache 85).length = 77 := by decide

theorem case6BlockChunk85 : case6RangeCheck case6BlockOk 85 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 85 case6Block85CacheLength case6Block85Coordinates)

end Conjectures.Erdos.P931.FourThree
