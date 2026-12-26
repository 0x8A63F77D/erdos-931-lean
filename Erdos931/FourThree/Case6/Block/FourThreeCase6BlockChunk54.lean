module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block54CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 54) 4 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 54) 8 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 54) 12 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 54) 16 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 54) 20 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 54) 24 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 54) 28 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 54) 32 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 54) 36 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 54) 40 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 54) 44 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 54) 48 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 54) 52 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 54) 56 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 54) 60 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 54) 64 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 54) 68 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 54) 72 4 = true := by
  decide +kernel

theorem case6Block54CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 54) 76 1 = true := by
  decide +kernel

theorem case6Block54CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 4 4 case6Block54CoordChunk0 case6Block54CoordChunk1

theorem case6Block54CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 8 4 case6Block54CoordinatesPrefix8 case6Block54CoordChunk2

theorem case6Block54CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 12 4 case6Block54CoordinatesPrefix12 case6Block54CoordChunk3

theorem case6Block54CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 16 4 case6Block54CoordinatesPrefix16 case6Block54CoordChunk4

theorem case6Block54CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 20 4 case6Block54CoordinatesPrefix20 case6Block54CoordChunk5

theorem case6Block54CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 24 4 case6Block54CoordinatesPrefix24 case6Block54CoordChunk6

theorem case6Block54CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 28 4 case6Block54CoordinatesPrefix28 case6Block54CoordChunk7

theorem case6Block54CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 32 4 case6Block54CoordinatesPrefix32 case6Block54CoordChunk8

theorem case6Block54CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 36 4 case6Block54CoordinatesPrefix36 case6Block54CoordChunk9

theorem case6Block54CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 40 4 case6Block54CoordinatesPrefix40 case6Block54CoordChunk10

theorem case6Block54CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 44 4 case6Block54CoordinatesPrefix44 case6Block54CoordChunk11

theorem case6Block54CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 48 4 case6Block54CoordinatesPrefix48 case6Block54CoordChunk12

theorem case6Block54CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 52 4 case6Block54CoordinatesPrefix52 case6Block54CoordChunk13

theorem case6Block54CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 56 4 case6Block54CoordinatesPrefix56 case6Block54CoordChunk14

theorem case6Block54CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 60 4 case6Block54CoordinatesPrefix60 case6Block54CoordChunk15

theorem case6Block54CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 64 4 case6Block54CoordinatesPrefix64 case6Block54CoordChunk16

theorem case6Block54CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 68 4 case6Block54CoordinatesPrefix68 case6Block54CoordChunk17

theorem case6Block54CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 72 4 case6Block54CoordinatesPrefix72 case6Block54CoordChunk18

theorem case6Block54Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 54) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 54) 0 76 1 case6Block54CoordinatesPrefix76 case6Block54CoordChunk19

theorem case6Block54CacheLength :
    (case6LookupBlock case6BlockCache 54).length = 77 := by decide

theorem case6BlockChunk54 : case6RangeCheck case6BlockOk 54 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 54 case6Block54CacheLength case6Block54Coordinates)

end Conjectures.Erdos.P931.FourThree
