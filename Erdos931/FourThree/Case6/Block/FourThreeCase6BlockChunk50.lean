module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block50CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 50) 4 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 50) 8 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 50) 12 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 50) 16 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 50) 20 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 50) 24 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 50) 28 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 50) 32 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 50) 36 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 50) 40 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 50) 44 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 50) 48 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 50) 52 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 50) 56 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 50) 60 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 50) 64 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 50) 68 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 50) 72 4 = true := by
  decide +kernel

theorem case6Block50CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 50) 76 1 = true := by
  decide +kernel

theorem case6Block50CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 4 4 case6Block50CoordChunk0 case6Block50CoordChunk1

theorem case6Block50CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 8 4 case6Block50CoordinatesPrefix8 case6Block50CoordChunk2

theorem case6Block50CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 12 4 case6Block50CoordinatesPrefix12 case6Block50CoordChunk3

theorem case6Block50CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 16 4 case6Block50CoordinatesPrefix16 case6Block50CoordChunk4

theorem case6Block50CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 20 4 case6Block50CoordinatesPrefix20 case6Block50CoordChunk5

theorem case6Block50CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 24 4 case6Block50CoordinatesPrefix24 case6Block50CoordChunk6

theorem case6Block50CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 28 4 case6Block50CoordinatesPrefix28 case6Block50CoordChunk7

theorem case6Block50CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 32 4 case6Block50CoordinatesPrefix32 case6Block50CoordChunk8

theorem case6Block50CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 36 4 case6Block50CoordinatesPrefix36 case6Block50CoordChunk9

theorem case6Block50CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 40 4 case6Block50CoordinatesPrefix40 case6Block50CoordChunk10

theorem case6Block50CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 44 4 case6Block50CoordinatesPrefix44 case6Block50CoordChunk11

theorem case6Block50CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 48 4 case6Block50CoordinatesPrefix48 case6Block50CoordChunk12

theorem case6Block50CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 52 4 case6Block50CoordinatesPrefix52 case6Block50CoordChunk13

theorem case6Block50CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 56 4 case6Block50CoordinatesPrefix56 case6Block50CoordChunk14

theorem case6Block50CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 60 4 case6Block50CoordinatesPrefix60 case6Block50CoordChunk15

theorem case6Block50CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 64 4 case6Block50CoordinatesPrefix64 case6Block50CoordChunk16

theorem case6Block50CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 68 4 case6Block50CoordinatesPrefix68 case6Block50CoordChunk17

theorem case6Block50CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 72 4 case6Block50CoordinatesPrefix72 case6Block50CoordChunk18

theorem case6Block50Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 50) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 50) 0 76 1 case6Block50CoordinatesPrefix76 case6Block50CoordChunk19

theorem case6Block50CacheLength :
    (case6LookupBlock case6BlockCache 50).length = 77 := by decide

theorem case6BlockChunk50 : case6RangeCheck case6BlockOk 50 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 50 case6Block50CacheLength case6Block50Coordinates)

end Conjectures.Erdos.P931.FourThree
