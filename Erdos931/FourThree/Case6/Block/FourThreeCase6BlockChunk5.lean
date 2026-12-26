module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block5CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 5) 4 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 5) 8 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 5) 12 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 5) 16 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 5) 20 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 5) 24 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 5) 28 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 5) 32 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 5) 36 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 5) 40 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 5) 44 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 5) 48 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 5) 52 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 5) 56 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 5) 60 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 5) 64 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 5) 68 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 5) 72 4 = true := by
  decide +kernel

theorem case6Block5CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 5) 76 1 = true := by
  decide +kernel

theorem case6Block5CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 4 4 case6Block5CoordChunk0 case6Block5CoordChunk1

theorem case6Block5CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 8 4 case6Block5CoordinatesPrefix8 case6Block5CoordChunk2

theorem case6Block5CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 12 4 case6Block5CoordinatesPrefix12 case6Block5CoordChunk3

theorem case6Block5CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 16 4 case6Block5CoordinatesPrefix16 case6Block5CoordChunk4

theorem case6Block5CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 20 4 case6Block5CoordinatesPrefix20 case6Block5CoordChunk5

theorem case6Block5CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 24 4 case6Block5CoordinatesPrefix24 case6Block5CoordChunk6

theorem case6Block5CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 28 4 case6Block5CoordinatesPrefix28 case6Block5CoordChunk7

theorem case6Block5CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 32 4 case6Block5CoordinatesPrefix32 case6Block5CoordChunk8

theorem case6Block5CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 36 4 case6Block5CoordinatesPrefix36 case6Block5CoordChunk9

theorem case6Block5CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 40 4 case6Block5CoordinatesPrefix40 case6Block5CoordChunk10

theorem case6Block5CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 44 4 case6Block5CoordinatesPrefix44 case6Block5CoordChunk11

theorem case6Block5CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 48 4 case6Block5CoordinatesPrefix48 case6Block5CoordChunk12

theorem case6Block5CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 52 4 case6Block5CoordinatesPrefix52 case6Block5CoordChunk13

theorem case6Block5CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 56 4 case6Block5CoordinatesPrefix56 case6Block5CoordChunk14

theorem case6Block5CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 60 4 case6Block5CoordinatesPrefix60 case6Block5CoordChunk15

theorem case6Block5CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 64 4 case6Block5CoordinatesPrefix64 case6Block5CoordChunk16

theorem case6Block5CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 68 4 case6Block5CoordinatesPrefix68 case6Block5CoordChunk17

theorem case6Block5CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 72 4 case6Block5CoordinatesPrefix72 case6Block5CoordChunk18

theorem case6Block5Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 5) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 5) 0 76 1 case6Block5CoordinatesPrefix76 case6Block5CoordChunk19

theorem case6Block5CacheLength :
    (case6LookupBlock case6BlockCache 5).length = 77 := by decide

theorem case6BlockChunk5 : case6RangeCheck case6BlockOk 5 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 5 case6Block5CacheLength case6Block5Coordinates)

end Conjectures.Erdos.P931.FourThree
