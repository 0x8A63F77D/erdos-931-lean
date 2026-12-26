module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block93CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 93) 4 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 93) 8 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 93) 12 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 93) 16 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 93) 20 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 93) 24 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 93) 28 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 93) 32 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 93) 36 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 93) 40 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 93) 44 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 93) 48 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 93) 52 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 93) 56 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 93) 60 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 93) 64 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 93) 68 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 93) 72 4 = true := by
  decide +kernel

theorem case6Block93CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 93) 76 1 = true := by
  decide +kernel

theorem case6Block93CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 4 4 case6Block93CoordChunk0 case6Block93CoordChunk1

theorem case6Block93CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 8 4 case6Block93CoordinatesPrefix8 case6Block93CoordChunk2

theorem case6Block93CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 12 4 case6Block93CoordinatesPrefix12 case6Block93CoordChunk3

theorem case6Block93CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 16 4 case6Block93CoordinatesPrefix16 case6Block93CoordChunk4

theorem case6Block93CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 20 4 case6Block93CoordinatesPrefix20 case6Block93CoordChunk5

theorem case6Block93CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 24 4 case6Block93CoordinatesPrefix24 case6Block93CoordChunk6

theorem case6Block93CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 28 4 case6Block93CoordinatesPrefix28 case6Block93CoordChunk7

theorem case6Block93CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 32 4 case6Block93CoordinatesPrefix32 case6Block93CoordChunk8

theorem case6Block93CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 36 4 case6Block93CoordinatesPrefix36 case6Block93CoordChunk9

theorem case6Block93CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 40 4 case6Block93CoordinatesPrefix40 case6Block93CoordChunk10

theorem case6Block93CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 44 4 case6Block93CoordinatesPrefix44 case6Block93CoordChunk11

theorem case6Block93CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 48 4 case6Block93CoordinatesPrefix48 case6Block93CoordChunk12

theorem case6Block93CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 52 4 case6Block93CoordinatesPrefix52 case6Block93CoordChunk13

theorem case6Block93CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 56 4 case6Block93CoordinatesPrefix56 case6Block93CoordChunk14

theorem case6Block93CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 60 4 case6Block93CoordinatesPrefix60 case6Block93CoordChunk15

theorem case6Block93CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 64 4 case6Block93CoordinatesPrefix64 case6Block93CoordChunk16

theorem case6Block93CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 68 4 case6Block93CoordinatesPrefix68 case6Block93CoordChunk17

theorem case6Block93CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 72 4 case6Block93CoordinatesPrefix72 case6Block93CoordChunk18

theorem case6Block93Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 93) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 93) 0 76 1 case6Block93CoordinatesPrefix76 case6Block93CoordChunk19

theorem case6Block93CacheLength :
    (case6LookupBlock case6BlockCache 93).length = 77 := by decide

theorem case6BlockChunk93 : case6RangeCheck case6BlockOk 93 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 93 case6Block93CacheLength case6Block93Coordinates)

end Conjectures.Erdos.P931.FourThree
