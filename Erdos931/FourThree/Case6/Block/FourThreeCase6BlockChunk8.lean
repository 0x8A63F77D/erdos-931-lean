module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block8CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 8) 4 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 8) 8 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 8) 12 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 8) 16 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 8) 20 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 8) 24 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 8) 28 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 8) 32 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 8) 36 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 8) 40 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 8) 44 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 8) 48 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 8) 52 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 8) 56 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 8) 60 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 8) 64 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 8) 68 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 8) 72 4 = true := by
  decide +kernel

theorem case6Block8CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 8) 76 1 = true := by
  decide +kernel

theorem case6Block8CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 4 4 case6Block8CoordChunk0 case6Block8CoordChunk1

theorem case6Block8CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 8 4 case6Block8CoordinatesPrefix8 case6Block8CoordChunk2

theorem case6Block8CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 12 4 case6Block8CoordinatesPrefix12 case6Block8CoordChunk3

theorem case6Block8CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 16 4 case6Block8CoordinatesPrefix16 case6Block8CoordChunk4

theorem case6Block8CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 20 4 case6Block8CoordinatesPrefix20 case6Block8CoordChunk5

theorem case6Block8CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 24 4 case6Block8CoordinatesPrefix24 case6Block8CoordChunk6

theorem case6Block8CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 28 4 case6Block8CoordinatesPrefix28 case6Block8CoordChunk7

theorem case6Block8CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 32 4 case6Block8CoordinatesPrefix32 case6Block8CoordChunk8

theorem case6Block8CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 36 4 case6Block8CoordinatesPrefix36 case6Block8CoordChunk9

theorem case6Block8CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 40 4 case6Block8CoordinatesPrefix40 case6Block8CoordChunk10

theorem case6Block8CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 44 4 case6Block8CoordinatesPrefix44 case6Block8CoordChunk11

theorem case6Block8CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 48 4 case6Block8CoordinatesPrefix48 case6Block8CoordChunk12

theorem case6Block8CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 52 4 case6Block8CoordinatesPrefix52 case6Block8CoordChunk13

theorem case6Block8CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 56 4 case6Block8CoordinatesPrefix56 case6Block8CoordChunk14

theorem case6Block8CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 60 4 case6Block8CoordinatesPrefix60 case6Block8CoordChunk15

theorem case6Block8CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 64 4 case6Block8CoordinatesPrefix64 case6Block8CoordChunk16

theorem case6Block8CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 68 4 case6Block8CoordinatesPrefix68 case6Block8CoordChunk17

theorem case6Block8CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 72 4 case6Block8CoordinatesPrefix72 case6Block8CoordChunk18

theorem case6Block8Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 8) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 8) 0 76 1 case6Block8CoordinatesPrefix76 case6Block8CoordChunk19

theorem case6Block8CacheLength :
    (case6LookupBlock case6BlockCache 8).length = 77 := by decide

theorem case6BlockChunk8 : case6RangeCheck case6BlockOk 8 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 8 case6Block8CacheLength case6Block8Coordinates)

end Conjectures.Erdos.P931.FourThree
