module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block1CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 1) 4 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 1) 8 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 1) 12 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 1) 16 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 1) 20 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 1) 24 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 1) 28 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 1) 32 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 1) 36 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 1) 40 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 1) 44 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 1) 48 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 1) 52 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 1) 56 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 1) 60 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 1) 64 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 1) 68 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 1) 72 4 = true := by
  decide +kernel

theorem case6Block1CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 1) 76 1 = true := by
  decide +kernel

theorem case6Block1CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 4 4 case6Block1CoordChunk0 case6Block1CoordChunk1

theorem case6Block1CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 8 4 case6Block1CoordinatesPrefix8 case6Block1CoordChunk2

theorem case6Block1CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 12 4 case6Block1CoordinatesPrefix12 case6Block1CoordChunk3

theorem case6Block1CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 16 4 case6Block1CoordinatesPrefix16 case6Block1CoordChunk4

theorem case6Block1CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 20 4 case6Block1CoordinatesPrefix20 case6Block1CoordChunk5

theorem case6Block1CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 24 4 case6Block1CoordinatesPrefix24 case6Block1CoordChunk6

theorem case6Block1CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 28 4 case6Block1CoordinatesPrefix28 case6Block1CoordChunk7

theorem case6Block1CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 32 4 case6Block1CoordinatesPrefix32 case6Block1CoordChunk8

theorem case6Block1CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 36 4 case6Block1CoordinatesPrefix36 case6Block1CoordChunk9

theorem case6Block1CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 40 4 case6Block1CoordinatesPrefix40 case6Block1CoordChunk10

theorem case6Block1CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 44 4 case6Block1CoordinatesPrefix44 case6Block1CoordChunk11

theorem case6Block1CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 48 4 case6Block1CoordinatesPrefix48 case6Block1CoordChunk12

theorem case6Block1CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 52 4 case6Block1CoordinatesPrefix52 case6Block1CoordChunk13

theorem case6Block1CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 56 4 case6Block1CoordinatesPrefix56 case6Block1CoordChunk14

theorem case6Block1CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 60 4 case6Block1CoordinatesPrefix60 case6Block1CoordChunk15

theorem case6Block1CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 64 4 case6Block1CoordinatesPrefix64 case6Block1CoordChunk16

theorem case6Block1CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 68 4 case6Block1CoordinatesPrefix68 case6Block1CoordChunk17

theorem case6Block1CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 72 4 case6Block1CoordinatesPrefix72 case6Block1CoordChunk18

theorem case6Block1Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 1) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 1) 0 76 1 case6Block1CoordinatesPrefix76 case6Block1CoordChunk19

theorem case6Block1CacheLength :
    (case6LookupBlock case6BlockCache 1).length = 77 := by decide

theorem case6BlockChunk1 : case6RangeCheck case6BlockOk 1 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 1 case6Block1CacheLength case6Block1Coordinates)

end Conjectures.Erdos.P931.FourThree
