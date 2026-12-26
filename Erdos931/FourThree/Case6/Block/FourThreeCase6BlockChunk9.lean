module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block9CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 9) 4 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 9) 8 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 9) 12 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 9) 16 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 9) 20 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 9) 24 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 9) 28 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 9) 32 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 9) 36 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 9) 40 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 9) 44 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 9) 48 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 9) 52 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 9) 56 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 9) 60 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 9) 64 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 9) 68 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 9) 72 4 = true := by
  decide +kernel

theorem case6Block9CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 9) 76 1 = true := by
  decide +kernel

theorem case6Block9CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 4 4 case6Block9CoordChunk0 case6Block9CoordChunk1

theorem case6Block9CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 8 4 case6Block9CoordinatesPrefix8 case6Block9CoordChunk2

theorem case6Block9CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 12 4 case6Block9CoordinatesPrefix12 case6Block9CoordChunk3

theorem case6Block9CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 16 4 case6Block9CoordinatesPrefix16 case6Block9CoordChunk4

theorem case6Block9CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 20 4 case6Block9CoordinatesPrefix20 case6Block9CoordChunk5

theorem case6Block9CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 24 4 case6Block9CoordinatesPrefix24 case6Block9CoordChunk6

theorem case6Block9CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 28 4 case6Block9CoordinatesPrefix28 case6Block9CoordChunk7

theorem case6Block9CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 32 4 case6Block9CoordinatesPrefix32 case6Block9CoordChunk8

theorem case6Block9CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 36 4 case6Block9CoordinatesPrefix36 case6Block9CoordChunk9

theorem case6Block9CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 40 4 case6Block9CoordinatesPrefix40 case6Block9CoordChunk10

theorem case6Block9CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 44 4 case6Block9CoordinatesPrefix44 case6Block9CoordChunk11

theorem case6Block9CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 48 4 case6Block9CoordinatesPrefix48 case6Block9CoordChunk12

theorem case6Block9CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 52 4 case6Block9CoordinatesPrefix52 case6Block9CoordChunk13

theorem case6Block9CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 56 4 case6Block9CoordinatesPrefix56 case6Block9CoordChunk14

theorem case6Block9CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 60 4 case6Block9CoordinatesPrefix60 case6Block9CoordChunk15

theorem case6Block9CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 64 4 case6Block9CoordinatesPrefix64 case6Block9CoordChunk16

theorem case6Block9CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 68 4 case6Block9CoordinatesPrefix68 case6Block9CoordChunk17

theorem case6Block9CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 72 4 case6Block9CoordinatesPrefix72 case6Block9CoordChunk18

theorem case6Block9Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 9) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 9) 0 76 1 case6Block9CoordinatesPrefix76 case6Block9CoordChunk19

theorem case6Block9CacheLength :
    (case6LookupBlock case6BlockCache 9).length = 77 := by decide

theorem case6BlockChunk9 : case6RangeCheck case6BlockOk 9 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 9 case6Block9CacheLength case6Block9Coordinates)

end Conjectures.Erdos.P931.FourThree
