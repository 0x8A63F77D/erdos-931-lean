module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block25CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 25) 4 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 25) 8 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 25) 12 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 25) 16 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 25) 20 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 25) 24 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 25) 28 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 25) 32 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 25) 36 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 25) 40 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 25) 44 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 25) 48 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 25) 52 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 25) 56 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 25) 60 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 25) 64 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 25) 68 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 25) 72 4 = true := by
  decide +kernel

theorem case6Block25CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 25) 76 1 = true := by
  decide +kernel

theorem case6Block25CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 4 4 case6Block25CoordChunk0 case6Block25CoordChunk1

theorem case6Block25CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 8 4 case6Block25CoordinatesPrefix8 case6Block25CoordChunk2

theorem case6Block25CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 12 4 case6Block25CoordinatesPrefix12 case6Block25CoordChunk3

theorem case6Block25CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 16 4 case6Block25CoordinatesPrefix16 case6Block25CoordChunk4

theorem case6Block25CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 20 4 case6Block25CoordinatesPrefix20 case6Block25CoordChunk5

theorem case6Block25CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 24 4 case6Block25CoordinatesPrefix24 case6Block25CoordChunk6

theorem case6Block25CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 28 4 case6Block25CoordinatesPrefix28 case6Block25CoordChunk7

theorem case6Block25CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 32 4 case6Block25CoordinatesPrefix32 case6Block25CoordChunk8

theorem case6Block25CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 36 4 case6Block25CoordinatesPrefix36 case6Block25CoordChunk9

theorem case6Block25CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 40 4 case6Block25CoordinatesPrefix40 case6Block25CoordChunk10

theorem case6Block25CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 44 4 case6Block25CoordinatesPrefix44 case6Block25CoordChunk11

theorem case6Block25CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 48 4 case6Block25CoordinatesPrefix48 case6Block25CoordChunk12

theorem case6Block25CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 52 4 case6Block25CoordinatesPrefix52 case6Block25CoordChunk13

theorem case6Block25CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 56 4 case6Block25CoordinatesPrefix56 case6Block25CoordChunk14

theorem case6Block25CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 60 4 case6Block25CoordinatesPrefix60 case6Block25CoordChunk15

theorem case6Block25CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 64 4 case6Block25CoordinatesPrefix64 case6Block25CoordChunk16

theorem case6Block25CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 68 4 case6Block25CoordinatesPrefix68 case6Block25CoordChunk17

theorem case6Block25CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 72 4 case6Block25CoordinatesPrefix72 case6Block25CoordChunk18

theorem case6Block25Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 76 1 case6Block25CoordinatesPrefix76 case6Block25CoordChunk19

theorem case6Block25CacheLength :
    (case6LookupBlock case6BlockCache 25).length = 77 := by decide

theorem case6BlockChunk25 : case6RangeCheck case6BlockOk 25 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 25 case6Block25CacheLength case6Block25Coordinates)

end Conjectures.Erdos.P931.FourThree
