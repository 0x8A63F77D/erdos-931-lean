module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block77CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 77) 4 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 77) 8 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 77) 12 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 77) 16 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 77) 20 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 77) 24 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 77) 28 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 77) 32 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 77) 36 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 77) 40 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 77) 44 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 77) 48 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 77) 52 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 77) 56 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 77) 60 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 77) 64 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 77) 68 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 77) 72 4 = true := by
  decide +kernel

theorem case6Block77CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 77) 76 1 = true := by
  decide +kernel

theorem case6Block77CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 4 4 case6Block77CoordChunk0 case6Block77CoordChunk1

theorem case6Block77CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 8 4 case6Block77CoordinatesPrefix8 case6Block77CoordChunk2

theorem case6Block77CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 12 4 case6Block77CoordinatesPrefix12 case6Block77CoordChunk3

theorem case6Block77CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 16 4 case6Block77CoordinatesPrefix16 case6Block77CoordChunk4

theorem case6Block77CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 20 4 case6Block77CoordinatesPrefix20 case6Block77CoordChunk5

theorem case6Block77CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 24 4 case6Block77CoordinatesPrefix24 case6Block77CoordChunk6

theorem case6Block77CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 28 4 case6Block77CoordinatesPrefix28 case6Block77CoordChunk7

theorem case6Block77CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 32 4 case6Block77CoordinatesPrefix32 case6Block77CoordChunk8

theorem case6Block77CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 36 4 case6Block77CoordinatesPrefix36 case6Block77CoordChunk9

theorem case6Block77CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 40 4 case6Block77CoordinatesPrefix40 case6Block77CoordChunk10

theorem case6Block77CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 44 4 case6Block77CoordinatesPrefix44 case6Block77CoordChunk11

theorem case6Block77CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 48 4 case6Block77CoordinatesPrefix48 case6Block77CoordChunk12

theorem case6Block77CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 52 4 case6Block77CoordinatesPrefix52 case6Block77CoordChunk13

theorem case6Block77CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 56 4 case6Block77CoordinatesPrefix56 case6Block77CoordChunk14

theorem case6Block77CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 60 4 case6Block77CoordinatesPrefix60 case6Block77CoordChunk15

theorem case6Block77CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 64 4 case6Block77CoordinatesPrefix64 case6Block77CoordChunk16

theorem case6Block77CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 68 4 case6Block77CoordinatesPrefix68 case6Block77CoordChunk17

theorem case6Block77CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 72 4 case6Block77CoordinatesPrefix72 case6Block77CoordChunk18

theorem case6Block77Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 76 1 case6Block77CoordinatesPrefix76 case6Block77CoordChunk19

theorem case6Block77CacheLength :
    (case6LookupBlock case6BlockCache 77).length = 77 := by decide

theorem case6BlockChunk77 : case6RangeCheck case6BlockOk 77 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 77 case6Block77CacheLength case6Block77Coordinates)

end Conjectures.Erdos.P931.FourThree
