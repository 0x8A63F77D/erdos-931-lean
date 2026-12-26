module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block60CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 60) 4 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 60) 8 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 60) 12 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 60) 16 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 60) 20 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 60) 24 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 60) 28 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 60) 32 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 60) 36 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 60) 40 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 60) 44 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 60) 48 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 60) 52 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 60) 56 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 60) 60 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 60) 64 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 60) 68 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 60) 72 4 = true := by
  decide +kernel

theorem case6Block60CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 60) 76 1 = true := by
  decide +kernel

theorem case6Block60CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 4 4 case6Block60CoordChunk0 case6Block60CoordChunk1

theorem case6Block60CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 8 4 case6Block60CoordinatesPrefix8 case6Block60CoordChunk2

theorem case6Block60CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 12 4 case6Block60CoordinatesPrefix12 case6Block60CoordChunk3

theorem case6Block60CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 16 4 case6Block60CoordinatesPrefix16 case6Block60CoordChunk4

theorem case6Block60CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 20 4 case6Block60CoordinatesPrefix20 case6Block60CoordChunk5

theorem case6Block60CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 24 4 case6Block60CoordinatesPrefix24 case6Block60CoordChunk6

theorem case6Block60CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 28 4 case6Block60CoordinatesPrefix28 case6Block60CoordChunk7

theorem case6Block60CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 32 4 case6Block60CoordinatesPrefix32 case6Block60CoordChunk8

theorem case6Block60CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 36 4 case6Block60CoordinatesPrefix36 case6Block60CoordChunk9

theorem case6Block60CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 40 4 case6Block60CoordinatesPrefix40 case6Block60CoordChunk10

theorem case6Block60CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 44 4 case6Block60CoordinatesPrefix44 case6Block60CoordChunk11

theorem case6Block60CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 48 4 case6Block60CoordinatesPrefix48 case6Block60CoordChunk12

theorem case6Block60CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 52 4 case6Block60CoordinatesPrefix52 case6Block60CoordChunk13

theorem case6Block60CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 56 4 case6Block60CoordinatesPrefix56 case6Block60CoordChunk14

theorem case6Block60CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 60 4 case6Block60CoordinatesPrefix60 case6Block60CoordChunk15

theorem case6Block60CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 64 4 case6Block60CoordinatesPrefix64 case6Block60CoordChunk16

theorem case6Block60CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 68 4 case6Block60CoordinatesPrefix68 case6Block60CoordChunk17

theorem case6Block60CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 72 4 case6Block60CoordinatesPrefix72 case6Block60CoordChunk18

theorem case6Block60Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 60) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 60) 0 76 1 case6Block60CoordinatesPrefix76 case6Block60CoordChunk19

theorem case6Block60CacheLength :
    (case6LookupBlock case6BlockCache 60).length = 77 := by decide

theorem case6BlockChunk60 : case6RangeCheck case6BlockOk 60 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 60 case6Block60CacheLength case6Block60Coordinates)

end Conjectures.Erdos.P931.FourThree
