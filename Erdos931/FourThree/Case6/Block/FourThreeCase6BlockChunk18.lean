module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block18CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 18) 4 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 18) 8 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 18) 12 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 18) 16 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 18) 20 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 18) 24 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 18) 28 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 18) 32 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 18) 36 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 18) 40 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 18) 44 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 18) 48 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 18) 52 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 18) 56 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 18) 60 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 18) 64 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 18) 68 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 18) 72 4 = true := by
  decide +kernel

theorem case6Block18CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 18) 76 1 = true := by
  decide +kernel

theorem case6Block18CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 4 4 case6Block18CoordChunk0 case6Block18CoordChunk1

theorem case6Block18CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 8 4 case6Block18CoordinatesPrefix8 case6Block18CoordChunk2

theorem case6Block18CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 12 4 case6Block18CoordinatesPrefix12 case6Block18CoordChunk3

theorem case6Block18CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 16 4 case6Block18CoordinatesPrefix16 case6Block18CoordChunk4

theorem case6Block18CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 20 4 case6Block18CoordinatesPrefix20 case6Block18CoordChunk5

theorem case6Block18CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 24 4 case6Block18CoordinatesPrefix24 case6Block18CoordChunk6

theorem case6Block18CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 28 4 case6Block18CoordinatesPrefix28 case6Block18CoordChunk7

theorem case6Block18CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 32 4 case6Block18CoordinatesPrefix32 case6Block18CoordChunk8

theorem case6Block18CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 36 4 case6Block18CoordinatesPrefix36 case6Block18CoordChunk9

theorem case6Block18CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 40 4 case6Block18CoordinatesPrefix40 case6Block18CoordChunk10

theorem case6Block18CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 44 4 case6Block18CoordinatesPrefix44 case6Block18CoordChunk11

theorem case6Block18CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 48 4 case6Block18CoordinatesPrefix48 case6Block18CoordChunk12

theorem case6Block18CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 52 4 case6Block18CoordinatesPrefix52 case6Block18CoordChunk13

theorem case6Block18CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 56 4 case6Block18CoordinatesPrefix56 case6Block18CoordChunk14

theorem case6Block18CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 60 4 case6Block18CoordinatesPrefix60 case6Block18CoordChunk15

theorem case6Block18CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 64 4 case6Block18CoordinatesPrefix64 case6Block18CoordChunk16

theorem case6Block18CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 68 4 case6Block18CoordinatesPrefix68 case6Block18CoordChunk17

theorem case6Block18CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 72 4 case6Block18CoordinatesPrefix72 case6Block18CoordChunk18

theorem case6Block18Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 76 1 case6Block18CoordinatesPrefix76 case6Block18CoordChunk19

theorem case6Block18CacheLength :
    (case6LookupBlock case6BlockCache 18).length = 77 := by decide

theorem case6BlockChunk18 : case6RangeCheck case6BlockOk 18 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 18 case6Block18CacheLength case6Block18Coordinates)

end Conjectures.Erdos.P931.FourThree
