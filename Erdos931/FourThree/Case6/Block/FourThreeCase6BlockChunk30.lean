module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block30CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 30) 4 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 30) 8 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 30) 12 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 30) 16 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 30) 20 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 30) 24 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 30) 28 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 30) 32 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 30) 36 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 30) 40 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 30) 44 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 30) 48 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 30) 52 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 30) 56 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 30) 60 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 30) 64 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 30) 68 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 30) 72 4 = true := by
  decide +kernel

theorem case6Block30CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 30) 76 1 = true := by
  decide +kernel

theorem case6Block30CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 4 4 case6Block30CoordChunk0 case6Block30CoordChunk1

theorem case6Block30CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 8 4 case6Block30CoordinatesPrefix8 case6Block30CoordChunk2

theorem case6Block30CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 12 4 case6Block30CoordinatesPrefix12 case6Block30CoordChunk3

theorem case6Block30CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 16 4 case6Block30CoordinatesPrefix16 case6Block30CoordChunk4

theorem case6Block30CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 20 4 case6Block30CoordinatesPrefix20 case6Block30CoordChunk5

theorem case6Block30CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 24 4 case6Block30CoordinatesPrefix24 case6Block30CoordChunk6

theorem case6Block30CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 28 4 case6Block30CoordinatesPrefix28 case6Block30CoordChunk7

theorem case6Block30CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 32 4 case6Block30CoordinatesPrefix32 case6Block30CoordChunk8

theorem case6Block30CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 36 4 case6Block30CoordinatesPrefix36 case6Block30CoordChunk9

theorem case6Block30CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 40 4 case6Block30CoordinatesPrefix40 case6Block30CoordChunk10

theorem case6Block30CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 44 4 case6Block30CoordinatesPrefix44 case6Block30CoordChunk11

theorem case6Block30CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 48 4 case6Block30CoordinatesPrefix48 case6Block30CoordChunk12

theorem case6Block30CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 52 4 case6Block30CoordinatesPrefix52 case6Block30CoordChunk13

theorem case6Block30CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 56 4 case6Block30CoordinatesPrefix56 case6Block30CoordChunk14

theorem case6Block30CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 60 4 case6Block30CoordinatesPrefix60 case6Block30CoordChunk15

theorem case6Block30CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 64 4 case6Block30CoordinatesPrefix64 case6Block30CoordChunk16

theorem case6Block30CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 68 4 case6Block30CoordinatesPrefix68 case6Block30CoordChunk17

theorem case6Block30CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 72 4 case6Block30CoordinatesPrefix72 case6Block30CoordChunk18

theorem case6Block30Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 76 1 case6Block30CoordinatesPrefix76 case6Block30CoordChunk19

theorem case6Block30CacheLength :
    (case6LookupBlock case6BlockCache 30).length = 77 := by decide

theorem case6BlockChunk30 : case6RangeCheck case6BlockOk 30 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 30 case6Block30CacheLength case6Block30Coordinates)

end Conjectures.Erdos.P931.FourThree
