module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block84CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 84) 4 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 84) 8 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 84) 12 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 84) 16 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 84) 20 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 84) 24 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 84) 28 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 84) 32 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 84) 36 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 84) 40 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 84) 44 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 84) 48 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 84) 52 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 84) 56 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 84) 60 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 84) 64 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 84) 68 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 84) 72 4 = true := by
  decide +kernel

theorem case6Block84CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 84) 76 1 = true := by
  decide +kernel

theorem case6Block84CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 4 4 case6Block84CoordChunk0 case6Block84CoordChunk1

theorem case6Block84CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 8 4 case6Block84CoordinatesPrefix8 case6Block84CoordChunk2

theorem case6Block84CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 12 4 case6Block84CoordinatesPrefix12 case6Block84CoordChunk3

theorem case6Block84CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 16 4 case6Block84CoordinatesPrefix16 case6Block84CoordChunk4

theorem case6Block84CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 20 4 case6Block84CoordinatesPrefix20 case6Block84CoordChunk5

theorem case6Block84CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 24 4 case6Block84CoordinatesPrefix24 case6Block84CoordChunk6

theorem case6Block84CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 28 4 case6Block84CoordinatesPrefix28 case6Block84CoordChunk7

theorem case6Block84CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 32 4 case6Block84CoordinatesPrefix32 case6Block84CoordChunk8

theorem case6Block84CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 36 4 case6Block84CoordinatesPrefix36 case6Block84CoordChunk9

theorem case6Block84CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 40 4 case6Block84CoordinatesPrefix40 case6Block84CoordChunk10

theorem case6Block84CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 44 4 case6Block84CoordinatesPrefix44 case6Block84CoordChunk11

theorem case6Block84CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 48 4 case6Block84CoordinatesPrefix48 case6Block84CoordChunk12

theorem case6Block84CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 52 4 case6Block84CoordinatesPrefix52 case6Block84CoordChunk13

theorem case6Block84CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 56 4 case6Block84CoordinatesPrefix56 case6Block84CoordChunk14

theorem case6Block84CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 60 4 case6Block84CoordinatesPrefix60 case6Block84CoordChunk15

theorem case6Block84CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 64 4 case6Block84CoordinatesPrefix64 case6Block84CoordChunk16

theorem case6Block84CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 68 4 case6Block84CoordinatesPrefix68 case6Block84CoordChunk17

theorem case6Block84CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 72 4 case6Block84CoordinatesPrefix72 case6Block84CoordChunk18

theorem case6Block84Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 84) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 84) 0 76 1 case6Block84CoordinatesPrefix76 case6Block84CoordChunk19

theorem case6Block84CacheLength :
    (case6LookupBlock case6BlockCache 84).length = 77 := by decide

theorem case6BlockChunk84 : case6RangeCheck case6BlockOk 84 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 84 case6Block84CacheLength case6Block84Coordinates)

end Conjectures.Erdos.P931.FourThree
