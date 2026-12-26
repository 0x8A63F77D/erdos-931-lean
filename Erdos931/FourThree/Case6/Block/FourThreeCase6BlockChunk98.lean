module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block98CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 98) 4 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 98) 8 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 98) 12 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 98) 16 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 98) 20 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 98) 24 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 98) 28 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 98) 32 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 98) 36 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 98) 40 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 98) 44 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 98) 48 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 98) 52 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 98) 56 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 98) 60 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 98) 64 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 98) 68 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 98) 72 4 = true := by
  decide +kernel

theorem case6Block98CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 98) 76 1 = true := by
  decide +kernel

theorem case6Block98CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 4 4 case6Block98CoordChunk0 case6Block98CoordChunk1

theorem case6Block98CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 8 4 case6Block98CoordinatesPrefix8 case6Block98CoordChunk2

theorem case6Block98CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 12 4 case6Block98CoordinatesPrefix12 case6Block98CoordChunk3

theorem case6Block98CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 16 4 case6Block98CoordinatesPrefix16 case6Block98CoordChunk4

theorem case6Block98CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 20 4 case6Block98CoordinatesPrefix20 case6Block98CoordChunk5

theorem case6Block98CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 24 4 case6Block98CoordinatesPrefix24 case6Block98CoordChunk6

theorem case6Block98CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 28 4 case6Block98CoordinatesPrefix28 case6Block98CoordChunk7

theorem case6Block98CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 32 4 case6Block98CoordinatesPrefix32 case6Block98CoordChunk8

theorem case6Block98CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 36 4 case6Block98CoordinatesPrefix36 case6Block98CoordChunk9

theorem case6Block98CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 40 4 case6Block98CoordinatesPrefix40 case6Block98CoordChunk10

theorem case6Block98CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 44 4 case6Block98CoordinatesPrefix44 case6Block98CoordChunk11

theorem case6Block98CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 48 4 case6Block98CoordinatesPrefix48 case6Block98CoordChunk12

theorem case6Block98CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 52 4 case6Block98CoordinatesPrefix52 case6Block98CoordChunk13

theorem case6Block98CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 56 4 case6Block98CoordinatesPrefix56 case6Block98CoordChunk14

theorem case6Block98CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 60 4 case6Block98CoordinatesPrefix60 case6Block98CoordChunk15

theorem case6Block98CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 64 4 case6Block98CoordinatesPrefix64 case6Block98CoordChunk16

theorem case6Block98CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 68 4 case6Block98CoordinatesPrefix68 case6Block98CoordChunk17

theorem case6Block98CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 72 4 case6Block98CoordinatesPrefix72 case6Block98CoordChunk18

theorem case6Block98Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 76 1 case6Block98CoordinatesPrefix76 case6Block98CoordChunk19

theorem case6Block98CacheLength :
    (case6LookupBlock case6BlockCache 98).length = 77 := by decide

theorem case6BlockChunk98 : case6RangeCheck case6BlockOk 98 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 98 case6Block98CacheLength case6Block98Coordinates)

end Conjectures.Erdos.P931.FourThree
