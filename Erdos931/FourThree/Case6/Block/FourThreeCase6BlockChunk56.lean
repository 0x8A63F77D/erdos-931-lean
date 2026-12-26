module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block56CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 56) 4 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 56) 8 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 56) 12 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 56) 16 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 56) 20 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 56) 24 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 56) 28 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 56) 32 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 56) 36 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 56) 40 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 56) 44 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 56) 48 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 56) 52 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 56) 56 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 56) 60 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 56) 64 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 56) 68 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 56) 72 4 = true := by
  decide +kernel

theorem case6Block56CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 56) 76 1 = true := by
  decide +kernel

theorem case6Block56CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 4 4 case6Block56CoordChunk0 case6Block56CoordChunk1

theorem case6Block56CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 8 4 case6Block56CoordinatesPrefix8 case6Block56CoordChunk2

theorem case6Block56CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 12 4 case6Block56CoordinatesPrefix12 case6Block56CoordChunk3

theorem case6Block56CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 16 4 case6Block56CoordinatesPrefix16 case6Block56CoordChunk4

theorem case6Block56CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 20 4 case6Block56CoordinatesPrefix20 case6Block56CoordChunk5

theorem case6Block56CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 24 4 case6Block56CoordinatesPrefix24 case6Block56CoordChunk6

theorem case6Block56CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 28 4 case6Block56CoordinatesPrefix28 case6Block56CoordChunk7

theorem case6Block56CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 32 4 case6Block56CoordinatesPrefix32 case6Block56CoordChunk8

theorem case6Block56CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 36 4 case6Block56CoordinatesPrefix36 case6Block56CoordChunk9

theorem case6Block56CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 40 4 case6Block56CoordinatesPrefix40 case6Block56CoordChunk10

theorem case6Block56CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 44 4 case6Block56CoordinatesPrefix44 case6Block56CoordChunk11

theorem case6Block56CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 48 4 case6Block56CoordinatesPrefix48 case6Block56CoordChunk12

theorem case6Block56CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 52 4 case6Block56CoordinatesPrefix52 case6Block56CoordChunk13

theorem case6Block56CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 56 4 case6Block56CoordinatesPrefix56 case6Block56CoordChunk14

theorem case6Block56CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 60 4 case6Block56CoordinatesPrefix60 case6Block56CoordChunk15

theorem case6Block56CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 64 4 case6Block56CoordinatesPrefix64 case6Block56CoordChunk16

theorem case6Block56CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 68 4 case6Block56CoordinatesPrefix68 case6Block56CoordChunk17

theorem case6Block56CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 72 4 case6Block56CoordinatesPrefix72 case6Block56CoordChunk18

theorem case6Block56Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 56) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 56) 0 76 1 case6Block56CoordinatesPrefix76 case6Block56CoordChunk19

theorem case6Block56CacheLength :
    (case6LookupBlock case6BlockCache 56).length = 77 := by decide

theorem case6BlockChunk56 : case6RangeCheck case6BlockOk 56 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 56 case6Block56CacheLength case6Block56Coordinates)

end Conjectures.Erdos.P931.FourThree
