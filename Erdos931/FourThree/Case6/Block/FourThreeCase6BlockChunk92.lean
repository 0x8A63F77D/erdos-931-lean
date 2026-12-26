module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block92CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 92) 4 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 92) 8 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 92) 12 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 92) 16 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 92) 20 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 92) 24 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 92) 28 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 92) 32 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 92) 36 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 92) 40 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 92) 44 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 92) 48 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 92) 52 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 92) 56 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 92) 60 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 92) 64 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 92) 68 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 92) 72 4 = true := by
  decide +kernel

theorem case6Block92CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 92) 76 1 = true := by
  decide +kernel

theorem case6Block92CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 4 4 case6Block92CoordChunk0 case6Block92CoordChunk1

theorem case6Block92CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 8 4 case6Block92CoordinatesPrefix8 case6Block92CoordChunk2

theorem case6Block92CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 12 4 case6Block92CoordinatesPrefix12 case6Block92CoordChunk3

theorem case6Block92CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 16 4 case6Block92CoordinatesPrefix16 case6Block92CoordChunk4

theorem case6Block92CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 20 4 case6Block92CoordinatesPrefix20 case6Block92CoordChunk5

theorem case6Block92CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 24 4 case6Block92CoordinatesPrefix24 case6Block92CoordChunk6

theorem case6Block92CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 28 4 case6Block92CoordinatesPrefix28 case6Block92CoordChunk7

theorem case6Block92CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 32 4 case6Block92CoordinatesPrefix32 case6Block92CoordChunk8

theorem case6Block92CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 36 4 case6Block92CoordinatesPrefix36 case6Block92CoordChunk9

theorem case6Block92CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 40 4 case6Block92CoordinatesPrefix40 case6Block92CoordChunk10

theorem case6Block92CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 44 4 case6Block92CoordinatesPrefix44 case6Block92CoordChunk11

theorem case6Block92CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 48 4 case6Block92CoordinatesPrefix48 case6Block92CoordChunk12

theorem case6Block92CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 52 4 case6Block92CoordinatesPrefix52 case6Block92CoordChunk13

theorem case6Block92CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 56 4 case6Block92CoordinatesPrefix56 case6Block92CoordChunk14

theorem case6Block92CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 60 4 case6Block92CoordinatesPrefix60 case6Block92CoordChunk15

theorem case6Block92CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 64 4 case6Block92CoordinatesPrefix64 case6Block92CoordChunk16

theorem case6Block92CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 68 4 case6Block92CoordinatesPrefix68 case6Block92CoordChunk17

theorem case6Block92CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 72 4 case6Block92CoordinatesPrefix72 case6Block92CoordChunk18

theorem case6Block92Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 92) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 92) 0 76 1 case6Block92CoordinatesPrefix76 case6Block92CoordChunk19

theorem case6Block92CacheLength :
    (case6LookupBlock case6BlockCache 92).length = 77 := by decide

theorem case6BlockChunk92 : case6RangeCheck case6BlockOk 92 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 92 case6Block92CacheLength case6Block92Coordinates)

end Conjectures.Erdos.P931.FourThree
