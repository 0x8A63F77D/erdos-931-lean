module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block33CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 33) 4 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 33) 8 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 33) 12 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 33) 16 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 33) 20 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 33) 24 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 33) 28 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 33) 32 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 33) 36 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 33) 40 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 33) 44 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 33) 48 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 33) 52 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 33) 56 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 33) 60 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 33) 64 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 33) 68 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 33) 72 4 = true := by
  decide +kernel

theorem case6Block33CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 33) 76 1 = true := by
  decide +kernel

theorem case6Block33CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 4 4 case6Block33CoordChunk0 case6Block33CoordChunk1

theorem case6Block33CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 8 4 case6Block33CoordinatesPrefix8 case6Block33CoordChunk2

theorem case6Block33CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 12 4 case6Block33CoordinatesPrefix12 case6Block33CoordChunk3

theorem case6Block33CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 16 4 case6Block33CoordinatesPrefix16 case6Block33CoordChunk4

theorem case6Block33CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 20 4 case6Block33CoordinatesPrefix20 case6Block33CoordChunk5

theorem case6Block33CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 24 4 case6Block33CoordinatesPrefix24 case6Block33CoordChunk6

theorem case6Block33CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 28 4 case6Block33CoordinatesPrefix28 case6Block33CoordChunk7

theorem case6Block33CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 32 4 case6Block33CoordinatesPrefix32 case6Block33CoordChunk8

theorem case6Block33CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 36 4 case6Block33CoordinatesPrefix36 case6Block33CoordChunk9

theorem case6Block33CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 40 4 case6Block33CoordinatesPrefix40 case6Block33CoordChunk10

theorem case6Block33CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 44 4 case6Block33CoordinatesPrefix44 case6Block33CoordChunk11

theorem case6Block33CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 48 4 case6Block33CoordinatesPrefix48 case6Block33CoordChunk12

theorem case6Block33CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 52 4 case6Block33CoordinatesPrefix52 case6Block33CoordChunk13

theorem case6Block33CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 56 4 case6Block33CoordinatesPrefix56 case6Block33CoordChunk14

theorem case6Block33CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 60 4 case6Block33CoordinatesPrefix60 case6Block33CoordChunk15

theorem case6Block33CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 64 4 case6Block33CoordinatesPrefix64 case6Block33CoordChunk16

theorem case6Block33CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 68 4 case6Block33CoordinatesPrefix68 case6Block33CoordChunk17

theorem case6Block33CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 72 4 case6Block33CoordinatesPrefix72 case6Block33CoordChunk18

theorem case6Block33Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 76 1 case6Block33CoordinatesPrefix76 case6Block33CoordChunk19

theorem case6Block33CacheLength :
    (case6LookupBlock case6BlockCache 33).length = 77 := by decide

theorem case6BlockChunk33 : case6RangeCheck case6BlockOk 33 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 33 case6Block33CacheLength case6Block33Coordinates)

end Conjectures.Erdos.P931.FourThree
