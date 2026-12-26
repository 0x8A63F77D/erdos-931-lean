module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block11CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 11) 4 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 11) 8 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 11) 12 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 11) 16 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 11) 20 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 11) 24 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 11) 28 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 11) 32 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 11) 36 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 11) 40 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 11) 44 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 11) 48 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 11) 52 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 11) 56 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 11) 60 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 11) 64 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 11) 68 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 11) 72 4 = true := by
  decide +kernel

theorem case6Block11CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 11) 76 1 = true := by
  decide +kernel

theorem case6Block11CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 4 4 case6Block11CoordChunk0 case6Block11CoordChunk1

theorem case6Block11CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 8 4 case6Block11CoordinatesPrefix8 case6Block11CoordChunk2

theorem case6Block11CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 12 4 case6Block11CoordinatesPrefix12 case6Block11CoordChunk3

theorem case6Block11CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 16 4 case6Block11CoordinatesPrefix16 case6Block11CoordChunk4

theorem case6Block11CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 20 4 case6Block11CoordinatesPrefix20 case6Block11CoordChunk5

theorem case6Block11CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 24 4 case6Block11CoordinatesPrefix24 case6Block11CoordChunk6

theorem case6Block11CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 28 4 case6Block11CoordinatesPrefix28 case6Block11CoordChunk7

theorem case6Block11CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 32 4 case6Block11CoordinatesPrefix32 case6Block11CoordChunk8

theorem case6Block11CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 36 4 case6Block11CoordinatesPrefix36 case6Block11CoordChunk9

theorem case6Block11CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 40 4 case6Block11CoordinatesPrefix40 case6Block11CoordChunk10

theorem case6Block11CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 44 4 case6Block11CoordinatesPrefix44 case6Block11CoordChunk11

theorem case6Block11CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 48 4 case6Block11CoordinatesPrefix48 case6Block11CoordChunk12

theorem case6Block11CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 52 4 case6Block11CoordinatesPrefix52 case6Block11CoordChunk13

theorem case6Block11CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 56 4 case6Block11CoordinatesPrefix56 case6Block11CoordChunk14

theorem case6Block11CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 60 4 case6Block11CoordinatesPrefix60 case6Block11CoordChunk15

theorem case6Block11CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 64 4 case6Block11CoordinatesPrefix64 case6Block11CoordChunk16

theorem case6Block11CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 68 4 case6Block11CoordinatesPrefix68 case6Block11CoordChunk17

theorem case6Block11CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 72 4 case6Block11CoordinatesPrefix72 case6Block11CoordChunk18

theorem case6Block11Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 11) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 11) 0 76 1 case6Block11CoordinatesPrefix76 case6Block11CoordChunk19

theorem case6Block11CacheLength :
    (case6LookupBlock case6BlockCache 11).length = 77 := by decide

theorem case6BlockChunk11 : case6RangeCheck case6BlockOk 11 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 11 case6Block11CacheLength case6Block11Coordinates)

end Conjectures.Erdos.P931.FourThree
