module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block59CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 59) 4 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 59) 8 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 59) 12 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 59) 16 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 59) 20 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 59) 24 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 59) 28 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 59) 32 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 59) 36 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 59) 40 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 59) 44 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 59) 48 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 59) 52 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 59) 56 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 59) 60 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 59) 64 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 59) 68 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 59) 72 4 = true := by
  decide +kernel

theorem case6Block59CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 59) 76 1 = true := by
  decide +kernel

theorem case6Block59CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 4 4 case6Block59CoordChunk0 case6Block59CoordChunk1

theorem case6Block59CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 8 4 case6Block59CoordinatesPrefix8 case6Block59CoordChunk2

theorem case6Block59CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 12 4 case6Block59CoordinatesPrefix12 case6Block59CoordChunk3

theorem case6Block59CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 16 4 case6Block59CoordinatesPrefix16 case6Block59CoordChunk4

theorem case6Block59CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 20 4 case6Block59CoordinatesPrefix20 case6Block59CoordChunk5

theorem case6Block59CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 24 4 case6Block59CoordinatesPrefix24 case6Block59CoordChunk6

theorem case6Block59CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 28 4 case6Block59CoordinatesPrefix28 case6Block59CoordChunk7

theorem case6Block59CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 32 4 case6Block59CoordinatesPrefix32 case6Block59CoordChunk8

theorem case6Block59CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 36 4 case6Block59CoordinatesPrefix36 case6Block59CoordChunk9

theorem case6Block59CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 40 4 case6Block59CoordinatesPrefix40 case6Block59CoordChunk10

theorem case6Block59CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 44 4 case6Block59CoordinatesPrefix44 case6Block59CoordChunk11

theorem case6Block59CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 48 4 case6Block59CoordinatesPrefix48 case6Block59CoordChunk12

theorem case6Block59CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 52 4 case6Block59CoordinatesPrefix52 case6Block59CoordChunk13

theorem case6Block59CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 56 4 case6Block59CoordinatesPrefix56 case6Block59CoordChunk14

theorem case6Block59CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 60 4 case6Block59CoordinatesPrefix60 case6Block59CoordChunk15

theorem case6Block59CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 64 4 case6Block59CoordinatesPrefix64 case6Block59CoordChunk16

theorem case6Block59CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 68 4 case6Block59CoordinatesPrefix68 case6Block59CoordChunk17

theorem case6Block59CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 72 4 case6Block59CoordinatesPrefix72 case6Block59CoordChunk18

theorem case6Block59Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 59) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 59) 0 76 1 case6Block59CoordinatesPrefix76 case6Block59CoordChunk19

theorem case6Block59CacheLength :
    (case6LookupBlock case6BlockCache 59).length = 77 := by decide

theorem case6BlockChunk59 : case6RangeCheck case6BlockOk 59 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 59 case6Block59CacheLength case6Block59Coordinates)

end Conjectures.Erdos.P931.FourThree
