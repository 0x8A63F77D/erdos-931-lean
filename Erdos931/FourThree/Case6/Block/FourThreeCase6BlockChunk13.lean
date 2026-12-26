module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block13CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 13) 4 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 13) 8 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 13) 12 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 13) 16 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 13) 20 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 13) 24 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 13) 28 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 13) 32 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 13) 36 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 13) 40 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 13) 44 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 13) 48 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 13) 52 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 13) 56 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 13) 60 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 13) 64 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 13) 68 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 13) 72 4 = true := by
  decide +kernel

theorem case6Block13CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 13) 76 1 = true := by
  decide +kernel

theorem case6Block13CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 4 4 case6Block13CoordChunk0 case6Block13CoordChunk1

theorem case6Block13CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 8 4 case6Block13CoordinatesPrefix8 case6Block13CoordChunk2

theorem case6Block13CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 12 4 case6Block13CoordinatesPrefix12 case6Block13CoordChunk3

theorem case6Block13CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 16 4 case6Block13CoordinatesPrefix16 case6Block13CoordChunk4

theorem case6Block13CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 20 4 case6Block13CoordinatesPrefix20 case6Block13CoordChunk5

theorem case6Block13CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 24 4 case6Block13CoordinatesPrefix24 case6Block13CoordChunk6

theorem case6Block13CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 28 4 case6Block13CoordinatesPrefix28 case6Block13CoordChunk7

theorem case6Block13CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 32 4 case6Block13CoordinatesPrefix32 case6Block13CoordChunk8

theorem case6Block13CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 36 4 case6Block13CoordinatesPrefix36 case6Block13CoordChunk9

theorem case6Block13CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 40 4 case6Block13CoordinatesPrefix40 case6Block13CoordChunk10

theorem case6Block13CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 44 4 case6Block13CoordinatesPrefix44 case6Block13CoordChunk11

theorem case6Block13CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 48 4 case6Block13CoordinatesPrefix48 case6Block13CoordChunk12

theorem case6Block13CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 52 4 case6Block13CoordinatesPrefix52 case6Block13CoordChunk13

theorem case6Block13CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 56 4 case6Block13CoordinatesPrefix56 case6Block13CoordChunk14

theorem case6Block13CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 60 4 case6Block13CoordinatesPrefix60 case6Block13CoordChunk15

theorem case6Block13CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 64 4 case6Block13CoordinatesPrefix64 case6Block13CoordChunk16

theorem case6Block13CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 68 4 case6Block13CoordinatesPrefix68 case6Block13CoordChunk17

theorem case6Block13CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 72 4 case6Block13CoordinatesPrefix72 case6Block13CoordChunk18

theorem case6Block13Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 13) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 13) 0 76 1 case6Block13CoordinatesPrefix76 case6Block13CoordChunk19

theorem case6Block13CacheLength :
    (case6LookupBlock case6BlockCache 13).length = 77 := by decide

theorem case6BlockChunk13 : case6RangeCheck case6BlockOk 13 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 13 case6Block13CacheLength case6Block13Coordinates)

end Conjectures.Erdos.P931.FourThree
