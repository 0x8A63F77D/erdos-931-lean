module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block6CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 6) 4 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 6) 8 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 6) 12 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 6) 16 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 6) 20 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 6) 24 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 6) 28 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 6) 32 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 6) 36 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 6) 40 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 6) 44 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 6) 48 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 6) 52 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 6) 56 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 6) 60 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 6) 64 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 6) 68 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 6) 72 4 = true := by
  decide +kernel

theorem case6Block6CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 6) 76 1 = true := by
  decide +kernel

theorem case6Block6CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 4 4 case6Block6CoordChunk0 case6Block6CoordChunk1

theorem case6Block6CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 8 4 case6Block6CoordinatesPrefix8 case6Block6CoordChunk2

theorem case6Block6CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 12 4 case6Block6CoordinatesPrefix12 case6Block6CoordChunk3

theorem case6Block6CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 16 4 case6Block6CoordinatesPrefix16 case6Block6CoordChunk4

theorem case6Block6CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 20 4 case6Block6CoordinatesPrefix20 case6Block6CoordChunk5

theorem case6Block6CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 24 4 case6Block6CoordinatesPrefix24 case6Block6CoordChunk6

theorem case6Block6CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 28 4 case6Block6CoordinatesPrefix28 case6Block6CoordChunk7

theorem case6Block6CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 32 4 case6Block6CoordinatesPrefix32 case6Block6CoordChunk8

theorem case6Block6CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 36 4 case6Block6CoordinatesPrefix36 case6Block6CoordChunk9

theorem case6Block6CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 40 4 case6Block6CoordinatesPrefix40 case6Block6CoordChunk10

theorem case6Block6CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 44 4 case6Block6CoordinatesPrefix44 case6Block6CoordChunk11

theorem case6Block6CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 48 4 case6Block6CoordinatesPrefix48 case6Block6CoordChunk12

theorem case6Block6CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 52 4 case6Block6CoordinatesPrefix52 case6Block6CoordChunk13

theorem case6Block6CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 56 4 case6Block6CoordinatesPrefix56 case6Block6CoordChunk14

theorem case6Block6CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 60 4 case6Block6CoordinatesPrefix60 case6Block6CoordChunk15

theorem case6Block6CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 64 4 case6Block6CoordinatesPrefix64 case6Block6CoordChunk16

theorem case6Block6CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 68 4 case6Block6CoordinatesPrefix68 case6Block6CoordChunk17

theorem case6Block6CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 72 4 case6Block6CoordinatesPrefix72 case6Block6CoordChunk18

theorem case6Block6Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 6) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 6) 0 76 1 case6Block6CoordinatesPrefix76 case6Block6CoordChunk19

theorem case6Block6CacheLength :
    (case6LookupBlock case6BlockCache 6).length = 77 := by decide

theorem case6BlockChunk6 : case6RangeCheck case6BlockOk 6 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 6 case6Block6CacheLength case6Block6Coordinates)

end Conjectures.Erdos.P931.FourThree
