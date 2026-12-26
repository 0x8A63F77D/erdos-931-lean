module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block89CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 89) 4 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 89) 8 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 89) 12 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 89) 16 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 89) 20 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 89) 24 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 89) 28 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 89) 32 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 89) 36 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 89) 40 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 89) 44 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 89) 48 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 89) 52 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 89) 56 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 89) 60 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 89) 64 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 89) 68 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 89) 72 4 = true := by
  decide +kernel

theorem case6Block89CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 89) 76 1 = true := by
  decide +kernel

theorem case6Block89CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 4 4 case6Block89CoordChunk0 case6Block89CoordChunk1

theorem case6Block89CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 8 4 case6Block89CoordinatesPrefix8 case6Block89CoordChunk2

theorem case6Block89CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 12 4 case6Block89CoordinatesPrefix12 case6Block89CoordChunk3

theorem case6Block89CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 16 4 case6Block89CoordinatesPrefix16 case6Block89CoordChunk4

theorem case6Block89CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 20 4 case6Block89CoordinatesPrefix20 case6Block89CoordChunk5

theorem case6Block89CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 24 4 case6Block89CoordinatesPrefix24 case6Block89CoordChunk6

theorem case6Block89CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 28 4 case6Block89CoordinatesPrefix28 case6Block89CoordChunk7

theorem case6Block89CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 32 4 case6Block89CoordinatesPrefix32 case6Block89CoordChunk8

theorem case6Block89CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 36 4 case6Block89CoordinatesPrefix36 case6Block89CoordChunk9

theorem case6Block89CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 40 4 case6Block89CoordinatesPrefix40 case6Block89CoordChunk10

theorem case6Block89CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 44 4 case6Block89CoordinatesPrefix44 case6Block89CoordChunk11

theorem case6Block89CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 48 4 case6Block89CoordinatesPrefix48 case6Block89CoordChunk12

theorem case6Block89CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 52 4 case6Block89CoordinatesPrefix52 case6Block89CoordChunk13

theorem case6Block89CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 56 4 case6Block89CoordinatesPrefix56 case6Block89CoordChunk14

theorem case6Block89CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 60 4 case6Block89CoordinatesPrefix60 case6Block89CoordChunk15

theorem case6Block89CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 64 4 case6Block89CoordinatesPrefix64 case6Block89CoordChunk16

theorem case6Block89CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 68 4 case6Block89CoordinatesPrefix68 case6Block89CoordChunk17

theorem case6Block89CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 72 4 case6Block89CoordinatesPrefix72 case6Block89CoordChunk18

theorem case6Block89Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 89) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 89) 0 76 1 case6Block89CoordinatesPrefix76 case6Block89CoordChunk19

theorem case6Block89CacheLength :
    (case6LookupBlock case6BlockCache 89).length = 77 := by decide

theorem case6BlockChunk89 : case6RangeCheck case6BlockOk 89 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 89 case6Block89CacheLength case6Block89Coordinates)

end Conjectures.Erdos.P931.FourThree
