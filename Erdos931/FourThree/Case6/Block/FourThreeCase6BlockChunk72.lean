module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block72CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 72) 4 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 72) 8 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 72) 12 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 72) 16 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 72) 20 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 72) 24 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 72) 28 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 72) 32 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 72) 36 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 72) 40 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 72) 44 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 72) 48 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 72) 52 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 72) 56 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 72) 60 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 72) 64 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 72) 68 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 72) 72 4 = true := by
  decide +kernel

theorem case6Block72CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 72) 76 1 = true := by
  decide +kernel

theorem case6Block72CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 4 4 case6Block72CoordChunk0 case6Block72CoordChunk1

theorem case6Block72CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 8 4 case6Block72CoordinatesPrefix8 case6Block72CoordChunk2

theorem case6Block72CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 12 4 case6Block72CoordinatesPrefix12 case6Block72CoordChunk3

theorem case6Block72CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 16 4 case6Block72CoordinatesPrefix16 case6Block72CoordChunk4

theorem case6Block72CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 20 4 case6Block72CoordinatesPrefix20 case6Block72CoordChunk5

theorem case6Block72CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 24 4 case6Block72CoordinatesPrefix24 case6Block72CoordChunk6

theorem case6Block72CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 28 4 case6Block72CoordinatesPrefix28 case6Block72CoordChunk7

theorem case6Block72CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 32 4 case6Block72CoordinatesPrefix32 case6Block72CoordChunk8

theorem case6Block72CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 36 4 case6Block72CoordinatesPrefix36 case6Block72CoordChunk9

theorem case6Block72CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 40 4 case6Block72CoordinatesPrefix40 case6Block72CoordChunk10

theorem case6Block72CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 44 4 case6Block72CoordinatesPrefix44 case6Block72CoordChunk11

theorem case6Block72CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 48 4 case6Block72CoordinatesPrefix48 case6Block72CoordChunk12

theorem case6Block72CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 52 4 case6Block72CoordinatesPrefix52 case6Block72CoordChunk13

theorem case6Block72CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 56 4 case6Block72CoordinatesPrefix56 case6Block72CoordChunk14

theorem case6Block72CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 60 4 case6Block72CoordinatesPrefix60 case6Block72CoordChunk15

theorem case6Block72CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 64 4 case6Block72CoordinatesPrefix64 case6Block72CoordChunk16

theorem case6Block72CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 68 4 case6Block72CoordinatesPrefix68 case6Block72CoordChunk17

theorem case6Block72CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 72 4 case6Block72CoordinatesPrefix72 case6Block72CoordChunk18

theorem case6Block72Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 76 1 case6Block72CoordinatesPrefix76 case6Block72CoordChunk19

theorem case6Block72CacheLength :
    (case6LookupBlock case6BlockCache 72).length = 77 := by decide

theorem case6BlockChunk72 : case6RangeCheck case6BlockOk 72 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 72 case6Block72CacheLength case6Block72Coordinates)

end Conjectures.Erdos.P931.FourThree
