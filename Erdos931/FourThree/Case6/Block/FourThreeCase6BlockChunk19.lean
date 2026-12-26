module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block19CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 19) 4 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 19) 8 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 19) 12 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 19) 16 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 19) 20 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 19) 24 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 19) 28 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 19) 32 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 19) 36 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 19) 40 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 19) 44 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 19) 48 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 19) 52 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 19) 56 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 19) 60 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 19) 64 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 19) 68 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 19) 72 4 = true := by
  decide +kernel

theorem case6Block19CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 19) 76 1 = true := by
  decide +kernel

theorem case6Block19CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 4 4 case6Block19CoordChunk0 case6Block19CoordChunk1

theorem case6Block19CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 8 4 case6Block19CoordinatesPrefix8 case6Block19CoordChunk2

theorem case6Block19CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 12 4 case6Block19CoordinatesPrefix12 case6Block19CoordChunk3

theorem case6Block19CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 16 4 case6Block19CoordinatesPrefix16 case6Block19CoordChunk4

theorem case6Block19CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 20 4 case6Block19CoordinatesPrefix20 case6Block19CoordChunk5

theorem case6Block19CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 24 4 case6Block19CoordinatesPrefix24 case6Block19CoordChunk6

theorem case6Block19CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 28 4 case6Block19CoordinatesPrefix28 case6Block19CoordChunk7

theorem case6Block19CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 32 4 case6Block19CoordinatesPrefix32 case6Block19CoordChunk8

theorem case6Block19CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 36 4 case6Block19CoordinatesPrefix36 case6Block19CoordChunk9

theorem case6Block19CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 40 4 case6Block19CoordinatesPrefix40 case6Block19CoordChunk10

theorem case6Block19CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 44 4 case6Block19CoordinatesPrefix44 case6Block19CoordChunk11

theorem case6Block19CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 48 4 case6Block19CoordinatesPrefix48 case6Block19CoordChunk12

theorem case6Block19CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 52 4 case6Block19CoordinatesPrefix52 case6Block19CoordChunk13

theorem case6Block19CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 56 4 case6Block19CoordinatesPrefix56 case6Block19CoordChunk14

theorem case6Block19CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 60 4 case6Block19CoordinatesPrefix60 case6Block19CoordChunk15

theorem case6Block19CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 64 4 case6Block19CoordinatesPrefix64 case6Block19CoordChunk16

theorem case6Block19CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 68 4 case6Block19CoordinatesPrefix68 case6Block19CoordChunk17

theorem case6Block19CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 72 4 case6Block19CoordinatesPrefix72 case6Block19CoordChunk18

theorem case6Block19Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 76 1 case6Block19CoordinatesPrefix76 case6Block19CoordChunk19

theorem case6Block19CacheLength :
    (case6LookupBlock case6BlockCache 19).length = 77 := by decide

theorem case6BlockChunk19 : case6RangeCheck case6BlockOk 19 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 19 case6Block19CacheLength case6Block19Coordinates)

end Conjectures.Erdos.P931.FourThree
