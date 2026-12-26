module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block76CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 76) 4 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 76) 8 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 76) 12 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 76) 16 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 76) 20 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 76) 24 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 76) 28 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 76) 32 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 76) 36 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 76) 40 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 76) 44 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 76) 48 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 76) 52 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 76) 56 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 76) 60 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 76) 64 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 76) 68 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 76) 72 4 = true := by
  decide +kernel

theorem case6Block76CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 76) 76 1 = true := by
  decide +kernel

theorem case6Block76CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 4 4 case6Block76CoordChunk0 case6Block76CoordChunk1

theorem case6Block76CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 8 4 case6Block76CoordinatesPrefix8 case6Block76CoordChunk2

theorem case6Block76CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 12 4 case6Block76CoordinatesPrefix12 case6Block76CoordChunk3

theorem case6Block76CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 16 4 case6Block76CoordinatesPrefix16 case6Block76CoordChunk4

theorem case6Block76CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 20 4 case6Block76CoordinatesPrefix20 case6Block76CoordChunk5

theorem case6Block76CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 24 4 case6Block76CoordinatesPrefix24 case6Block76CoordChunk6

theorem case6Block76CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 28 4 case6Block76CoordinatesPrefix28 case6Block76CoordChunk7

theorem case6Block76CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 32 4 case6Block76CoordinatesPrefix32 case6Block76CoordChunk8

theorem case6Block76CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 36 4 case6Block76CoordinatesPrefix36 case6Block76CoordChunk9

theorem case6Block76CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 40 4 case6Block76CoordinatesPrefix40 case6Block76CoordChunk10

theorem case6Block76CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 44 4 case6Block76CoordinatesPrefix44 case6Block76CoordChunk11

theorem case6Block76CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 48 4 case6Block76CoordinatesPrefix48 case6Block76CoordChunk12

theorem case6Block76CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 52 4 case6Block76CoordinatesPrefix52 case6Block76CoordChunk13

theorem case6Block76CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 56 4 case6Block76CoordinatesPrefix56 case6Block76CoordChunk14

theorem case6Block76CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 60 4 case6Block76CoordinatesPrefix60 case6Block76CoordChunk15

theorem case6Block76CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 64 4 case6Block76CoordinatesPrefix64 case6Block76CoordChunk16

theorem case6Block76CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 68 4 case6Block76CoordinatesPrefix68 case6Block76CoordChunk17

theorem case6Block76CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 72 4 case6Block76CoordinatesPrefix72 case6Block76CoordChunk18

theorem case6Block76Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 76 1 case6Block76CoordinatesPrefix76 case6Block76CoordChunk19

theorem case6Block76CacheLength :
    (case6LookupBlock case6BlockCache 76).length = 77 := by decide

theorem case6BlockChunk76 : case6RangeCheck case6BlockOk 76 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 76 case6Block76CacheLength case6Block76Coordinates)

end Conjectures.Erdos.P931.FourThree
