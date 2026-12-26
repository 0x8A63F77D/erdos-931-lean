module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block78CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 78) 4 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 78) 8 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 78) 12 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 78) 16 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 78) 20 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 78) 24 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 78) 28 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 78) 32 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 78) 36 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 78) 40 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 78) 44 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 78) 48 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 78) 52 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 78) 56 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 78) 60 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 78) 64 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 78) 68 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 78) 72 4 = true := by
  decide +kernel

theorem case6Block78CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 78) 76 1 = true := by
  decide +kernel

theorem case6Block78CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 4 4 case6Block78CoordChunk0 case6Block78CoordChunk1

theorem case6Block78CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 8 4 case6Block78CoordinatesPrefix8 case6Block78CoordChunk2

theorem case6Block78CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 12 4 case6Block78CoordinatesPrefix12 case6Block78CoordChunk3

theorem case6Block78CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 16 4 case6Block78CoordinatesPrefix16 case6Block78CoordChunk4

theorem case6Block78CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 20 4 case6Block78CoordinatesPrefix20 case6Block78CoordChunk5

theorem case6Block78CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 24 4 case6Block78CoordinatesPrefix24 case6Block78CoordChunk6

theorem case6Block78CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 28 4 case6Block78CoordinatesPrefix28 case6Block78CoordChunk7

theorem case6Block78CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 32 4 case6Block78CoordinatesPrefix32 case6Block78CoordChunk8

theorem case6Block78CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 36 4 case6Block78CoordinatesPrefix36 case6Block78CoordChunk9

theorem case6Block78CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 40 4 case6Block78CoordinatesPrefix40 case6Block78CoordChunk10

theorem case6Block78CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 44 4 case6Block78CoordinatesPrefix44 case6Block78CoordChunk11

theorem case6Block78CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 48 4 case6Block78CoordinatesPrefix48 case6Block78CoordChunk12

theorem case6Block78CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 52 4 case6Block78CoordinatesPrefix52 case6Block78CoordChunk13

theorem case6Block78CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 56 4 case6Block78CoordinatesPrefix56 case6Block78CoordChunk14

theorem case6Block78CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 60 4 case6Block78CoordinatesPrefix60 case6Block78CoordChunk15

theorem case6Block78CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 64 4 case6Block78CoordinatesPrefix64 case6Block78CoordChunk16

theorem case6Block78CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 68 4 case6Block78CoordinatesPrefix68 case6Block78CoordChunk17

theorem case6Block78CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 72 4 case6Block78CoordinatesPrefix72 case6Block78CoordChunk18

theorem case6Block78Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 76 1 case6Block78CoordinatesPrefix76 case6Block78CoordChunk19

theorem case6Block78CacheLength :
    (case6LookupBlock case6BlockCache 78).length = 77 := by decide

theorem case6BlockChunk78 : case6RangeCheck case6BlockOk 78 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 78 case6Block78CacheLength case6Block78Coordinates)

end Conjectures.Erdos.P931.FourThree
