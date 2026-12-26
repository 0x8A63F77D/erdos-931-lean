module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block20CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 20) 4 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 20) 8 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 20) 12 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 20) 16 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 20) 20 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 20) 24 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 20) 28 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 20) 32 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 20) 36 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 20) 40 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 20) 44 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 20) 48 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 20) 52 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 20) 56 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 20) 60 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 20) 64 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 20) 68 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 20) 72 4 = true := by
  decide +kernel

theorem case6Block20CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 20) 76 1 = true := by
  decide +kernel

theorem case6Block20CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 4 4 case6Block20CoordChunk0 case6Block20CoordChunk1

theorem case6Block20CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 8 4 case6Block20CoordinatesPrefix8 case6Block20CoordChunk2

theorem case6Block20CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 12 4 case6Block20CoordinatesPrefix12 case6Block20CoordChunk3

theorem case6Block20CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 16 4 case6Block20CoordinatesPrefix16 case6Block20CoordChunk4

theorem case6Block20CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 20 4 case6Block20CoordinatesPrefix20 case6Block20CoordChunk5

theorem case6Block20CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 24 4 case6Block20CoordinatesPrefix24 case6Block20CoordChunk6

theorem case6Block20CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 28 4 case6Block20CoordinatesPrefix28 case6Block20CoordChunk7

theorem case6Block20CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 32 4 case6Block20CoordinatesPrefix32 case6Block20CoordChunk8

theorem case6Block20CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 36 4 case6Block20CoordinatesPrefix36 case6Block20CoordChunk9

theorem case6Block20CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 40 4 case6Block20CoordinatesPrefix40 case6Block20CoordChunk10

theorem case6Block20CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 44 4 case6Block20CoordinatesPrefix44 case6Block20CoordChunk11

theorem case6Block20CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 48 4 case6Block20CoordinatesPrefix48 case6Block20CoordChunk12

theorem case6Block20CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 52 4 case6Block20CoordinatesPrefix52 case6Block20CoordChunk13

theorem case6Block20CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 56 4 case6Block20CoordinatesPrefix56 case6Block20CoordChunk14

theorem case6Block20CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 60 4 case6Block20CoordinatesPrefix60 case6Block20CoordChunk15

theorem case6Block20CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 64 4 case6Block20CoordinatesPrefix64 case6Block20CoordChunk16

theorem case6Block20CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 68 4 case6Block20CoordinatesPrefix68 case6Block20CoordChunk17

theorem case6Block20CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 72 4 case6Block20CoordinatesPrefix72 case6Block20CoordChunk18

theorem case6Block20Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 76 1 case6Block20CoordinatesPrefix76 case6Block20CoordChunk19

theorem case6Block20CacheLength :
    (case6LookupBlock case6BlockCache 20).length = 77 := by decide

theorem case6BlockChunk20 : case6RangeCheck case6BlockOk 20 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 20 case6Block20CacheLength case6Block20Coordinates)

end Conjectures.Erdos.P931.FourThree
