module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block7CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 7) 4 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 7) 8 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 7) 12 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 7) 16 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 7) 20 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 7) 24 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 7) 28 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 7) 32 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 7) 36 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 7) 40 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 7) 44 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 7) 48 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 7) 52 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 7) 56 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 7) 60 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 7) 64 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 7) 68 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 7) 72 4 = true := by
  decide +kernel

theorem case6Block7CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 7) 76 1 = true := by
  decide +kernel

theorem case6Block7CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 4 4 case6Block7CoordChunk0 case6Block7CoordChunk1

theorem case6Block7CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 8 4 case6Block7CoordinatesPrefix8 case6Block7CoordChunk2

theorem case6Block7CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 12 4 case6Block7CoordinatesPrefix12 case6Block7CoordChunk3

theorem case6Block7CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 16 4 case6Block7CoordinatesPrefix16 case6Block7CoordChunk4

theorem case6Block7CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 20 4 case6Block7CoordinatesPrefix20 case6Block7CoordChunk5

theorem case6Block7CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 24 4 case6Block7CoordinatesPrefix24 case6Block7CoordChunk6

theorem case6Block7CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 28 4 case6Block7CoordinatesPrefix28 case6Block7CoordChunk7

theorem case6Block7CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 32 4 case6Block7CoordinatesPrefix32 case6Block7CoordChunk8

theorem case6Block7CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 36 4 case6Block7CoordinatesPrefix36 case6Block7CoordChunk9

theorem case6Block7CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 40 4 case6Block7CoordinatesPrefix40 case6Block7CoordChunk10

theorem case6Block7CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 44 4 case6Block7CoordinatesPrefix44 case6Block7CoordChunk11

theorem case6Block7CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 48 4 case6Block7CoordinatesPrefix48 case6Block7CoordChunk12

theorem case6Block7CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 52 4 case6Block7CoordinatesPrefix52 case6Block7CoordChunk13

theorem case6Block7CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 56 4 case6Block7CoordinatesPrefix56 case6Block7CoordChunk14

theorem case6Block7CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 60 4 case6Block7CoordinatesPrefix60 case6Block7CoordChunk15

theorem case6Block7CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 64 4 case6Block7CoordinatesPrefix64 case6Block7CoordChunk16

theorem case6Block7CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 68 4 case6Block7CoordinatesPrefix68 case6Block7CoordChunk17

theorem case6Block7CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 72 4 case6Block7CoordinatesPrefix72 case6Block7CoordChunk18

theorem case6Block7Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 7) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 7) 0 76 1 case6Block7CoordinatesPrefix76 case6Block7CoordChunk19

theorem case6Block7CacheLength :
    (case6LookupBlock case6BlockCache 7).length = 77 := by decide

theorem case6BlockChunk7 : case6RangeCheck case6BlockOk 7 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 7 case6Block7CacheLength case6Block7Coordinates)

end Conjectures.Erdos.P931.FourThree
