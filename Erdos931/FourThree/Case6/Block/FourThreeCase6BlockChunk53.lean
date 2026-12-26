module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block53CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 53) 4 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 53) 8 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 53) 12 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 53) 16 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 53) 20 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 53) 24 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 53) 28 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 53) 32 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 53) 36 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 53) 40 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 53) 44 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 53) 48 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 53) 52 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 53) 56 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 53) 60 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 53) 64 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 53) 68 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 53) 72 4 = true := by
  decide +kernel

theorem case6Block53CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 53) 76 1 = true := by
  decide +kernel

theorem case6Block53CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 4 4 case6Block53CoordChunk0 case6Block53CoordChunk1

theorem case6Block53CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 8 4 case6Block53CoordinatesPrefix8 case6Block53CoordChunk2

theorem case6Block53CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 12 4 case6Block53CoordinatesPrefix12 case6Block53CoordChunk3

theorem case6Block53CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 16 4 case6Block53CoordinatesPrefix16 case6Block53CoordChunk4

theorem case6Block53CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 20 4 case6Block53CoordinatesPrefix20 case6Block53CoordChunk5

theorem case6Block53CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 24 4 case6Block53CoordinatesPrefix24 case6Block53CoordChunk6

theorem case6Block53CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 28 4 case6Block53CoordinatesPrefix28 case6Block53CoordChunk7

theorem case6Block53CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 32 4 case6Block53CoordinatesPrefix32 case6Block53CoordChunk8

theorem case6Block53CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 36 4 case6Block53CoordinatesPrefix36 case6Block53CoordChunk9

theorem case6Block53CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 40 4 case6Block53CoordinatesPrefix40 case6Block53CoordChunk10

theorem case6Block53CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 44 4 case6Block53CoordinatesPrefix44 case6Block53CoordChunk11

theorem case6Block53CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 48 4 case6Block53CoordinatesPrefix48 case6Block53CoordChunk12

theorem case6Block53CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 52 4 case6Block53CoordinatesPrefix52 case6Block53CoordChunk13

theorem case6Block53CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 56 4 case6Block53CoordinatesPrefix56 case6Block53CoordChunk14

theorem case6Block53CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 60 4 case6Block53CoordinatesPrefix60 case6Block53CoordChunk15

theorem case6Block53CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 64 4 case6Block53CoordinatesPrefix64 case6Block53CoordChunk16

theorem case6Block53CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 68 4 case6Block53CoordinatesPrefix68 case6Block53CoordChunk17

theorem case6Block53CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 72 4 case6Block53CoordinatesPrefix72 case6Block53CoordChunk18

theorem case6Block53Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 53) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 53) 0 76 1 case6Block53CoordinatesPrefix76 case6Block53CoordChunk19

theorem case6Block53CacheLength :
    (case6LookupBlock case6BlockCache 53).length = 77 := by decide

theorem case6BlockChunk53 : case6RangeCheck case6BlockOk 53 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 53 case6Block53CacheLength case6Block53Coordinates)

end Conjectures.Erdos.P931.FourThree
