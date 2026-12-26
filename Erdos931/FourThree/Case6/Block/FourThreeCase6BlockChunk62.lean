module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block62CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 62) 4 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 62) 8 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 62) 12 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 62) 16 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 62) 20 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 62) 24 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 62) 28 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 62) 32 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 62) 36 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 62) 40 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 62) 44 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 62) 48 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 62) 52 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 62) 56 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 62) 60 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 62) 64 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 62) 68 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 62) 72 4 = true := by
  decide +kernel

theorem case6Block62CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 62) 76 1 = true := by
  decide +kernel

theorem case6Block62CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 4 4 case6Block62CoordChunk0 case6Block62CoordChunk1

theorem case6Block62CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 8 4 case6Block62CoordinatesPrefix8 case6Block62CoordChunk2

theorem case6Block62CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 12 4 case6Block62CoordinatesPrefix12 case6Block62CoordChunk3

theorem case6Block62CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 16 4 case6Block62CoordinatesPrefix16 case6Block62CoordChunk4

theorem case6Block62CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 20 4 case6Block62CoordinatesPrefix20 case6Block62CoordChunk5

theorem case6Block62CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 24 4 case6Block62CoordinatesPrefix24 case6Block62CoordChunk6

theorem case6Block62CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 28 4 case6Block62CoordinatesPrefix28 case6Block62CoordChunk7

theorem case6Block62CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 32 4 case6Block62CoordinatesPrefix32 case6Block62CoordChunk8

theorem case6Block62CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 36 4 case6Block62CoordinatesPrefix36 case6Block62CoordChunk9

theorem case6Block62CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 40 4 case6Block62CoordinatesPrefix40 case6Block62CoordChunk10

theorem case6Block62CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 44 4 case6Block62CoordinatesPrefix44 case6Block62CoordChunk11

theorem case6Block62CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 48 4 case6Block62CoordinatesPrefix48 case6Block62CoordChunk12

theorem case6Block62CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 52 4 case6Block62CoordinatesPrefix52 case6Block62CoordChunk13

theorem case6Block62CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 56 4 case6Block62CoordinatesPrefix56 case6Block62CoordChunk14

theorem case6Block62CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 60 4 case6Block62CoordinatesPrefix60 case6Block62CoordChunk15

theorem case6Block62CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 64 4 case6Block62CoordinatesPrefix64 case6Block62CoordChunk16

theorem case6Block62CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 68 4 case6Block62CoordinatesPrefix68 case6Block62CoordChunk17

theorem case6Block62CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 72 4 case6Block62CoordinatesPrefix72 case6Block62CoordChunk18

theorem case6Block62Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 62) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 62) 0 76 1 case6Block62CoordinatesPrefix76 case6Block62CoordChunk19

theorem case6Block62CacheLength :
    (case6LookupBlock case6BlockCache 62).length = 77 := by decide

theorem case6BlockChunk62 : case6RangeCheck case6BlockOk 62 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 62 case6Block62CacheLength case6Block62Coordinates)

end Conjectures.Erdos.P931.FourThree
