module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block0CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 0) 4 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 0) 8 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 0) 12 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 0) 16 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 0) 20 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 0) 24 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 0) 28 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 0) 32 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 0) 36 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 0) 40 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 0) 44 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 0) 48 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 0) 52 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 0) 56 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 0) 60 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 0) 64 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 0) 68 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 0) 72 4 = true := by
  decide +kernel

theorem case6Block0CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 0) 76 1 = true := by
  decide +kernel

theorem case6Block0CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 4 4 case6Block0CoordChunk0 case6Block0CoordChunk1

theorem case6Block0CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 8 4 case6Block0CoordinatesPrefix8 case6Block0CoordChunk2

theorem case6Block0CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 12 4 case6Block0CoordinatesPrefix12 case6Block0CoordChunk3

theorem case6Block0CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 16 4 case6Block0CoordinatesPrefix16 case6Block0CoordChunk4

theorem case6Block0CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 20 4 case6Block0CoordinatesPrefix20 case6Block0CoordChunk5

theorem case6Block0CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 24 4 case6Block0CoordinatesPrefix24 case6Block0CoordChunk6

theorem case6Block0CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 28 4 case6Block0CoordinatesPrefix28 case6Block0CoordChunk7

theorem case6Block0CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 32 4 case6Block0CoordinatesPrefix32 case6Block0CoordChunk8

theorem case6Block0CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 36 4 case6Block0CoordinatesPrefix36 case6Block0CoordChunk9

theorem case6Block0CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 40 4 case6Block0CoordinatesPrefix40 case6Block0CoordChunk10

theorem case6Block0CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 44 4 case6Block0CoordinatesPrefix44 case6Block0CoordChunk11

theorem case6Block0CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 48 4 case6Block0CoordinatesPrefix48 case6Block0CoordChunk12

theorem case6Block0CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 52 4 case6Block0CoordinatesPrefix52 case6Block0CoordChunk13

theorem case6Block0CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 56 4 case6Block0CoordinatesPrefix56 case6Block0CoordChunk14

theorem case6Block0CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 60 4 case6Block0CoordinatesPrefix60 case6Block0CoordChunk15

theorem case6Block0CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 64 4 case6Block0CoordinatesPrefix64 case6Block0CoordChunk16

theorem case6Block0CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 68 4 case6Block0CoordinatesPrefix68 case6Block0CoordChunk17

theorem case6Block0CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 72 4 case6Block0CoordinatesPrefix72 case6Block0CoordChunk18

theorem case6Block0Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 0) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 0) 0 76 1 case6Block0CoordinatesPrefix76 case6Block0CoordChunk19

theorem case6Block0CacheLength :
    (case6LookupBlock case6BlockCache 0).length = 77 := by decide

theorem case6BlockChunk0 : case6RangeCheck case6BlockOk 0 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 0 case6Block0CacheLength case6Block0Coordinates)

end Conjectures.Erdos.P931.FourThree
