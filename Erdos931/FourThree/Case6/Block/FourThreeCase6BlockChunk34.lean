module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block34CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 34) 4 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 34) 8 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 34) 12 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 34) 16 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 34) 20 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 34) 24 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 34) 28 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 34) 32 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 34) 36 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 34) 40 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 34) 44 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 34) 48 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 34) 52 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 34) 56 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 34) 60 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 34) 64 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 34) 68 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 34) 72 4 = true := by
  decide +kernel

theorem case6Block34CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 34) 76 1 = true := by
  decide +kernel

theorem case6Block34CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 4 4 case6Block34CoordChunk0 case6Block34CoordChunk1

theorem case6Block34CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 8 4 case6Block34CoordinatesPrefix8 case6Block34CoordChunk2

theorem case6Block34CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 12 4 case6Block34CoordinatesPrefix12 case6Block34CoordChunk3

theorem case6Block34CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 16 4 case6Block34CoordinatesPrefix16 case6Block34CoordChunk4

theorem case6Block34CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 20 4 case6Block34CoordinatesPrefix20 case6Block34CoordChunk5

theorem case6Block34CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 24 4 case6Block34CoordinatesPrefix24 case6Block34CoordChunk6

theorem case6Block34CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 28 4 case6Block34CoordinatesPrefix28 case6Block34CoordChunk7

theorem case6Block34CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 32 4 case6Block34CoordinatesPrefix32 case6Block34CoordChunk8

theorem case6Block34CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 36 4 case6Block34CoordinatesPrefix36 case6Block34CoordChunk9

theorem case6Block34CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 40 4 case6Block34CoordinatesPrefix40 case6Block34CoordChunk10

theorem case6Block34CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 44 4 case6Block34CoordinatesPrefix44 case6Block34CoordChunk11

theorem case6Block34CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 48 4 case6Block34CoordinatesPrefix48 case6Block34CoordChunk12

theorem case6Block34CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 52 4 case6Block34CoordinatesPrefix52 case6Block34CoordChunk13

theorem case6Block34CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 56 4 case6Block34CoordinatesPrefix56 case6Block34CoordChunk14

theorem case6Block34CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 60 4 case6Block34CoordinatesPrefix60 case6Block34CoordChunk15

theorem case6Block34CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 64 4 case6Block34CoordinatesPrefix64 case6Block34CoordChunk16

theorem case6Block34CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 68 4 case6Block34CoordinatesPrefix68 case6Block34CoordChunk17

theorem case6Block34CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 72 4 case6Block34CoordinatesPrefix72 case6Block34CoordChunk18

theorem case6Block34Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 76 1 case6Block34CoordinatesPrefix76 case6Block34CoordChunk19

theorem case6Block34CacheLength :
    (case6LookupBlock case6BlockCache 34).length = 77 := by decide

theorem case6BlockChunk34 : case6RangeCheck case6BlockOk 34 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 34 case6Block34CacheLength case6Block34Coordinates)

end Conjectures.Erdos.P931.FourThree
