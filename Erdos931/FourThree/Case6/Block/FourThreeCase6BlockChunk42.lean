module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block42CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 42) 4 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 42) 8 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 42) 12 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 42) 16 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 42) 20 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 42) 24 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 42) 28 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 42) 32 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 42) 36 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 42) 40 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 42) 44 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 42) 48 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 42) 52 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 42) 56 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 42) 60 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 42) 64 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 42) 68 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 42) 72 4 = true := by
  decide +kernel

theorem case6Block42CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 42) 76 1 = true := by
  decide +kernel

theorem case6Block42CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 4 4 case6Block42CoordChunk0 case6Block42CoordChunk1

theorem case6Block42CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 8 4 case6Block42CoordinatesPrefix8 case6Block42CoordChunk2

theorem case6Block42CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 12 4 case6Block42CoordinatesPrefix12 case6Block42CoordChunk3

theorem case6Block42CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 16 4 case6Block42CoordinatesPrefix16 case6Block42CoordChunk4

theorem case6Block42CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 20 4 case6Block42CoordinatesPrefix20 case6Block42CoordChunk5

theorem case6Block42CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 24 4 case6Block42CoordinatesPrefix24 case6Block42CoordChunk6

theorem case6Block42CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 28 4 case6Block42CoordinatesPrefix28 case6Block42CoordChunk7

theorem case6Block42CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 32 4 case6Block42CoordinatesPrefix32 case6Block42CoordChunk8

theorem case6Block42CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 36 4 case6Block42CoordinatesPrefix36 case6Block42CoordChunk9

theorem case6Block42CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 40 4 case6Block42CoordinatesPrefix40 case6Block42CoordChunk10

theorem case6Block42CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 44 4 case6Block42CoordinatesPrefix44 case6Block42CoordChunk11

theorem case6Block42CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 48 4 case6Block42CoordinatesPrefix48 case6Block42CoordChunk12

theorem case6Block42CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 52 4 case6Block42CoordinatesPrefix52 case6Block42CoordChunk13

theorem case6Block42CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 56 4 case6Block42CoordinatesPrefix56 case6Block42CoordChunk14

theorem case6Block42CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 60 4 case6Block42CoordinatesPrefix60 case6Block42CoordChunk15

theorem case6Block42CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 64 4 case6Block42CoordinatesPrefix64 case6Block42CoordChunk16

theorem case6Block42CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 68 4 case6Block42CoordinatesPrefix68 case6Block42CoordChunk17

theorem case6Block42CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 72 4 case6Block42CoordinatesPrefix72 case6Block42CoordChunk18

theorem case6Block42Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 76 1 case6Block42CoordinatesPrefix76 case6Block42CoordChunk19

theorem case6Block42CacheLength :
    (case6LookupBlock case6BlockCache 42).length = 77 := by decide

theorem case6BlockChunk42 : case6RangeCheck case6BlockOk 42 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 42 case6Block42CacheLength case6Block42Coordinates)

end Conjectures.Erdos.P931.FourThree
