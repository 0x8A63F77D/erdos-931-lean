module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block15CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 15) 4 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 15) 8 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 15) 12 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 15) 16 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 15) 20 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 15) 24 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 15) 28 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 15) 32 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 15) 36 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 15) 40 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 15) 44 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 15) 48 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 15) 52 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 15) 56 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 15) 60 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 15) 64 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 15) 68 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 15) 72 4 = true := by
  decide +kernel

theorem case6Block15CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 15) 76 1 = true := by
  decide +kernel

theorem case6Block15CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 4 4 case6Block15CoordChunk0 case6Block15CoordChunk1

theorem case6Block15CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 8 4 case6Block15CoordinatesPrefix8 case6Block15CoordChunk2

theorem case6Block15CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 12 4 case6Block15CoordinatesPrefix12 case6Block15CoordChunk3

theorem case6Block15CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 16 4 case6Block15CoordinatesPrefix16 case6Block15CoordChunk4

theorem case6Block15CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 20 4 case6Block15CoordinatesPrefix20 case6Block15CoordChunk5

theorem case6Block15CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 24 4 case6Block15CoordinatesPrefix24 case6Block15CoordChunk6

theorem case6Block15CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 28 4 case6Block15CoordinatesPrefix28 case6Block15CoordChunk7

theorem case6Block15CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 32 4 case6Block15CoordinatesPrefix32 case6Block15CoordChunk8

theorem case6Block15CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 36 4 case6Block15CoordinatesPrefix36 case6Block15CoordChunk9

theorem case6Block15CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 40 4 case6Block15CoordinatesPrefix40 case6Block15CoordChunk10

theorem case6Block15CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 44 4 case6Block15CoordinatesPrefix44 case6Block15CoordChunk11

theorem case6Block15CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 48 4 case6Block15CoordinatesPrefix48 case6Block15CoordChunk12

theorem case6Block15CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 52 4 case6Block15CoordinatesPrefix52 case6Block15CoordChunk13

theorem case6Block15CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 56 4 case6Block15CoordinatesPrefix56 case6Block15CoordChunk14

theorem case6Block15CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 60 4 case6Block15CoordinatesPrefix60 case6Block15CoordChunk15

theorem case6Block15CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 64 4 case6Block15CoordinatesPrefix64 case6Block15CoordChunk16

theorem case6Block15CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 68 4 case6Block15CoordinatesPrefix68 case6Block15CoordChunk17

theorem case6Block15CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 72 4 case6Block15CoordinatesPrefix72 case6Block15CoordChunk18

theorem case6Block15Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 15) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 15) 0 76 1 case6Block15CoordinatesPrefix76 case6Block15CoordChunk19

theorem case6Block15CacheLength :
    (case6LookupBlock case6BlockCache 15).length = 77 := by decide

theorem case6BlockChunk15 : case6RangeCheck case6BlockOk 15 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 15 case6Block15CacheLength case6Block15Coordinates)

end Conjectures.Erdos.P931.FourThree
