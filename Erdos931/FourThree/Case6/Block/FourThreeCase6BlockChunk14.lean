module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block14CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 14) 4 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 14) 8 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 14) 12 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 14) 16 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 14) 20 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 14) 24 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 14) 28 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 14) 32 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 14) 36 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 14) 40 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 14) 44 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 14) 48 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 14) 52 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 14) 56 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 14) 60 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 14) 64 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 14) 68 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 14) 72 4 = true := by
  decide +kernel

theorem case6Block14CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 14) 76 1 = true := by
  decide +kernel

theorem case6Block14CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 4 4 case6Block14CoordChunk0 case6Block14CoordChunk1

theorem case6Block14CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 8 4 case6Block14CoordinatesPrefix8 case6Block14CoordChunk2

theorem case6Block14CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 12 4 case6Block14CoordinatesPrefix12 case6Block14CoordChunk3

theorem case6Block14CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 16 4 case6Block14CoordinatesPrefix16 case6Block14CoordChunk4

theorem case6Block14CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 20 4 case6Block14CoordinatesPrefix20 case6Block14CoordChunk5

theorem case6Block14CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 24 4 case6Block14CoordinatesPrefix24 case6Block14CoordChunk6

theorem case6Block14CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 28 4 case6Block14CoordinatesPrefix28 case6Block14CoordChunk7

theorem case6Block14CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 32 4 case6Block14CoordinatesPrefix32 case6Block14CoordChunk8

theorem case6Block14CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 36 4 case6Block14CoordinatesPrefix36 case6Block14CoordChunk9

theorem case6Block14CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 40 4 case6Block14CoordinatesPrefix40 case6Block14CoordChunk10

theorem case6Block14CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 44 4 case6Block14CoordinatesPrefix44 case6Block14CoordChunk11

theorem case6Block14CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 48 4 case6Block14CoordinatesPrefix48 case6Block14CoordChunk12

theorem case6Block14CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 52 4 case6Block14CoordinatesPrefix52 case6Block14CoordChunk13

theorem case6Block14CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 56 4 case6Block14CoordinatesPrefix56 case6Block14CoordChunk14

theorem case6Block14CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 60 4 case6Block14CoordinatesPrefix60 case6Block14CoordChunk15

theorem case6Block14CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 64 4 case6Block14CoordinatesPrefix64 case6Block14CoordChunk16

theorem case6Block14CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 68 4 case6Block14CoordinatesPrefix68 case6Block14CoordChunk17

theorem case6Block14CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 72 4 case6Block14CoordinatesPrefix72 case6Block14CoordChunk18

theorem case6Block14Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 14) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 14) 0 76 1 case6Block14CoordinatesPrefix76 case6Block14CoordChunk19

theorem case6Block14CacheLength :
    (case6LookupBlock case6BlockCache 14).length = 77 := by decide

theorem case6BlockChunk14 : case6RangeCheck case6BlockOk 14 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 14 case6Block14CacheLength case6Block14Coordinates)

end Conjectures.Erdos.P931.FourThree
