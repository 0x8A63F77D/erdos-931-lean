module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block75CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 75) 4 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 75) 8 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 75) 12 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 75) 16 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 75) 20 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 75) 24 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 75) 28 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 75) 32 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 75) 36 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 75) 40 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 75) 44 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 75) 48 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 75) 52 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 75) 56 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 75) 60 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 75) 64 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 75) 68 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 75) 72 4 = true := by
  decide +kernel

theorem case6Block75CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 75) 76 1 = true := by
  decide +kernel

theorem case6Block75CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 4 4 case6Block75CoordChunk0 case6Block75CoordChunk1

theorem case6Block75CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 8 4 case6Block75CoordinatesPrefix8 case6Block75CoordChunk2

theorem case6Block75CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 12 4 case6Block75CoordinatesPrefix12 case6Block75CoordChunk3

theorem case6Block75CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 16 4 case6Block75CoordinatesPrefix16 case6Block75CoordChunk4

theorem case6Block75CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 20 4 case6Block75CoordinatesPrefix20 case6Block75CoordChunk5

theorem case6Block75CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 24 4 case6Block75CoordinatesPrefix24 case6Block75CoordChunk6

theorem case6Block75CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 28 4 case6Block75CoordinatesPrefix28 case6Block75CoordChunk7

theorem case6Block75CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 32 4 case6Block75CoordinatesPrefix32 case6Block75CoordChunk8

theorem case6Block75CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 36 4 case6Block75CoordinatesPrefix36 case6Block75CoordChunk9

theorem case6Block75CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 40 4 case6Block75CoordinatesPrefix40 case6Block75CoordChunk10

theorem case6Block75CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 44 4 case6Block75CoordinatesPrefix44 case6Block75CoordChunk11

theorem case6Block75CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 48 4 case6Block75CoordinatesPrefix48 case6Block75CoordChunk12

theorem case6Block75CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 52 4 case6Block75CoordinatesPrefix52 case6Block75CoordChunk13

theorem case6Block75CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 56 4 case6Block75CoordinatesPrefix56 case6Block75CoordChunk14

theorem case6Block75CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 60 4 case6Block75CoordinatesPrefix60 case6Block75CoordChunk15

theorem case6Block75CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 64 4 case6Block75CoordinatesPrefix64 case6Block75CoordChunk16

theorem case6Block75CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 68 4 case6Block75CoordinatesPrefix68 case6Block75CoordChunk17

theorem case6Block75CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 72 4 case6Block75CoordinatesPrefix72 case6Block75CoordChunk18

theorem case6Block75Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 76 1 case6Block75CoordinatesPrefix76 case6Block75CoordChunk19

theorem case6Block75CacheLength :
    (case6LookupBlock case6BlockCache 75).length = 77 := by decide

theorem case6BlockChunk75 : case6RangeCheck case6BlockOk 75 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 75 case6Block75CacheLength case6Block75Coordinates)

end Conjectures.Erdos.P931.FourThree
