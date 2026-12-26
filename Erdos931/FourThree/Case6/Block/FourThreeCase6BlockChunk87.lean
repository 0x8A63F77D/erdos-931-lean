module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block87CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 87) 4 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 87) 8 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 87) 12 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 87) 16 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 87) 20 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 87) 24 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 87) 28 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 87) 32 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 87) 36 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 87) 40 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 87) 44 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 87) 48 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 87) 52 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 87) 56 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 87) 60 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 87) 64 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 87) 68 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 87) 72 4 = true := by
  decide +kernel

theorem case6Block87CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 87) 76 1 = true := by
  decide +kernel

theorem case6Block87CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 4 4 case6Block87CoordChunk0 case6Block87CoordChunk1

theorem case6Block87CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 8 4 case6Block87CoordinatesPrefix8 case6Block87CoordChunk2

theorem case6Block87CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 12 4 case6Block87CoordinatesPrefix12 case6Block87CoordChunk3

theorem case6Block87CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 16 4 case6Block87CoordinatesPrefix16 case6Block87CoordChunk4

theorem case6Block87CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 20 4 case6Block87CoordinatesPrefix20 case6Block87CoordChunk5

theorem case6Block87CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 24 4 case6Block87CoordinatesPrefix24 case6Block87CoordChunk6

theorem case6Block87CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 28 4 case6Block87CoordinatesPrefix28 case6Block87CoordChunk7

theorem case6Block87CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 32 4 case6Block87CoordinatesPrefix32 case6Block87CoordChunk8

theorem case6Block87CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 36 4 case6Block87CoordinatesPrefix36 case6Block87CoordChunk9

theorem case6Block87CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 40 4 case6Block87CoordinatesPrefix40 case6Block87CoordChunk10

theorem case6Block87CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 44 4 case6Block87CoordinatesPrefix44 case6Block87CoordChunk11

theorem case6Block87CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 48 4 case6Block87CoordinatesPrefix48 case6Block87CoordChunk12

theorem case6Block87CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 52 4 case6Block87CoordinatesPrefix52 case6Block87CoordChunk13

theorem case6Block87CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 56 4 case6Block87CoordinatesPrefix56 case6Block87CoordChunk14

theorem case6Block87CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 60 4 case6Block87CoordinatesPrefix60 case6Block87CoordChunk15

theorem case6Block87CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 64 4 case6Block87CoordinatesPrefix64 case6Block87CoordChunk16

theorem case6Block87CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 68 4 case6Block87CoordinatesPrefix68 case6Block87CoordChunk17

theorem case6Block87CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 72 4 case6Block87CoordinatesPrefix72 case6Block87CoordChunk18

theorem case6Block87Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 87) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 87) 0 76 1 case6Block87CoordinatesPrefix76 case6Block87CoordChunk19

theorem case6Block87CacheLength :
    (case6LookupBlock case6BlockCache 87).length = 77 := by decide

theorem case6BlockChunk87 : case6RangeCheck case6BlockOk 87 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 87 case6Block87CacheLength case6Block87Coordinates)

end Conjectures.Erdos.P931.FourThree
