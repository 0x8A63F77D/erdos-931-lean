module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block70CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 70) 4 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 70) 8 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 70) 12 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 70) 16 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 70) 20 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 70) 24 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 70) 28 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 70) 32 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 70) 36 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 70) 40 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 70) 44 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 70) 48 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 70) 52 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 70) 56 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 70) 60 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 70) 64 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 70) 68 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 70) 72 4 = true := by
  decide +kernel

theorem case6Block70CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 70) 76 1 = true := by
  decide +kernel

theorem case6Block70CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 4 4 case6Block70CoordChunk0 case6Block70CoordChunk1

theorem case6Block70CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 8 4 case6Block70CoordinatesPrefix8 case6Block70CoordChunk2

theorem case6Block70CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 12 4 case6Block70CoordinatesPrefix12 case6Block70CoordChunk3

theorem case6Block70CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 16 4 case6Block70CoordinatesPrefix16 case6Block70CoordChunk4

theorem case6Block70CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 20 4 case6Block70CoordinatesPrefix20 case6Block70CoordChunk5

theorem case6Block70CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 24 4 case6Block70CoordinatesPrefix24 case6Block70CoordChunk6

theorem case6Block70CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 28 4 case6Block70CoordinatesPrefix28 case6Block70CoordChunk7

theorem case6Block70CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 32 4 case6Block70CoordinatesPrefix32 case6Block70CoordChunk8

theorem case6Block70CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 36 4 case6Block70CoordinatesPrefix36 case6Block70CoordChunk9

theorem case6Block70CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 40 4 case6Block70CoordinatesPrefix40 case6Block70CoordChunk10

theorem case6Block70CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 44 4 case6Block70CoordinatesPrefix44 case6Block70CoordChunk11

theorem case6Block70CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 48 4 case6Block70CoordinatesPrefix48 case6Block70CoordChunk12

theorem case6Block70CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 52 4 case6Block70CoordinatesPrefix52 case6Block70CoordChunk13

theorem case6Block70CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 56 4 case6Block70CoordinatesPrefix56 case6Block70CoordChunk14

theorem case6Block70CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 60 4 case6Block70CoordinatesPrefix60 case6Block70CoordChunk15

theorem case6Block70CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 64 4 case6Block70CoordinatesPrefix64 case6Block70CoordChunk16

theorem case6Block70CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 68 4 case6Block70CoordinatesPrefix68 case6Block70CoordChunk17

theorem case6Block70CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 72 4 case6Block70CoordinatesPrefix72 case6Block70CoordChunk18

theorem case6Block70Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 76 1 case6Block70CoordinatesPrefix76 case6Block70CoordChunk19

theorem case6Block70CacheLength :
    (case6LookupBlock case6BlockCache 70).length = 77 := by decide

theorem case6BlockChunk70 : case6RangeCheck case6BlockOk 70 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 70 case6Block70CacheLength case6Block70Coordinates)

end Conjectures.Erdos.P931.FourThree
