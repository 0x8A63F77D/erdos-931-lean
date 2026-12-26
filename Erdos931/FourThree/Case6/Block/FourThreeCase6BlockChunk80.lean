module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block80CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 80) 4 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 80) 8 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 80) 12 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 80) 16 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 80) 20 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 80) 24 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 80) 28 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 80) 32 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 80) 36 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 80) 40 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 80) 44 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 80) 48 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 80) 52 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 80) 56 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 80) 60 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 80) 64 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 80) 68 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 80) 72 4 = true := by
  decide +kernel

theorem case6Block80CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 80) 76 1 = true := by
  decide +kernel

theorem case6Block80CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 4 4 case6Block80CoordChunk0 case6Block80CoordChunk1

theorem case6Block80CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 8 4 case6Block80CoordinatesPrefix8 case6Block80CoordChunk2

theorem case6Block80CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 12 4 case6Block80CoordinatesPrefix12 case6Block80CoordChunk3

theorem case6Block80CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 16 4 case6Block80CoordinatesPrefix16 case6Block80CoordChunk4

theorem case6Block80CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 20 4 case6Block80CoordinatesPrefix20 case6Block80CoordChunk5

theorem case6Block80CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 24 4 case6Block80CoordinatesPrefix24 case6Block80CoordChunk6

theorem case6Block80CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 28 4 case6Block80CoordinatesPrefix28 case6Block80CoordChunk7

theorem case6Block80CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 32 4 case6Block80CoordinatesPrefix32 case6Block80CoordChunk8

theorem case6Block80CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 36 4 case6Block80CoordinatesPrefix36 case6Block80CoordChunk9

theorem case6Block80CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 40 4 case6Block80CoordinatesPrefix40 case6Block80CoordChunk10

theorem case6Block80CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 44 4 case6Block80CoordinatesPrefix44 case6Block80CoordChunk11

theorem case6Block80CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 48 4 case6Block80CoordinatesPrefix48 case6Block80CoordChunk12

theorem case6Block80CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 52 4 case6Block80CoordinatesPrefix52 case6Block80CoordChunk13

theorem case6Block80CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 56 4 case6Block80CoordinatesPrefix56 case6Block80CoordChunk14

theorem case6Block80CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 60 4 case6Block80CoordinatesPrefix60 case6Block80CoordChunk15

theorem case6Block80CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 64 4 case6Block80CoordinatesPrefix64 case6Block80CoordChunk16

theorem case6Block80CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 68 4 case6Block80CoordinatesPrefix68 case6Block80CoordChunk17

theorem case6Block80CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 72 4 case6Block80CoordinatesPrefix72 case6Block80CoordChunk18

theorem case6Block80Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 80) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 80) 0 76 1 case6Block80CoordinatesPrefix76 case6Block80CoordChunk19

theorem case6Block80CacheLength :
    (case6LookupBlock case6BlockCache 80).length = 77 := by decide

theorem case6BlockChunk80 : case6RangeCheck case6BlockOk 80 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 80 case6Block80CacheLength case6Block80Coordinates)

end Conjectures.Erdos.P931.FourThree
