module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block99CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 99) 4 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 99) 8 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 99) 12 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 99) 16 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 99) 20 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 99) 24 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 99) 28 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 99) 32 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 99) 36 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 99) 40 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 99) 44 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 99) 48 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 99) 52 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 99) 56 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 99) 60 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 99) 64 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 99) 68 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 99) 72 4 = true := by
  decide +kernel

theorem case6Block99CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 99) 76 1 = true := by
  decide +kernel

theorem case6Block99CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 4 4 case6Block99CoordChunk0 case6Block99CoordChunk1

theorem case6Block99CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 8 4 case6Block99CoordinatesPrefix8 case6Block99CoordChunk2

theorem case6Block99CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 12 4 case6Block99CoordinatesPrefix12 case6Block99CoordChunk3

theorem case6Block99CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 16 4 case6Block99CoordinatesPrefix16 case6Block99CoordChunk4

theorem case6Block99CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 20 4 case6Block99CoordinatesPrefix20 case6Block99CoordChunk5

theorem case6Block99CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 24 4 case6Block99CoordinatesPrefix24 case6Block99CoordChunk6

theorem case6Block99CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 28 4 case6Block99CoordinatesPrefix28 case6Block99CoordChunk7

theorem case6Block99CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 32 4 case6Block99CoordinatesPrefix32 case6Block99CoordChunk8

theorem case6Block99CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 36 4 case6Block99CoordinatesPrefix36 case6Block99CoordChunk9

theorem case6Block99CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 40 4 case6Block99CoordinatesPrefix40 case6Block99CoordChunk10

theorem case6Block99CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 44 4 case6Block99CoordinatesPrefix44 case6Block99CoordChunk11

theorem case6Block99CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 48 4 case6Block99CoordinatesPrefix48 case6Block99CoordChunk12

theorem case6Block99CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 52 4 case6Block99CoordinatesPrefix52 case6Block99CoordChunk13

theorem case6Block99CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 56 4 case6Block99CoordinatesPrefix56 case6Block99CoordChunk14

theorem case6Block99CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 60 4 case6Block99CoordinatesPrefix60 case6Block99CoordChunk15

theorem case6Block99CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 64 4 case6Block99CoordinatesPrefix64 case6Block99CoordChunk16

theorem case6Block99CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 68 4 case6Block99CoordinatesPrefix68 case6Block99CoordChunk17

theorem case6Block99CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 72 4 case6Block99CoordinatesPrefix72 case6Block99CoordChunk18

theorem case6Block99Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 76 1 case6Block99CoordinatesPrefix76 case6Block99CoordChunk19

theorem case6Block99CacheLength :
    (case6LookupBlock case6BlockCache 99).length = 77 := by decide

theorem case6BlockChunk99 : case6RangeCheck case6BlockOk 99 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 99 case6Block99CacheLength case6Block99Coordinates)

end Conjectures.Erdos.P931.FourThree
