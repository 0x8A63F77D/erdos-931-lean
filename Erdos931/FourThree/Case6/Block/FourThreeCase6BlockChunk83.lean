module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block83CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 83) 4 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 83) 8 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 83) 12 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 83) 16 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 83) 20 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 83) 24 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 83) 28 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 83) 32 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 83) 36 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 83) 40 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 83) 44 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 83) 48 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 83) 52 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 83) 56 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 83) 60 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 83) 64 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 83) 68 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 83) 72 4 = true := by
  decide +kernel

theorem case6Block83CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 83) 76 1 = true := by
  decide +kernel

theorem case6Block83CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 4 4 case6Block83CoordChunk0 case6Block83CoordChunk1

theorem case6Block83CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 8 4 case6Block83CoordinatesPrefix8 case6Block83CoordChunk2

theorem case6Block83CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 12 4 case6Block83CoordinatesPrefix12 case6Block83CoordChunk3

theorem case6Block83CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 16 4 case6Block83CoordinatesPrefix16 case6Block83CoordChunk4

theorem case6Block83CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 20 4 case6Block83CoordinatesPrefix20 case6Block83CoordChunk5

theorem case6Block83CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 24 4 case6Block83CoordinatesPrefix24 case6Block83CoordChunk6

theorem case6Block83CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 28 4 case6Block83CoordinatesPrefix28 case6Block83CoordChunk7

theorem case6Block83CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 32 4 case6Block83CoordinatesPrefix32 case6Block83CoordChunk8

theorem case6Block83CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 36 4 case6Block83CoordinatesPrefix36 case6Block83CoordChunk9

theorem case6Block83CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 40 4 case6Block83CoordinatesPrefix40 case6Block83CoordChunk10

theorem case6Block83CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 44 4 case6Block83CoordinatesPrefix44 case6Block83CoordChunk11

theorem case6Block83CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 48 4 case6Block83CoordinatesPrefix48 case6Block83CoordChunk12

theorem case6Block83CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 52 4 case6Block83CoordinatesPrefix52 case6Block83CoordChunk13

theorem case6Block83CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 56 4 case6Block83CoordinatesPrefix56 case6Block83CoordChunk14

theorem case6Block83CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 60 4 case6Block83CoordinatesPrefix60 case6Block83CoordChunk15

theorem case6Block83CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 64 4 case6Block83CoordinatesPrefix64 case6Block83CoordChunk16

theorem case6Block83CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 68 4 case6Block83CoordinatesPrefix68 case6Block83CoordChunk17

theorem case6Block83CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 72 4 case6Block83CoordinatesPrefix72 case6Block83CoordChunk18

theorem case6Block83Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 83) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 83) 0 76 1 case6Block83CoordinatesPrefix76 case6Block83CoordChunk19

theorem case6Block83CacheLength :
    (case6LookupBlock case6BlockCache 83).length = 77 := by decide

theorem case6BlockChunk83 : case6RangeCheck case6BlockOk 83 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 83 case6Block83CacheLength case6Block83Coordinates)

end Conjectures.Erdos.P931.FourThree
