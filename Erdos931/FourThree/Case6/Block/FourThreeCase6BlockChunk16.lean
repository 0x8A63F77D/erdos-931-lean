module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block16CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 16) 4 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 16) 8 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 16) 12 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 16) 16 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 16) 20 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 16) 24 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 16) 28 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 16) 32 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 16) 36 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 16) 40 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 16) 44 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 16) 48 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 16) 52 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 16) 56 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 16) 60 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 16) 64 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 16) 68 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 16) 72 4 = true := by
  decide +kernel

theorem case6Block16CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 16) 76 1 = true := by
  decide +kernel

theorem case6Block16CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 4 4 case6Block16CoordChunk0 case6Block16CoordChunk1

theorem case6Block16CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 8 4 case6Block16CoordinatesPrefix8 case6Block16CoordChunk2

theorem case6Block16CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 12 4 case6Block16CoordinatesPrefix12 case6Block16CoordChunk3

theorem case6Block16CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 16 4 case6Block16CoordinatesPrefix16 case6Block16CoordChunk4

theorem case6Block16CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 20 4 case6Block16CoordinatesPrefix20 case6Block16CoordChunk5

theorem case6Block16CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 24 4 case6Block16CoordinatesPrefix24 case6Block16CoordChunk6

theorem case6Block16CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 28 4 case6Block16CoordinatesPrefix28 case6Block16CoordChunk7

theorem case6Block16CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 32 4 case6Block16CoordinatesPrefix32 case6Block16CoordChunk8

theorem case6Block16CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 36 4 case6Block16CoordinatesPrefix36 case6Block16CoordChunk9

theorem case6Block16CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 40 4 case6Block16CoordinatesPrefix40 case6Block16CoordChunk10

theorem case6Block16CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 44 4 case6Block16CoordinatesPrefix44 case6Block16CoordChunk11

theorem case6Block16CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 48 4 case6Block16CoordinatesPrefix48 case6Block16CoordChunk12

theorem case6Block16CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 52 4 case6Block16CoordinatesPrefix52 case6Block16CoordChunk13

theorem case6Block16CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 56 4 case6Block16CoordinatesPrefix56 case6Block16CoordChunk14

theorem case6Block16CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 60 4 case6Block16CoordinatesPrefix60 case6Block16CoordChunk15

theorem case6Block16CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 64 4 case6Block16CoordinatesPrefix64 case6Block16CoordChunk16

theorem case6Block16CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 68 4 case6Block16CoordinatesPrefix68 case6Block16CoordChunk17

theorem case6Block16CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 72 4 case6Block16CoordinatesPrefix72 case6Block16CoordChunk18

theorem case6Block16Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 76 1 case6Block16CoordinatesPrefix76 case6Block16CoordChunk19

theorem case6Block16CacheLength :
    (case6LookupBlock case6BlockCache 16).length = 77 := by decide

theorem case6BlockChunk16 : case6RangeCheck case6BlockOk 16 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 16 case6Block16CacheLength case6Block16Coordinates)

end Conjectures.Erdos.P931.FourThree
