module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block44CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 44) 4 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 44) 8 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 44) 12 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 44) 16 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 44) 20 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 44) 24 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 44) 28 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 44) 32 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 44) 36 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 44) 40 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 44) 44 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 44) 48 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 44) 52 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 44) 56 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 44) 60 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 44) 64 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 44) 68 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 44) 72 4 = true := by
  decide +kernel

theorem case6Block44CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 44) 76 1 = true := by
  decide +kernel

theorem case6Block44CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 4 4 case6Block44CoordChunk0 case6Block44CoordChunk1

theorem case6Block44CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 8 4 case6Block44CoordinatesPrefix8 case6Block44CoordChunk2

theorem case6Block44CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 12 4 case6Block44CoordinatesPrefix12 case6Block44CoordChunk3

theorem case6Block44CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 16 4 case6Block44CoordinatesPrefix16 case6Block44CoordChunk4

theorem case6Block44CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 20 4 case6Block44CoordinatesPrefix20 case6Block44CoordChunk5

theorem case6Block44CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 24 4 case6Block44CoordinatesPrefix24 case6Block44CoordChunk6

theorem case6Block44CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 28 4 case6Block44CoordinatesPrefix28 case6Block44CoordChunk7

theorem case6Block44CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 32 4 case6Block44CoordinatesPrefix32 case6Block44CoordChunk8

theorem case6Block44CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 36 4 case6Block44CoordinatesPrefix36 case6Block44CoordChunk9

theorem case6Block44CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 40 4 case6Block44CoordinatesPrefix40 case6Block44CoordChunk10

theorem case6Block44CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 44 4 case6Block44CoordinatesPrefix44 case6Block44CoordChunk11

theorem case6Block44CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 48 4 case6Block44CoordinatesPrefix48 case6Block44CoordChunk12

theorem case6Block44CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 52 4 case6Block44CoordinatesPrefix52 case6Block44CoordChunk13

theorem case6Block44CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 56 4 case6Block44CoordinatesPrefix56 case6Block44CoordChunk14

theorem case6Block44CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 60 4 case6Block44CoordinatesPrefix60 case6Block44CoordChunk15

theorem case6Block44CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 64 4 case6Block44CoordinatesPrefix64 case6Block44CoordChunk16

theorem case6Block44CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 68 4 case6Block44CoordinatesPrefix68 case6Block44CoordChunk17

theorem case6Block44CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 72 4 case6Block44CoordinatesPrefix72 case6Block44CoordChunk18

theorem case6Block44Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 76 1 case6Block44CoordinatesPrefix76 case6Block44CoordChunk19

theorem case6Block44CacheLength :
    (case6LookupBlock case6BlockCache 44).length = 77 := by decide

theorem case6BlockChunk44 : case6RangeCheck case6BlockOk 44 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 44 case6Block44CacheLength case6Block44Coordinates)

end Conjectures.Erdos.P931.FourThree
