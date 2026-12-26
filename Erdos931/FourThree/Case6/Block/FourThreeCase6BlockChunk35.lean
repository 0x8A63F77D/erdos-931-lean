module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block35CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 35) 4 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 35) 8 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 35) 12 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 35) 16 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 35) 20 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 35) 24 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 35) 28 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 35) 32 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 35) 36 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 35) 40 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 35) 44 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 35) 48 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 35) 52 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 35) 56 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 35) 60 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 35) 64 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 35) 68 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 35) 72 4 = true := by
  decide +kernel

theorem case6Block35CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 35) 76 1 = true := by
  decide +kernel

theorem case6Block35CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 4 4 case6Block35CoordChunk0 case6Block35CoordChunk1

theorem case6Block35CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 8 4 case6Block35CoordinatesPrefix8 case6Block35CoordChunk2

theorem case6Block35CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 12 4 case6Block35CoordinatesPrefix12 case6Block35CoordChunk3

theorem case6Block35CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 16 4 case6Block35CoordinatesPrefix16 case6Block35CoordChunk4

theorem case6Block35CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 20 4 case6Block35CoordinatesPrefix20 case6Block35CoordChunk5

theorem case6Block35CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 24 4 case6Block35CoordinatesPrefix24 case6Block35CoordChunk6

theorem case6Block35CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 28 4 case6Block35CoordinatesPrefix28 case6Block35CoordChunk7

theorem case6Block35CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 32 4 case6Block35CoordinatesPrefix32 case6Block35CoordChunk8

theorem case6Block35CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 36 4 case6Block35CoordinatesPrefix36 case6Block35CoordChunk9

theorem case6Block35CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 40 4 case6Block35CoordinatesPrefix40 case6Block35CoordChunk10

theorem case6Block35CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 44 4 case6Block35CoordinatesPrefix44 case6Block35CoordChunk11

theorem case6Block35CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 48 4 case6Block35CoordinatesPrefix48 case6Block35CoordChunk12

theorem case6Block35CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 52 4 case6Block35CoordinatesPrefix52 case6Block35CoordChunk13

theorem case6Block35CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 56 4 case6Block35CoordinatesPrefix56 case6Block35CoordChunk14

theorem case6Block35CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 60 4 case6Block35CoordinatesPrefix60 case6Block35CoordChunk15

theorem case6Block35CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 64 4 case6Block35CoordinatesPrefix64 case6Block35CoordChunk16

theorem case6Block35CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 68 4 case6Block35CoordinatesPrefix68 case6Block35CoordChunk17

theorem case6Block35CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 72 4 case6Block35CoordinatesPrefix72 case6Block35CoordChunk18

theorem case6Block35Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 76 1 case6Block35CoordinatesPrefix76 case6Block35CoordChunk19

theorem case6Block35CacheLength :
    (case6LookupBlock case6BlockCache 35).length = 77 := by decide

theorem case6BlockChunk35 : case6RangeCheck case6BlockOk 35 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 35 case6Block35CacheLength case6Block35Coordinates)

end Conjectures.Erdos.P931.FourThree
