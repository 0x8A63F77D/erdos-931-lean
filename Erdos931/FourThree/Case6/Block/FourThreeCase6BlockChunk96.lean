module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block96CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 96) 4 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 96) 8 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 96) 12 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 96) 16 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 96) 20 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 96) 24 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 96) 28 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 96) 32 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 96) 36 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 96) 40 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 96) 44 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 96) 48 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 96) 52 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 96) 56 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 96) 60 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 96) 64 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 96) 68 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 96) 72 4 = true := by
  decide +kernel

theorem case6Block96CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 96) 76 1 = true := by
  decide +kernel

theorem case6Block96CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 4 4 case6Block96CoordChunk0 case6Block96CoordChunk1

theorem case6Block96CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 8 4 case6Block96CoordinatesPrefix8 case6Block96CoordChunk2

theorem case6Block96CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 12 4 case6Block96CoordinatesPrefix12 case6Block96CoordChunk3

theorem case6Block96CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 16 4 case6Block96CoordinatesPrefix16 case6Block96CoordChunk4

theorem case6Block96CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 20 4 case6Block96CoordinatesPrefix20 case6Block96CoordChunk5

theorem case6Block96CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 24 4 case6Block96CoordinatesPrefix24 case6Block96CoordChunk6

theorem case6Block96CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 28 4 case6Block96CoordinatesPrefix28 case6Block96CoordChunk7

theorem case6Block96CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 32 4 case6Block96CoordinatesPrefix32 case6Block96CoordChunk8

theorem case6Block96CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 36 4 case6Block96CoordinatesPrefix36 case6Block96CoordChunk9

theorem case6Block96CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 40 4 case6Block96CoordinatesPrefix40 case6Block96CoordChunk10

theorem case6Block96CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 44 4 case6Block96CoordinatesPrefix44 case6Block96CoordChunk11

theorem case6Block96CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 48 4 case6Block96CoordinatesPrefix48 case6Block96CoordChunk12

theorem case6Block96CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 52 4 case6Block96CoordinatesPrefix52 case6Block96CoordChunk13

theorem case6Block96CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 56 4 case6Block96CoordinatesPrefix56 case6Block96CoordChunk14

theorem case6Block96CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 60 4 case6Block96CoordinatesPrefix60 case6Block96CoordChunk15

theorem case6Block96CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 64 4 case6Block96CoordinatesPrefix64 case6Block96CoordChunk16

theorem case6Block96CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 68 4 case6Block96CoordinatesPrefix68 case6Block96CoordChunk17

theorem case6Block96CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 72 4 case6Block96CoordinatesPrefix72 case6Block96CoordChunk18

theorem case6Block96Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 76 1 case6Block96CoordinatesPrefix76 case6Block96CoordChunk19

theorem case6Block96CacheLength :
    (case6LookupBlock case6BlockCache 96).length = 77 := by decide

theorem case6BlockChunk96 : case6RangeCheck case6BlockOk 96 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 96 case6Block96CacheLength case6Block96Coordinates)

end Conjectures.Erdos.P931.FourThree
