module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block48CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 48) 4 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 48) 8 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 48) 12 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 48) 16 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 48) 20 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 48) 24 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 48) 28 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 48) 32 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 48) 36 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 48) 40 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 48) 44 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 48) 48 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 48) 52 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 48) 56 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 48) 60 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 48) 64 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 48) 68 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 48) 72 4 = true := by
  decide +kernel

theorem case6Block48CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 48) 76 1 = true := by
  decide +kernel

theorem case6Block48CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 4 4 case6Block48CoordChunk0 case6Block48CoordChunk1

theorem case6Block48CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 8 4 case6Block48CoordinatesPrefix8 case6Block48CoordChunk2

theorem case6Block48CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 12 4 case6Block48CoordinatesPrefix12 case6Block48CoordChunk3

theorem case6Block48CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 16 4 case6Block48CoordinatesPrefix16 case6Block48CoordChunk4

theorem case6Block48CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 20 4 case6Block48CoordinatesPrefix20 case6Block48CoordChunk5

theorem case6Block48CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 24 4 case6Block48CoordinatesPrefix24 case6Block48CoordChunk6

theorem case6Block48CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 28 4 case6Block48CoordinatesPrefix28 case6Block48CoordChunk7

theorem case6Block48CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 32 4 case6Block48CoordinatesPrefix32 case6Block48CoordChunk8

theorem case6Block48CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 36 4 case6Block48CoordinatesPrefix36 case6Block48CoordChunk9

theorem case6Block48CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 40 4 case6Block48CoordinatesPrefix40 case6Block48CoordChunk10

theorem case6Block48CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 44 4 case6Block48CoordinatesPrefix44 case6Block48CoordChunk11

theorem case6Block48CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 48 4 case6Block48CoordinatesPrefix48 case6Block48CoordChunk12

theorem case6Block48CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 52 4 case6Block48CoordinatesPrefix52 case6Block48CoordChunk13

theorem case6Block48CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 56 4 case6Block48CoordinatesPrefix56 case6Block48CoordChunk14

theorem case6Block48CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 60 4 case6Block48CoordinatesPrefix60 case6Block48CoordChunk15

theorem case6Block48CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 64 4 case6Block48CoordinatesPrefix64 case6Block48CoordChunk16

theorem case6Block48CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 68 4 case6Block48CoordinatesPrefix68 case6Block48CoordChunk17

theorem case6Block48CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 72 4 case6Block48CoordinatesPrefix72 case6Block48CoordChunk18

theorem case6Block48Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 48) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 48) 0 76 1 case6Block48CoordinatesPrefix76 case6Block48CoordChunk19

theorem case6Block48CacheLength :
    (case6LookupBlock case6BlockCache 48).length = 77 := by decide

theorem case6BlockChunk48 : case6RangeCheck case6BlockOk 48 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 48 case6Block48CacheLength case6Block48Coordinates)

end Conjectures.Erdos.P931.FourThree
