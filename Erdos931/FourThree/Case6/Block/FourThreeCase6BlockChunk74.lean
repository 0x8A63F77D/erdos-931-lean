module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block74CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 74) 4 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 74) 8 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 74) 12 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 74) 16 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 74) 20 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 74) 24 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 74) 28 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 74) 32 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 74) 36 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 74) 40 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 74) 44 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 74) 48 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 74) 52 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 74) 56 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 74) 60 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 74) 64 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 74) 68 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 74) 72 4 = true := by
  decide +kernel

theorem case6Block74CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 74) 76 1 = true := by
  decide +kernel

theorem case6Block74CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 4 4 case6Block74CoordChunk0 case6Block74CoordChunk1

theorem case6Block74CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 8 4 case6Block74CoordinatesPrefix8 case6Block74CoordChunk2

theorem case6Block74CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 12 4 case6Block74CoordinatesPrefix12 case6Block74CoordChunk3

theorem case6Block74CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 16 4 case6Block74CoordinatesPrefix16 case6Block74CoordChunk4

theorem case6Block74CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 20 4 case6Block74CoordinatesPrefix20 case6Block74CoordChunk5

theorem case6Block74CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 24 4 case6Block74CoordinatesPrefix24 case6Block74CoordChunk6

theorem case6Block74CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 28 4 case6Block74CoordinatesPrefix28 case6Block74CoordChunk7

theorem case6Block74CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 32 4 case6Block74CoordinatesPrefix32 case6Block74CoordChunk8

theorem case6Block74CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 36 4 case6Block74CoordinatesPrefix36 case6Block74CoordChunk9

theorem case6Block74CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 40 4 case6Block74CoordinatesPrefix40 case6Block74CoordChunk10

theorem case6Block74CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 44 4 case6Block74CoordinatesPrefix44 case6Block74CoordChunk11

theorem case6Block74CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 48 4 case6Block74CoordinatesPrefix48 case6Block74CoordChunk12

theorem case6Block74CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 52 4 case6Block74CoordinatesPrefix52 case6Block74CoordChunk13

theorem case6Block74CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 56 4 case6Block74CoordinatesPrefix56 case6Block74CoordChunk14

theorem case6Block74CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 60 4 case6Block74CoordinatesPrefix60 case6Block74CoordChunk15

theorem case6Block74CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 64 4 case6Block74CoordinatesPrefix64 case6Block74CoordChunk16

theorem case6Block74CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 68 4 case6Block74CoordinatesPrefix68 case6Block74CoordChunk17

theorem case6Block74CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 72 4 case6Block74CoordinatesPrefix72 case6Block74CoordChunk18

theorem case6Block74Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 76 1 case6Block74CoordinatesPrefix76 case6Block74CoordChunk19

theorem case6Block74CacheLength :
    (case6LookupBlock case6BlockCache 74).length = 77 := by decide

theorem case6BlockChunk74 : case6RangeCheck case6BlockOk 74 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 74 case6Block74CacheLength case6Block74Coordinates)

end Conjectures.Erdos.P931.FourThree
