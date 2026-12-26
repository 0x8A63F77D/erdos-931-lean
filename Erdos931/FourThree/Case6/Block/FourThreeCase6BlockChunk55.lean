module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block55CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 55) 4 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 55) 8 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 55) 12 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 55) 16 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 55) 20 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 55) 24 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 55) 28 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 55) 32 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 55) 36 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 55) 40 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 55) 44 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 55) 48 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 55) 52 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 55) 56 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 55) 60 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 55) 64 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 55) 68 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 55) 72 4 = true := by
  decide +kernel

theorem case6Block55CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 55) 76 1 = true := by
  decide +kernel

theorem case6Block55CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 4 4 case6Block55CoordChunk0 case6Block55CoordChunk1

theorem case6Block55CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 8 4 case6Block55CoordinatesPrefix8 case6Block55CoordChunk2

theorem case6Block55CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 12 4 case6Block55CoordinatesPrefix12 case6Block55CoordChunk3

theorem case6Block55CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 16 4 case6Block55CoordinatesPrefix16 case6Block55CoordChunk4

theorem case6Block55CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 20 4 case6Block55CoordinatesPrefix20 case6Block55CoordChunk5

theorem case6Block55CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 24 4 case6Block55CoordinatesPrefix24 case6Block55CoordChunk6

theorem case6Block55CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 28 4 case6Block55CoordinatesPrefix28 case6Block55CoordChunk7

theorem case6Block55CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 32 4 case6Block55CoordinatesPrefix32 case6Block55CoordChunk8

theorem case6Block55CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 36 4 case6Block55CoordinatesPrefix36 case6Block55CoordChunk9

theorem case6Block55CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 40 4 case6Block55CoordinatesPrefix40 case6Block55CoordChunk10

theorem case6Block55CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 44 4 case6Block55CoordinatesPrefix44 case6Block55CoordChunk11

theorem case6Block55CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 48 4 case6Block55CoordinatesPrefix48 case6Block55CoordChunk12

theorem case6Block55CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 52 4 case6Block55CoordinatesPrefix52 case6Block55CoordChunk13

theorem case6Block55CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 56 4 case6Block55CoordinatesPrefix56 case6Block55CoordChunk14

theorem case6Block55CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 60 4 case6Block55CoordinatesPrefix60 case6Block55CoordChunk15

theorem case6Block55CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 64 4 case6Block55CoordinatesPrefix64 case6Block55CoordChunk16

theorem case6Block55CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 68 4 case6Block55CoordinatesPrefix68 case6Block55CoordChunk17

theorem case6Block55CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 72 4 case6Block55CoordinatesPrefix72 case6Block55CoordChunk18

theorem case6Block55Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 55) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 55) 0 76 1 case6Block55CoordinatesPrefix76 case6Block55CoordChunk19

theorem case6Block55CacheLength :
    (case6LookupBlock case6BlockCache 55).length = 77 := by decide

theorem case6BlockChunk55 : case6RangeCheck case6BlockOk 55 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 55 case6Block55CacheLength case6Block55Coordinates)

end Conjectures.Erdos.P931.FourThree
