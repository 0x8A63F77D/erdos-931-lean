module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block86CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 86) 4 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 86) 8 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 86) 12 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 86) 16 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 86) 20 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 86) 24 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 86) 28 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 86) 32 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 86) 36 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 86) 40 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 86) 44 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 86) 48 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 86) 52 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 86) 56 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 86) 60 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 86) 64 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 86) 68 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 86) 72 4 = true := by
  decide +kernel

theorem case6Block86CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 86) 76 1 = true := by
  decide +kernel

theorem case6Block86CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 4 4 case6Block86CoordChunk0 case6Block86CoordChunk1

theorem case6Block86CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 8 4 case6Block86CoordinatesPrefix8 case6Block86CoordChunk2

theorem case6Block86CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 12 4 case6Block86CoordinatesPrefix12 case6Block86CoordChunk3

theorem case6Block86CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 16 4 case6Block86CoordinatesPrefix16 case6Block86CoordChunk4

theorem case6Block86CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 20 4 case6Block86CoordinatesPrefix20 case6Block86CoordChunk5

theorem case6Block86CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 24 4 case6Block86CoordinatesPrefix24 case6Block86CoordChunk6

theorem case6Block86CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 28 4 case6Block86CoordinatesPrefix28 case6Block86CoordChunk7

theorem case6Block86CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 32 4 case6Block86CoordinatesPrefix32 case6Block86CoordChunk8

theorem case6Block86CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 36 4 case6Block86CoordinatesPrefix36 case6Block86CoordChunk9

theorem case6Block86CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 40 4 case6Block86CoordinatesPrefix40 case6Block86CoordChunk10

theorem case6Block86CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 44 4 case6Block86CoordinatesPrefix44 case6Block86CoordChunk11

theorem case6Block86CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 48 4 case6Block86CoordinatesPrefix48 case6Block86CoordChunk12

theorem case6Block86CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 52 4 case6Block86CoordinatesPrefix52 case6Block86CoordChunk13

theorem case6Block86CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 56 4 case6Block86CoordinatesPrefix56 case6Block86CoordChunk14

theorem case6Block86CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 60 4 case6Block86CoordinatesPrefix60 case6Block86CoordChunk15

theorem case6Block86CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 64 4 case6Block86CoordinatesPrefix64 case6Block86CoordChunk16

theorem case6Block86CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 68 4 case6Block86CoordinatesPrefix68 case6Block86CoordChunk17

theorem case6Block86CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 72 4 case6Block86CoordinatesPrefix72 case6Block86CoordChunk18

theorem case6Block86Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 86) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 86) 0 76 1 case6Block86CoordinatesPrefix76 case6Block86CoordChunk19

theorem case6Block86CacheLength :
    (case6LookupBlock case6BlockCache 86).length = 77 := by decide

theorem case6BlockChunk86 : case6RangeCheck case6BlockOk 86 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 86 case6Block86CacheLength case6Block86Coordinates)

end Conjectures.Erdos.P931.FourThree
