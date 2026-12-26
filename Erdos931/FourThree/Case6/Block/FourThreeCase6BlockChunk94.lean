module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block94CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 94) 4 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 94) 8 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 94) 12 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 94) 16 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 94) 20 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 94) 24 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 94) 28 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 94) 32 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 94) 36 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 94) 40 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 94) 44 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 94) 48 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 94) 52 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 94) 56 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 94) 60 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 94) 64 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 94) 68 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 94) 72 4 = true := by
  decide +kernel

theorem case6Block94CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 94) 76 1 = true := by
  decide +kernel

theorem case6Block94CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 4 4 case6Block94CoordChunk0 case6Block94CoordChunk1

theorem case6Block94CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 8 4 case6Block94CoordinatesPrefix8 case6Block94CoordChunk2

theorem case6Block94CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 12 4 case6Block94CoordinatesPrefix12 case6Block94CoordChunk3

theorem case6Block94CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 16 4 case6Block94CoordinatesPrefix16 case6Block94CoordChunk4

theorem case6Block94CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 20 4 case6Block94CoordinatesPrefix20 case6Block94CoordChunk5

theorem case6Block94CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 24 4 case6Block94CoordinatesPrefix24 case6Block94CoordChunk6

theorem case6Block94CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 28 4 case6Block94CoordinatesPrefix28 case6Block94CoordChunk7

theorem case6Block94CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 32 4 case6Block94CoordinatesPrefix32 case6Block94CoordChunk8

theorem case6Block94CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 36 4 case6Block94CoordinatesPrefix36 case6Block94CoordChunk9

theorem case6Block94CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 40 4 case6Block94CoordinatesPrefix40 case6Block94CoordChunk10

theorem case6Block94CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 44 4 case6Block94CoordinatesPrefix44 case6Block94CoordChunk11

theorem case6Block94CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 48 4 case6Block94CoordinatesPrefix48 case6Block94CoordChunk12

theorem case6Block94CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 52 4 case6Block94CoordinatesPrefix52 case6Block94CoordChunk13

theorem case6Block94CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 56 4 case6Block94CoordinatesPrefix56 case6Block94CoordChunk14

theorem case6Block94CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 60 4 case6Block94CoordinatesPrefix60 case6Block94CoordChunk15

theorem case6Block94CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 64 4 case6Block94CoordinatesPrefix64 case6Block94CoordChunk16

theorem case6Block94CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 68 4 case6Block94CoordinatesPrefix68 case6Block94CoordChunk17

theorem case6Block94CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 72 4 case6Block94CoordinatesPrefix72 case6Block94CoordChunk18

theorem case6Block94Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 94) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 94) 0 76 1 case6Block94CoordinatesPrefix76 case6Block94CoordChunk19

theorem case6Block94CacheLength :
    (case6LookupBlock case6BlockCache 94).length = 77 := by decide

theorem case6BlockChunk94 : case6RangeCheck case6BlockOk 94 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 94 case6Block94CacheLength case6Block94Coordinates)

end Conjectures.Erdos.P931.FourThree
