module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block28CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 28) 4 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 28) 8 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 28) 12 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 28) 16 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 28) 20 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 28) 24 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 28) 28 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 28) 32 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 28) 36 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 28) 40 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 28) 44 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 28) 48 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 28) 52 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 28) 56 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 28) 60 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 28) 64 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 28) 68 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 28) 72 4 = true := by
  decide +kernel

theorem case6Block28CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 28) 76 1 = true := by
  decide +kernel

theorem case6Block28CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 4 4 case6Block28CoordChunk0 case6Block28CoordChunk1

theorem case6Block28CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 8 4 case6Block28CoordinatesPrefix8 case6Block28CoordChunk2

theorem case6Block28CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 12 4 case6Block28CoordinatesPrefix12 case6Block28CoordChunk3

theorem case6Block28CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 16 4 case6Block28CoordinatesPrefix16 case6Block28CoordChunk4

theorem case6Block28CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 20 4 case6Block28CoordinatesPrefix20 case6Block28CoordChunk5

theorem case6Block28CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 24 4 case6Block28CoordinatesPrefix24 case6Block28CoordChunk6

theorem case6Block28CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 28 4 case6Block28CoordinatesPrefix28 case6Block28CoordChunk7

theorem case6Block28CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 32 4 case6Block28CoordinatesPrefix32 case6Block28CoordChunk8

theorem case6Block28CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 36 4 case6Block28CoordinatesPrefix36 case6Block28CoordChunk9

theorem case6Block28CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 40 4 case6Block28CoordinatesPrefix40 case6Block28CoordChunk10

theorem case6Block28CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 44 4 case6Block28CoordinatesPrefix44 case6Block28CoordChunk11

theorem case6Block28CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 48 4 case6Block28CoordinatesPrefix48 case6Block28CoordChunk12

theorem case6Block28CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 52 4 case6Block28CoordinatesPrefix52 case6Block28CoordChunk13

theorem case6Block28CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 56 4 case6Block28CoordinatesPrefix56 case6Block28CoordChunk14

theorem case6Block28CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 60 4 case6Block28CoordinatesPrefix60 case6Block28CoordChunk15

theorem case6Block28CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 64 4 case6Block28CoordinatesPrefix64 case6Block28CoordChunk16

theorem case6Block28CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 68 4 case6Block28CoordinatesPrefix68 case6Block28CoordChunk17

theorem case6Block28CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 72 4 case6Block28CoordinatesPrefix72 case6Block28CoordChunk18

theorem case6Block28Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 76 1 case6Block28CoordinatesPrefix76 case6Block28CoordChunk19

theorem case6Block28CacheLength :
    (case6LookupBlock case6BlockCache 28).length = 77 := by decide

theorem case6BlockChunk28 : case6RangeCheck case6BlockOk 28 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 28 case6Block28CacheLength case6Block28Coordinates)

end Conjectures.Erdos.P931.FourThree
