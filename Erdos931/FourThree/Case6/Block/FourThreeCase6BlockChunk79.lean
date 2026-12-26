module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block79CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 79) 4 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 79) 8 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 79) 12 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 79) 16 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 79) 20 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 79) 24 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 79) 28 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 79) 32 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 79) 36 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 79) 40 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 79) 44 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 79) 48 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 79) 52 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 79) 56 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 79) 60 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 79) 64 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 79) 68 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 79) 72 4 = true := by
  decide +kernel

theorem case6Block79CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 79) 76 1 = true := by
  decide +kernel

theorem case6Block79CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 4 4 case6Block79CoordChunk0 case6Block79CoordChunk1

theorem case6Block79CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 8 4 case6Block79CoordinatesPrefix8 case6Block79CoordChunk2

theorem case6Block79CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 12 4 case6Block79CoordinatesPrefix12 case6Block79CoordChunk3

theorem case6Block79CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 16 4 case6Block79CoordinatesPrefix16 case6Block79CoordChunk4

theorem case6Block79CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 20 4 case6Block79CoordinatesPrefix20 case6Block79CoordChunk5

theorem case6Block79CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 24 4 case6Block79CoordinatesPrefix24 case6Block79CoordChunk6

theorem case6Block79CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 28 4 case6Block79CoordinatesPrefix28 case6Block79CoordChunk7

theorem case6Block79CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 32 4 case6Block79CoordinatesPrefix32 case6Block79CoordChunk8

theorem case6Block79CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 36 4 case6Block79CoordinatesPrefix36 case6Block79CoordChunk9

theorem case6Block79CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 40 4 case6Block79CoordinatesPrefix40 case6Block79CoordChunk10

theorem case6Block79CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 44 4 case6Block79CoordinatesPrefix44 case6Block79CoordChunk11

theorem case6Block79CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 48 4 case6Block79CoordinatesPrefix48 case6Block79CoordChunk12

theorem case6Block79CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 52 4 case6Block79CoordinatesPrefix52 case6Block79CoordChunk13

theorem case6Block79CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 56 4 case6Block79CoordinatesPrefix56 case6Block79CoordChunk14

theorem case6Block79CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 60 4 case6Block79CoordinatesPrefix60 case6Block79CoordChunk15

theorem case6Block79CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 64 4 case6Block79CoordinatesPrefix64 case6Block79CoordChunk16

theorem case6Block79CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 68 4 case6Block79CoordinatesPrefix68 case6Block79CoordChunk17

theorem case6Block79CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 72 4 case6Block79CoordinatesPrefix72 case6Block79CoordChunk18

theorem case6Block79Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 76 1 case6Block79CoordinatesPrefix76 case6Block79CoordChunk19

theorem case6Block79CacheLength :
    (case6LookupBlock case6BlockCache 79).length = 77 := by decide

theorem case6BlockChunk79 : case6RangeCheck case6BlockOk 79 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 79 case6Block79CacheLength case6Block79Coordinates)

end Conjectures.Erdos.P931.FourThree
