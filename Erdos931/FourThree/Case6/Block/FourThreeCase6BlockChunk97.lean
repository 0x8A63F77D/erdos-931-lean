module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block97CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 97) 4 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 97) 8 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 97) 12 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 97) 16 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 97) 20 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 97) 24 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 97) 28 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 97) 32 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 97) 36 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 97) 40 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 97) 44 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 97) 48 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 97) 52 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 97) 56 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 97) 60 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 97) 64 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 97) 68 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 97) 72 4 = true := by
  decide +kernel

theorem case6Block97CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 97) 76 1 = true := by
  decide +kernel

theorem case6Block97CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 4 4 case6Block97CoordChunk0 case6Block97CoordChunk1

theorem case6Block97CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 8 4 case6Block97CoordinatesPrefix8 case6Block97CoordChunk2

theorem case6Block97CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 12 4 case6Block97CoordinatesPrefix12 case6Block97CoordChunk3

theorem case6Block97CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 16 4 case6Block97CoordinatesPrefix16 case6Block97CoordChunk4

theorem case6Block97CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 20 4 case6Block97CoordinatesPrefix20 case6Block97CoordChunk5

theorem case6Block97CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 24 4 case6Block97CoordinatesPrefix24 case6Block97CoordChunk6

theorem case6Block97CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 28 4 case6Block97CoordinatesPrefix28 case6Block97CoordChunk7

theorem case6Block97CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 32 4 case6Block97CoordinatesPrefix32 case6Block97CoordChunk8

theorem case6Block97CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 36 4 case6Block97CoordinatesPrefix36 case6Block97CoordChunk9

theorem case6Block97CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 40 4 case6Block97CoordinatesPrefix40 case6Block97CoordChunk10

theorem case6Block97CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 44 4 case6Block97CoordinatesPrefix44 case6Block97CoordChunk11

theorem case6Block97CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 48 4 case6Block97CoordinatesPrefix48 case6Block97CoordChunk12

theorem case6Block97CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 52 4 case6Block97CoordinatesPrefix52 case6Block97CoordChunk13

theorem case6Block97CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 56 4 case6Block97CoordinatesPrefix56 case6Block97CoordChunk14

theorem case6Block97CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 60 4 case6Block97CoordinatesPrefix60 case6Block97CoordChunk15

theorem case6Block97CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 64 4 case6Block97CoordinatesPrefix64 case6Block97CoordChunk16

theorem case6Block97CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 68 4 case6Block97CoordinatesPrefix68 case6Block97CoordChunk17

theorem case6Block97CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 72 4 case6Block97CoordinatesPrefix72 case6Block97CoordChunk18

theorem case6Block97Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 76 1 case6Block97CoordinatesPrefix76 case6Block97CoordChunk19

theorem case6Block97CacheLength :
    (case6LookupBlock case6BlockCache 97).length = 77 := by decide

theorem case6BlockChunk97 : case6RangeCheck case6BlockOk 97 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 97 case6Block97CacheLength case6Block97Coordinates)

end Conjectures.Erdos.P931.FourThree
