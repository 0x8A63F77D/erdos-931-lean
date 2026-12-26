module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block22CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 22) 4 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 22) 8 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 22) 12 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 22) 16 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 22) 20 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 22) 24 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 22) 28 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 22) 32 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 22) 36 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 22) 40 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 22) 44 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 22) 48 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 22) 52 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 22) 56 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 22) 60 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 22) 64 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 22) 68 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 22) 72 4 = true := by
  decide +kernel

theorem case6Block22CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 22) 76 1 = true := by
  decide +kernel

theorem case6Block22CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 4 4 case6Block22CoordChunk0 case6Block22CoordChunk1

theorem case6Block22CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 8 4 case6Block22CoordinatesPrefix8 case6Block22CoordChunk2

theorem case6Block22CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 12 4 case6Block22CoordinatesPrefix12 case6Block22CoordChunk3

theorem case6Block22CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 16 4 case6Block22CoordinatesPrefix16 case6Block22CoordChunk4

theorem case6Block22CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 20 4 case6Block22CoordinatesPrefix20 case6Block22CoordChunk5

theorem case6Block22CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 24 4 case6Block22CoordinatesPrefix24 case6Block22CoordChunk6

theorem case6Block22CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 28 4 case6Block22CoordinatesPrefix28 case6Block22CoordChunk7

theorem case6Block22CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 32 4 case6Block22CoordinatesPrefix32 case6Block22CoordChunk8

theorem case6Block22CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 36 4 case6Block22CoordinatesPrefix36 case6Block22CoordChunk9

theorem case6Block22CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 40 4 case6Block22CoordinatesPrefix40 case6Block22CoordChunk10

theorem case6Block22CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 44 4 case6Block22CoordinatesPrefix44 case6Block22CoordChunk11

theorem case6Block22CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 48 4 case6Block22CoordinatesPrefix48 case6Block22CoordChunk12

theorem case6Block22CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 52 4 case6Block22CoordinatesPrefix52 case6Block22CoordChunk13

theorem case6Block22CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 56 4 case6Block22CoordinatesPrefix56 case6Block22CoordChunk14

theorem case6Block22CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 60 4 case6Block22CoordinatesPrefix60 case6Block22CoordChunk15

theorem case6Block22CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 64 4 case6Block22CoordinatesPrefix64 case6Block22CoordChunk16

theorem case6Block22CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 68 4 case6Block22CoordinatesPrefix68 case6Block22CoordChunk17

theorem case6Block22CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 72 4 case6Block22CoordinatesPrefix72 case6Block22CoordChunk18

theorem case6Block22Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 76 1 case6Block22CoordinatesPrefix76 case6Block22CoordChunk19

theorem case6Block22CacheLength :
    (case6LookupBlock case6BlockCache 22).length = 77 := by decide

theorem case6BlockChunk22 : case6RangeCheck case6BlockOk 22 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 22 case6Block22CacheLength case6Block22Coordinates)

end Conjectures.Erdos.P931.FourThree
