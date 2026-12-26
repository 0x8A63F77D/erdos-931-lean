module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block38CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 38) 4 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 38) 8 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 38) 12 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 38) 16 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 38) 20 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 38) 24 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 38) 28 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 38) 32 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 38) 36 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 38) 40 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 38) 44 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 38) 48 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 38) 52 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 38) 56 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 38) 60 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 38) 64 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 38) 68 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 38) 72 4 = true := by
  decide +kernel

theorem case6Block38CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 38) 76 1 = true := by
  decide +kernel

theorem case6Block38CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 4 4 case6Block38CoordChunk0 case6Block38CoordChunk1

theorem case6Block38CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 8 4 case6Block38CoordinatesPrefix8 case6Block38CoordChunk2

theorem case6Block38CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 12 4 case6Block38CoordinatesPrefix12 case6Block38CoordChunk3

theorem case6Block38CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 16 4 case6Block38CoordinatesPrefix16 case6Block38CoordChunk4

theorem case6Block38CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 20 4 case6Block38CoordinatesPrefix20 case6Block38CoordChunk5

theorem case6Block38CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 24 4 case6Block38CoordinatesPrefix24 case6Block38CoordChunk6

theorem case6Block38CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 28 4 case6Block38CoordinatesPrefix28 case6Block38CoordChunk7

theorem case6Block38CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 32 4 case6Block38CoordinatesPrefix32 case6Block38CoordChunk8

theorem case6Block38CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 36 4 case6Block38CoordinatesPrefix36 case6Block38CoordChunk9

theorem case6Block38CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 40 4 case6Block38CoordinatesPrefix40 case6Block38CoordChunk10

theorem case6Block38CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 44 4 case6Block38CoordinatesPrefix44 case6Block38CoordChunk11

theorem case6Block38CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 48 4 case6Block38CoordinatesPrefix48 case6Block38CoordChunk12

theorem case6Block38CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 52 4 case6Block38CoordinatesPrefix52 case6Block38CoordChunk13

theorem case6Block38CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 56 4 case6Block38CoordinatesPrefix56 case6Block38CoordChunk14

theorem case6Block38CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 60 4 case6Block38CoordinatesPrefix60 case6Block38CoordChunk15

theorem case6Block38CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 64 4 case6Block38CoordinatesPrefix64 case6Block38CoordChunk16

theorem case6Block38CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 68 4 case6Block38CoordinatesPrefix68 case6Block38CoordChunk17

theorem case6Block38CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 72 4 case6Block38CoordinatesPrefix72 case6Block38CoordChunk18

theorem case6Block38Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 76 1 case6Block38CoordinatesPrefix76 case6Block38CoordChunk19

theorem case6Block38CacheLength :
    (case6LookupBlock case6BlockCache 38).length = 77 := by decide

theorem case6BlockChunk38 : case6RangeCheck case6BlockOk 38 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 38 case6Block38CacheLength case6Block38Coordinates)

end Conjectures.Erdos.P931.FourThree
