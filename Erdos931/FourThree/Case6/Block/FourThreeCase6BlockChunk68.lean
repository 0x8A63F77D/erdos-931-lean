module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block68CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 68) 4 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 68) 8 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 68) 12 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 68) 16 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 68) 20 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 68) 24 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 68) 28 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 68) 32 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 68) 36 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 68) 40 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 68) 44 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 68) 48 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 68) 52 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 68) 56 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 68) 60 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 68) 64 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 68) 68 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 68) 72 4 = true := by
  decide +kernel

theorem case6Block68CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 68) 76 1 = true := by
  decide +kernel

theorem case6Block68CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 4 4 case6Block68CoordChunk0 case6Block68CoordChunk1

theorem case6Block68CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 8 4 case6Block68CoordinatesPrefix8 case6Block68CoordChunk2

theorem case6Block68CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 12 4 case6Block68CoordinatesPrefix12 case6Block68CoordChunk3

theorem case6Block68CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 16 4 case6Block68CoordinatesPrefix16 case6Block68CoordChunk4

theorem case6Block68CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 20 4 case6Block68CoordinatesPrefix20 case6Block68CoordChunk5

theorem case6Block68CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 24 4 case6Block68CoordinatesPrefix24 case6Block68CoordChunk6

theorem case6Block68CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 28 4 case6Block68CoordinatesPrefix28 case6Block68CoordChunk7

theorem case6Block68CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 32 4 case6Block68CoordinatesPrefix32 case6Block68CoordChunk8

theorem case6Block68CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 36 4 case6Block68CoordinatesPrefix36 case6Block68CoordChunk9

theorem case6Block68CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 40 4 case6Block68CoordinatesPrefix40 case6Block68CoordChunk10

theorem case6Block68CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 44 4 case6Block68CoordinatesPrefix44 case6Block68CoordChunk11

theorem case6Block68CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 48 4 case6Block68CoordinatesPrefix48 case6Block68CoordChunk12

theorem case6Block68CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 52 4 case6Block68CoordinatesPrefix52 case6Block68CoordChunk13

theorem case6Block68CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 56 4 case6Block68CoordinatesPrefix56 case6Block68CoordChunk14

theorem case6Block68CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 60 4 case6Block68CoordinatesPrefix60 case6Block68CoordChunk15

theorem case6Block68CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 64 4 case6Block68CoordinatesPrefix64 case6Block68CoordChunk16

theorem case6Block68CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 68 4 case6Block68CoordinatesPrefix68 case6Block68CoordChunk17

theorem case6Block68CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 72 4 case6Block68CoordinatesPrefix72 case6Block68CoordChunk18

theorem case6Block68Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 76 1 case6Block68CoordinatesPrefix76 case6Block68CoordChunk19

theorem case6Block68CacheLength :
    (case6LookupBlock case6BlockCache 68).length = 77 := by decide

theorem case6BlockChunk68 : case6RangeCheck case6BlockOk 68 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 68 case6Block68CacheLength case6Block68Coordinates)

end Conjectures.Erdos.P931.FourThree
