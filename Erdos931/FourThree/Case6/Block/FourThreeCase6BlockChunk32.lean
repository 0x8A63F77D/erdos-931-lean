module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block32CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 32) 4 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 32) 8 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 32) 12 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 32) 16 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 32) 20 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 32) 24 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 32) 28 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 32) 32 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 32) 36 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 32) 40 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 32) 44 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 32) 48 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 32) 52 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 32) 56 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 32) 60 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 32) 64 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 32) 68 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 32) 72 4 = true := by
  decide +kernel

theorem case6Block32CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 32) 76 1 = true := by
  decide +kernel

theorem case6Block32CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 4 4 case6Block32CoordChunk0 case6Block32CoordChunk1

theorem case6Block32CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 8 4 case6Block32CoordinatesPrefix8 case6Block32CoordChunk2

theorem case6Block32CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 12 4 case6Block32CoordinatesPrefix12 case6Block32CoordChunk3

theorem case6Block32CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 16 4 case6Block32CoordinatesPrefix16 case6Block32CoordChunk4

theorem case6Block32CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 20 4 case6Block32CoordinatesPrefix20 case6Block32CoordChunk5

theorem case6Block32CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 24 4 case6Block32CoordinatesPrefix24 case6Block32CoordChunk6

theorem case6Block32CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 28 4 case6Block32CoordinatesPrefix28 case6Block32CoordChunk7

theorem case6Block32CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 32 4 case6Block32CoordinatesPrefix32 case6Block32CoordChunk8

theorem case6Block32CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 36 4 case6Block32CoordinatesPrefix36 case6Block32CoordChunk9

theorem case6Block32CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 40 4 case6Block32CoordinatesPrefix40 case6Block32CoordChunk10

theorem case6Block32CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 44 4 case6Block32CoordinatesPrefix44 case6Block32CoordChunk11

theorem case6Block32CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 48 4 case6Block32CoordinatesPrefix48 case6Block32CoordChunk12

theorem case6Block32CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 52 4 case6Block32CoordinatesPrefix52 case6Block32CoordChunk13

theorem case6Block32CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 56 4 case6Block32CoordinatesPrefix56 case6Block32CoordChunk14

theorem case6Block32CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 60 4 case6Block32CoordinatesPrefix60 case6Block32CoordChunk15

theorem case6Block32CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 64 4 case6Block32CoordinatesPrefix64 case6Block32CoordChunk16

theorem case6Block32CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 68 4 case6Block32CoordinatesPrefix68 case6Block32CoordChunk17

theorem case6Block32CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 72 4 case6Block32CoordinatesPrefix72 case6Block32CoordChunk18

theorem case6Block32Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 76 1 case6Block32CoordinatesPrefix76 case6Block32CoordChunk19

theorem case6Block32CacheLength :
    (case6LookupBlock case6BlockCache 32).length = 77 := by decide

theorem case6BlockChunk32 : case6RangeCheck case6BlockOk 32 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 32 case6Block32CacheLength case6Block32Coordinates)

end Conjectures.Erdos.P931.FourThree
