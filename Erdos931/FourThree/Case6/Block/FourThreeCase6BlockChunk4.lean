module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block4CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 4) 4 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 4) 8 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 4) 12 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 4) 16 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 4) 20 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 4) 24 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 4) 28 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 4) 32 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 4) 36 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 4) 40 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 4) 44 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 4) 48 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 4) 52 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 4) 56 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 4) 60 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 4) 64 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 4) 68 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 4) 72 4 = true := by
  decide +kernel

theorem case6Block4CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 4) 76 1 = true := by
  decide +kernel

theorem case6Block4CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 4 4 case6Block4CoordChunk0 case6Block4CoordChunk1

theorem case6Block4CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 8 4 case6Block4CoordinatesPrefix8 case6Block4CoordChunk2

theorem case6Block4CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 12 4 case6Block4CoordinatesPrefix12 case6Block4CoordChunk3

theorem case6Block4CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 16 4 case6Block4CoordinatesPrefix16 case6Block4CoordChunk4

theorem case6Block4CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 20 4 case6Block4CoordinatesPrefix20 case6Block4CoordChunk5

theorem case6Block4CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 24 4 case6Block4CoordinatesPrefix24 case6Block4CoordChunk6

theorem case6Block4CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 28 4 case6Block4CoordinatesPrefix28 case6Block4CoordChunk7

theorem case6Block4CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 32 4 case6Block4CoordinatesPrefix32 case6Block4CoordChunk8

theorem case6Block4CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 36 4 case6Block4CoordinatesPrefix36 case6Block4CoordChunk9

theorem case6Block4CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 40 4 case6Block4CoordinatesPrefix40 case6Block4CoordChunk10

theorem case6Block4CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 44 4 case6Block4CoordinatesPrefix44 case6Block4CoordChunk11

theorem case6Block4CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 48 4 case6Block4CoordinatesPrefix48 case6Block4CoordChunk12

theorem case6Block4CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 52 4 case6Block4CoordinatesPrefix52 case6Block4CoordChunk13

theorem case6Block4CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 56 4 case6Block4CoordinatesPrefix56 case6Block4CoordChunk14

theorem case6Block4CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 60 4 case6Block4CoordinatesPrefix60 case6Block4CoordChunk15

theorem case6Block4CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 64 4 case6Block4CoordinatesPrefix64 case6Block4CoordChunk16

theorem case6Block4CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 68 4 case6Block4CoordinatesPrefix68 case6Block4CoordChunk17

theorem case6Block4CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 72 4 case6Block4CoordinatesPrefix72 case6Block4CoordChunk18

theorem case6Block4Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 4) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 4) 0 76 1 case6Block4CoordinatesPrefix76 case6Block4CoordChunk19

theorem case6Block4CacheLength :
    (case6LookupBlock case6BlockCache 4).length = 77 := by decide

theorem case6BlockChunk4 : case6RangeCheck case6BlockOk 4 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 4 case6Block4CacheLength case6Block4Coordinates)

end Conjectures.Erdos.P931.FourThree
