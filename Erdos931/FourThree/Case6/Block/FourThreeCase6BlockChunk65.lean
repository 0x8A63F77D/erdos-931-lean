module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block65CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 65) 4 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 65) 8 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 65) 12 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 65) 16 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 65) 20 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 65) 24 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 65) 28 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 65) 32 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 65) 36 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 65) 40 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 65) 44 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 65) 48 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 65) 52 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 65) 56 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 65) 60 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 65) 64 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 65) 68 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 65) 72 4 = true := by
  decide +kernel

theorem case6Block65CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 65) 76 1 = true := by
  decide +kernel

theorem case6Block65CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 4 4 case6Block65CoordChunk0 case6Block65CoordChunk1

theorem case6Block65CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 8 4 case6Block65CoordinatesPrefix8 case6Block65CoordChunk2

theorem case6Block65CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 12 4 case6Block65CoordinatesPrefix12 case6Block65CoordChunk3

theorem case6Block65CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 16 4 case6Block65CoordinatesPrefix16 case6Block65CoordChunk4

theorem case6Block65CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 20 4 case6Block65CoordinatesPrefix20 case6Block65CoordChunk5

theorem case6Block65CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 24 4 case6Block65CoordinatesPrefix24 case6Block65CoordChunk6

theorem case6Block65CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 28 4 case6Block65CoordinatesPrefix28 case6Block65CoordChunk7

theorem case6Block65CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 32 4 case6Block65CoordinatesPrefix32 case6Block65CoordChunk8

theorem case6Block65CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 36 4 case6Block65CoordinatesPrefix36 case6Block65CoordChunk9

theorem case6Block65CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 40 4 case6Block65CoordinatesPrefix40 case6Block65CoordChunk10

theorem case6Block65CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 44 4 case6Block65CoordinatesPrefix44 case6Block65CoordChunk11

theorem case6Block65CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 48 4 case6Block65CoordinatesPrefix48 case6Block65CoordChunk12

theorem case6Block65CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 52 4 case6Block65CoordinatesPrefix52 case6Block65CoordChunk13

theorem case6Block65CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 56 4 case6Block65CoordinatesPrefix56 case6Block65CoordChunk14

theorem case6Block65CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 60 4 case6Block65CoordinatesPrefix60 case6Block65CoordChunk15

theorem case6Block65CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 64 4 case6Block65CoordinatesPrefix64 case6Block65CoordChunk16

theorem case6Block65CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 68 4 case6Block65CoordinatesPrefix68 case6Block65CoordChunk17

theorem case6Block65CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 72 4 case6Block65CoordinatesPrefix72 case6Block65CoordChunk18

theorem case6Block65Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 76 1 case6Block65CoordinatesPrefix76 case6Block65CoordChunk19

theorem case6Block65CacheLength :
    (case6LookupBlock case6BlockCache 65).length = 77 := by decide

theorem case6BlockChunk65 : case6RangeCheck case6BlockOk 65 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 65 case6Block65CacheLength case6Block65Coordinates)

end Conjectures.Erdos.P931.FourThree
