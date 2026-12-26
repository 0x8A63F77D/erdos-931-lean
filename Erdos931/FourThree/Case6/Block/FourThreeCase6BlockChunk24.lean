module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block24CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 24) 4 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 24) 8 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 24) 12 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 24) 16 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 24) 20 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 24) 24 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 24) 28 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 24) 32 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 24) 36 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 24) 40 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 24) 44 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 24) 48 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 24) 52 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 24) 56 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 24) 60 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 24) 64 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 24) 68 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 24) 72 4 = true := by
  decide +kernel

theorem case6Block24CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 24) 76 1 = true := by
  decide +kernel

theorem case6Block24CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 4 4 case6Block24CoordChunk0 case6Block24CoordChunk1

theorem case6Block24CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 8 4 case6Block24CoordinatesPrefix8 case6Block24CoordChunk2

theorem case6Block24CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 12 4 case6Block24CoordinatesPrefix12 case6Block24CoordChunk3

theorem case6Block24CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 16 4 case6Block24CoordinatesPrefix16 case6Block24CoordChunk4

theorem case6Block24CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 20 4 case6Block24CoordinatesPrefix20 case6Block24CoordChunk5

theorem case6Block24CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 24 4 case6Block24CoordinatesPrefix24 case6Block24CoordChunk6

theorem case6Block24CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 28 4 case6Block24CoordinatesPrefix28 case6Block24CoordChunk7

theorem case6Block24CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 32 4 case6Block24CoordinatesPrefix32 case6Block24CoordChunk8

theorem case6Block24CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 36 4 case6Block24CoordinatesPrefix36 case6Block24CoordChunk9

theorem case6Block24CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 40 4 case6Block24CoordinatesPrefix40 case6Block24CoordChunk10

theorem case6Block24CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 44 4 case6Block24CoordinatesPrefix44 case6Block24CoordChunk11

theorem case6Block24CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 48 4 case6Block24CoordinatesPrefix48 case6Block24CoordChunk12

theorem case6Block24CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 52 4 case6Block24CoordinatesPrefix52 case6Block24CoordChunk13

theorem case6Block24CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 56 4 case6Block24CoordinatesPrefix56 case6Block24CoordChunk14

theorem case6Block24CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 60 4 case6Block24CoordinatesPrefix60 case6Block24CoordChunk15

theorem case6Block24CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 64 4 case6Block24CoordinatesPrefix64 case6Block24CoordChunk16

theorem case6Block24CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 68 4 case6Block24CoordinatesPrefix68 case6Block24CoordChunk17

theorem case6Block24CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 72 4 case6Block24CoordinatesPrefix72 case6Block24CoordChunk18

theorem case6Block24Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 76 1 case6Block24CoordinatesPrefix76 case6Block24CoordChunk19

theorem case6Block24CacheLength :
    (case6LookupBlock case6BlockCache 24).length = 77 := by decide

theorem case6BlockChunk24 : case6RangeCheck case6BlockOk 24 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 24 case6Block24CacheLength case6Block24Coordinates)

end Conjectures.Erdos.P931.FourThree
