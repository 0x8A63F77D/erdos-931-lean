module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block69CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 69) 4 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 69) 8 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 69) 12 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 69) 16 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 69) 20 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 69) 24 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 69) 28 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 69) 32 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 69) 36 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 69) 40 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 69) 44 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 69) 48 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 69) 52 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 69) 56 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 69) 60 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 69) 64 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 69) 68 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 69) 72 4 = true := by
  decide +kernel

theorem case6Block69CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 69) 76 1 = true := by
  decide +kernel

theorem case6Block69CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 4 4 case6Block69CoordChunk0 case6Block69CoordChunk1

theorem case6Block69CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 8 4 case6Block69CoordinatesPrefix8 case6Block69CoordChunk2

theorem case6Block69CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 12 4 case6Block69CoordinatesPrefix12 case6Block69CoordChunk3

theorem case6Block69CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 16 4 case6Block69CoordinatesPrefix16 case6Block69CoordChunk4

theorem case6Block69CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 20 4 case6Block69CoordinatesPrefix20 case6Block69CoordChunk5

theorem case6Block69CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 24 4 case6Block69CoordinatesPrefix24 case6Block69CoordChunk6

theorem case6Block69CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 28 4 case6Block69CoordinatesPrefix28 case6Block69CoordChunk7

theorem case6Block69CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 32 4 case6Block69CoordinatesPrefix32 case6Block69CoordChunk8

theorem case6Block69CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 36 4 case6Block69CoordinatesPrefix36 case6Block69CoordChunk9

theorem case6Block69CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 40 4 case6Block69CoordinatesPrefix40 case6Block69CoordChunk10

theorem case6Block69CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 44 4 case6Block69CoordinatesPrefix44 case6Block69CoordChunk11

theorem case6Block69CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 48 4 case6Block69CoordinatesPrefix48 case6Block69CoordChunk12

theorem case6Block69CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 52 4 case6Block69CoordinatesPrefix52 case6Block69CoordChunk13

theorem case6Block69CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 56 4 case6Block69CoordinatesPrefix56 case6Block69CoordChunk14

theorem case6Block69CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 60 4 case6Block69CoordinatesPrefix60 case6Block69CoordChunk15

theorem case6Block69CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 64 4 case6Block69CoordinatesPrefix64 case6Block69CoordChunk16

theorem case6Block69CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 68 4 case6Block69CoordinatesPrefix68 case6Block69CoordChunk17

theorem case6Block69CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 72 4 case6Block69CoordinatesPrefix72 case6Block69CoordChunk18

theorem case6Block69Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 76 1 case6Block69CoordinatesPrefix76 case6Block69CoordChunk19

theorem case6Block69CacheLength :
    (case6LookupBlock case6BlockCache 69).length = 77 := by decide

theorem case6BlockChunk69 : case6RangeCheck case6BlockOk 69 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 69 case6Block69CacheLength case6Block69Coordinates)

end Conjectures.Erdos.P931.FourThree
