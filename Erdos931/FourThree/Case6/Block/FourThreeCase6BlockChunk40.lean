module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block40CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 40) 4 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 40) 8 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 40) 12 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 40) 16 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 40) 20 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 40) 24 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 40) 28 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 40) 32 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 40) 36 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 40) 40 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 40) 44 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 40) 48 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 40) 52 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 40) 56 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 40) 60 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 40) 64 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 40) 68 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 40) 72 4 = true := by
  decide +kernel

theorem case6Block40CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 40) 76 1 = true := by
  decide +kernel

theorem case6Block40CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 4 4 case6Block40CoordChunk0 case6Block40CoordChunk1

theorem case6Block40CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 8 4 case6Block40CoordinatesPrefix8 case6Block40CoordChunk2

theorem case6Block40CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 12 4 case6Block40CoordinatesPrefix12 case6Block40CoordChunk3

theorem case6Block40CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 16 4 case6Block40CoordinatesPrefix16 case6Block40CoordChunk4

theorem case6Block40CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 20 4 case6Block40CoordinatesPrefix20 case6Block40CoordChunk5

theorem case6Block40CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 24 4 case6Block40CoordinatesPrefix24 case6Block40CoordChunk6

theorem case6Block40CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 28 4 case6Block40CoordinatesPrefix28 case6Block40CoordChunk7

theorem case6Block40CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 32 4 case6Block40CoordinatesPrefix32 case6Block40CoordChunk8

theorem case6Block40CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 36 4 case6Block40CoordinatesPrefix36 case6Block40CoordChunk9

theorem case6Block40CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 40 4 case6Block40CoordinatesPrefix40 case6Block40CoordChunk10

theorem case6Block40CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 44 4 case6Block40CoordinatesPrefix44 case6Block40CoordChunk11

theorem case6Block40CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 48 4 case6Block40CoordinatesPrefix48 case6Block40CoordChunk12

theorem case6Block40CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 52 4 case6Block40CoordinatesPrefix52 case6Block40CoordChunk13

theorem case6Block40CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 56 4 case6Block40CoordinatesPrefix56 case6Block40CoordChunk14

theorem case6Block40CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 60 4 case6Block40CoordinatesPrefix60 case6Block40CoordChunk15

theorem case6Block40CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 64 4 case6Block40CoordinatesPrefix64 case6Block40CoordChunk16

theorem case6Block40CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 68 4 case6Block40CoordinatesPrefix68 case6Block40CoordChunk17

theorem case6Block40CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 72 4 case6Block40CoordinatesPrefix72 case6Block40CoordChunk18

theorem case6Block40Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 76 1 case6Block40CoordinatesPrefix76 case6Block40CoordChunk19

theorem case6Block40CacheLength :
    (case6LookupBlock case6BlockCache 40).length = 77 := by decide

theorem case6BlockChunk40 : case6RangeCheck case6BlockOk 40 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 40 case6Block40CacheLength case6Block40Coordinates)

end Conjectures.Erdos.P931.FourThree
