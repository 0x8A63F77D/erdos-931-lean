module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block91CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 91) 4 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 91) 8 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 91) 12 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 91) 16 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 91) 20 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 91) 24 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 91) 28 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 91) 32 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 91) 36 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 91) 40 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 91) 44 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 91) 48 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 91) 52 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 91) 56 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 91) 60 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 91) 64 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 91) 68 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 91) 72 4 = true := by
  decide +kernel

theorem case6Block91CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 91) 76 1 = true := by
  decide +kernel

theorem case6Block91CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 4 4 case6Block91CoordChunk0 case6Block91CoordChunk1

theorem case6Block91CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 8 4 case6Block91CoordinatesPrefix8 case6Block91CoordChunk2

theorem case6Block91CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 12 4 case6Block91CoordinatesPrefix12 case6Block91CoordChunk3

theorem case6Block91CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 16 4 case6Block91CoordinatesPrefix16 case6Block91CoordChunk4

theorem case6Block91CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 20 4 case6Block91CoordinatesPrefix20 case6Block91CoordChunk5

theorem case6Block91CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 24 4 case6Block91CoordinatesPrefix24 case6Block91CoordChunk6

theorem case6Block91CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 28 4 case6Block91CoordinatesPrefix28 case6Block91CoordChunk7

theorem case6Block91CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 32 4 case6Block91CoordinatesPrefix32 case6Block91CoordChunk8

theorem case6Block91CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 36 4 case6Block91CoordinatesPrefix36 case6Block91CoordChunk9

theorem case6Block91CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 40 4 case6Block91CoordinatesPrefix40 case6Block91CoordChunk10

theorem case6Block91CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 44 4 case6Block91CoordinatesPrefix44 case6Block91CoordChunk11

theorem case6Block91CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 48 4 case6Block91CoordinatesPrefix48 case6Block91CoordChunk12

theorem case6Block91CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 52 4 case6Block91CoordinatesPrefix52 case6Block91CoordChunk13

theorem case6Block91CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 56 4 case6Block91CoordinatesPrefix56 case6Block91CoordChunk14

theorem case6Block91CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 60 4 case6Block91CoordinatesPrefix60 case6Block91CoordChunk15

theorem case6Block91CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 64 4 case6Block91CoordinatesPrefix64 case6Block91CoordChunk16

theorem case6Block91CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 68 4 case6Block91CoordinatesPrefix68 case6Block91CoordChunk17

theorem case6Block91CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 72 4 case6Block91CoordinatesPrefix72 case6Block91CoordChunk18

theorem case6Block91Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 91) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 91) 0 76 1 case6Block91CoordinatesPrefix76 case6Block91CoordChunk19

theorem case6Block91CacheLength :
    (case6LookupBlock case6BlockCache 91).length = 77 := by decide

theorem case6BlockChunk91 : case6RangeCheck case6BlockOk 91 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 91 case6Block91CacheLength case6Block91Coordinates)

end Conjectures.Erdos.P931.FourThree
