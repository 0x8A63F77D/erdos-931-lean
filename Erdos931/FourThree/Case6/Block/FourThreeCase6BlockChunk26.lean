module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block26CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 26) 4 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 26) 8 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 26) 12 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 26) 16 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 26) 20 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 26) 24 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 26) 28 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 26) 32 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 26) 36 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 26) 40 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 26) 44 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 26) 48 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 26) 52 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 26) 56 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 26) 60 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 26) 64 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 26) 68 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 26) 72 4 = true := by
  decide +kernel

theorem case6Block26CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 26) 76 1 = true := by
  decide +kernel

theorem case6Block26CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 4 4 case6Block26CoordChunk0 case6Block26CoordChunk1

theorem case6Block26CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 8 4 case6Block26CoordinatesPrefix8 case6Block26CoordChunk2

theorem case6Block26CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 12 4 case6Block26CoordinatesPrefix12 case6Block26CoordChunk3

theorem case6Block26CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 16 4 case6Block26CoordinatesPrefix16 case6Block26CoordChunk4

theorem case6Block26CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 20 4 case6Block26CoordinatesPrefix20 case6Block26CoordChunk5

theorem case6Block26CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 24 4 case6Block26CoordinatesPrefix24 case6Block26CoordChunk6

theorem case6Block26CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 28 4 case6Block26CoordinatesPrefix28 case6Block26CoordChunk7

theorem case6Block26CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 32 4 case6Block26CoordinatesPrefix32 case6Block26CoordChunk8

theorem case6Block26CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 36 4 case6Block26CoordinatesPrefix36 case6Block26CoordChunk9

theorem case6Block26CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 40 4 case6Block26CoordinatesPrefix40 case6Block26CoordChunk10

theorem case6Block26CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 44 4 case6Block26CoordinatesPrefix44 case6Block26CoordChunk11

theorem case6Block26CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 48 4 case6Block26CoordinatesPrefix48 case6Block26CoordChunk12

theorem case6Block26CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 52 4 case6Block26CoordinatesPrefix52 case6Block26CoordChunk13

theorem case6Block26CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 56 4 case6Block26CoordinatesPrefix56 case6Block26CoordChunk14

theorem case6Block26CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 60 4 case6Block26CoordinatesPrefix60 case6Block26CoordChunk15

theorem case6Block26CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 64 4 case6Block26CoordinatesPrefix64 case6Block26CoordChunk16

theorem case6Block26CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 68 4 case6Block26CoordinatesPrefix68 case6Block26CoordChunk17

theorem case6Block26CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 72 4 case6Block26CoordinatesPrefix72 case6Block26CoordChunk18

theorem case6Block26Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 76 1 case6Block26CoordinatesPrefix76 case6Block26CoordChunk19

theorem case6Block26CacheLength :
    (case6LookupBlock case6BlockCache 26).length = 77 := by decide

theorem case6BlockChunk26 : case6RangeCheck case6BlockOk 26 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 26 case6Block26CacheLength case6Block26Coordinates)

end Conjectures.Erdos.P931.FourThree
