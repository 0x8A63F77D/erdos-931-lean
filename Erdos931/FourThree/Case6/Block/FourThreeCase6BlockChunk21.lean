module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block21CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 21) 4 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 21) 8 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 21) 12 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 21) 16 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 21) 20 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 21) 24 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 21) 28 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 21) 32 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 21) 36 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 21) 40 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 21) 44 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 21) 48 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 21) 52 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 21) 56 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 21) 60 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 21) 64 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 21) 68 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 21) 72 4 = true := by
  decide +kernel

theorem case6Block21CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 21) 76 1 = true := by
  decide +kernel

theorem case6Block21CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 4 4 case6Block21CoordChunk0 case6Block21CoordChunk1

theorem case6Block21CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 8 4 case6Block21CoordinatesPrefix8 case6Block21CoordChunk2

theorem case6Block21CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 12 4 case6Block21CoordinatesPrefix12 case6Block21CoordChunk3

theorem case6Block21CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 16 4 case6Block21CoordinatesPrefix16 case6Block21CoordChunk4

theorem case6Block21CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 20 4 case6Block21CoordinatesPrefix20 case6Block21CoordChunk5

theorem case6Block21CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 24 4 case6Block21CoordinatesPrefix24 case6Block21CoordChunk6

theorem case6Block21CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 28 4 case6Block21CoordinatesPrefix28 case6Block21CoordChunk7

theorem case6Block21CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 32 4 case6Block21CoordinatesPrefix32 case6Block21CoordChunk8

theorem case6Block21CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 36 4 case6Block21CoordinatesPrefix36 case6Block21CoordChunk9

theorem case6Block21CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 40 4 case6Block21CoordinatesPrefix40 case6Block21CoordChunk10

theorem case6Block21CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 44 4 case6Block21CoordinatesPrefix44 case6Block21CoordChunk11

theorem case6Block21CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 48 4 case6Block21CoordinatesPrefix48 case6Block21CoordChunk12

theorem case6Block21CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 52 4 case6Block21CoordinatesPrefix52 case6Block21CoordChunk13

theorem case6Block21CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 56 4 case6Block21CoordinatesPrefix56 case6Block21CoordChunk14

theorem case6Block21CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 60 4 case6Block21CoordinatesPrefix60 case6Block21CoordChunk15

theorem case6Block21CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 64 4 case6Block21CoordinatesPrefix64 case6Block21CoordChunk16

theorem case6Block21CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 68 4 case6Block21CoordinatesPrefix68 case6Block21CoordChunk17

theorem case6Block21CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 72 4 case6Block21CoordinatesPrefix72 case6Block21CoordChunk18

theorem case6Block21Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 76 1 case6Block21CoordinatesPrefix76 case6Block21CoordChunk19

theorem case6Block21CacheLength :
    (case6LookupBlock case6BlockCache 21).length = 77 := by decide

theorem case6BlockChunk21 : case6RangeCheck case6BlockOk 21 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 21 case6Block21CacheLength case6Block21Coordinates)

end Conjectures.Erdos.P931.FourThree
