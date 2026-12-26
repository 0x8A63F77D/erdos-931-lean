module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block12CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 12) 4 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 12) 8 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 12) 12 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 12) 16 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 12) 20 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 12) 24 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 12) 28 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 12) 32 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 12) 36 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 12) 40 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 12) 44 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 12) 48 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 12) 52 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 12) 56 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 12) 60 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 12) 64 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 12) 68 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 12) 72 4 = true := by
  decide +kernel

theorem case6Block12CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 12) 76 1 = true := by
  decide +kernel

theorem case6Block12CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 4 4 case6Block12CoordChunk0 case6Block12CoordChunk1

theorem case6Block12CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 8 4 case6Block12CoordinatesPrefix8 case6Block12CoordChunk2

theorem case6Block12CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 12 4 case6Block12CoordinatesPrefix12 case6Block12CoordChunk3

theorem case6Block12CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 16 4 case6Block12CoordinatesPrefix16 case6Block12CoordChunk4

theorem case6Block12CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 20 4 case6Block12CoordinatesPrefix20 case6Block12CoordChunk5

theorem case6Block12CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 24 4 case6Block12CoordinatesPrefix24 case6Block12CoordChunk6

theorem case6Block12CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 28 4 case6Block12CoordinatesPrefix28 case6Block12CoordChunk7

theorem case6Block12CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 32 4 case6Block12CoordinatesPrefix32 case6Block12CoordChunk8

theorem case6Block12CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 36 4 case6Block12CoordinatesPrefix36 case6Block12CoordChunk9

theorem case6Block12CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 40 4 case6Block12CoordinatesPrefix40 case6Block12CoordChunk10

theorem case6Block12CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 44 4 case6Block12CoordinatesPrefix44 case6Block12CoordChunk11

theorem case6Block12CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 48 4 case6Block12CoordinatesPrefix48 case6Block12CoordChunk12

theorem case6Block12CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 52 4 case6Block12CoordinatesPrefix52 case6Block12CoordChunk13

theorem case6Block12CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 56 4 case6Block12CoordinatesPrefix56 case6Block12CoordChunk14

theorem case6Block12CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 60 4 case6Block12CoordinatesPrefix60 case6Block12CoordChunk15

theorem case6Block12CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 64 4 case6Block12CoordinatesPrefix64 case6Block12CoordChunk16

theorem case6Block12CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 68 4 case6Block12CoordinatesPrefix68 case6Block12CoordChunk17

theorem case6Block12CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 72 4 case6Block12CoordinatesPrefix72 case6Block12CoordChunk18

theorem case6Block12Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 12) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 12) 0 76 1 case6Block12CoordinatesPrefix76 case6Block12CoordChunk19

theorem case6Block12CacheLength :
    (case6LookupBlock case6BlockCache 12).length = 77 := by decide

theorem case6BlockChunk12 : case6RangeCheck case6BlockOk 12 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 12 case6Block12CacheLength case6Block12Coordinates)

end Conjectures.Erdos.P931.FourThree
