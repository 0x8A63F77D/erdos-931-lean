module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block17CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 17) 4 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 17) 8 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 17) 12 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 17) 16 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 17) 20 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 17) 24 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 17) 28 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 17) 32 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 17) 36 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 17) 40 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 17) 44 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 17) 48 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 17) 52 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 17) 56 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 17) 60 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 17) 64 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 17) 68 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 17) 72 4 = true := by
  decide +kernel

theorem case6Block17CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 17) 76 1 = true := by
  decide +kernel

theorem case6Block17CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 4 4 case6Block17CoordChunk0 case6Block17CoordChunk1

theorem case6Block17CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 8 4 case6Block17CoordinatesPrefix8 case6Block17CoordChunk2

theorem case6Block17CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 12 4 case6Block17CoordinatesPrefix12 case6Block17CoordChunk3

theorem case6Block17CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 16 4 case6Block17CoordinatesPrefix16 case6Block17CoordChunk4

theorem case6Block17CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 20 4 case6Block17CoordinatesPrefix20 case6Block17CoordChunk5

theorem case6Block17CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 24 4 case6Block17CoordinatesPrefix24 case6Block17CoordChunk6

theorem case6Block17CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 28 4 case6Block17CoordinatesPrefix28 case6Block17CoordChunk7

theorem case6Block17CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 32 4 case6Block17CoordinatesPrefix32 case6Block17CoordChunk8

theorem case6Block17CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 36 4 case6Block17CoordinatesPrefix36 case6Block17CoordChunk9

theorem case6Block17CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 40 4 case6Block17CoordinatesPrefix40 case6Block17CoordChunk10

theorem case6Block17CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 44 4 case6Block17CoordinatesPrefix44 case6Block17CoordChunk11

theorem case6Block17CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 48 4 case6Block17CoordinatesPrefix48 case6Block17CoordChunk12

theorem case6Block17CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 52 4 case6Block17CoordinatesPrefix52 case6Block17CoordChunk13

theorem case6Block17CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 56 4 case6Block17CoordinatesPrefix56 case6Block17CoordChunk14

theorem case6Block17CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 60 4 case6Block17CoordinatesPrefix60 case6Block17CoordChunk15

theorem case6Block17CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 64 4 case6Block17CoordinatesPrefix64 case6Block17CoordChunk16

theorem case6Block17CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 68 4 case6Block17CoordinatesPrefix68 case6Block17CoordChunk17

theorem case6Block17CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 72 4 case6Block17CoordinatesPrefix72 case6Block17CoordChunk18

theorem case6Block17Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 76 1 case6Block17CoordinatesPrefix76 case6Block17CoordChunk19

theorem case6Block17CacheLength :
    (case6LookupBlock case6BlockCache 17).length = 77 := by decide

theorem case6BlockChunk17 : case6RangeCheck case6BlockOk 17 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 17 case6Block17CacheLength case6Block17Coordinates)

end Conjectures.Erdos.P931.FourThree
