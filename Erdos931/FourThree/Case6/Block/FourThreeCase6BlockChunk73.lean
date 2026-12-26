module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block73CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 73) 4 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 73) 8 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 73) 12 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 73) 16 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 73) 20 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 73) 24 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 73) 28 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 73) 32 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 73) 36 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 73) 40 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 73) 44 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 73) 48 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 73) 52 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 73) 56 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 73) 60 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 73) 64 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 73) 68 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 73) 72 4 = true := by
  decide +kernel

theorem case6Block73CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 73) 76 1 = true := by
  decide +kernel

theorem case6Block73CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 4 4 case6Block73CoordChunk0 case6Block73CoordChunk1

theorem case6Block73CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 8 4 case6Block73CoordinatesPrefix8 case6Block73CoordChunk2

theorem case6Block73CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 12 4 case6Block73CoordinatesPrefix12 case6Block73CoordChunk3

theorem case6Block73CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 16 4 case6Block73CoordinatesPrefix16 case6Block73CoordChunk4

theorem case6Block73CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 20 4 case6Block73CoordinatesPrefix20 case6Block73CoordChunk5

theorem case6Block73CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 24 4 case6Block73CoordinatesPrefix24 case6Block73CoordChunk6

theorem case6Block73CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 28 4 case6Block73CoordinatesPrefix28 case6Block73CoordChunk7

theorem case6Block73CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 32 4 case6Block73CoordinatesPrefix32 case6Block73CoordChunk8

theorem case6Block73CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 36 4 case6Block73CoordinatesPrefix36 case6Block73CoordChunk9

theorem case6Block73CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 40 4 case6Block73CoordinatesPrefix40 case6Block73CoordChunk10

theorem case6Block73CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 44 4 case6Block73CoordinatesPrefix44 case6Block73CoordChunk11

theorem case6Block73CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 48 4 case6Block73CoordinatesPrefix48 case6Block73CoordChunk12

theorem case6Block73CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 52 4 case6Block73CoordinatesPrefix52 case6Block73CoordChunk13

theorem case6Block73CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 56 4 case6Block73CoordinatesPrefix56 case6Block73CoordChunk14

theorem case6Block73CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 60 4 case6Block73CoordinatesPrefix60 case6Block73CoordChunk15

theorem case6Block73CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 64 4 case6Block73CoordinatesPrefix64 case6Block73CoordChunk16

theorem case6Block73CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 68 4 case6Block73CoordinatesPrefix68 case6Block73CoordChunk17

theorem case6Block73CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 72 4 case6Block73CoordinatesPrefix72 case6Block73CoordChunk18

theorem case6Block73Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 76 1 case6Block73CoordinatesPrefix76 case6Block73CoordChunk19

theorem case6Block73CacheLength :
    (case6LookupBlock case6BlockCache 73).length = 77 := by decide

theorem case6BlockChunk73 : case6RangeCheck case6BlockOk 73 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 73 case6Block73CacheLength case6Block73Coordinates)

end Conjectures.Erdos.P931.FourThree
