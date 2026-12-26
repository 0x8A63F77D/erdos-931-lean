module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6Block47CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 47) 4 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 47) 8 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 47) 12 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 47) 16 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 47) 20 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 47) 24 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 47) 28 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 47) 32 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 47) 36 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 47) 40 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 47) 44 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 47) 48 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 47) 52 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 47) 56 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 47) 60 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 47) 64 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 47) 68 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 47) 72 4 = true := by
  decide +kernel

theorem case6Block47CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 47) 76 1 = true := by
  decide +kernel

theorem case6Block47CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 4 4 case6Block47CoordChunk0 case6Block47CoordChunk1

theorem case6Block47CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 8 4 case6Block47CoordinatesPrefix8 case6Block47CoordChunk2

theorem case6Block47CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 12 4 case6Block47CoordinatesPrefix12 case6Block47CoordChunk3

theorem case6Block47CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 16 4 case6Block47CoordinatesPrefix16 case6Block47CoordChunk4

theorem case6Block47CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 20 4 case6Block47CoordinatesPrefix20 case6Block47CoordChunk5

theorem case6Block47CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 24 4 case6Block47CoordinatesPrefix24 case6Block47CoordChunk6

theorem case6Block47CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 28 4 case6Block47CoordinatesPrefix28 case6Block47CoordChunk7

theorem case6Block47CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 32 4 case6Block47CoordinatesPrefix32 case6Block47CoordChunk8

theorem case6Block47CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 36 4 case6Block47CoordinatesPrefix36 case6Block47CoordChunk9

theorem case6Block47CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 40 4 case6Block47CoordinatesPrefix40 case6Block47CoordChunk10

theorem case6Block47CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 44 4 case6Block47CoordinatesPrefix44 case6Block47CoordChunk11

theorem case6Block47CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 48 4 case6Block47CoordinatesPrefix48 case6Block47CoordChunk12

theorem case6Block47CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 52 4 case6Block47CoordinatesPrefix52 case6Block47CoordChunk13

theorem case6Block47CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 56 4 case6Block47CoordinatesPrefix56 case6Block47CoordChunk14

theorem case6Block47CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 60 4 case6Block47CoordinatesPrefix60 case6Block47CoordChunk15

theorem case6Block47CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 64 4 case6Block47CoordinatesPrefix64 case6Block47CoordChunk16

theorem case6Block47CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 68 4 case6Block47CoordinatesPrefix68 case6Block47CoordChunk17

theorem case6Block47CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 72 4 case6Block47CoordinatesPrefix72 case6Block47CoordChunk18

theorem case6Block47Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 76 1 case6Block47CoordinatesPrefix76 case6Block47CoordChunk19

theorem case6Block47CacheLength :
    (case6LookupBlock case6BlockCache 47).length = 77 := by decide

theorem case6BlockChunk47 : case6RangeCheck case6BlockOk 47 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 47 case6Block47CacheLength case6Block47Coordinates)

end Conjectures.Erdos.P931.FourThree
