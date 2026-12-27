module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block96FastCheck : case6BlockOk 96 = true :=
  case6FastBlock_sound 96 (by decide +kernel)

theorem case6Block96CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 4 = true :=
  case6Coordinates_of_block 96 0 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 96) 4 4 = true :=
  case6Coordinates_of_block 96 4 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 96) 8 4 = true :=
  case6Coordinates_of_block 96 8 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 96) 12 4 = true :=
  case6Coordinates_of_block 96 12 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 96) 16 4 = true :=
  case6Coordinates_of_block 96 16 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 96) 20 4 = true :=
  case6Coordinates_of_block 96 20 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 96) 24 4 = true :=
  case6Coordinates_of_block 96 24 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 96) 28 4 = true :=
  case6Coordinates_of_block 96 28 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 96) 32 4 = true :=
  case6Coordinates_of_block 96 32 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 96) 36 4 = true :=
  case6Coordinates_of_block 96 36 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 96) 40 4 = true :=
  case6Coordinates_of_block 96 40 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 96) 44 4 = true :=
  case6Coordinates_of_block 96 44 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 96) 48 4 = true :=
  case6Coordinates_of_block 96 48 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 96) 52 4 = true :=
  case6Coordinates_of_block 96 52 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 96) 56 4 = true :=
  case6Coordinates_of_block 96 56 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 96) 60 4 = true :=
  case6Coordinates_of_block 96 60 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 96) 64 4 = true :=
  case6Coordinates_of_block 96 64 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 96) 68 4 = true :=
  case6Coordinates_of_block 96 68 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 96) 72 4 = true :=
  case6Coordinates_of_block 96 72 4 case6Block96FastCheck (by decide)

theorem case6Block96CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 96) 76 1 = true :=
  case6Coordinates_of_block 96 76 1 case6Block96FastCheck (by decide)

theorem case6Block96CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 4 4 case6Block96CoordChunk0 case6Block96CoordChunk1

theorem case6Block96CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 8 4 case6Block96CoordinatesPrefix8 case6Block96CoordChunk2

theorem case6Block96CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 12 4 case6Block96CoordinatesPrefix12 case6Block96CoordChunk3

theorem case6Block96CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 16 4 case6Block96CoordinatesPrefix16 case6Block96CoordChunk4

theorem case6Block96CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 20 4 case6Block96CoordinatesPrefix20 case6Block96CoordChunk5

theorem case6Block96CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 24 4 case6Block96CoordinatesPrefix24 case6Block96CoordChunk6

theorem case6Block96CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 28 4 case6Block96CoordinatesPrefix28 case6Block96CoordChunk7

theorem case6Block96CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 32 4 case6Block96CoordinatesPrefix32 case6Block96CoordChunk8

theorem case6Block96CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 36 4 case6Block96CoordinatesPrefix36 case6Block96CoordChunk9

theorem case6Block96CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 40 4 case6Block96CoordinatesPrefix40 case6Block96CoordChunk10

theorem case6Block96CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 44 4 case6Block96CoordinatesPrefix44 case6Block96CoordChunk11

theorem case6Block96CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 48 4 case6Block96CoordinatesPrefix48 case6Block96CoordChunk12

theorem case6Block96CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 52 4 case6Block96CoordinatesPrefix52 case6Block96CoordChunk13

theorem case6Block96CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 56 4 case6Block96CoordinatesPrefix56 case6Block96CoordChunk14

theorem case6Block96CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 60 4 case6Block96CoordinatesPrefix60 case6Block96CoordChunk15

theorem case6Block96CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 64 4 case6Block96CoordinatesPrefix64 case6Block96CoordChunk16

theorem case6Block96CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 68 4 case6Block96CoordinatesPrefix68 case6Block96CoordChunk17

theorem case6Block96CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 72 4 case6Block96CoordinatesPrefix72 case6Block96CoordChunk18

theorem case6Block96Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 96) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 96) 0 76 1 case6Block96CoordinatesPrefix76 case6Block96CoordChunk19

theorem case6Block96CacheLength :
    (case6LookupBlock case6BlockCache 96).length = 77 := by decide

theorem case6BlockChunk96 : case6RangeCheck case6BlockOk 96 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 96 case6Block96CacheLength case6Block96Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block97FastCheck : case6BlockOk 97 = true :=
  case6FastBlock_sound 97 (by decide +kernel)

theorem case6Block97CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 4 = true :=
  case6Coordinates_of_block 97 0 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 97) 4 4 = true :=
  case6Coordinates_of_block 97 4 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 97) 8 4 = true :=
  case6Coordinates_of_block 97 8 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 97) 12 4 = true :=
  case6Coordinates_of_block 97 12 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 97) 16 4 = true :=
  case6Coordinates_of_block 97 16 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 97) 20 4 = true :=
  case6Coordinates_of_block 97 20 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 97) 24 4 = true :=
  case6Coordinates_of_block 97 24 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 97) 28 4 = true :=
  case6Coordinates_of_block 97 28 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 97) 32 4 = true :=
  case6Coordinates_of_block 97 32 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 97) 36 4 = true :=
  case6Coordinates_of_block 97 36 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 97) 40 4 = true :=
  case6Coordinates_of_block 97 40 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 97) 44 4 = true :=
  case6Coordinates_of_block 97 44 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 97) 48 4 = true :=
  case6Coordinates_of_block 97 48 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 97) 52 4 = true :=
  case6Coordinates_of_block 97 52 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 97) 56 4 = true :=
  case6Coordinates_of_block 97 56 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 97) 60 4 = true :=
  case6Coordinates_of_block 97 60 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 97) 64 4 = true :=
  case6Coordinates_of_block 97 64 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 97) 68 4 = true :=
  case6Coordinates_of_block 97 68 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 97) 72 4 = true :=
  case6Coordinates_of_block 97 72 4 case6Block97FastCheck (by decide)

theorem case6Block97CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 97) 76 1 = true :=
  case6Coordinates_of_block 97 76 1 case6Block97FastCheck (by decide)

theorem case6Block97CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 4 4 case6Block97CoordChunk0 case6Block97CoordChunk1

theorem case6Block97CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 8 4 case6Block97CoordinatesPrefix8 case6Block97CoordChunk2

theorem case6Block97CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 12 4 case6Block97CoordinatesPrefix12 case6Block97CoordChunk3

theorem case6Block97CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 16 4 case6Block97CoordinatesPrefix16 case6Block97CoordChunk4

theorem case6Block97CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 20 4 case6Block97CoordinatesPrefix20 case6Block97CoordChunk5

theorem case6Block97CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 24 4 case6Block97CoordinatesPrefix24 case6Block97CoordChunk6

theorem case6Block97CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 28 4 case6Block97CoordinatesPrefix28 case6Block97CoordChunk7

theorem case6Block97CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 32 4 case6Block97CoordinatesPrefix32 case6Block97CoordChunk8

theorem case6Block97CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 36 4 case6Block97CoordinatesPrefix36 case6Block97CoordChunk9

theorem case6Block97CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 40 4 case6Block97CoordinatesPrefix40 case6Block97CoordChunk10

theorem case6Block97CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 44 4 case6Block97CoordinatesPrefix44 case6Block97CoordChunk11

theorem case6Block97CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 48 4 case6Block97CoordinatesPrefix48 case6Block97CoordChunk12

theorem case6Block97CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 52 4 case6Block97CoordinatesPrefix52 case6Block97CoordChunk13

theorem case6Block97CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 56 4 case6Block97CoordinatesPrefix56 case6Block97CoordChunk14

theorem case6Block97CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 60 4 case6Block97CoordinatesPrefix60 case6Block97CoordChunk15

theorem case6Block97CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 64 4 case6Block97CoordinatesPrefix64 case6Block97CoordChunk16

theorem case6Block97CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 68 4 case6Block97CoordinatesPrefix68 case6Block97CoordChunk17

theorem case6Block97CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 72 4 case6Block97CoordinatesPrefix72 case6Block97CoordChunk18

theorem case6Block97Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 97) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 97) 0 76 1 case6Block97CoordinatesPrefix76 case6Block97CoordChunk19

theorem case6Block97CacheLength :
    (case6LookupBlock case6BlockCache 97).length = 77 := by decide

theorem case6BlockChunk97 : case6RangeCheck case6BlockOk 97 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 97 case6Block97CacheLength case6Block97Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block98FastCheck : case6BlockOk 98 = true :=
  case6FastBlock_sound 98 (by decide +kernel)

theorem case6Block98CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 4 = true :=
  case6Coordinates_of_block 98 0 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 98) 4 4 = true :=
  case6Coordinates_of_block 98 4 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 98) 8 4 = true :=
  case6Coordinates_of_block 98 8 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 98) 12 4 = true :=
  case6Coordinates_of_block 98 12 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 98) 16 4 = true :=
  case6Coordinates_of_block 98 16 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 98) 20 4 = true :=
  case6Coordinates_of_block 98 20 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 98) 24 4 = true :=
  case6Coordinates_of_block 98 24 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 98) 28 4 = true :=
  case6Coordinates_of_block 98 28 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 98) 32 4 = true :=
  case6Coordinates_of_block 98 32 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 98) 36 4 = true :=
  case6Coordinates_of_block 98 36 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 98) 40 4 = true :=
  case6Coordinates_of_block 98 40 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 98) 44 4 = true :=
  case6Coordinates_of_block 98 44 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 98) 48 4 = true :=
  case6Coordinates_of_block 98 48 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 98) 52 4 = true :=
  case6Coordinates_of_block 98 52 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 98) 56 4 = true :=
  case6Coordinates_of_block 98 56 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 98) 60 4 = true :=
  case6Coordinates_of_block 98 60 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 98) 64 4 = true :=
  case6Coordinates_of_block 98 64 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 98) 68 4 = true :=
  case6Coordinates_of_block 98 68 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 98) 72 4 = true :=
  case6Coordinates_of_block 98 72 4 case6Block98FastCheck (by decide)

theorem case6Block98CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 98) 76 1 = true :=
  case6Coordinates_of_block 98 76 1 case6Block98FastCheck (by decide)

theorem case6Block98CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 4 4 case6Block98CoordChunk0 case6Block98CoordChunk1

theorem case6Block98CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 8 4 case6Block98CoordinatesPrefix8 case6Block98CoordChunk2

theorem case6Block98CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 12 4 case6Block98CoordinatesPrefix12 case6Block98CoordChunk3

theorem case6Block98CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 16 4 case6Block98CoordinatesPrefix16 case6Block98CoordChunk4

theorem case6Block98CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 20 4 case6Block98CoordinatesPrefix20 case6Block98CoordChunk5

theorem case6Block98CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 24 4 case6Block98CoordinatesPrefix24 case6Block98CoordChunk6

theorem case6Block98CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 28 4 case6Block98CoordinatesPrefix28 case6Block98CoordChunk7

theorem case6Block98CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 32 4 case6Block98CoordinatesPrefix32 case6Block98CoordChunk8

theorem case6Block98CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 36 4 case6Block98CoordinatesPrefix36 case6Block98CoordChunk9

theorem case6Block98CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 40 4 case6Block98CoordinatesPrefix40 case6Block98CoordChunk10

theorem case6Block98CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 44 4 case6Block98CoordinatesPrefix44 case6Block98CoordChunk11

theorem case6Block98CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 48 4 case6Block98CoordinatesPrefix48 case6Block98CoordChunk12

theorem case6Block98CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 52 4 case6Block98CoordinatesPrefix52 case6Block98CoordChunk13

theorem case6Block98CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 56 4 case6Block98CoordinatesPrefix56 case6Block98CoordChunk14

theorem case6Block98CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 60 4 case6Block98CoordinatesPrefix60 case6Block98CoordChunk15

theorem case6Block98CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 64 4 case6Block98CoordinatesPrefix64 case6Block98CoordChunk16

theorem case6Block98CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 68 4 case6Block98CoordinatesPrefix68 case6Block98CoordChunk17

theorem case6Block98CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 72 4 case6Block98CoordinatesPrefix72 case6Block98CoordChunk18

theorem case6Block98Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 98) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 98) 0 76 1 case6Block98CoordinatesPrefix76 case6Block98CoordChunk19

theorem case6Block98CacheLength :
    (case6LookupBlock case6BlockCache 98).length = 77 := by decide

theorem case6BlockChunk98 : case6RangeCheck case6BlockOk 98 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 98 case6Block98CacheLength case6Block98Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block99FastCheck : case6BlockOk 99 = true :=
  case6FastBlock_sound 99 (by decide +kernel)

theorem case6Block99CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 4 = true :=
  case6Coordinates_of_block 99 0 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 99) 4 4 = true :=
  case6Coordinates_of_block 99 4 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 99) 8 4 = true :=
  case6Coordinates_of_block 99 8 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 99) 12 4 = true :=
  case6Coordinates_of_block 99 12 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 99) 16 4 = true :=
  case6Coordinates_of_block 99 16 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 99) 20 4 = true :=
  case6Coordinates_of_block 99 20 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 99) 24 4 = true :=
  case6Coordinates_of_block 99 24 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 99) 28 4 = true :=
  case6Coordinates_of_block 99 28 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 99) 32 4 = true :=
  case6Coordinates_of_block 99 32 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 99) 36 4 = true :=
  case6Coordinates_of_block 99 36 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 99) 40 4 = true :=
  case6Coordinates_of_block 99 40 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 99) 44 4 = true :=
  case6Coordinates_of_block 99 44 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 99) 48 4 = true :=
  case6Coordinates_of_block 99 48 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 99) 52 4 = true :=
  case6Coordinates_of_block 99 52 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 99) 56 4 = true :=
  case6Coordinates_of_block 99 56 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 99) 60 4 = true :=
  case6Coordinates_of_block 99 60 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 99) 64 4 = true :=
  case6Coordinates_of_block 99 64 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 99) 68 4 = true :=
  case6Coordinates_of_block 99 68 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 99) 72 4 = true :=
  case6Coordinates_of_block 99 72 4 case6Block99FastCheck (by decide)

theorem case6Block99CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 99) 76 1 = true :=
  case6Coordinates_of_block 99 76 1 case6Block99FastCheck (by decide)

theorem case6Block99CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 4 4 case6Block99CoordChunk0 case6Block99CoordChunk1

theorem case6Block99CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 8 4 case6Block99CoordinatesPrefix8 case6Block99CoordChunk2

theorem case6Block99CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 12 4 case6Block99CoordinatesPrefix12 case6Block99CoordChunk3

theorem case6Block99CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 16 4 case6Block99CoordinatesPrefix16 case6Block99CoordChunk4

theorem case6Block99CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 20 4 case6Block99CoordinatesPrefix20 case6Block99CoordChunk5

theorem case6Block99CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 24 4 case6Block99CoordinatesPrefix24 case6Block99CoordChunk6

theorem case6Block99CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 28 4 case6Block99CoordinatesPrefix28 case6Block99CoordChunk7

theorem case6Block99CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 32 4 case6Block99CoordinatesPrefix32 case6Block99CoordChunk8

theorem case6Block99CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 36 4 case6Block99CoordinatesPrefix36 case6Block99CoordChunk9

theorem case6Block99CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 40 4 case6Block99CoordinatesPrefix40 case6Block99CoordChunk10

theorem case6Block99CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 44 4 case6Block99CoordinatesPrefix44 case6Block99CoordChunk11

theorem case6Block99CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 48 4 case6Block99CoordinatesPrefix48 case6Block99CoordChunk12

theorem case6Block99CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 52 4 case6Block99CoordinatesPrefix52 case6Block99CoordChunk13

theorem case6Block99CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 56 4 case6Block99CoordinatesPrefix56 case6Block99CoordChunk14

theorem case6Block99CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 60 4 case6Block99CoordinatesPrefix60 case6Block99CoordChunk15

theorem case6Block99CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 64 4 case6Block99CoordinatesPrefix64 case6Block99CoordChunk16

theorem case6Block99CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 68 4 case6Block99CoordinatesPrefix68 case6Block99CoordChunk17

theorem case6Block99CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 72 4 case6Block99CoordinatesPrefix72 case6Block99CoordChunk18

theorem case6Block99Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 99) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 99) 0 76 1 case6Block99CoordinatesPrefix76 case6Block99CoordChunk19

theorem case6Block99CacheLength :
    (case6LookupBlock case6BlockCache 99).length = 77 := by decide

theorem case6BlockChunk99 : case6RangeCheck case6BlockOk 99 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 99 case6Block99CacheLength case6Block99Coordinates)

end Conjectures.Erdos.P931.FourThree
