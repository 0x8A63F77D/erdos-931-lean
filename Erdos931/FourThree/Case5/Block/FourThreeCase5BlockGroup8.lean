module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block96FastCheck : case5BlockOk 96 = true :=
  case5FastBlock_sound 96 (by decide +kernel)

theorem case5Block96CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 4 = true :=
  case5Coordinates_of_block 96 0 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 96) 4 4 = true :=
  case5Coordinates_of_block 96 4 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 96) 8 4 = true :=
  case5Coordinates_of_block 96 8 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 96) 12 4 = true :=
  case5Coordinates_of_block 96 12 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 96) 16 4 = true :=
  case5Coordinates_of_block 96 16 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 96) 20 4 = true :=
  case5Coordinates_of_block 96 20 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 96) 24 4 = true :=
  case5Coordinates_of_block 96 24 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 96) 28 4 = true :=
  case5Coordinates_of_block 96 28 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 96) 32 4 = true :=
  case5Coordinates_of_block 96 32 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 96) 36 4 = true :=
  case5Coordinates_of_block 96 36 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 96) 40 4 = true :=
  case5Coordinates_of_block 96 40 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 96) 44 4 = true :=
  case5Coordinates_of_block 96 44 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 96) 48 4 = true :=
  case5Coordinates_of_block 96 48 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 96) 52 4 = true :=
  case5Coordinates_of_block 96 52 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 96) 56 4 = true :=
  case5Coordinates_of_block 96 56 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 96) 60 4 = true :=
  case5Coordinates_of_block 96 60 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 96) 64 4 = true :=
  case5Coordinates_of_block 96 64 4 case5Block96FastCheck (by decide)

theorem case5Block96CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 96) 68 2 = true :=
  case5Coordinates_of_block 96 68 2 case5Block96FastCheck (by decide)

theorem case5Block96CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 4 4 case5Block96CoordChunk0 case5Block96CoordChunk1

theorem case5Block96CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 8 4 case5Block96CoordinatesPrefix8 case5Block96CoordChunk2

theorem case5Block96CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 12 4 case5Block96CoordinatesPrefix12 case5Block96CoordChunk3

theorem case5Block96CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 16 4 case5Block96CoordinatesPrefix16 case5Block96CoordChunk4

theorem case5Block96CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 20 4 case5Block96CoordinatesPrefix20 case5Block96CoordChunk5

theorem case5Block96CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 24 4 case5Block96CoordinatesPrefix24 case5Block96CoordChunk6

theorem case5Block96CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 28 4 case5Block96CoordinatesPrefix28 case5Block96CoordChunk7

theorem case5Block96CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 32 4 case5Block96CoordinatesPrefix32 case5Block96CoordChunk8

theorem case5Block96CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 36 4 case5Block96CoordinatesPrefix36 case5Block96CoordChunk9

theorem case5Block96CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 40 4 case5Block96CoordinatesPrefix40 case5Block96CoordChunk10

theorem case5Block96CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 44 4 case5Block96CoordinatesPrefix44 case5Block96CoordChunk11

theorem case5Block96CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 48 4 case5Block96CoordinatesPrefix48 case5Block96CoordChunk12

theorem case5Block96CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 52 4 case5Block96CoordinatesPrefix52 case5Block96CoordChunk13

theorem case5Block96CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 56 4 case5Block96CoordinatesPrefix56 case5Block96CoordChunk14

theorem case5Block96CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 60 4 case5Block96CoordinatesPrefix60 case5Block96CoordChunk15

theorem case5Block96CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 64 4 case5Block96CoordinatesPrefix64 case5Block96CoordChunk16

theorem case5Block96Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 96) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 96) 0 68 2 case5Block96CoordinatesPrefix68 case5Block96CoordChunk17

theorem case5Block96CacheLength :
    (case5LookupBlock case5BlockCache 96).length = 70 := by decide

theorem case5BlockChunk96 : case5RangeCheck case5BlockOk 96 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 96 case5Block96CacheLength case5Block96Coordinates)

private theorem case5Block97FastCheck : case5BlockOk 97 = true :=
  case5FastBlock_sound 97 (by decide +kernel)

theorem case5Block97CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 4 = true :=
  case5Coordinates_of_block 97 0 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 97) 4 4 = true :=
  case5Coordinates_of_block 97 4 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 97) 8 4 = true :=
  case5Coordinates_of_block 97 8 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 97) 12 4 = true :=
  case5Coordinates_of_block 97 12 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 97) 16 4 = true :=
  case5Coordinates_of_block 97 16 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 97) 20 4 = true :=
  case5Coordinates_of_block 97 20 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 97) 24 4 = true :=
  case5Coordinates_of_block 97 24 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 97) 28 4 = true :=
  case5Coordinates_of_block 97 28 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 97) 32 4 = true :=
  case5Coordinates_of_block 97 32 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 97) 36 4 = true :=
  case5Coordinates_of_block 97 36 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 97) 40 4 = true :=
  case5Coordinates_of_block 97 40 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 97) 44 4 = true :=
  case5Coordinates_of_block 97 44 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 97) 48 4 = true :=
  case5Coordinates_of_block 97 48 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 97) 52 4 = true :=
  case5Coordinates_of_block 97 52 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 97) 56 4 = true :=
  case5Coordinates_of_block 97 56 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 97) 60 4 = true :=
  case5Coordinates_of_block 97 60 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 97) 64 4 = true :=
  case5Coordinates_of_block 97 64 4 case5Block97FastCheck (by decide)

theorem case5Block97CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 97) 68 2 = true :=
  case5Coordinates_of_block 97 68 2 case5Block97FastCheck (by decide)

theorem case5Block97CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 4 4 case5Block97CoordChunk0 case5Block97CoordChunk1

theorem case5Block97CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 8 4 case5Block97CoordinatesPrefix8 case5Block97CoordChunk2

theorem case5Block97CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 12 4 case5Block97CoordinatesPrefix12 case5Block97CoordChunk3

theorem case5Block97CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 16 4 case5Block97CoordinatesPrefix16 case5Block97CoordChunk4

theorem case5Block97CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 20 4 case5Block97CoordinatesPrefix20 case5Block97CoordChunk5

theorem case5Block97CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 24 4 case5Block97CoordinatesPrefix24 case5Block97CoordChunk6

theorem case5Block97CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 28 4 case5Block97CoordinatesPrefix28 case5Block97CoordChunk7

theorem case5Block97CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 32 4 case5Block97CoordinatesPrefix32 case5Block97CoordChunk8

theorem case5Block97CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 36 4 case5Block97CoordinatesPrefix36 case5Block97CoordChunk9

theorem case5Block97CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 40 4 case5Block97CoordinatesPrefix40 case5Block97CoordChunk10

theorem case5Block97CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 44 4 case5Block97CoordinatesPrefix44 case5Block97CoordChunk11

theorem case5Block97CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 48 4 case5Block97CoordinatesPrefix48 case5Block97CoordChunk12

theorem case5Block97CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 52 4 case5Block97CoordinatesPrefix52 case5Block97CoordChunk13

theorem case5Block97CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 56 4 case5Block97CoordinatesPrefix56 case5Block97CoordChunk14

theorem case5Block97CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 60 4 case5Block97CoordinatesPrefix60 case5Block97CoordChunk15

theorem case5Block97CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 64 4 case5Block97CoordinatesPrefix64 case5Block97CoordChunk16

theorem case5Block97Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 97) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 97) 0 68 2 case5Block97CoordinatesPrefix68 case5Block97CoordChunk17

theorem case5Block97CacheLength :
    (case5LookupBlock case5BlockCache 97).length = 70 := by decide

theorem case5BlockChunk97 : case5RangeCheck case5BlockOk 97 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 97 case5Block97CacheLength case5Block97Coordinates)

private theorem case5Block98FastCheck : case5BlockOk 98 = true :=
  case5FastBlock_sound 98 (by decide +kernel)

theorem case5Block98CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 4 = true :=
  case5Coordinates_of_block 98 0 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 98) 4 4 = true :=
  case5Coordinates_of_block 98 4 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 98) 8 4 = true :=
  case5Coordinates_of_block 98 8 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 98) 12 4 = true :=
  case5Coordinates_of_block 98 12 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 98) 16 4 = true :=
  case5Coordinates_of_block 98 16 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 98) 20 4 = true :=
  case5Coordinates_of_block 98 20 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 98) 24 4 = true :=
  case5Coordinates_of_block 98 24 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 98) 28 4 = true :=
  case5Coordinates_of_block 98 28 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 98) 32 4 = true :=
  case5Coordinates_of_block 98 32 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 98) 36 4 = true :=
  case5Coordinates_of_block 98 36 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 98) 40 4 = true :=
  case5Coordinates_of_block 98 40 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 98) 44 4 = true :=
  case5Coordinates_of_block 98 44 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 98) 48 4 = true :=
  case5Coordinates_of_block 98 48 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 98) 52 4 = true :=
  case5Coordinates_of_block 98 52 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 98) 56 4 = true :=
  case5Coordinates_of_block 98 56 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 98) 60 4 = true :=
  case5Coordinates_of_block 98 60 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 98) 64 4 = true :=
  case5Coordinates_of_block 98 64 4 case5Block98FastCheck (by decide)

theorem case5Block98CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 98) 68 2 = true :=
  case5Coordinates_of_block 98 68 2 case5Block98FastCheck (by decide)

theorem case5Block98CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 4 4 case5Block98CoordChunk0 case5Block98CoordChunk1

theorem case5Block98CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 8 4 case5Block98CoordinatesPrefix8 case5Block98CoordChunk2

theorem case5Block98CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 12 4 case5Block98CoordinatesPrefix12 case5Block98CoordChunk3

theorem case5Block98CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 16 4 case5Block98CoordinatesPrefix16 case5Block98CoordChunk4

theorem case5Block98CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 20 4 case5Block98CoordinatesPrefix20 case5Block98CoordChunk5

theorem case5Block98CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 24 4 case5Block98CoordinatesPrefix24 case5Block98CoordChunk6

theorem case5Block98CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 28 4 case5Block98CoordinatesPrefix28 case5Block98CoordChunk7

theorem case5Block98CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 32 4 case5Block98CoordinatesPrefix32 case5Block98CoordChunk8

theorem case5Block98CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 36 4 case5Block98CoordinatesPrefix36 case5Block98CoordChunk9

theorem case5Block98CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 40 4 case5Block98CoordinatesPrefix40 case5Block98CoordChunk10

theorem case5Block98CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 44 4 case5Block98CoordinatesPrefix44 case5Block98CoordChunk11

theorem case5Block98CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 48 4 case5Block98CoordinatesPrefix48 case5Block98CoordChunk12

theorem case5Block98CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 52 4 case5Block98CoordinatesPrefix52 case5Block98CoordChunk13

theorem case5Block98CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 56 4 case5Block98CoordinatesPrefix56 case5Block98CoordChunk14

theorem case5Block98CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 60 4 case5Block98CoordinatesPrefix60 case5Block98CoordChunk15

theorem case5Block98CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 64 4 case5Block98CoordinatesPrefix64 case5Block98CoordChunk16

theorem case5Block98Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 98) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 98) 0 68 2 case5Block98CoordinatesPrefix68 case5Block98CoordChunk17

theorem case5Block98CacheLength :
    (case5LookupBlock case5BlockCache 98).length = 70 := by decide

theorem case5BlockChunk98 : case5RangeCheck case5BlockOk 98 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 98 case5Block98CacheLength case5Block98Coordinates)

private theorem case5Block99FastCheck : case5BlockOk 99 = true :=
  case5FastBlock_sound 99 (by decide +kernel)

theorem case5Block99CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 4 = true :=
  case5Coordinates_of_block 99 0 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 99) 4 4 = true :=
  case5Coordinates_of_block 99 4 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 99) 8 4 = true :=
  case5Coordinates_of_block 99 8 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 99) 12 4 = true :=
  case5Coordinates_of_block 99 12 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 99) 16 4 = true :=
  case5Coordinates_of_block 99 16 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 99) 20 4 = true :=
  case5Coordinates_of_block 99 20 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 99) 24 4 = true :=
  case5Coordinates_of_block 99 24 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 99) 28 4 = true :=
  case5Coordinates_of_block 99 28 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 99) 32 4 = true :=
  case5Coordinates_of_block 99 32 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 99) 36 4 = true :=
  case5Coordinates_of_block 99 36 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 99) 40 4 = true :=
  case5Coordinates_of_block 99 40 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 99) 44 4 = true :=
  case5Coordinates_of_block 99 44 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 99) 48 4 = true :=
  case5Coordinates_of_block 99 48 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 99) 52 4 = true :=
  case5Coordinates_of_block 99 52 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 99) 56 4 = true :=
  case5Coordinates_of_block 99 56 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 99) 60 4 = true :=
  case5Coordinates_of_block 99 60 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 99) 64 4 = true :=
  case5Coordinates_of_block 99 64 4 case5Block99FastCheck (by decide)

theorem case5Block99CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 99) 68 2 = true :=
  case5Coordinates_of_block 99 68 2 case5Block99FastCheck (by decide)

theorem case5Block99CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 4 4 case5Block99CoordChunk0 case5Block99CoordChunk1

theorem case5Block99CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 8 4 case5Block99CoordinatesPrefix8 case5Block99CoordChunk2

theorem case5Block99CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 12 4 case5Block99CoordinatesPrefix12 case5Block99CoordChunk3

theorem case5Block99CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 16 4 case5Block99CoordinatesPrefix16 case5Block99CoordChunk4

theorem case5Block99CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 20 4 case5Block99CoordinatesPrefix20 case5Block99CoordChunk5

theorem case5Block99CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 24 4 case5Block99CoordinatesPrefix24 case5Block99CoordChunk6

theorem case5Block99CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 28 4 case5Block99CoordinatesPrefix28 case5Block99CoordChunk7

theorem case5Block99CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 32 4 case5Block99CoordinatesPrefix32 case5Block99CoordChunk8

theorem case5Block99CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 36 4 case5Block99CoordinatesPrefix36 case5Block99CoordChunk9

theorem case5Block99CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 40 4 case5Block99CoordinatesPrefix40 case5Block99CoordChunk10

theorem case5Block99CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 44 4 case5Block99CoordinatesPrefix44 case5Block99CoordChunk11

theorem case5Block99CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 48 4 case5Block99CoordinatesPrefix48 case5Block99CoordChunk12

theorem case5Block99CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 52 4 case5Block99CoordinatesPrefix52 case5Block99CoordChunk13

theorem case5Block99CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 56 4 case5Block99CoordinatesPrefix56 case5Block99CoordChunk14

theorem case5Block99CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 60 4 case5Block99CoordinatesPrefix60 case5Block99CoordChunk15

theorem case5Block99CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 64 4 case5Block99CoordinatesPrefix64 case5Block99CoordChunk16

theorem case5Block99Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 99) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 99) 0 68 2 case5Block99CoordinatesPrefix68 case5Block99CoordChunk17

theorem case5Block99CacheLength :
    (case5LookupBlock case5BlockCache 99).length = 70 := by decide

theorem case5BlockChunk99 : case5RangeCheck case5BlockOk 99 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 99 case5Block99CacheLength case5Block99Coordinates)

private theorem case5Block100FastCheck : case5BlockOk 100 = true :=
  case5FastBlock_sound 100 (by decide +kernel)

theorem case5Block100CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 4 = true :=
  case5Coordinates_of_block 100 0 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 100) 4 4 = true :=
  case5Coordinates_of_block 100 4 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 100) 8 4 = true :=
  case5Coordinates_of_block 100 8 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 100) 12 4 = true :=
  case5Coordinates_of_block 100 12 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 100) 16 4 = true :=
  case5Coordinates_of_block 100 16 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 100) 20 4 = true :=
  case5Coordinates_of_block 100 20 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 100) 24 4 = true :=
  case5Coordinates_of_block 100 24 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 100) 28 4 = true :=
  case5Coordinates_of_block 100 28 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 100) 32 4 = true :=
  case5Coordinates_of_block 100 32 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 100) 36 4 = true :=
  case5Coordinates_of_block 100 36 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 100) 40 4 = true :=
  case5Coordinates_of_block 100 40 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 100) 44 4 = true :=
  case5Coordinates_of_block 100 44 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 100) 48 4 = true :=
  case5Coordinates_of_block 100 48 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 100) 52 4 = true :=
  case5Coordinates_of_block 100 52 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 100) 56 4 = true :=
  case5Coordinates_of_block 100 56 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 100) 60 4 = true :=
  case5Coordinates_of_block 100 60 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 100) 64 4 = true :=
  case5Coordinates_of_block 100 64 4 case5Block100FastCheck (by decide)

theorem case5Block100CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 100) 68 2 = true :=
  case5Coordinates_of_block 100 68 2 case5Block100FastCheck (by decide)

theorem case5Block100CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 4 4 case5Block100CoordChunk0 case5Block100CoordChunk1

theorem case5Block100CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 8 4 case5Block100CoordinatesPrefix8 case5Block100CoordChunk2

theorem case5Block100CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 12 4 case5Block100CoordinatesPrefix12 case5Block100CoordChunk3

theorem case5Block100CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 16 4 case5Block100CoordinatesPrefix16 case5Block100CoordChunk4

theorem case5Block100CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 20 4 case5Block100CoordinatesPrefix20 case5Block100CoordChunk5

theorem case5Block100CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 24 4 case5Block100CoordinatesPrefix24 case5Block100CoordChunk6

theorem case5Block100CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 28 4 case5Block100CoordinatesPrefix28 case5Block100CoordChunk7

theorem case5Block100CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 32 4 case5Block100CoordinatesPrefix32 case5Block100CoordChunk8

theorem case5Block100CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 36 4 case5Block100CoordinatesPrefix36 case5Block100CoordChunk9

theorem case5Block100CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 40 4 case5Block100CoordinatesPrefix40 case5Block100CoordChunk10

theorem case5Block100CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 44 4 case5Block100CoordinatesPrefix44 case5Block100CoordChunk11

theorem case5Block100CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 48 4 case5Block100CoordinatesPrefix48 case5Block100CoordChunk12

theorem case5Block100CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 52 4 case5Block100CoordinatesPrefix52 case5Block100CoordChunk13

theorem case5Block100CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 56 4 case5Block100CoordinatesPrefix56 case5Block100CoordChunk14

theorem case5Block100CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 60 4 case5Block100CoordinatesPrefix60 case5Block100CoordChunk15

theorem case5Block100CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 64 4 case5Block100CoordinatesPrefix64 case5Block100CoordChunk16

theorem case5Block100Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 100) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 100) 0 68 2 case5Block100CoordinatesPrefix68 case5Block100CoordChunk17

theorem case5Block100CacheLength :
    (case5LookupBlock case5BlockCache 100).length = 70 := by decide

theorem case5BlockChunk100 : case5RangeCheck case5BlockOk 100 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 100 case5Block100CacheLength case5Block100Coordinates)

private theorem case5Block101FastCheck : case5BlockOk 101 = true :=
  case5FastBlock_sound 101 (by decide +kernel)

theorem case5Block101CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 4 = true :=
  case5Coordinates_of_block 101 0 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 101) 4 4 = true :=
  case5Coordinates_of_block 101 4 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 101) 8 4 = true :=
  case5Coordinates_of_block 101 8 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 101) 12 4 = true :=
  case5Coordinates_of_block 101 12 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 101) 16 4 = true :=
  case5Coordinates_of_block 101 16 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 101) 20 4 = true :=
  case5Coordinates_of_block 101 20 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 101) 24 4 = true :=
  case5Coordinates_of_block 101 24 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 101) 28 4 = true :=
  case5Coordinates_of_block 101 28 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 101) 32 4 = true :=
  case5Coordinates_of_block 101 32 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 101) 36 4 = true :=
  case5Coordinates_of_block 101 36 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 101) 40 4 = true :=
  case5Coordinates_of_block 101 40 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 101) 44 4 = true :=
  case5Coordinates_of_block 101 44 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 101) 48 4 = true :=
  case5Coordinates_of_block 101 48 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 101) 52 4 = true :=
  case5Coordinates_of_block 101 52 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 101) 56 4 = true :=
  case5Coordinates_of_block 101 56 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 101) 60 4 = true :=
  case5Coordinates_of_block 101 60 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 101) 64 4 = true :=
  case5Coordinates_of_block 101 64 4 case5Block101FastCheck (by decide)

theorem case5Block101CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 101) 68 2 = true :=
  case5Coordinates_of_block 101 68 2 case5Block101FastCheck (by decide)

theorem case5Block101CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 4 4 case5Block101CoordChunk0 case5Block101CoordChunk1

theorem case5Block101CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 8 4 case5Block101CoordinatesPrefix8 case5Block101CoordChunk2

theorem case5Block101CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 12 4 case5Block101CoordinatesPrefix12 case5Block101CoordChunk3

theorem case5Block101CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 16 4 case5Block101CoordinatesPrefix16 case5Block101CoordChunk4

theorem case5Block101CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 20 4 case5Block101CoordinatesPrefix20 case5Block101CoordChunk5

theorem case5Block101CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 24 4 case5Block101CoordinatesPrefix24 case5Block101CoordChunk6

theorem case5Block101CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 28 4 case5Block101CoordinatesPrefix28 case5Block101CoordChunk7

theorem case5Block101CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 32 4 case5Block101CoordinatesPrefix32 case5Block101CoordChunk8

theorem case5Block101CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 36 4 case5Block101CoordinatesPrefix36 case5Block101CoordChunk9

theorem case5Block101CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 40 4 case5Block101CoordinatesPrefix40 case5Block101CoordChunk10

theorem case5Block101CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 44 4 case5Block101CoordinatesPrefix44 case5Block101CoordChunk11

theorem case5Block101CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 48 4 case5Block101CoordinatesPrefix48 case5Block101CoordChunk12

theorem case5Block101CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 52 4 case5Block101CoordinatesPrefix52 case5Block101CoordChunk13

theorem case5Block101CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 56 4 case5Block101CoordinatesPrefix56 case5Block101CoordChunk14

theorem case5Block101CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 60 4 case5Block101CoordinatesPrefix60 case5Block101CoordChunk15

theorem case5Block101CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 64 4 case5Block101CoordinatesPrefix64 case5Block101CoordChunk16

theorem case5Block101Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 101) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 101) 0 68 2 case5Block101CoordinatesPrefix68 case5Block101CoordChunk17

theorem case5Block101CacheLength :
    (case5LookupBlock case5BlockCache 101).length = 70 := by decide

theorem case5BlockChunk101 : case5RangeCheck case5BlockOk 101 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 101 case5Block101CacheLength case5Block101Coordinates)

private theorem case5Block102FastCheck : case5BlockOk 102 = true :=
  case5FastBlock_sound 102 (by decide +kernel)

theorem case5Block102CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 4 = true :=
  case5Coordinates_of_block 102 0 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 102) 4 4 = true :=
  case5Coordinates_of_block 102 4 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 102) 8 4 = true :=
  case5Coordinates_of_block 102 8 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 102) 12 4 = true :=
  case5Coordinates_of_block 102 12 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 102) 16 4 = true :=
  case5Coordinates_of_block 102 16 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 102) 20 4 = true :=
  case5Coordinates_of_block 102 20 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 102) 24 4 = true :=
  case5Coordinates_of_block 102 24 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 102) 28 4 = true :=
  case5Coordinates_of_block 102 28 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 102) 32 4 = true :=
  case5Coordinates_of_block 102 32 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 102) 36 4 = true :=
  case5Coordinates_of_block 102 36 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 102) 40 4 = true :=
  case5Coordinates_of_block 102 40 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 102) 44 4 = true :=
  case5Coordinates_of_block 102 44 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 102) 48 4 = true :=
  case5Coordinates_of_block 102 48 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 102) 52 4 = true :=
  case5Coordinates_of_block 102 52 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 102) 56 4 = true :=
  case5Coordinates_of_block 102 56 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 102) 60 4 = true :=
  case5Coordinates_of_block 102 60 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 102) 64 4 = true :=
  case5Coordinates_of_block 102 64 4 case5Block102FastCheck (by decide)

theorem case5Block102CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 102) 68 2 = true :=
  case5Coordinates_of_block 102 68 2 case5Block102FastCheck (by decide)

theorem case5Block102CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 4 4 case5Block102CoordChunk0 case5Block102CoordChunk1

theorem case5Block102CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 8 4 case5Block102CoordinatesPrefix8 case5Block102CoordChunk2

theorem case5Block102CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 12 4 case5Block102CoordinatesPrefix12 case5Block102CoordChunk3

theorem case5Block102CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 16 4 case5Block102CoordinatesPrefix16 case5Block102CoordChunk4

theorem case5Block102CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 20 4 case5Block102CoordinatesPrefix20 case5Block102CoordChunk5

theorem case5Block102CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 24 4 case5Block102CoordinatesPrefix24 case5Block102CoordChunk6

theorem case5Block102CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 28 4 case5Block102CoordinatesPrefix28 case5Block102CoordChunk7

theorem case5Block102CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 32 4 case5Block102CoordinatesPrefix32 case5Block102CoordChunk8

theorem case5Block102CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 36 4 case5Block102CoordinatesPrefix36 case5Block102CoordChunk9

theorem case5Block102CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 40 4 case5Block102CoordinatesPrefix40 case5Block102CoordChunk10

theorem case5Block102CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 44 4 case5Block102CoordinatesPrefix44 case5Block102CoordChunk11

theorem case5Block102CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 48 4 case5Block102CoordinatesPrefix48 case5Block102CoordChunk12

theorem case5Block102CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 52 4 case5Block102CoordinatesPrefix52 case5Block102CoordChunk13

theorem case5Block102CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 56 4 case5Block102CoordinatesPrefix56 case5Block102CoordChunk14

theorem case5Block102CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 60 4 case5Block102CoordinatesPrefix60 case5Block102CoordChunk15

theorem case5Block102CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 64 4 case5Block102CoordinatesPrefix64 case5Block102CoordChunk16

theorem case5Block102Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 102) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 102) 0 68 2 case5Block102CoordinatesPrefix68 case5Block102CoordChunk17

theorem case5Block102CacheLength :
    (case5LookupBlock case5BlockCache 102).length = 70 := by decide

theorem case5BlockChunk102 : case5RangeCheck case5BlockOk 102 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 102 case5Block102CacheLength case5Block102Coordinates)

private theorem case5Block103FastCheck : case5BlockOk 103 = true :=
  case5FastBlock_sound 103 (by decide +kernel)

theorem case5Block103CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 4 = true :=
  case5Coordinates_of_block 103 0 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 103) 4 4 = true :=
  case5Coordinates_of_block 103 4 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 103) 8 4 = true :=
  case5Coordinates_of_block 103 8 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 103) 12 4 = true :=
  case5Coordinates_of_block 103 12 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 103) 16 4 = true :=
  case5Coordinates_of_block 103 16 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 103) 20 4 = true :=
  case5Coordinates_of_block 103 20 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 103) 24 4 = true :=
  case5Coordinates_of_block 103 24 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 103) 28 4 = true :=
  case5Coordinates_of_block 103 28 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 103) 32 4 = true :=
  case5Coordinates_of_block 103 32 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 103) 36 4 = true :=
  case5Coordinates_of_block 103 36 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 103) 40 4 = true :=
  case5Coordinates_of_block 103 40 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 103) 44 4 = true :=
  case5Coordinates_of_block 103 44 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 103) 48 4 = true :=
  case5Coordinates_of_block 103 48 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 103) 52 4 = true :=
  case5Coordinates_of_block 103 52 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 103) 56 4 = true :=
  case5Coordinates_of_block 103 56 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 103) 60 4 = true :=
  case5Coordinates_of_block 103 60 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 103) 64 4 = true :=
  case5Coordinates_of_block 103 64 4 case5Block103FastCheck (by decide)

theorem case5Block103CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 103) 68 2 = true :=
  case5Coordinates_of_block 103 68 2 case5Block103FastCheck (by decide)

theorem case5Block103CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 4 4 case5Block103CoordChunk0 case5Block103CoordChunk1

theorem case5Block103CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 8 4 case5Block103CoordinatesPrefix8 case5Block103CoordChunk2

theorem case5Block103CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 12 4 case5Block103CoordinatesPrefix12 case5Block103CoordChunk3

theorem case5Block103CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 16 4 case5Block103CoordinatesPrefix16 case5Block103CoordChunk4

theorem case5Block103CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 20 4 case5Block103CoordinatesPrefix20 case5Block103CoordChunk5

theorem case5Block103CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 24 4 case5Block103CoordinatesPrefix24 case5Block103CoordChunk6

theorem case5Block103CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 28 4 case5Block103CoordinatesPrefix28 case5Block103CoordChunk7

theorem case5Block103CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 32 4 case5Block103CoordinatesPrefix32 case5Block103CoordChunk8

theorem case5Block103CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 36 4 case5Block103CoordinatesPrefix36 case5Block103CoordChunk9

theorem case5Block103CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 40 4 case5Block103CoordinatesPrefix40 case5Block103CoordChunk10

theorem case5Block103CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 44 4 case5Block103CoordinatesPrefix44 case5Block103CoordChunk11

theorem case5Block103CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 48 4 case5Block103CoordinatesPrefix48 case5Block103CoordChunk12

theorem case5Block103CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 52 4 case5Block103CoordinatesPrefix52 case5Block103CoordChunk13

theorem case5Block103CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 56 4 case5Block103CoordinatesPrefix56 case5Block103CoordChunk14

theorem case5Block103CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 60 4 case5Block103CoordinatesPrefix60 case5Block103CoordChunk15

theorem case5Block103CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 64 4 case5Block103CoordinatesPrefix64 case5Block103CoordChunk16

theorem case5Block103Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 103) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 103) 0 68 2 case5Block103CoordinatesPrefix68 case5Block103CoordChunk17

theorem case5Block103CacheLength :
    (case5LookupBlock case5BlockCache 103).length = 70 := by decide

theorem case5BlockChunk103 : case5RangeCheck case5BlockOk 103 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 103 case5Block103CacheLength case5Block103Coordinates)

private theorem case5Block104FastCheck : case5BlockOk 104 = true :=
  case5FastBlock_sound 104 (by decide +kernel)

theorem case5Block104CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 4 = true :=
  case5Coordinates_of_block 104 0 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 104) 4 4 = true :=
  case5Coordinates_of_block 104 4 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 104) 8 4 = true :=
  case5Coordinates_of_block 104 8 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 104) 12 4 = true :=
  case5Coordinates_of_block 104 12 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 104) 16 4 = true :=
  case5Coordinates_of_block 104 16 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 104) 20 4 = true :=
  case5Coordinates_of_block 104 20 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 104) 24 4 = true :=
  case5Coordinates_of_block 104 24 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 104) 28 4 = true :=
  case5Coordinates_of_block 104 28 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 104) 32 4 = true :=
  case5Coordinates_of_block 104 32 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 104) 36 4 = true :=
  case5Coordinates_of_block 104 36 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 104) 40 4 = true :=
  case5Coordinates_of_block 104 40 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 104) 44 4 = true :=
  case5Coordinates_of_block 104 44 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 104) 48 4 = true :=
  case5Coordinates_of_block 104 48 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 104) 52 4 = true :=
  case5Coordinates_of_block 104 52 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 104) 56 4 = true :=
  case5Coordinates_of_block 104 56 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 104) 60 4 = true :=
  case5Coordinates_of_block 104 60 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 104) 64 4 = true :=
  case5Coordinates_of_block 104 64 4 case5Block104FastCheck (by decide)

theorem case5Block104CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 104) 68 2 = true :=
  case5Coordinates_of_block 104 68 2 case5Block104FastCheck (by decide)

theorem case5Block104CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 4 4 case5Block104CoordChunk0 case5Block104CoordChunk1

theorem case5Block104CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 8 4 case5Block104CoordinatesPrefix8 case5Block104CoordChunk2

theorem case5Block104CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 12 4 case5Block104CoordinatesPrefix12 case5Block104CoordChunk3

theorem case5Block104CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 16 4 case5Block104CoordinatesPrefix16 case5Block104CoordChunk4

theorem case5Block104CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 20 4 case5Block104CoordinatesPrefix20 case5Block104CoordChunk5

theorem case5Block104CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 24 4 case5Block104CoordinatesPrefix24 case5Block104CoordChunk6

theorem case5Block104CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 28 4 case5Block104CoordinatesPrefix28 case5Block104CoordChunk7

theorem case5Block104CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 32 4 case5Block104CoordinatesPrefix32 case5Block104CoordChunk8

theorem case5Block104CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 36 4 case5Block104CoordinatesPrefix36 case5Block104CoordChunk9

theorem case5Block104CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 40 4 case5Block104CoordinatesPrefix40 case5Block104CoordChunk10

theorem case5Block104CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 44 4 case5Block104CoordinatesPrefix44 case5Block104CoordChunk11

theorem case5Block104CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 48 4 case5Block104CoordinatesPrefix48 case5Block104CoordChunk12

theorem case5Block104CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 52 4 case5Block104CoordinatesPrefix52 case5Block104CoordChunk13

theorem case5Block104CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 56 4 case5Block104CoordinatesPrefix56 case5Block104CoordChunk14

theorem case5Block104CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 60 4 case5Block104CoordinatesPrefix60 case5Block104CoordChunk15

theorem case5Block104CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 64 4 case5Block104CoordinatesPrefix64 case5Block104CoordChunk16

theorem case5Block104Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 104) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 104) 0 68 2 case5Block104CoordinatesPrefix68 case5Block104CoordChunk17

theorem case5Block104CacheLength :
    (case5LookupBlock case5BlockCache 104).length = 70 := by decide

theorem case5BlockChunk104 : case5RangeCheck case5BlockOk 104 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 104 case5Block104CacheLength case5Block104Coordinates)

private theorem case5Block105FastCheck : case5BlockOk 105 = true :=
  case5FastBlock_sound 105 (by decide +kernel)

theorem case5Block105CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 4 = true :=
  case5Coordinates_of_block 105 0 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 105) 4 4 = true :=
  case5Coordinates_of_block 105 4 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 105) 8 4 = true :=
  case5Coordinates_of_block 105 8 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 105) 12 4 = true :=
  case5Coordinates_of_block 105 12 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 105) 16 4 = true :=
  case5Coordinates_of_block 105 16 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 105) 20 4 = true :=
  case5Coordinates_of_block 105 20 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 105) 24 4 = true :=
  case5Coordinates_of_block 105 24 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 105) 28 4 = true :=
  case5Coordinates_of_block 105 28 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 105) 32 4 = true :=
  case5Coordinates_of_block 105 32 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 105) 36 4 = true :=
  case5Coordinates_of_block 105 36 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 105) 40 4 = true :=
  case5Coordinates_of_block 105 40 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 105) 44 4 = true :=
  case5Coordinates_of_block 105 44 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 105) 48 4 = true :=
  case5Coordinates_of_block 105 48 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 105) 52 4 = true :=
  case5Coordinates_of_block 105 52 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 105) 56 4 = true :=
  case5Coordinates_of_block 105 56 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 105) 60 4 = true :=
  case5Coordinates_of_block 105 60 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 105) 64 4 = true :=
  case5Coordinates_of_block 105 64 4 case5Block105FastCheck (by decide)

theorem case5Block105CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 105) 68 2 = true :=
  case5Coordinates_of_block 105 68 2 case5Block105FastCheck (by decide)

theorem case5Block105CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 4 4 case5Block105CoordChunk0 case5Block105CoordChunk1

theorem case5Block105CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 8 4 case5Block105CoordinatesPrefix8 case5Block105CoordChunk2

theorem case5Block105CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 12 4 case5Block105CoordinatesPrefix12 case5Block105CoordChunk3

theorem case5Block105CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 16 4 case5Block105CoordinatesPrefix16 case5Block105CoordChunk4

theorem case5Block105CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 20 4 case5Block105CoordinatesPrefix20 case5Block105CoordChunk5

theorem case5Block105CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 24 4 case5Block105CoordinatesPrefix24 case5Block105CoordChunk6

theorem case5Block105CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 28 4 case5Block105CoordinatesPrefix28 case5Block105CoordChunk7

theorem case5Block105CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 32 4 case5Block105CoordinatesPrefix32 case5Block105CoordChunk8

theorem case5Block105CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 36 4 case5Block105CoordinatesPrefix36 case5Block105CoordChunk9

theorem case5Block105CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 40 4 case5Block105CoordinatesPrefix40 case5Block105CoordChunk10

theorem case5Block105CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 44 4 case5Block105CoordinatesPrefix44 case5Block105CoordChunk11

theorem case5Block105CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 48 4 case5Block105CoordinatesPrefix48 case5Block105CoordChunk12

theorem case5Block105CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 52 4 case5Block105CoordinatesPrefix52 case5Block105CoordChunk13

theorem case5Block105CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 56 4 case5Block105CoordinatesPrefix56 case5Block105CoordChunk14

theorem case5Block105CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 60 4 case5Block105CoordinatesPrefix60 case5Block105CoordChunk15

theorem case5Block105CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 64 4 case5Block105CoordinatesPrefix64 case5Block105CoordChunk16

theorem case5Block105Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 105) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 105) 0 68 2 case5Block105CoordinatesPrefix68 case5Block105CoordChunk17

theorem case5Block105CacheLength :
    (case5LookupBlock case5BlockCache 105).length = 70 := by decide

theorem case5BlockChunk105 : case5RangeCheck case5BlockOk 105 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 105 case5Block105CacheLength case5Block105Coordinates)

private theorem case5Block106FastCheck : case5BlockOk 106 = true :=
  case5FastBlock_sound 106 (by decide +kernel)

theorem case5Block106CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 4 = true :=
  case5Coordinates_of_block 106 0 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 106) 4 4 = true :=
  case5Coordinates_of_block 106 4 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 106) 8 4 = true :=
  case5Coordinates_of_block 106 8 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 106) 12 4 = true :=
  case5Coordinates_of_block 106 12 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 106) 16 4 = true :=
  case5Coordinates_of_block 106 16 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 106) 20 4 = true :=
  case5Coordinates_of_block 106 20 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 106) 24 4 = true :=
  case5Coordinates_of_block 106 24 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 106) 28 4 = true :=
  case5Coordinates_of_block 106 28 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 106) 32 4 = true :=
  case5Coordinates_of_block 106 32 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 106) 36 4 = true :=
  case5Coordinates_of_block 106 36 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 106) 40 4 = true :=
  case5Coordinates_of_block 106 40 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 106) 44 4 = true :=
  case5Coordinates_of_block 106 44 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 106) 48 4 = true :=
  case5Coordinates_of_block 106 48 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 106) 52 4 = true :=
  case5Coordinates_of_block 106 52 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 106) 56 4 = true :=
  case5Coordinates_of_block 106 56 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 106) 60 4 = true :=
  case5Coordinates_of_block 106 60 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 106) 64 4 = true :=
  case5Coordinates_of_block 106 64 4 case5Block106FastCheck (by decide)

theorem case5Block106CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 106) 68 2 = true :=
  case5Coordinates_of_block 106 68 2 case5Block106FastCheck (by decide)

theorem case5Block106CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 4 4 case5Block106CoordChunk0 case5Block106CoordChunk1

theorem case5Block106CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 8 4 case5Block106CoordinatesPrefix8 case5Block106CoordChunk2

theorem case5Block106CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 12 4 case5Block106CoordinatesPrefix12 case5Block106CoordChunk3

theorem case5Block106CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 16 4 case5Block106CoordinatesPrefix16 case5Block106CoordChunk4

theorem case5Block106CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 20 4 case5Block106CoordinatesPrefix20 case5Block106CoordChunk5

theorem case5Block106CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 24 4 case5Block106CoordinatesPrefix24 case5Block106CoordChunk6

theorem case5Block106CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 28 4 case5Block106CoordinatesPrefix28 case5Block106CoordChunk7

theorem case5Block106CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 32 4 case5Block106CoordinatesPrefix32 case5Block106CoordChunk8

theorem case5Block106CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 36 4 case5Block106CoordinatesPrefix36 case5Block106CoordChunk9

theorem case5Block106CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 40 4 case5Block106CoordinatesPrefix40 case5Block106CoordChunk10

theorem case5Block106CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 44 4 case5Block106CoordinatesPrefix44 case5Block106CoordChunk11

theorem case5Block106CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 48 4 case5Block106CoordinatesPrefix48 case5Block106CoordChunk12

theorem case5Block106CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 52 4 case5Block106CoordinatesPrefix52 case5Block106CoordChunk13

theorem case5Block106CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 56 4 case5Block106CoordinatesPrefix56 case5Block106CoordChunk14

theorem case5Block106CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 60 4 case5Block106CoordinatesPrefix60 case5Block106CoordChunk15

theorem case5Block106CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 64 4 case5Block106CoordinatesPrefix64 case5Block106CoordChunk16

theorem case5Block106Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 106) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 106) 0 68 2 case5Block106CoordinatesPrefix68 case5Block106CoordChunk17

theorem case5Block106CacheLength :
    (case5LookupBlock case5BlockCache 106).length = 70 := by decide

theorem case5BlockChunk106 : case5RangeCheck case5BlockOk 106 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 106 case5Block106CacheLength case5Block106Coordinates)

private theorem case5Block107FastCheck : case5BlockOk 107 = true :=
  case5FastBlock_sound 107 (by decide +kernel)

theorem case5Block107CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 4 = true :=
  case5Coordinates_of_block 107 0 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 107) 4 4 = true :=
  case5Coordinates_of_block 107 4 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 107) 8 4 = true :=
  case5Coordinates_of_block 107 8 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 107) 12 4 = true :=
  case5Coordinates_of_block 107 12 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 107) 16 4 = true :=
  case5Coordinates_of_block 107 16 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 107) 20 4 = true :=
  case5Coordinates_of_block 107 20 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 107) 24 4 = true :=
  case5Coordinates_of_block 107 24 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 107) 28 4 = true :=
  case5Coordinates_of_block 107 28 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 107) 32 4 = true :=
  case5Coordinates_of_block 107 32 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 107) 36 4 = true :=
  case5Coordinates_of_block 107 36 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 107) 40 4 = true :=
  case5Coordinates_of_block 107 40 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 107) 44 4 = true :=
  case5Coordinates_of_block 107 44 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 107) 48 4 = true :=
  case5Coordinates_of_block 107 48 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 107) 52 4 = true :=
  case5Coordinates_of_block 107 52 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 107) 56 4 = true :=
  case5Coordinates_of_block 107 56 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 107) 60 4 = true :=
  case5Coordinates_of_block 107 60 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 107) 64 4 = true :=
  case5Coordinates_of_block 107 64 4 case5Block107FastCheck (by decide)

theorem case5Block107CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 107) 68 2 = true :=
  case5Coordinates_of_block 107 68 2 case5Block107FastCheck (by decide)

theorem case5Block107CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 4 4 case5Block107CoordChunk0 case5Block107CoordChunk1

theorem case5Block107CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 8 4 case5Block107CoordinatesPrefix8 case5Block107CoordChunk2

theorem case5Block107CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 12 4 case5Block107CoordinatesPrefix12 case5Block107CoordChunk3

theorem case5Block107CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 16 4 case5Block107CoordinatesPrefix16 case5Block107CoordChunk4

theorem case5Block107CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 20 4 case5Block107CoordinatesPrefix20 case5Block107CoordChunk5

theorem case5Block107CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 24 4 case5Block107CoordinatesPrefix24 case5Block107CoordChunk6

theorem case5Block107CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 28 4 case5Block107CoordinatesPrefix28 case5Block107CoordChunk7

theorem case5Block107CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 32 4 case5Block107CoordinatesPrefix32 case5Block107CoordChunk8

theorem case5Block107CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 36 4 case5Block107CoordinatesPrefix36 case5Block107CoordChunk9

theorem case5Block107CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 40 4 case5Block107CoordinatesPrefix40 case5Block107CoordChunk10

theorem case5Block107CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 44 4 case5Block107CoordinatesPrefix44 case5Block107CoordChunk11

theorem case5Block107CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 48 4 case5Block107CoordinatesPrefix48 case5Block107CoordChunk12

theorem case5Block107CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 52 4 case5Block107CoordinatesPrefix52 case5Block107CoordChunk13

theorem case5Block107CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 56 4 case5Block107CoordinatesPrefix56 case5Block107CoordChunk14

theorem case5Block107CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 60 4 case5Block107CoordinatesPrefix60 case5Block107CoordChunk15

theorem case5Block107CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 64 4 case5Block107CoordinatesPrefix64 case5Block107CoordChunk16

theorem case5Block107Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 107) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 107) 0 68 2 case5Block107CoordinatesPrefix68 case5Block107CoordChunk17

theorem case5Block107CacheLength :
    (case5LookupBlock case5BlockCache 107).length = 70 := by decide

theorem case5BlockChunk107 : case5RangeCheck case5BlockOk 107 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 107 case5Block107CacheLength case5Block107Coordinates)

end Conjectures.Erdos.P931.FourThree
