module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block36FastCheck : case5BlockOk 36 = true :=
  case5FastBlock_sound 36 (by decide +kernel)

theorem case5Block36CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 4 = true :=
  case5Coordinates_of_block 36 0 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 36) 4 4 = true :=
  case5Coordinates_of_block 36 4 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 36) 8 4 = true :=
  case5Coordinates_of_block 36 8 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 36) 12 4 = true :=
  case5Coordinates_of_block 36 12 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 36) 16 4 = true :=
  case5Coordinates_of_block 36 16 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 36) 20 4 = true :=
  case5Coordinates_of_block 36 20 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 36) 24 4 = true :=
  case5Coordinates_of_block 36 24 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 36) 28 4 = true :=
  case5Coordinates_of_block 36 28 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 36) 32 4 = true :=
  case5Coordinates_of_block 36 32 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 36) 36 4 = true :=
  case5Coordinates_of_block 36 36 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 36) 40 4 = true :=
  case5Coordinates_of_block 36 40 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 36) 44 4 = true :=
  case5Coordinates_of_block 36 44 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 36) 48 4 = true :=
  case5Coordinates_of_block 36 48 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 36) 52 4 = true :=
  case5Coordinates_of_block 36 52 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 36) 56 4 = true :=
  case5Coordinates_of_block 36 56 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 36) 60 4 = true :=
  case5Coordinates_of_block 36 60 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 36) 64 4 = true :=
  case5Coordinates_of_block 36 64 4 case5Block36FastCheck (by decide)

theorem case5Block36CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 36) 68 2 = true :=
  case5Coordinates_of_block 36 68 2 case5Block36FastCheck (by decide)

theorem case5Block36CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 4 4 case5Block36CoordChunk0 case5Block36CoordChunk1

theorem case5Block36CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 8 4 case5Block36CoordinatesPrefix8 case5Block36CoordChunk2

theorem case5Block36CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 12 4 case5Block36CoordinatesPrefix12 case5Block36CoordChunk3

theorem case5Block36CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 16 4 case5Block36CoordinatesPrefix16 case5Block36CoordChunk4

theorem case5Block36CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 20 4 case5Block36CoordinatesPrefix20 case5Block36CoordChunk5

theorem case5Block36CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 24 4 case5Block36CoordinatesPrefix24 case5Block36CoordChunk6

theorem case5Block36CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 28 4 case5Block36CoordinatesPrefix28 case5Block36CoordChunk7

theorem case5Block36CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 32 4 case5Block36CoordinatesPrefix32 case5Block36CoordChunk8

theorem case5Block36CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 36 4 case5Block36CoordinatesPrefix36 case5Block36CoordChunk9

theorem case5Block36CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 40 4 case5Block36CoordinatesPrefix40 case5Block36CoordChunk10

theorem case5Block36CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 44 4 case5Block36CoordinatesPrefix44 case5Block36CoordChunk11

theorem case5Block36CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 48 4 case5Block36CoordinatesPrefix48 case5Block36CoordChunk12

theorem case5Block36CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 52 4 case5Block36CoordinatesPrefix52 case5Block36CoordChunk13

theorem case5Block36CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 56 4 case5Block36CoordinatesPrefix56 case5Block36CoordChunk14

theorem case5Block36CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 60 4 case5Block36CoordinatesPrefix60 case5Block36CoordChunk15

theorem case5Block36CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 64 4 case5Block36CoordinatesPrefix64 case5Block36CoordChunk16

theorem case5Block36Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 36) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 36) 0 68 2 case5Block36CoordinatesPrefix68 case5Block36CoordChunk17

theorem case5Block36CacheLength :
    (case5LookupBlock case5BlockCache 36).length = 70 := by decide

theorem case5BlockChunk36 : case5RangeCheck case5BlockOk 36 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 36 case5Block36CacheLength case5Block36Coordinates)

private theorem case5Block37FastCheck : case5BlockOk 37 = true :=
  case5FastBlock_sound 37 (by decide +kernel)

theorem case5Block37CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 4 = true :=
  case5Coordinates_of_block 37 0 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 37) 4 4 = true :=
  case5Coordinates_of_block 37 4 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 37) 8 4 = true :=
  case5Coordinates_of_block 37 8 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 37) 12 4 = true :=
  case5Coordinates_of_block 37 12 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 37) 16 4 = true :=
  case5Coordinates_of_block 37 16 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 37) 20 4 = true :=
  case5Coordinates_of_block 37 20 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 37) 24 4 = true :=
  case5Coordinates_of_block 37 24 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 37) 28 4 = true :=
  case5Coordinates_of_block 37 28 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 37) 32 4 = true :=
  case5Coordinates_of_block 37 32 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 37) 36 4 = true :=
  case5Coordinates_of_block 37 36 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 37) 40 4 = true :=
  case5Coordinates_of_block 37 40 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 37) 44 4 = true :=
  case5Coordinates_of_block 37 44 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 37) 48 4 = true :=
  case5Coordinates_of_block 37 48 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 37) 52 4 = true :=
  case5Coordinates_of_block 37 52 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 37) 56 4 = true :=
  case5Coordinates_of_block 37 56 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 37) 60 4 = true :=
  case5Coordinates_of_block 37 60 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 37) 64 4 = true :=
  case5Coordinates_of_block 37 64 4 case5Block37FastCheck (by decide)

theorem case5Block37CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 37) 68 2 = true :=
  case5Coordinates_of_block 37 68 2 case5Block37FastCheck (by decide)

theorem case5Block37CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 4 4 case5Block37CoordChunk0 case5Block37CoordChunk1

theorem case5Block37CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 8 4 case5Block37CoordinatesPrefix8 case5Block37CoordChunk2

theorem case5Block37CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 12 4 case5Block37CoordinatesPrefix12 case5Block37CoordChunk3

theorem case5Block37CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 16 4 case5Block37CoordinatesPrefix16 case5Block37CoordChunk4

theorem case5Block37CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 20 4 case5Block37CoordinatesPrefix20 case5Block37CoordChunk5

theorem case5Block37CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 24 4 case5Block37CoordinatesPrefix24 case5Block37CoordChunk6

theorem case5Block37CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 28 4 case5Block37CoordinatesPrefix28 case5Block37CoordChunk7

theorem case5Block37CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 32 4 case5Block37CoordinatesPrefix32 case5Block37CoordChunk8

theorem case5Block37CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 36 4 case5Block37CoordinatesPrefix36 case5Block37CoordChunk9

theorem case5Block37CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 40 4 case5Block37CoordinatesPrefix40 case5Block37CoordChunk10

theorem case5Block37CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 44 4 case5Block37CoordinatesPrefix44 case5Block37CoordChunk11

theorem case5Block37CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 48 4 case5Block37CoordinatesPrefix48 case5Block37CoordChunk12

theorem case5Block37CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 52 4 case5Block37CoordinatesPrefix52 case5Block37CoordChunk13

theorem case5Block37CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 56 4 case5Block37CoordinatesPrefix56 case5Block37CoordChunk14

theorem case5Block37CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 60 4 case5Block37CoordinatesPrefix60 case5Block37CoordChunk15

theorem case5Block37CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 64 4 case5Block37CoordinatesPrefix64 case5Block37CoordChunk16

theorem case5Block37Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 37) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 37) 0 68 2 case5Block37CoordinatesPrefix68 case5Block37CoordChunk17

theorem case5Block37CacheLength :
    (case5LookupBlock case5BlockCache 37).length = 70 := by decide

theorem case5BlockChunk37 : case5RangeCheck case5BlockOk 37 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 37 case5Block37CacheLength case5Block37Coordinates)

private theorem case5Block38FastCheck : case5BlockOk 38 = true :=
  case5FastBlock_sound 38 (by decide +kernel)

theorem case5Block38CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 4 = true :=
  case5Coordinates_of_block 38 0 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 38) 4 4 = true :=
  case5Coordinates_of_block 38 4 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 38) 8 4 = true :=
  case5Coordinates_of_block 38 8 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 38) 12 4 = true :=
  case5Coordinates_of_block 38 12 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 38) 16 4 = true :=
  case5Coordinates_of_block 38 16 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 38) 20 4 = true :=
  case5Coordinates_of_block 38 20 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 38) 24 4 = true :=
  case5Coordinates_of_block 38 24 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 38) 28 4 = true :=
  case5Coordinates_of_block 38 28 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 38) 32 4 = true :=
  case5Coordinates_of_block 38 32 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 38) 36 4 = true :=
  case5Coordinates_of_block 38 36 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 38) 40 4 = true :=
  case5Coordinates_of_block 38 40 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 38) 44 4 = true :=
  case5Coordinates_of_block 38 44 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 38) 48 4 = true :=
  case5Coordinates_of_block 38 48 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 38) 52 4 = true :=
  case5Coordinates_of_block 38 52 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 38) 56 4 = true :=
  case5Coordinates_of_block 38 56 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 38) 60 4 = true :=
  case5Coordinates_of_block 38 60 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 38) 64 4 = true :=
  case5Coordinates_of_block 38 64 4 case5Block38FastCheck (by decide)

theorem case5Block38CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 38) 68 2 = true :=
  case5Coordinates_of_block 38 68 2 case5Block38FastCheck (by decide)

theorem case5Block38CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 4 4 case5Block38CoordChunk0 case5Block38CoordChunk1

theorem case5Block38CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 8 4 case5Block38CoordinatesPrefix8 case5Block38CoordChunk2

theorem case5Block38CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 12 4 case5Block38CoordinatesPrefix12 case5Block38CoordChunk3

theorem case5Block38CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 16 4 case5Block38CoordinatesPrefix16 case5Block38CoordChunk4

theorem case5Block38CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 20 4 case5Block38CoordinatesPrefix20 case5Block38CoordChunk5

theorem case5Block38CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 24 4 case5Block38CoordinatesPrefix24 case5Block38CoordChunk6

theorem case5Block38CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 28 4 case5Block38CoordinatesPrefix28 case5Block38CoordChunk7

theorem case5Block38CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 32 4 case5Block38CoordinatesPrefix32 case5Block38CoordChunk8

theorem case5Block38CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 36 4 case5Block38CoordinatesPrefix36 case5Block38CoordChunk9

theorem case5Block38CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 40 4 case5Block38CoordinatesPrefix40 case5Block38CoordChunk10

theorem case5Block38CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 44 4 case5Block38CoordinatesPrefix44 case5Block38CoordChunk11

theorem case5Block38CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 48 4 case5Block38CoordinatesPrefix48 case5Block38CoordChunk12

theorem case5Block38CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 52 4 case5Block38CoordinatesPrefix52 case5Block38CoordChunk13

theorem case5Block38CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 56 4 case5Block38CoordinatesPrefix56 case5Block38CoordChunk14

theorem case5Block38CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 60 4 case5Block38CoordinatesPrefix60 case5Block38CoordChunk15

theorem case5Block38CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 64 4 case5Block38CoordinatesPrefix64 case5Block38CoordChunk16

theorem case5Block38Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 38) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 38) 0 68 2 case5Block38CoordinatesPrefix68 case5Block38CoordChunk17

theorem case5Block38CacheLength :
    (case5LookupBlock case5BlockCache 38).length = 70 := by decide

theorem case5BlockChunk38 : case5RangeCheck case5BlockOk 38 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 38 case5Block38CacheLength case5Block38Coordinates)

private theorem case5Block39FastCheck : case5BlockOk 39 = true :=
  case5FastBlock_sound 39 (by decide +kernel)

theorem case5Block39CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 4 = true :=
  case5Coordinates_of_block 39 0 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 39) 4 4 = true :=
  case5Coordinates_of_block 39 4 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 39) 8 4 = true :=
  case5Coordinates_of_block 39 8 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 39) 12 4 = true :=
  case5Coordinates_of_block 39 12 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 39) 16 4 = true :=
  case5Coordinates_of_block 39 16 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 39) 20 4 = true :=
  case5Coordinates_of_block 39 20 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 39) 24 4 = true :=
  case5Coordinates_of_block 39 24 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 39) 28 4 = true :=
  case5Coordinates_of_block 39 28 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 39) 32 4 = true :=
  case5Coordinates_of_block 39 32 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 39) 36 4 = true :=
  case5Coordinates_of_block 39 36 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 39) 40 4 = true :=
  case5Coordinates_of_block 39 40 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 39) 44 4 = true :=
  case5Coordinates_of_block 39 44 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 39) 48 4 = true :=
  case5Coordinates_of_block 39 48 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 39) 52 4 = true :=
  case5Coordinates_of_block 39 52 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 39) 56 4 = true :=
  case5Coordinates_of_block 39 56 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 39) 60 4 = true :=
  case5Coordinates_of_block 39 60 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 39) 64 4 = true :=
  case5Coordinates_of_block 39 64 4 case5Block39FastCheck (by decide)

theorem case5Block39CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 39) 68 2 = true :=
  case5Coordinates_of_block 39 68 2 case5Block39FastCheck (by decide)

theorem case5Block39CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 4 4 case5Block39CoordChunk0 case5Block39CoordChunk1

theorem case5Block39CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 8 4 case5Block39CoordinatesPrefix8 case5Block39CoordChunk2

theorem case5Block39CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 12 4 case5Block39CoordinatesPrefix12 case5Block39CoordChunk3

theorem case5Block39CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 16 4 case5Block39CoordinatesPrefix16 case5Block39CoordChunk4

theorem case5Block39CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 20 4 case5Block39CoordinatesPrefix20 case5Block39CoordChunk5

theorem case5Block39CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 24 4 case5Block39CoordinatesPrefix24 case5Block39CoordChunk6

theorem case5Block39CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 28 4 case5Block39CoordinatesPrefix28 case5Block39CoordChunk7

theorem case5Block39CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 32 4 case5Block39CoordinatesPrefix32 case5Block39CoordChunk8

theorem case5Block39CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 36 4 case5Block39CoordinatesPrefix36 case5Block39CoordChunk9

theorem case5Block39CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 40 4 case5Block39CoordinatesPrefix40 case5Block39CoordChunk10

theorem case5Block39CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 44 4 case5Block39CoordinatesPrefix44 case5Block39CoordChunk11

theorem case5Block39CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 48 4 case5Block39CoordinatesPrefix48 case5Block39CoordChunk12

theorem case5Block39CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 52 4 case5Block39CoordinatesPrefix52 case5Block39CoordChunk13

theorem case5Block39CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 56 4 case5Block39CoordinatesPrefix56 case5Block39CoordChunk14

theorem case5Block39CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 60 4 case5Block39CoordinatesPrefix60 case5Block39CoordChunk15

theorem case5Block39CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 64 4 case5Block39CoordinatesPrefix64 case5Block39CoordChunk16

theorem case5Block39Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 39) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 39) 0 68 2 case5Block39CoordinatesPrefix68 case5Block39CoordChunk17

theorem case5Block39CacheLength :
    (case5LookupBlock case5BlockCache 39).length = 70 := by decide

theorem case5BlockChunk39 : case5RangeCheck case5BlockOk 39 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 39 case5Block39CacheLength case5Block39Coordinates)

private theorem case5Block40FastCheck : case5BlockOk 40 = true :=
  case5FastBlock_sound 40 (by decide +kernel)

theorem case5Block40CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 4 = true :=
  case5Coordinates_of_block 40 0 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 40) 4 4 = true :=
  case5Coordinates_of_block 40 4 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 40) 8 4 = true :=
  case5Coordinates_of_block 40 8 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 40) 12 4 = true :=
  case5Coordinates_of_block 40 12 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 40) 16 4 = true :=
  case5Coordinates_of_block 40 16 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 40) 20 4 = true :=
  case5Coordinates_of_block 40 20 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 40) 24 4 = true :=
  case5Coordinates_of_block 40 24 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 40) 28 4 = true :=
  case5Coordinates_of_block 40 28 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 40) 32 4 = true :=
  case5Coordinates_of_block 40 32 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 40) 36 4 = true :=
  case5Coordinates_of_block 40 36 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 40) 40 4 = true :=
  case5Coordinates_of_block 40 40 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 40) 44 4 = true :=
  case5Coordinates_of_block 40 44 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 40) 48 4 = true :=
  case5Coordinates_of_block 40 48 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 40) 52 4 = true :=
  case5Coordinates_of_block 40 52 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 40) 56 4 = true :=
  case5Coordinates_of_block 40 56 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 40) 60 4 = true :=
  case5Coordinates_of_block 40 60 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 40) 64 4 = true :=
  case5Coordinates_of_block 40 64 4 case5Block40FastCheck (by decide)

theorem case5Block40CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 40) 68 2 = true :=
  case5Coordinates_of_block 40 68 2 case5Block40FastCheck (by decide)

theorem case5Block40CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 4 4 case5Block40CoordChunk0 case5Block40CoordChunk1

theorem case5Block40CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 8 4 case5Block40CoordinatesPrefix8 case5Block40CoordChunk2

theorem case5Block40CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 12 4 case5Block40CoordinatesPrefix12 case5Block40CoordChunk3

theorem case5Block40CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 16 4 case5Block40CoordinatesPrefix16 case5Block40CoordChunk4

theorem case5Block40CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 20 4 case5Block40CoordinatesPrefix20 case5Block40CoordChunk5

theorem case5Block40CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 24 4 case5Block40CoordinatesPrefix24 case5Block40CoordChunk6

theorem case5Block40CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 28 4 case5Block40CoordinatesPrefix28 case5Block40CoordChunk7

theorem case5Block40CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 32 4 case5Block40CoordinatesPrefix32 case5Block40CoordChunk8

theorem case5Block40CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 36 4 case5Block40CoordinatesPrefix36 case5Block40CoordChunk9

theorem case5Block40CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 40 4 case5Block40CoordinatesPrefix40 case5Block40CoordChunk10

theorem case5Block40CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 44 4 case5Block40CoordinatesPrefix44 case5Block40CoordChunk11

theorem case5Block40CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 48 4 case5Block40CoordinatesPrefix48 case5Block40CoordChunk12

theorem case5Block40CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 52 4 case5Block40CoordinatesPrefix52 case5Block40CoordChunk13

theorem case5Block40CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 56 4 case5Block40CoordinatesPrefix56 case5Block40CoordChunk14

theorem case5Block40CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 60 4 case5Block40CoordinatesPrefix60 case5Block40CoordChunk15

theorem case5Block40CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 64 4 case5Block40CoordinatesPrefix64 case5Block40CoordChunk16

theorem case5Block40Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 40) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 40) 0 68 2 case5Block40CoordinatesPrefix68 case5Block40CoordChunk17

theorem case5Block40CacheLength :
    (case5LookupBlock case5BlockCache 40).length = 70 := by decide

theorem case5BlockChunk40 : case5RangeCheck case5BlockOk 40 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 40 case5Block40CacheLength case5Block40Coordinates)

private theorem case5Block41FastCheck : case5BlockOk 41 = true :=
  case5FastBlock_sound 41 (by decide +kernel)

theorem case5Block41CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 4 = true :=
  case5Coordinates_of_block 41 0 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 41) 4 4 = true :=
  case5Coordinates_of_block 41 4 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 41) 8 4 = true :=
  case5Coordinates_of_block 41 8 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 41) 12 4 = true :=
  case5Coordinates_of_block 41 12 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 41) 16 4 = true :=
  case5Coordinates_of_block 41 16 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 41) 20 4 = true :=
  case5Coordinates_of_block 41 20 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 41) 24 4 = true :=
  case5Coordinates_of_block 41 24 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 41) 28 4 = true :=
  case5Coordinates_of_block 41 28 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 41) 32 4 = true :=
  case5Coordinates_of_block 41 32 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 41) 36 4 = true :=
  case5Coordinates_of_block 41 36 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 41) 40 4 = true :=
  case5Coordinates_of_block 41 40 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 41) 44 4 = true :=
  case5Coordinates_of_block 41 44 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 41) 48 4 = true :=
  case5Coordinates_of_block 41 48 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 41) 52 4 = true :=
  case5Coordinates_of_block 41 52 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 41) 56 4 = true :=
  case5Coordinates_of_block 41 56 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 41) 60 4 = true :=
  case5Coordinates_of_block 41 60 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 41) 64 4 = true :=
  case5Coordinates_of_block 41 64 4 case5Block41FastCheck (by decide)

theorem case5Block41CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 41) 68 2 = true :=
  case5Coordinates_of_block 41 68 2 case5Block41FastCheck (by decide)

theorem case5Block41CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 4 4 case5Block41CoordChunk0 case5Block41CoordChunk1

theorem case5Block41CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 8 4 case5Block41CoordinatesPrefix8 case5Block41CoordChunk2

theorem case5Block41CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 12 4 case5Block41CoordinatesPrefix12 case5Block41CoordChunk3

theorem case5Block41CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 16 4 case5Block41CoordinatesPrefix16 case5Block41CoordChunk4

theorem case5Block41CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 20 4 case5Block41CoordinatesPrefix20 case5Block41CoordChunk5

theorem case5Block41CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 24 4 case5Block41CoordinatesPrefix24 case5Block41CoordChunk6

theorem case5Block41CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 28 4 case5Block41CoordinatesPrefix28 case5Block41CoordChunk7

theorem case5Block41CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 32 4 case5Block41CoordinatesPrefix32 case5Block41CoordChunk8

theorem case5Block41CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 36 4 case5Block41CoordinatesPrefix36 case5Block41CoordChunk9

theorem case5Block41CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 40 4 case5Block41CoordinatesPrefix40 case5Block41CoordChunk10

theorem case5Block41CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 44 4 case5Block41CoordinatesPrefix44 case5Block41CoordChunk11

theorem case5Block41CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 48 4 case5Block41CoordinatesPrefix48 case5Block41CoordChunk12

theorem case5Block41CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 52 4 case5Block41CoordinatesPrefix52 case5Block41CoordChunk13

theorem case5Block41CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 56 4 case5Block41CoordinatesPrefix56 case5Block41CoordChunk14

theorem case5Block41CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 60 4 case5Block41CoordinatesPrefix60 case5Block41CoordChunk15

theorem case5Block41CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 64 4 case5Block41CoordinatesPrefix64 case5Block41CoordChunk16

theorem case5Block41Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 41) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 41) 0 68 2 case5Block41CoordinatesPrefix68 case5Block41CoordChunk17

theorem case5Block41CacheLength :
    (case5LookupBlock case5BlockCache 41).length = 70 := by decide

theorem case5BlockChunk41 : case5RangeCheck case5BlockOk 41 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 41 case5Block41CacheLength case5Block41Coordinates)

private theorem case5Block42FastCheck : case5BlockOk 42 = true :=
  case5FastBlock_sound 42 (by decide +kernel)

theorem case5Block42CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 4 = true :=
  case5Coordinates_of_block 42 0 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 42) 4 4 = true :=
  case5Coordinates_of_block 42 4 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 42) 8 4 = true :=
  case5Coordinates_of_block 42 8 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 42) 12 4 = true :=
  case5Coordinates_of_block 42 12 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 42) 16 4 = true :=
  case5Coordinates_of_block 42 16 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 42) 20 4 = true :=
  case5Coordinates_of_block 42 20 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 42) 24 4 = true :=
  case5Coordinates_of_block 42 24 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 42) 28 4 = true :=
  case5Coordinates_of_block 42 28 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 42) 32 4 = true :=
  case5Coordinates_of_block 42 32 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 42) 36 4 = true :=
  case5Coordinates_of_block 42 36 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 42) 40 4 = true :=
  case5Coordinates_of_block 42 40 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 42) 44 4 = true :=
  case5Coordinates_of_block 42 44 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 42) 48 4 = true :=
  case5Coordinates_of_block 42 48 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 42) 52 4 = true :=
  case5Coordinates_of_block 42 52 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 42) 56 4 = true :=
  case5Coordinates_of_block 42 56 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 42) 60 4 = true :=
  case5Coordinates_of_block 42 60 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 42) 64 4 = true :=
  case5Coordinates_of_block 42 64 4 case5Block42FastCheck (by decide)

theorem case5Block42CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 42) 68 2 = true :=
  case5Coordinates_of_block 42 68 2 case5Block42FastCheck (by decide)

theorem case5Block42CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 4 4 case5Block42CoordChunk0 case5Block42CoordChunk1

theorem case5Block42CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 8 4 case5Block42CoordinatesPrefix8 case5Block42CoordChunk2

theorem case5Block42CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 12 4 case5Block42CoordinatesPrefix12 case5Block42CoordChunk3

theorem case5Block42CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 16 4 case5Block42CoordinatesPrefix16 case5Block42CoordChunk4

theorem case5Block42CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 20 4 case5Block42CoordinatesPrefix20 case5Block42CoordChunk5

theorem case5Block42CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 24 4 case5Block42CoordinatesPrefix24 case5Block42CoordChunk6

theorem case5Block42CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 28 4 case5Block42CoordinatesPrefix28 case5Block42CoordChunk7

theorem case5Block42CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 32 4 case5Block42CoordinatesPrefix32 case5Block42CoordChunk8

theorem case5Block42CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 36 4 case5Block42CoordinatesPrefix36 case5Block42CoordChunk9

theorem case5Block42CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 40 4 case5Block42CoordinatesPrefix40 case5Block42CoordChunk10

theorem case5Block42CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 44 4 case5Block42CoordinatesPrefix44 case5Block42CoordChunk11

theorem case5Block42CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 48 4 case5Block42CoordinatesPrefix48 case5Block42CoordChunk12

theorem case5Block42CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 52 4 case5Block42CoordinatesPrefix52 case5Block42CoordChunk13

theorem case5Block42CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 56 4 case5Block42CoordinatesPrefix56 case5Block42CoordChunk14

theorem case5Block42CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 60 4 case5Block42CoordinatesPrefix60 case5Block42CoordChunk15

theorem case5Block42CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 64 4 case5Block42CoordinatesPrefix64 case5Block42CoordChunk16

theorem case5Block42Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 42) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 42) 0 68 2 case5Block42CoordinatesPrefix68 case5Block42CoordChunk17

theorem case5Block42CacheLength :
    (case5LookupBlock case5BlockCache 42).length = 70 := by decide

theorem case5BlockChunk42 : case5RangeCheck case5BlockOk 42 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 42 case5Block42CacheLength case5Block42Coordinates)

private theorem case5Block43FastCheck : case5BlockOk 43 = true :=
  case5FastBlock_sound 43 (by decide +kernel)

theorem case5Block43CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 4 = true :=
  case5Coordinates_of_block 43 0 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 43) 4 4 = true :=
  case5Coordinates_of_block 43 4 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 43) 8 4 = true :=
  case5Coordinates_of_block 43 8 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 43) 12 4 = true :=
  case5Coordinates_of_block 43 12 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 43) 16 4 = true :=
  case5Coordinates_of_block 43 16 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 43) 20 4 = true :=
  case5Coordinates_of_block 43 20 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 43) 24 4 = true :=
  case5Coordinates_of_block 43 24 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 43) 28 4 = true :=
  case5Coordinates_of_block 43 28 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 43) 32 4 = true :=
  case5Coordinates_of_block 43 32 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 43) 36 4 = true :=
  case5Coordinates_of_block 43 36 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 43) 40 4 = true :=
  case5Coordinates_of_block 43 40 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 43) 44 4 = true :=
  case5Coordinates_of_block 43 44 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 43) 48 4 = true :=
  case5Coordinates_of_block 43 48 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 43) 52 4 = true :=
  case5Coordinates_of_block 43 52 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 43) 56 4 = true :=
  case5Coordinates_of_block 43 56 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 43) 60 4 = true :=
  case5Coordinates_of_block 43 60 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 43) 64 4 = true :=
  case5Coordinates_of_block 43 64 4 case5Block43FastCheck (by decide)

theorem case5Block43CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 43) 68 2 = true :=
  case5Coordinates_of_block 43 68 2 case5Block43FastCheck (by decide)

theorem case5Block43CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 4 4 case5Block43CoordChunk0 case5Block43CoordChunk1

theorem case5Block43CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 8 4 case5Block43CoordinatesPrefix8 case5Block43CoordChunk2

theorem case5Block43CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 12 4 case5Block43CoordinatesPrefix12 case5Block43CoordChunk3

theorem case5Block43CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 16 4 case5Block43CoordinatesPrefix16 case5Block43CoordChunk4

theorem case5Block43CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 20 4 case5Block43CoordinatesPrefix20 case5Block43CoordChunk5

theorem case5Block43CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 24 4 case5Block43CoordinatesPrefix24 case5Block43CoordChunk6

theorem case5Block43CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 28 4 case5Block43CoordinatesPrefix28 case5Block43CoordChunk7

theorem case5Block43CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 32 4 case5Block43CoordinatesPrefix32 case5Block43CoordChunk8

theorem case5Block43CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 36 4 case5Block43CoordinatesPrefix36 case5Block43CoordChunk9

theorem case5Block43CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 40 4 case5Block43CoordinatesPrefix40 case5Block43CoordChunk10

theorem case5Block43CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 44 4 case5Block43CoordinatesPrefix44 case5Block43CoordChunk11

theorem case5Block43CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 48 4 case5Block43CoordinatesPrefix48 case5Block43CoordChunk12

theorem case5Block43CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 52 4 case5Block43CoordinatesPrefix52 case5Block43CoordChunk13

theorem case5Block43CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 56 4 case5Block43CoordinatesPrefix56 case5Block43CoordChunk14

theorem case5Block43CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 60 4 case5Block43CoordinatesPrefix60 case5Block43CoordChunk15

theorem case5Block43CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 64 4 case5Block43CoordinatesPrefix64 case5Block43CoordChunk16

theorem case5Block43Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 43) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 43) 0 68 2 case5Block43CoordinatesPrefix68 case5Block43CoordChunk17

theorem case5Block43CacheLength :
    (case5LookupBlock case5BlockCache 43).length = 70 := by decide

theorem case5BlockChunk43 : case5RangeCheck case5BlockOk 43 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 43 case5Block43CacheLength case5Block43Coordinates)

private theorem case5Block44FastCheck : case5BlockOk 44 = true :=
  case5FastBlock_sound 44 (by decide +kernel)

theorem case5Block44CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 4 = true :=
  case5Coordinates_of_block 44 0 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 44) 4 4 = true :=
  case5Coordinates_of_block 44 4 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 44) 8 4 = true :=
  case5Coordinates_of_block 44 8 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 44) 12 4 = true :=
  case5Coordinates_of_block 44 12 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 44) 16 4 = true :=
  case5Coordinates_of_block 44 16 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 44) 20 4 = true :=
  case5Coordinates_of_block 44 20 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 44) 24 4 = true :=
  case5Coordinates_of_block 44 24 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 44) 28 4 = true :=
  case5Coordinates_of_block 44 28 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 44) 32 4 = true :=
  case5Coordinates_of_block 44 32 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 44) 36 4 = true :=
  case5Coordinates_of_block 44 36 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 44) 40 4 = true :=
  case5Coordinates_of_block 44 40 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 44) 44 4 = true :=
  case5Coordinates_of_block 44 44 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 44) 48 4 = true :=
  case5Coordinates_of_block 44 48 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 44) 52 4 = true :=
  case5Coordinates_of_block 44 52 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 44) 56 4 = true :=
  case5Coordinates_of_block 44 56 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 44) 60 4 = true :=
  case5Coordinates_of_block 44 60 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 44) 64 4 = true :=
  case5Coordinates_of_block 44 64 4 case5Block44FastCheck (by decide)

theorem case5Block44CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 44) 68 2 = true :=
  case5Coordinates_of_block 44 68 2 case5Block44FastCheck (by decide)

theorem case5Block44CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 4 4 case5Block44CoordChunk0 case5Block44CoordChunk1

theorem case5Block44CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 8 4 case5Block44CoordinatesPrefix8 case5Block44CoordChunk2

theorem case5Block44CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 12 4 case5Block44CoordinatesPrefix12 case5Block44CoordChunk3

theorem case5Block44CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 16 4 case5Block44CoordinatesPrefix16 case5Block44CoordChunk4

theorem case5Block44CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 20 4 case5Block44CoordinatesPrefix20 case5Block44CoordChunk5

theorem case5Block44CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 24 4 case5Block44CoordinatesPrefix24 case5Block44CoordChunk6

theorem case5Block44CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 28 4 case5Block44CoordinatesPrefix28 case5Block44CoordChunk7

theorem case5Block44CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 32 4 case5Block44CoordinatesPrefix32 case5Block44CoordChunk8

theorem case5Block44CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 36 4 case5Block44CoordinatesPrefix36 case5Block44CoordChunk9

theorem case5Block44CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 40 4 case5Block44CoordinatesPrefix40 case5Block44CoordChunk10

theorem case5Block44CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 44 4 case5Block44CoordinatesPrefix44 case5Block44CoordChunk11

theorem case5Block44CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 48 4 case5Block44CoordinatesPrefix48 case5Block44CoordChunk12

theorem case5Block44CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 52 4 case5Block44CoordinatesPrefix52 case5Block44CoordChunk13

theorem case5Block44CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 56 4 case5Block44CoordinatesPrefix56 case5Block44CoordChunk14

theorem case5Block44CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 60 4 case5Block44CoordinatesPrefix60 case5Block44CoordChunk15

theorem case5Block44CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 64 4 case5Block44CoordinatesPrefix64 case5Block44CoordChunk16

theorem case5Block44Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 44) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 44) 0 68 2 case5Block44CoordinatesPrefix68 case5Block44CoordChunk17

theorem case5Block44CacheLength :
    (case5LookupBlock case5BlockCache 44).length = 70 := by decide

theorem case5BlockChunk44 : case5RangeCheck case5BlockOk 44 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 44 case5Block44CacheLength case5Block44Coordinates)

private theorem case5Block45FastCheck : case5BlockOk 45 = true :=
  case5FastBlock_sound 45 (by decide +kernel)

theorem case5Block45CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 4 = true :=
  case5Coordinates_of_block 45 0 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 45) 4 4 = true :=
  case5Coordinates_of_block 45 4 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 45) 8 4 = true :=
  case5Coordinates_of_block 45 8 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 45) 12 4 = true :=
  case5Coordinates_of_block 45 12 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 45) 16 4 = true :=
  case5Coordinates_of_block 45 16 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 45) 20 4 = true :=
  case5Coordinates_of_block 45 20 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 45) 24 4 = true :=
  case5Coordinates_of_block 45 24 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 45) 28 4 = true :=
  case5Coordinates_of_block 45 28 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 45) 32 4 = true :=
  case5Coordinates_of_block 45 32 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 45) 36 4 = true :=
  case5Coordinates_of_block 45 36 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 45) 40 4 = true :=
  case5Coordinates_of_block 45 40 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 45) 44 4 = true :=
  case5Coordinates_of_block 45 44 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 45) 48 4 = true :=
  case5Coordinates_of_block 45 48 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 45) 52 4 = true :=
  case5Coordinates_of_block 45 52 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 45) 56 4 = true :=
  case5Coordinates_of_block 45 56 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 45) 60 4 = true :=
  case5Coordinates_of_block 45 60 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 45) 64 4 = true :=
  case5Coordinates_of_block 45 64 4 case5Block45FastCheck (by decide)

theorem case5Block45CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 45) 68 2 = true :=
  case5Coordinates_of_block 45 68 2 case5Block45FastCheck (by decide)

theorem case5Block45CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 4 4 case5Block45CoordChunk0 case5Block45CoordChunk1

theorem case5Block45CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 8 4 case5Block45CoordinatesPrefix8 case5Block45CoordChunk2

theorem case5Block45CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 12 4 case5Block45CoordinatesPrefix12 case5Block45CoordChunk3

theorem case5Block45CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 16 4 case5Block45CoordinatesPrefix16 case5Block45CoordChunk4

theorem case5Block45CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 20 4 case5Block45CoordinatesPrefix20 case5Block45CoordChunk5

theorem case5Block45CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 24 4 case5Block45CoordinatesPrefix24 case5Block45CoordChunk6

theorem case5Block45CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 28 4 case5Block45CoordinatesPrefix28 case5Block45CoordChunk7

theorem case5Block45CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 32 4 case5Block45CoordinatesPrefix32 case5Block45CoordChunk8

theorem case5Block45CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 36 4 case5Block45CoordinatesPrefix36 case5Block45CoordChunk9

theorem case5Block45CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 40 4 case5Block45CoordinatesPrefix40 case5Block45CoordChunk10

theorem case5Block45CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 44 4 case5Block45CoordinatesPrefix44 case5Block45CoordChunk11

theorem case5Block45CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 48 4 case5Block45CoordinatesPrefix48 case5Block45CoordChunk12

theorem case5Block45CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 52 4 case5Block45CoordinatesPrefix52 case5Block45CoordChunk13

theorem case5Block45CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 56 4 case5Block45CoordinatesPrefix56 case5Block45CoordChunk14

theorem case5Block45CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 60 4 case5Block45CoordinatesPrefix60 case5Block45CoordChunk15

theorem case5Block45CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 64 4 case5Block45CoordinatesPrefix64 case5Block45CoordChunk16

theorem case5Block45Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 45) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 45) 0 68 2 case5Block45CoordinatesPrefix68 case5Block45CoordChunk17

theorem case5Block45CacheLength :
    (case5LookupBlock case5BlockCache 45).length = 70 := by decide

theorem case5BlockChunk45 : case5RangeCheck case5BlockOk 45 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 45 case5Block45CacheLength case5Block45Coordinates)

private theorem case5Block46FastCheck : case5BlockOk 46 = true :=
  case5FastBlock_sound 46 (by decide +kernel)

theorem case5Block46CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 4 = true :=
  case5Coordinates_of_block 46 0 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 46) 4 4 = true :=
  case5Coordinates_of_block 46 4 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 46) 8 4 = true :=
  case5Coordinates_of_block 46 8 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 46) 12 4 = true :=
  case5Coordinates_of_block 46 12 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 46) 16 4 = true :=
  case5Coordinates_of_block 46 16 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 46) 20 4 = true :=
  case5Coordinates_of_block 46 20 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 46) 24 4 = true :=
  case5Coordinates_of_block 46 24 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 46) 28 4 = true :=
  case5Coordinates_of_block 46 28 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 46) 32 4 = true :=
  case5Coordinates_of_block 46 32 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 46) 36 4 = true :=
  case5Coordinates_of_block 46 36 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 46) 40 4 = true :=
  case5Coordinates_of_block 46 40 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 46) 44 4 = true :=
  case5Coordinates_of_block 46 44 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 46) 48 4 = true :=
  case5Coordinates_of_block 46 48 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 46) 52 4 = true :=
  case5Coordinates_of_block 46 52 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 46) 56 4 = true :=
  case5Coordinates_of_block 46 56 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 46) 60 4 = true :=
  case5Coordinates_of_block 46 60 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 46) 64 4 = true :=
  case5Coordinates_of_block 46 64 4 case5Block46FastCheck (by decide)

theorem case5Block46CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 46) 68 2 = true :=
  case5Coordinates_of_block 46 68 2 case5Block46FastCheck (by decide)

theorem case5Block46CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 4 4 case5Block46CoordChunk0 case5Block46CoordChunk1

theorem case5Block46CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 8 4 case5Block46CoordinatesPrefix8 case5Block46CoordChunk2

theorem case5Block46CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 12 4 case5Block46CoordinatesPrefix12 case5Block46CoordChunk3

theorem case5Block46CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 16 4 case5Block46CoordinatesPrefix16 case5Block46CoordChunk4

theorem case5Block46CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 20 4 case5Block46CoordinatesPrefix20 case5Block46CoordChunk5

theorem case5Block46CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 24 4 case5Block46CoordinatesPrefix24 case5Block46CoordChunk6

theorem case5Block46CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 28 4 case5Block46CoordinatesPrefix28 case5Block46CoordChunk7

theorem case5Block46CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 32 4 case5Block46CoordinatesPrefix32 case5Block46CoordChunk8

theorem case5Block46CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 36 4 case5Block46CoordinatesPrefix36 case5Block46CoordChunk9

theorem case5Block46CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 40 4 case5Block46CoordinatesPrefix40 case5Block46CoordChunk10

theorem case5Block46CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 44 4 case5Block46CoordinatesPrefix44 case5Block46CoordChunk11

theorem case5Block46CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 48 4 case5Block46CoordinatesPrefix48 case5Block46CoordChunk12

theorem case5Block46CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 52 4 case5Block46CoordinatesPrefix52 case5Block46CoordChunk13

theorem case5Block46CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 56 4 case5Block46CoordinatesPrefix56 case5Block46CoordChunk14

theorem case5Block46CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 60 4 case5Block46CoordinatesPrefix60 case5Block46CoordChunk15

theorem case5Block46CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 64 4 case5Block46CoordinatesPrefix64 case5Block46CoordChunk16

theorem case5Block46Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 46) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 46) 0 68 2 case5Block46CoordinatesPrefix68 case5Block46CoordChunk17

theorem case5Block46CacheLength :
    (case5LookupBlock case5BlockCache 46).length = 70 := by decide

theorem case5BlockChunk46 : case5RangeCheck case5BlockOk 46 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 46 case5Block46CacheLength case5Block46Coordinates)

private theorem case5Block47FastCheck : case5BlockOk 47 = true :=
  case5FastBlock_sound 47 (by decide +kernel)

theorem case5Block47CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 4 = true :=
  case5Coordinates_of_block 47 0 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 47) 4 4 = true :=
  case5Coordinates_of_block 47 4 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 47) 8 4 = true :=
  case5Coordinates_of_block 47 8 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 47) 12 4 = true :=
  case5Coordinates_of_block 47 12 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 47) 16 4 = true :=
  case5Coordinates_of_block 47 16 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 47) 20 4 = true :=
  case5Coordinates_of_block 47 20 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 47) 24 4 = true :=
  case5Coordinates_of_block 47 24 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 47) 28 4 = true :=
  case5Coordinates_of_block 47 28 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 47) 32 4 = true :=
  case5Coordinates_of_block 47 32 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 47) 36 4 = true :=
  case5Coordinates_of_block 47 36 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 47) 40 4 = true :=
  case5Coordinates_of_block 47 40 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 47) 44 4 = true :=
  case5Coordinates_of_block 47 44 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 47) 48 4 = true :=
  case5Coordinates_of_block 47 48 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 47) 52 4 = true :=
  case5Coordinates_of_block 47 52 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 47) 56 4 = true :=
  case5Coordinates_of_block 47 56 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 47) 60 4 = true :=
  case5Coordinates_of_block 47 60 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 47) 64 4 = true :=
  case5Coordinates_of_block 47 64 4 case5Block47FastCheck (by decide)

theorem case5Block47CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 47) 68 2 = true :=
  case5Coordinates_of_block 47 68 2 case5Block47FastCheck (by decide)

theorem case5Block47CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 4 4 case5Block47CoordChunk0 case5Block47CoordChunk1

theorem case5Block47CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 8 4 case5Block47CoordinatesPrefix8 case5Block47CoordChunk2

theorem case5Block47CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 12 4 case5Block47CoordinatesPrefix12 case5Block47CoordChunk3

theorem case5Block47CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 16 4 case5Block47CoordinatesPrefix16 case5Block47CoordChunk4

theorem case5Block47CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 20 4 case5Block47CoordinatesPrefix20 case5Block47CoordChunk5

theorem case5Block47CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 24 4 case5Block47CoordinatesPrefix24 case5Block47CoordChunk6

theorem case5Block47CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 28 4 case5Block47CoordinatesPrefix28 case5Block47CoordChunk7

theorem case5Block47CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 32 4 case5Block47CoordinatesPrefix32 case5Block47CoordChunk8

theorem case5Block47CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 36 4 case5Block47CoordinatesPrefix36 case5Block47CoordChunk9

theorem case5Block47CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 40 4 case5Block47CoordinatesPrefix40 case5Block47CoordChunk10

theorem case5Block47CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 44 4 case5Block47CoordinatesPrefix44 case5Block47CoordChunk11

theorem case5Block47CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 48 4 case5Block47CoordinatesPrefix48 case5Block47CoordChunk12

theorem case5Block47CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 52 4 case5Block47CoordinatesPrefix52 case5Block47CoordChunk13

theorem case5Block47CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 56 4 case5Block47CoordinatesPrefix56 case5Block47CoordChunk14

theorem case5Block47CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 60 4 case5Block47CoordinatesPrefix60 case5Block47CoordChunk15

theorem case5Block47CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 64 4 case5Block47CoordinatesPrefix64 case5Block47CoordChunk16

theorem case5Block47Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 47) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 47) 0 68 2 case5Block47CoordinatesPrefix68 case5Block47CoordChunk17

theorem case5Block47CacheLength :
    (case5LookupBlock case5BlockCache 47).length = 70 := by decide

theorem case5BlockChunk47 : case5RangeCheck case5BlockOk 47 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 47 case5Block47CacheLength case5Block47Coordinates)

end Conjectures.Erdos.P931.FourThree
