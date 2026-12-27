module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block108FastCheck : case5BlockOk 108 = true :=
  case5FastBlock_sound 108 (by decide +kernel)

theorem case5Block108CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 4 = true :=
  case5Coordinates_of_block 108 0 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 108) 4 4 = true :=
  case5Coordinates_of_block 108 4 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 108) 8 4 = true :=
  case5Coordinates_of_block 108 8 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 108) 12 4 = true :=
  case5Coordinates_of_block 108 12 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 108) 16 4 = true :=
  case5Coordinates_of_block 108 16 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 108) 20 4 = true :=
  case5Coordinates_of_block 108 20 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 108) 24 4 = true :=
  case5Coordinates_of_block 108 24 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 108) 28 4 = true :=
  case5Coordinates_of_block 108 28 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 108) 32 4 = true :=
  case5Coordinates_of_block 108 32 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 108) 36 4 = true :=
  case5Coordinates_of_block 108 36 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 108) 40 4 = true :=
  case5Coordinates_of_block 108 40 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 108) 44 4 = true :=
  case5Coordinates_of_block 108 44 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 108) 48 4 = true :=
  case5Coordinates_of_block 108 48 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 108) 52 4 = true :=
  case5Coordinates_of_block 108 52 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 108) 56 4 = true :=
  case5Coordinates_of_block 108 56 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 108) 60 4 = true :=
  case5Coordinates_of_block 108 60 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 108) 64 4 = true :=
  case5Coordinates_of_block 108 64 4 case5Block108FastCheck (by decide)

theorem case5Block108CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 108) 68 2 = true :=
  case5Coordinates_of_block 108 68 2 case5Block108FastCheck (by decide)

theorem case5Block108CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 4 4 case5Block108CoordChunk0 case5Block108CoordChunk1

theorem case5Block108CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 8 4 case5Block108CoordinatesPrefix8 case5Block108CoordChunk2

theorem case5Block108CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 12 4 case5Block108CoordinatesPrefix12 case5Block108CoordChunk3

theorem case5Block108CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 16 4 case5Block108CoordinatesPrefix16 case5Block108CoordChunk4

theorem case5Block108CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 20 4 case5Block108CoordinatesPrefix20 case5Block108CoordChunk5

theorem case5Block108CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 24 4 case5Block108CoordinatesPrefix24 case5Block108CoordChunk6

theorem case5Block108CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 28 4 case5Block108CoordinatesPrefix28 case5Block108CoordChunk7

theorem case5Block108CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 32 4 case5Block108CoordinatesPrefix32 case5Block108CoordChunk8

theorem case5Block108CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 36 4 case5Block108CoordinatesPrefix36 case5Block108CoordChunk9

theorem case5Block108CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 40 4 case5Block108CoordinatesPrefix40 case5Block108CoordChunk10

theorem case5Block108CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 44 4 case5Block108CoordinatesPrefix44 case5Block108CoordChunk11

theorem case5Block108CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 48 4 case5Block108CoordinatesPrefix48 case5Block108CoordChunk12

theorem case5Block108CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 52 4 case5Block108CoordinatesPrefix52 case5Block108CoordChunk13

theorem case5Block108CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 56 4 case5Block108CoordinatesPrefix56 case5Block108CoordChunk14

theorem case5Block108CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 60 4 case5Block108CoordinatesPrefix60 case5Block108CoordChunk15

theorem case5Block108CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 64 4 case5Block108CoordinatesPrefix64 case5Block108CoordChunk16

theorem case5Block108Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 108) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 108) 0 68 2 case5Block108CoordinatesPrefix68 case5Block108CoordChunk17

theorem case5Block108CacheLength :
    (case5LookupBlock case5BlockCache 108).length = 70 := by decide

theorem case5BlockChunk108 : case5RangeCheck case5BlockOk 108 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 108 case5Block108CacheLength case5Block108Coordinates)

private theorem case5Block109FastCheck : case5BlockOk 109 = true :=
  case5FastBlock_sound 109 (by decide +kernel)

theorem case5Block109CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 4 = true :=
  case5Coordinates_of_block 109 0 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 109) 4 4 = true :=
  case5Coordinates_of_block 109 4 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 109) 8 4 = true :=
  case5Coordinates_of_block 109 8 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 109) 12 4 = true :=
  case5Coordinates_of_block 109 12 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 109) 16 4 = true :=
  case5Coordinates_of_block 109 16 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 109) 20 4 = true :=
  case5Coordinates_of_block 109 20 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 109) 24 4 = true :=
  case5Coordinates_of_block 109 24 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 109) 28 4 = true :=
  case5Coordinates_of_block 109 28 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 109) 32 4 = true :=
  case5Coordinates_of_block 109 32 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 109) 36 4 = true :=
  case5Coordinates_of_block 109 36 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 109) 40 4 = true :=
  case5Coordinates_of_block 109 40 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 109) 44 4 = true :=
  case5Coordinates_of_block 109 44 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 109) 48 4 = true :=
  case5Coordinates_of_block 109 48 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 109) 52 4 = true :=
  case5Coordinates_of_block 109 52 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 109) 56 4 = true :=
  case5Coordinates_of_block 109 56 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 109) 60 4 = true :=
  case5Coordinates_of_block 109 60 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 109) 64 4 = true :=
  case5Coordinates_of_block 109 64 4 case5Block109FastCheck (by decide)

theorem case5Block109CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 109) 68 2 = true :=
  case5Coordinates_of_block 109 68 2 case5Block109FastCheck (by decide)

theorem case5Block109CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 4 4 case5Block109CoordChunk0 case5Block109CoordChunk1

theorem case5Block109CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 8 4 case5Block109CoordinatesPrefix8 case5Block109CoordChunk2

theorem case5Block109CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 12 4 case5Block109CoordinatesPrefix12 case5Block109CoordChunk3

theorem case5Block109CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 16 4 case5Block109CoordinatesPrefix16 case5Block109CoordChunk4

theorem case5Block109CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 20 4 case5Block109CoordinatesPrefix20 case5Block109CoordChunk5

theorem case5Block109CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 24 4 case5Block109CoordinatesPrefix24 case5Block109CoordChunk6

theorem case5Block109CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 28 4 case5Block109CoordinatesPrefix28 case5Block109CoordChunk7

theorem case5Block109CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 32 4 case5Block109CoordinatesPrefix32 case5Block109CoordChunk8

theorem case5Block109CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 36 4 case5Block109CoordinatesPrefix36 case5Block109CoordChunk9

theorem case5Block109CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 40 4 case5Block109CoordinatesPrefix40 case5Block109CoordChunk10

theorem case5Block109CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 44 4 case5Block109CoordinatesPrefix44 case5Block109CoordChunk11

theorem case5Block109CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 48 4 case5Block109CoordinatesPrefix48 case5Block109CoordChunk12

theorem case5Block109CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 52 4 case5Block109CoordinatesPrefix52 case5Block109CoordChunk13

theorem case5Block109CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 56 4 case5Block109CoordinatesPrefix56 case5Block109CoordChunk14

theorem case5Block109CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 60 4 case5Block109CoordinatesPrefix60 case5Block109CoordChunk15

theorem case5Block109CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 64 4 case5Block109CoordinatesPrefix64 case5Block109CoordChunk16

theorem case5Block109Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 109) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 109) 0 68 2 case5Block109CoordinatesPrefix68 case5Block109CoordChunk17

theorem case5Block109CacheLength :
    (case5LookupBlock case5BlockCache 109).length = 70 := by decide

theorem case5BlockChunk109 : case5RangeCheck case5BlockOk 109 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 109 case5Block109CacheLength case5Block109Coordinates)

private theorem case5Block110FastCheck : case5BlockOk 110 = true :=
  case5FastBlock_sound 110 (by decide +kernel)

theorem case5Block110CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 4 = true :=
  case5Coordinates_of_block 110 0 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 110) 4 4 = true :=
  case5Coordinates_of_block 110 4 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 110) 8 4 = true :=
  case5Coordinates_of_block 110 8 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 110) 12 4 = true :=
  case5Coordinates_of_block 110 12 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 110) 16 4 = true :=
  case5Coordinates_of_block 110 16 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 110) 20 4 = true :=
  case5Coordinates_of_block 110 20 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 110) 24 4 = true :=
  case5Coordinates_of_block 110 24 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 110) 28 4 = true :=
  case5Coordinates_of_block 110 28 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 110) 32 4 = true :=
  case5Coordinates_of_block 110 32 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 110) 36 4 = true :=
  case5Coordinates_of_block 110 36 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 110) 40 4 = true :=
  case5Coordinates_of_block 110 40 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 110) 44 4 = true :=
  case5Coordinates_of_block 110 44 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 110) 48 4 = true :=
  case5Coordinates_of_block 110 48 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 110) 52 4 = true :=
  case5Coordinates_of_block 110 52 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 110) 56 4 = true :=
  case5Coordinates_of_block 110 56 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 110) 60 4 = true :=
  case5Coordinates_of_block 110 60 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 110) 64 4 = true :=
  case5Coordinates_of_block 110 64 4 case5Block110FastCheck (by decide)

theorem case5Block110CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 110) 68 2 = true :=
  case5Coordinates_of_block 110 68 2 case5Block110FastCheck (by decide)

theorem case5Block110CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 4 4 case5Block110CoordChunk0 case5Block110CoordChunk1

theorem case5Block110CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 8 4 case5Block110CoordinatesPrefix8 case5Block110CoordChunk2

theorem case5Block110CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 12 4 case5Block110CoordinatesPrefix12 case5Block110CoordChunk3

theorem case5Block110CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 16 4 case5Block110CoordinatesPrefix16 case5Block110CoordChunk4

theorem case5Block110CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 20 4 case5Block110CoordinatesPrefix20 case5Block110CoordChunk5

theorem case5Block110CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 24 4 case5Block110CoordinatesPrefix24 case5Block110CoordChunk6

theorem case5Block110CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 28 4 case5Block110CoordinatesPrefix28 case5Block110CoordChunk7

theorem case5Block110CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 32 4 case5Block110CoordinatesPrefix32 case5Block110CoordChunk8

theorem case5Block110CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 36 4 case5Block110CoordinatesPrefix36 case5Block110CoordChunk9

theorem case5Block110CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 40 4 case5Block110CoordinatesPrefix40 case5Block110CoordChunk10

theorem case5Block110CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 44 4 case5Block110CoordinatesPrefix44 case5Block110CoordChunk11

theorem case5Block110CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 48 4 case5Block110CoordinatesPrefix48 case5Block110CoordChunk12

theorem case5Block110CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 52 4 case5Block110CoordinatesPrefix52 case5Block110CoordChunk13

theorem case5Block110CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 56 4 case5Block110CoordinatesPrefix56 case5Block110CoordChunk14

theorem case5Block110CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 60 4 case5Block110CoordinatesPrefix60 case5Block110CoordChunk15

theorem case5Block110CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 64 4 case5Block110CoordinatesPrefix64 case5Block110CoordChunk16

theorem case5Block110Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 110) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 110) 0 68 2 case5Block110CoordinatesPrefix68 case5Block110CoordChunk17

theorem case5Block110CacheLength :
    (case5LookupBlock case5BlockCache 110).length = 70 := by decide

theorem case5BlockChunk110 : case5RangeCheck case5BlockOk 110 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 110 case5Block110CacheLength case5Block110Coordinates)

private theorem case5Block111FastCheck : case5BlockOk 111 = true :=
  case5FastBlock_sound 111 (by decide +kernel)

theorem case5Block111CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 4 = true :=
  case5Coordinates_of_block 111 0 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 111) 4 4 = true :=
  case5Coordinates_of_block 111 4 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 111) 8 4 = true :=
  case5Coordinates_of_block 111 8 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 111) 12 4 = true :=
  case5Coordinates_of_block 111 12 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 111) 16 4 = true :=
  case5Coordinates_of_block 111 16 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 111) 20 4 = true :=
  case5Coordinates_of_block 111 20 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 111) 24 4 = true :=
  case5Coordinates_of_block 111 24 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 111) 28 4 = true :=
  case5Coordinates_of_block 111 28 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 111) 32 4 = true :=
  case5Coordinates_of_block 111 32 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 111) 36 4 = true :=
  case5Coordinates_of_block 111 36 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 111) 40 4 = true :=
  case5Coordinates_of_block 111 40 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 111) 44 4 = true :=
  case5Coordinates_of_block 111 44 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 111) 48 4 = true :=
  case5Coordinates_of_block 111 48 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 111) 52 4 = true :=
  case5Coordinates_of_block 111 52 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 111) 56 4 = true :=
  case5Coordinates_of_block 111 56 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 111) 60 4 = true :=
  case5Coordinates_of_block 111 60 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 111) 64 4 = true :=
  case5Coordinates_of_block 111 64 4 case5Block111FastCheck (by decide)

theorem case5Block111CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 111) 68 2 = true :=
  case5Coordinates_of_block 111 68 2 case5Block111FastCheck (by decide)

theorem case5Block111CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 4 4 case5Block111CoordChunk0 case5Block111CoordChunk1

theorem case5Block111CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 8 4 case5Block111CoordinatesPrefix8 case5Block111CoordChunk2

theorem case5Block111CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 12 4 case5Block111CoordinatesPrefix12 case5Block111CoordChunk3

theorem case5Block111CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 16 4 case5Block111CoordinatesPrefix16 case5Block111CoordChunk4

theorem case5Block111CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 20 4 case5Block111CoordinatesPrefix20 case5Block111CoordChunk5

theorem case5Block111CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 24 4 case5Block111CoordinatesPrefix24 case5Block111CoordChunk6

theorem case5Block111CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 28 4 case5Block111CoordinatesPrefix28 case5Block111CoordChunk7

theorem case5Block111CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 32 4 case5Block111CoordinatesPrefix32 case5Block111CoordChunk8

theorem case5Block111CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 36 4 case5Block111CoordinatesPrefix36 case5Block111CoordChunk9

theorem case5Block111CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 40 4 case5Block111CoordinatesPrefix40 case5Block111CoordChunk10

theorem case5Block111CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 44 4 case5Block111CoordinatesPrefix44 case5Block111CoordChunk11

theorem case5Block111CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 48 4 case5Block111CoordinatesPrefix48 case5Block111CoordChunk12

theorem case5Block111CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 52 4 case5Block111CoordinatesPrefix52 case5Block111CoordChunk13

theorem case5Block111CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 56 4 case5Block111CoordinatesPrefix56 case5Block111CoordChunk14

theorem case5Block111CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 60 4 case5Block111CoordinatesPrefix60 case5Block111CoordChunk15

theorem case5Block111CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 64 4 case5Block111CoordinatesPrefix64 case5Block111CoordChunk16

theorem case5Block111Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 111) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 111) 0 68 2 case5Block111CoordinatesPrefix68 case5Block111CoordChunk17

theorem case5Block111CacheLength :
    (case5LookupBlock case5BlockCache 111).length = 70 := by decide

theorem case5BlockChunk111 : case5RangeCheck case5BlockOk 111 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 111 case5Block111CacheLength case5Block111Coordinates)

private theorem case5Block112FastCheck : case5BlockOk 112 = true :=
  case5FastBlock_sound 112 (by decide +kernel)

theorem case5Block112CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 4 = true :=
  case5Coordinates_of_block 112 0 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 112) 4 4 = true :=
  case5Coordinates_of_block 112 4 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 112) 8 4 = true :=
  case5Coordinates_of_block 112 8 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 112) 12 4 = true :=
  case5Coordinates_of_block 112 12 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 112) 16 4 = true :=
  case5Coordinates_of_block 112 16 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 112) 20 4 = true :=
  case5Coordinates_of_block 112 20 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 112) 24 4 = true :=
  case5Coordinates_of_block 112 24 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 112) 28 4 = true :=
  case5Coordinates_of_block 112 28 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 112) 32 4 = true :=
  case5Coordinates_of_block 112 32 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 112) 36 4 = true :=
  case5Coordinates_of_block 112 36 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 112) 40 4 = true :=
  case5Coordinates_of_block 112 40 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 112) 44 4 = true :=
  case5Coordinates_of_block 112 44 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 112) 48 4 = true :=
  case5Coordinates_of_block 112 48 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 112) 52 4 = true :=
  case5Coordinates_of_block 112 52 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 112) 56 4 = true :=
  case5Coordinates_of_block 112 56 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 112) 60 4 = true :=
  case5Coordinates_of_block 112 60 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 112) 64 4 = true :=
  case5Coordinates_of_block 112 64 4 case5Block112FastCheck (by decide)

theorem case5Block112CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 112) 68 2 = true :=
  case5Coordinates_of_block 112 68 2 case5Block112FastCheck (by decide)

theorem case5Block112CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 4 4 case5Block112CoordChunk0 case5Block112CoordChunk1

theorem case5Block112CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 8 4 case5Block112CoordinatesPrefix8 case5Block112CoordChunk2

theorem case5Block112CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 12 4 case5Block112CoordinatesPrefix12 case5Block112CoordChunk3

theorem case5Block112CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 16 4 case5Block112CoordinatesPrefix16 case5Block112CoordChunk4

theorem case5Block112CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 20 4 case5Block112CoordinatesPrefix20 case5Block112CoordChunk5

theorem case5Block112CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 24 4 case5Block112CoordinatesPrefix24 case5Block112CoordChunk6

theorem case5Block112CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 28 4 case5Block112CoordinatesPrefix28 case5Block112CoordChunk7

theorem case5Block112CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 32 4 case5Block112CoordinatesPrefix32 case5Block112CoordChunk8

theorem case5Block112CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 36 4 case5Block112CoordinatesPrefix36 case5Block112CoordChunk9

theorem case5Block112CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 40 4 case5Block112CoordinatesPrefix40 case5Block112CoordChunk10

theorem case5Block112CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 44 4 case5Block112CoordinatesPrefix44 case5Block112CoordChunk11

theorem case5Block112CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 48 4 case5Block112CoordinatesPrefix48 case5Block112CoordChunk12

theorem case5Block112CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 52 4 case5Block112CoordinatesPrefix52 case5Block112CoordChunk13

theorem case5Block112CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 56 4 case5Block112CoordinatesPrefix56 case5Block112CoordChunk14

theorem case5Block112CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 60 4 case5Block112CoordinatesPrefix60 case5Block112CoordChunk15

theorem case5Block112CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 64 4 case5Block112CoordinatesPrefix64 case5Block112CoordChunk16

theorem case5Block112Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 112) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 112) 0 68 2 case5Block112CoordinatesPrefix68 case5Block112CoordChunk17

theorem case5Block112CacheLength :
    (case5LookupBlock case5BlockCache 112).length = 70 := by decide

theorem case5BlockChunk112 : case5RangeCheck case5BlockOk 112 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 112 case5Block112CacheLength case5Block112Coordinates)

private theorem case5Block113FastCheck : case5BlockOk 113 = true :=
  case5FastBlock_sound 113 (by decide +kernel)

theorem case5Block113CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 4 = true :=
  case5Coordinates_of_block 113 0 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 113) 4 4 = true :=
  case5Coordinates_of_block 113 4 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 113) 8 4 = true :=
  case5Coordinates_of_block 113 8 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 113) 12 4 = true :=
  case5Coordinates_of_block 113 12 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 113) 16 4 = true :=
  case5Coordinates_of_block 113 16 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 113) 20 4 = true :=
  case5Coordinates_of_block 113 20 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 113) 24 4 = true :=
  case5Coordinates_of_block 113 24 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 113) 28 4 = true :=
  case5Coordinates_of_block 113 28 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 113) 32 4 = true :=
  case5Coordinates_of_block 113 32 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 113) 36 4 = true :=
  case5Coordinates_of_block 113 36 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 113) 40 4 = true :=
  case5Coordinates_of_block 113 40 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 113) 44 4 = true :=
  case5Coordinates_of_block 113 44 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 113) 48 4 = true :=
  case5Coordinates_of_block 113 48 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 113) 52 4 = true :=
  case5Coordinates_of_block 113 52 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 113) 56 4 = true :=
  case5Coordinates_of_block 113 56 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 113) 60 4 = true :=
  case5Coordinates_of_block 113 60 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 113) 64 4 = true :=
  case5Coordinates_of_block 113 64 4 case5Block113FastCheck (by decide)

theorem case5Block113CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 113) 68 2 = true :=
  case5Coordinates_of_block 113 68 2 case5Block113FastCheck (by decide)

theorem case5Block113CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 4 4 case5Block113CoordChunk0 case5Block113CoordChunk1

theorem case5Block113CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 8 4 case5Block113CoordinatesPrefix8 case5Block113CoordChunk2

theorem case5Block113CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 12 4 case5Block113CoordinatesPrefix12 case5Block113CoordChunk3

theorem case5Block113CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 16 4 case5Block113CoordinatesPrefix16 case5Block113CoordChunk4

theorem case5Block113CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 20 4 case5Block113CoordinatesPrefix20 case5Block113CoordChunk5

theorem case5Block113CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 24 4 case5Block113CoordinatesPrefix24 case5Block113CoordChunk6

theorem case5Block113CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 28 4 case5Block113CoordinatesPrefix28 case5Block113CoordChunk7

theorem case5Block113CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 32 4 case5Block113CoordinatesPrefix32 case5Block113CoordChunk8

theorem case5Block113CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 36 4 case5Block113CoordinatesPrefix36 case5Block113CoordChunk9

theorem case5Block113CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 40 4 case5Block113CoordinatesPrefix40 case5Block113CoordChunk10

theorem case5Block113CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 44 4 case5Block113CoordinatesPrefix44 case5Block113CoordChunk11

theorem case5Block113CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 48 4 case5Block113CoordinatesPrefix48 case5Block113CoordChunk12

theorem case5Block113CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 52 4 case5Block113CoordinatesPrefix52 case5Block113CoordChunk13

theorem case5Block113CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 56 4 case5Block113CoordinatesPrefix56 case5Block113CoordChunk14

theorem case5Block113CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 60 4 case5Block113CoordinatesPrefix60 case5Block113CoordChunk15

theorem case5Block113CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 64 4 case5Block113CoordinatesPrefix64 case5Block113CoordChunk16

theorem case5Block113Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 113) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 113) 0 68 2 case5Block113CoordinatesPrefix68 case5Block113CoordChunk17

theorem case5Block113CacheLength :
    (case5LookupBlock case5BlockCache 113).length = 70 := by decide

theorem case5BlockChunk113 : case5RangeCheck case5BlockOk 113 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 113 case5Block113CacheLength case5Block113Coordinates)

private theorem case5Block114FastCheck : case5BlockOk 114 = true :=
  case5FastBlock_sound 114 (by decide +kernel)

theorem case5Block114CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 4 = true :=
  case5Coordinates_of_block 114 0 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 114) 4 4 = true :=
  case5Coordinates_of_block 114 4 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 114) 8 4 = true :=
  case5Coordinates_of_block 114 8 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 114) 12 4 = true :=
  case5Coordinates_of_block 114 12 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 114) 16 4 = true :=
  case5Coordinates_of_block 114 16 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 114) 20 4 = true :=
  case5Coordinates_of_block 114 20 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 114) 24 4 = true :=
  case5Coordinates_of_block 114 24 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 114) 28 4 = true :=
  case5Coordinates_of_block 114 28 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 114) 32 4 = true :=
  case5Coordinates_of_block 114 32 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 114) 36 4 = true :=
  case5Coordinates_of_block 114 36 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 114) 40 4 = true :=
  case5Coordinates_of_block 114 40 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 114) 44 4 = true :=
  case5Coordinates_of_block 114 44 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 114) 48 4 = true :=
  case5Coordinates_of_block 114 48 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 114) 52 4 = true :=
  case5Coordinates_of_block 114 52 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 114) 56 4 = true :=
  case5Coordinates_of_block 114 56 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 114) 60 4 = true :=
  case5Coordinates_of_block 114 60 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 114) 64 4 = true :=
  case5Coordinates_of_block 114 64 4 case5Block114FastCheck (by decide)

theorem case5Block114CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 114) 68 2 = true :=
  case5Coordinates_of_block 114 68 2 case5Block114FastCheck (by decide)

theorem case5Block114CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 4 4 case5Block114CoordChunk0 case5Block114CoordChunk1

theorem case5Block114CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 8 4 case5Block114CoordinatesPrefix8 case5Block114CoordChunk2

theorem case5Block114CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 12 4 case5Block114CoordinatesPrefix12 case5Block114CoordChunk3

theorem case5Block114CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 16 4 case5Block114CoordinatesPrefix16 case5Block114CoordChunk4

theorem case5Block114CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 20 4 case5Block114CoordinatesPrefix20 case5Block114CoordChunk5

theorem case5Block114CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 24 4 case5Block114CoordinatesPrefix24 case5Block114CoordChunk6

theorem case5Block114CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 28 4 case5Block114CoordinatesPrefix28 case5Block114CoordChunk7

theorem case5Block114CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 32 4 case5Block114CoordinatesPrefix32 case5Block114CoordChunk8

theorem case5Block114CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 36 4 case5Block114CoordinatesPrefix36 case5Block114CoordChunk9

theorem case5Block114CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 40 4 case5Block114CoordinatesPrefix40 case5Block114CoordChunk10

theorem case5Block114CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 44 4 case5Block114CoordinatesPrefix44 case5Block114CoordChunk11

theorem case5Block114CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 48 4 case5Block114CoordinatesPrefix48 case5Block114CoordChunk12

theorem case5Block114CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 52 4 case5Block114CoordinatesPrefix52 case5Block114CoordChunk13

theorem case5Block114CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 56 4 case5Block114CoordinatesPrefix56 case5Block114CoordChunk14

theorem case5Block114CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 60 4 case5Block114CoordinatesPrefix60 case5Block114CoordChunk15

theorem case5Block114CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 64 4 case5Block114CoordinatesPrefix64 case5Block114CoordChunk16

theorem case5Block114Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 114) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 114) 0 68 2 case5Block114CoordinatesPrefix68 case5Block114CoordChunk17

theorem case5Block114CacheLength :
    (case5LookupBlock case5BlockCache 114).length = 70 := by decide

theorem case5BlockChunk114 : case5RangeCheck case5BlockOk 114 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 114 case5Block114CacheLength case5Block114Coordinates)

private theorem case5Block115FastCheck : case5BlockOk 115 = true :=
  case5FastBlock_sound 115 (by decide +kernel)

theorem case5Block115CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 4 = true :=
  case5Coordinates_of_block 115 0 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 115) 4 4 = true :=
  case5Coordinates_of_block 115 4 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 115) 8 4 = true :=
  case5Coordinates_of_block 115 8 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 115) 12 4 = true :=
  case5Coordinates_of_block 115 12 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 115) 16 4 = true :=
  case5Coordinates_of_block 115 16 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 115) 20 4 = true :=
  case5Coordinates_of_block 115 20 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 115) 24 4 = true :=
  case5Coordinates_of_block 115 24 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 115) 28 4 = true :=
  case5Coordinates_of_block 115 28 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 115) 32 4 = true :=
  case5Coordinates_of_block 115 32 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 115) 36 4 = true :=
  case5Coordinates_of_block 115 36 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 115) 40 4 = true :=
  case5Coordinates_of_block 115 40 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 115) 44 4 = true :=
  case5Coordinates_of_block 115 44 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 115) 48 4 = true :=
  case5Coordinates_of_block 115 48 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 115) 52 4 = true :=
  case5Coordinates_of_block 115 52 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 115) 56 4 = true :=
  case5Coordinates_of_block 115 56 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 115) 60 4 = true :=
  case5Coordinates_of_block 115 60 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 115) 64 4 = true :=
  case5Coordinates_of_block 115 64 4 case5Block115FastCheck (by decide)

theorem case5Block115CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 115) 68 2 = true :=
  case5Coordinates_of_block 115 68 2 case5Block115FastCheck (by decide)

theorem case5Block115CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 4 4 case5Block115CoordChunk0 case5Block115CoordChunk1

theorem case5Block115CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 8 4 case5Block115CoordinatesPrefix8 case5Block115CoordChunk2

theorem case5Block115CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 12 4 case5Block115CoordinatesPrefix12 case5Block115CoordChunk3

theorem case5Block115CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 16 4 case5Block115CoordinatesPrefix16 case5Block115CoordChunk4

theorem case5Block115CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 20 4 case5Block115CoordinatesPrefix20 case5Block115CoordChunk5

theorem case5Block115CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 24 4 case5Block115CoordinatesPrefix24 case5Block115CoordChunk6

theorem case5Block115CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 28 4 case5Block115CoordinatesPrefix28 case5Block115CoordChunk7

theorem case5Block115CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 32 4 case5Block115CoordinatesPrefix32 case5Block115CoordChunk8

theorem case5Block115CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 36 4 case5Block115CoordinatesPrefix36 case5Block115CoordChunk9

theorem case5Block115CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 40 4 case5Block115CoordinatesPrefix40 case5Block115CoordChunk10

theorem case5Block115CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 44 4 case5Block115CoordinatesPrefix44 case5Block115CoordChunk11

theorem case5Block115CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 48 4 case5Block115CoordinatesPrefix48 case5Block115CoordChunk12

theorem case5Block115CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 52 4 case5Block115CoordinatesPrefix52 case5Block115CoordChunk13

theorem case5Block115CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 56 4 case5Block115CoordinatesPrefix56 case5Block115CoordChunk14

theorem case5Block115CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 60 4 case5Block115CoordinatesPrefix60 case5Block115CoordChunk15

theorem case5Block115CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 64 4 case5Block115CoordinatesPrefix64 case5Block115CoordChunk16

theorem case5Block115Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 115) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 115) 0 68 2 case5Block115CoordinatesPrefix68 case5Block115CoordChunk17

theorem case5Block115CacheLength :
    (case5LookupBlock case5BlockCache 115).length = 70 := by decide

theorem case5BlockChunk115 : case5RangeCheck case5BlockOk 115 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 115 case5Block115CacheLength case5Block115Coordinates)

private theorem case5Block116FastCheck : case5BlockOk 116 = true :=
  case5FastBlock_sound 116 (by decide +kernel)

theorem case5Block116CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 4 = true :=
  case5Coordinates_of_block 116 0 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 116) 4 4 = true :=
  case5Coordinates_of_block 116 4 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 116) 8 4 = true :=
  case5Coordinates_of_block 116 8 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 116) 12 4 = true :=
  case5Coordinates_of_block 116 12 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 116) 16 4 = true :=
  case5Coordinates_of_block 116 16 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 116) 20 4 = true :=
  case5Coordinates_of_block 116 20 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 116) 24 4 = true :=
  case5Coordinates_of_block 116 24 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 116) 28 4 = true :=
  case5Coordinates_of_block 116 28 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 116) 32 4 = true :=
  case5Coordinates_of_block 116 32 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 116) 36 4 = true :=
  case5Coordinates_of_block 116 36 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 116) 40 4 = true :=
  case5Coordinates_of_block 116 40 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 116) 44 4 = true :=
  case5Coordinates_of_block 116 44 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 116) 48 4 = true :=
  case5Coordinates_of_block 116 48 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 116) 52 4 = true :=
  case5Coordinates_of_block 116 52 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 116) 56 4 = true :=
  case5Coordinates_of_block 116 56 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 116) 60 4 = true :=
  case5Coordinates_of_block 116 60 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 116) 64 4 = true :=
  case5Coordinates_of_block 116 64 4 case5Block116FastCheck (by decide)

theorem case5Block116CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 116) 68 2 = true :=
  case5Coordinates_of_block 116 68 2 case5Block116FastCheck (by decide)

theorem case5Block116CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 4 4 case5Block116CoordChunk0 case5Block116CoordChunk1

theorem case5Block116CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 8 4 case5Block116CoordinatesPrefix8 case5Block116CoordChunk2

theorem case5Block116CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 12 4 case5Block116CoordinatesPrefix12 case5Block116CoordChunk3

theorem case5Block116CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 16 4 case5Block116CoordinatesPrefix16 case5Block116CoordChunk4

theorem case5Block116CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 20 4 case5Block116CoordinatesPrefix20 case5Block116CoordChunk5

theorem case5Block116CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 24 4 case5Block116CoordinatesPrefix24 case5Block116CoordChunk6

theorem case5Block116CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 28 4 case5Block116CoordinatesPrefix28 case5Block116CoordChunk7

theorem case5Block116CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 32 4 case5Block116CoordinatesPrefix32 case5Block116CoordChunk8

theorem case5Block116CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 36 4 case5Block116CoordinatesPrefix36 case5Block116CoordChunk9

theorem case5Block116CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 40 4 case5Block116CoordinatesPrefix40 case5Block116CoordChunk10

theorem case5Block116CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 44 4 case5Block116CoordinatesPrefix44 case5Block116CoordChunk11

theorem case5Block116CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 48 4 case5Block116CoordinatesPrefix48 case5Block116CoordChunk12

theorem case5Block116CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 52 4 case5Block116CoordinatesPrefix52 case5Block116CoordChunk13

theorem case5Block116CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 56 4 case5Block116CoordinatesPrefix56 case5Block116CoordChunk14

theorem case5Block116CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 60 4 case5Block116CoordinatesPrefix60 case5Block116CoordChunk15

theorem case5Block116CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 64 4 case5Block116CoordinatesPrefix64 case5Block116CoordChunk16

theorem case5Block116Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 116) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 116) 0 68 2 case5Block116CoordinatesPrefix68 case5Block116CoordChunk17

theorem case5Block116CacheLength :
    (case5LookupBlock case5BlockCache 116).length = 70 := by decide

theorem case5BlockChunk116 : case5RangeCheck case5BlockOk 116 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 116 case5Block116CacheLength case5Block116Coordinates)

private theorem case5Block117FastCheck : case5BlockOk 117 = true :=
  case5FastBlock_sound 117 (by decide +kernel)

theorem case5Block117CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 4 = true :=
  case5Coordinates_of_block 117 0 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 117) 4 4 = true :=
  case5Coordinates_of_block 117 4 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 117) 8 4 = true :=
  case5Coordinates_of_block 117 8 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 117) 12 4 = true :=
  case5Coordinates_of_block 117 12 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 117) 16 4 = true :=
  case5Coordinates_of_block 117 16 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 117) 20 4 = true :=
  case5Coordinates_of_block 117 20 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 117) 24 4 = true :=
  case5Coordinates_of_block 117 24 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 117) 28 4 = true :=
  case5Coordinates_of_block 117 28 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 117) 32 4 = true :=
  case5Coordinates_of_block 117 32 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 117) 36 4 = true :=
  case5Coordinates_of_block 117 36 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 117) 40 4 = true :=
  case5Coordinates_of_block 117 40 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 117) 44 4 = true :=
  case5Coordinates_of_block 117 44 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 117) 48 4 = true :=
  case5Coordinates_of_block 117 48 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 117) 52 4 = true :=
  case5Coordinates_of_block 117 52 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 117) 56 4 = true :=
  case5Coordinates_of_block 117 56 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 117) 60 4 = true :=
  case5Coordinates_of_block 117 60 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 117) 64 4 = true :=
  case5Coordinates_of_block 117 64 4 case5Block117FastCheck (by decide)

theorem case5Block117CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 117) 68 2 = true :=
  case5Coordinates_of_block 117 68 2 case5Block117FastCheck (by decide)

theorem case5Block117CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 4 4 case5Block117CoordChunk0 case5Block117CoordChunk1

theorem case5Block117CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 8 4 case5Block117CoordinatesPrefix8 case5Block117CoordChunk2

theorem case5Block117CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 12 4 case5Block117CoordinatesPrefix12 case5Block117CoordChunk3

theorem case5Block117CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 16 4 case5Block117CoordinatesPrefix16 case5Block117CoordChunk4

theorem case5Block117CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 20 4 case5Block117CoordinatesPrefix20 case5Block117CoordChunk5

theorem case5Block117CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 24 4 case5Block117CoordinatesPrefix24 case5Block117CoordChunk6

theorem case5Block117CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 28 4 case5Block117CoordinatesPrefix28 case5Block117CoordChunk7

theorem case5Block117CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 32 4 case5Block117CoordinatesPrefix32 case5Block117CoordChunk8

theorem case5Block117CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 36 4 case5Block117CoordinatesPrefix36 case5Block117CoordChunk9

theorem case5Block117CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 40 4 case5Block117CoordinatesPrefix40 case5Block117CoordChunk10

theorem case5Block117CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 44 4 case5Block117CoordinatesPrefix44 case5Block117CoordChunk11

theorem case5Block117CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 48 4 case5Block117CoordinatesPrefix48 case5Block117CoordChunk12

theorem case5Block117CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 52 4 case5Block117CoordinatesPrefix52 case5Block117CoordChunk13

theorem case5Block117CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 56 4 case5Block117CoordinatesPrefix56 case5Block117CoordChunk14

theorem case5Block117CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 60 4 case5Block117CoordinatesPrefix60 case5Block117CoordChunk15

theorem case5Block117CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 64 4 case5Block117CoordinatesPrefix64 case5Block117CoordChunk16

theorem case5Block117Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 117) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 117) 0 68 2 case5Block117CoordinatesPrefix68 case5Block117CoordChunk17

theorem case5Block117CacheLength :
    (case5LookupBlock case5BlockCache 117).length = 70 := by decide

theorem case5BlockChunk117 : case5RangeCheck case5BlockOk 117 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 117 case5Block117CacheLength case5Block117Coordinates)

private theorem case5Block118FastCheck : case5BlockOk 118 = true :=
  case5FastBlock_sound 118 (by decide +kernel)

theorem case5Block118CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 4 = true :=
  case5Coordinates_of_block 118 0 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 118) 4 4 = true :=
  case5Coordinates_of_block 118 4 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 118) 8 4 = true :=
  case5Coordinates_of_block 118 8 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 118) 12 4 = true :=
  case5Coordinates_of_block 118 12 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 118) 16 4 = true :=
  case5Coordinates_of_block 118 16 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 118) 20 4 = true :=
  case5Coordinates_of_block 118 20 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 118) 24 4 = true :=
  case5Coordinates_of_block 118 24 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 118) 28 4 = true :=
  case5Coordinates_of_block 118 28 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 118) 32 4 = true :=
  case5Coordinates_of_block 118 32 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 118) 36 4 = true :=
  case5Coordinates_of_block 118 36 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 118) 40 4 = true :=
  case5Coordinates_of_block 118 40 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 118) 44 4 = true :=
  case5Coordinates_of_block 118 44 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 118) 48 4 = true :=
  case5Coordinates_of_block 118 48 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 118) 52 4 = true :=
  case5Coordinates_of_block 118 52 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 118) 56 4 = true :=
  case5Coordinates_of_block 118 56 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 118) 60 4 = true :=
  case5Coordinates_of_block 118 60 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 118) 64 4 = true :=
  case5Coordinates_of_block 118 64 4 case5Block118FastCheck (by decide)

theorem case5Block118CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 118) 68 2 = true :=
  case5Coordinates_of_block 118 68 2 case5Block118FastCheck (by decide)

theorem case5Block118CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 4 4 case5Block118CoordChunk0 case5Block118CoordChunk1

theorem case5Block118CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 8 4 case5Block118CoordinatesPrefix8 case5Block118CoordChunk2

theorem case5Block118CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 12 4 case5Block118CoordinatesPrefix12 case5Block118CoordChunk3

theorem case5Block118CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 16 4 case5Block118CoordinatesPrefix16 case5Block118CoordChunk4

theorem case5Block118CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 20 4 case5Block118CoordinatesPrefix20 case5Block118CoordChunk5

theorem case5Block118CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 24 4 case5Block118CoordinatesPrefix24 case5Block118CoordChunk6

theorem case5Block118CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 28 4 case5Block118CoordinatesPrefix28 case5Block118CoordChunk7

theorem case5Block118CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 32 4 case5Block118CoordinatesPrefix32 case5Block118CoordChunk8

theorem case5Block118CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 36 4 case5Block118CoordinatesPrefix36 case5Block118CoordChunk9

theorem case5Block118CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 40 4 case5Block118CoordinatesPrefix40 case5Block118CoordChunk10

theorem case5Block118CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 44 4 case5Block118CoordinatesPrefix44 case5Block118CoordChunk11

theorem case5Block118CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 48 4 case5Block118CoordinatesPrefix48 case5Block118CoordChunk12

theorem case5Block118CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 52 4 case5Block118CoordinatesPrefix52 case5Block118CoordChunk13

theorem case5Block118CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 56 4 case5Block118CoordinatesPrefix56 case5Block118CoordChunk14

theorem case5Block118CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 60 4 case5Block118CoordinatesPrefix60 case5Block118CoordChunk15

theorem case5Block118CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 64 4 case5Block118CoordinatesPrefix64 case5Block118CoordChunk16

theorem case5Block118Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 118) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 118) 0 68 2 case5Block118CoordinatesPrefix68 case5Block118CoordChunk17

theorem case5Block118CacheLength :
    (case5LookupBlock case5BlockCache 118).length = 70 := by decide

theorem case5BlockChunk118 : case5RangeCheck case5BlockOk 118 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 118 case5Block118CacheLength case5Block118Coordinates)

private theorem case5Block119FastCheck : case5BlockOk 119 = true :=
  case5FastBlock_sound 119 (by decide +kernel)

theorem case5Block119CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 4 = true :=
  case5Coordinates_of_block 119 0 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 119) 4 4 = true :=
  case5Coordinates_of_block 119 4 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 119) 8 4 = true :=
  case5Coordinates_of_block 119 8 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 119) 12 4 = true :=
  case5Coordinates_of_block 119 12 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 119) 16 4 = true :=
  case5Coordinates_of_block 119 16 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 119) 20 4 = true :=
  case5Coordinates_of_block 119 20 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 119) 24 4 = true :=
  case5Coordinates_of_block 119 24 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 119) 28 4 = true :=
  case5Coordinates_of_block 119 28 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 119) 32 4 = true :=
  case5Coordinates_of_block 119 32 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 119) 36 4 = true :=
  case5Coordinates_of_block 119 36 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 119) 40 4 = true :=
  case5Coordinates_of_block 119 40 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 119) 44 4 = true :=
  case5Coordinates_of_block 119 44 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 119) 48 4 = true :=
  case5Coordinates_of_block 119 48 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 119) 52 4 = true :=
  case5Coordinates_of_block 119 52 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 119) 56 4 = true :=
  case5Coordinates_of_block 119 56 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 119) 60 4 = true :=
  case5Coordinates_of_block 119 60 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 119) 64 4 = true :=
  case5Coordinates_of_block 119 64 4 case5Block119FastCheck (by decide)

theorem case5Block119CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 119) 68 2 = true :=
  case5Coordinates_of_block 119 68 2 case5Block119FastCheck (by decide)

theorem case5Block119CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 4 4 case5Block119CoordChunk0 case5Block119CoordChunk1

theorem case5Block119CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 8 4 case5Block119CoordinatesPrefix8 case5Block119CoordChunk2

theorem case5Block119CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 12 4 case5Block119CoordinatesPrefix12 case5Block119CoordChunk3

theorem case5Block119CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 16 4 case5Block119CoordinatesPrefix16 case5Block119CoordChunk4

theorem case5Block119CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 20 4 case5Block119CoordinatesPrefix20 case5Block119CoordChunk5

theorem case5Block119CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 24 4 case5Block119CoordinatesPrefix24 case5Block119CoordChunk6

theorem case5Block119CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 28 4 case5Block119CoordinatesPrefix28 case5Block119CoordChunk7

theorem case5Block119CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 32 4 case5Block119CoordinatesPrefix32 case5Block119CoordChunk8

theorem case5Block119CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 36 4 case5Block119CoordinatesPrefix36 case5Block119CoordChunk9

theorem case5Block119CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 40 4 case5Block119CoordinatesPrefix40 case5Block119CoordChunk10

theorem case5Block119CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 44 4 case5Block119CoordinatesPrefix44 case5Block119CoordChunk11

theorem case5Block119CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 48 4 case5Block119CoordinatesPrefix48 case5Block119CoordChunk12

theorem case5Block119CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 52 4 case5Block119CoordinatesPrefix52 case5Block119CoordChunk13

theorem case5Block119CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 56 4 case5Block119CoordinatesPrefix56 case5Block119CoordChunk14

theorem case5Block119CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 60 4 case5Block119CoordinatesPrefix60 case5Block119CoordChunk15

theorem case5Block119CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 64 4 case5Block119CoordinatesPrefix64 case5Block119CoordChunk16

theorem case5Block119Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 119) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 119) 0 68 2 case5Block119CoordinatesPrefix68 case5Block119CoordChunk17

theorem case5Block119CacheLength :
    (case5LookupBlock case5BlockCache 119).length = 70 := by decide

theorem case5BlockChunk119 : case5RangeCheck case5BlockOk 119 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 119 case5Block119CacheLength case5Block119Coordinates)

end Conjectures.Erdos.P931.FourThree
