module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block24FastCheck : case5BlockOk 24 = true :=
  case5FastBlock_sound 24 (by decide +kernel)

theorem case5Block24CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 4 = true :=
  case5Coordinates_of_block 24 0 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 24) 4 4 = true :=
  case5Coordinates_of_block 24 4 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 24) 8 4 = true :=
  case5Coordinates_of_block 24 8 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 24) 12 4 = true :=
  case5Coordinates_of_block 24 12 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 24) 16 4 = true :=
  case5Coordinates_of_block 24 16 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 24) 20 4 = true :=
  case5Coordinates_of_block 24 20 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 24) 24 4 = true :=
  case5Coordinates_of_block 24 24 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 24) 28 4 = true :=
  case5Coordinates_of_block 24 28 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 24) 32 4 = true :=
  case5Coordinates_of_block 24 32 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 24) 36 4 = true :=
  case5Coordinates_of_block 24 36 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 24) 40 4 = true :=
  case5Coordinates_of_block 24 40 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 24) 44 4 = true :=
  case5Coordinates_of_block 24 44 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 24) 48 4 = true :=
  case5Coordinates_of_block 24 48 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 24) 52 4 = true :=
  case5Coordinates_of_block 24 52 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 24) 56 4 = true :=
  case5Coordinates_of_block 24 56 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 24) 60 4 = true :=
  case5Coordinates_of_block 24 60 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 24) 64 4 = true :=
  case5Coordinates_of_block 24 64 4 case5Block24FastCheck (by decide)

theorem case5Block24CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 24) 68 2 = true :=
  case5Coordinates_of_block 24 68 2 case5Block24FastCheck (by decide)

theorem case5Block24CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 4 4 case5Block24CoordChunk0 case5Block24CoordChunk1

theorem case5Block24CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 8 4 case5Block24CoordinatesPrefix8 case5Block24CoordChunk2

theorem case5Block24CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 12 4 case5Block24CoordinatesPrefix12 case5Block24CoordChunk3

theorem case5Block24CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 16 4 case5Block24CoordinatesPrefix16 case5Block24CoordChunk4

theorem case5Block24CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 20 4 case5Block24CoordinatesPrefix20 case5Block24CoordChunk5

theorem case5Block24CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 24 4 case5Block24CoordinatesPrefix24 case5Block24CoordChunk6

theorem case5Block24CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 28 4 case5Block24CoordinatesPrefix28 case5Block24CoordChunk7

theorem case5Block24CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 32 4 case5Block24CoordinatesPrefix32 case5Block24CoordChunk8

theorem case5Block24CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 36 4 case5Block24CoordinatesPrefix36 case5Block24CoordChunk9

theorem case5Block24CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 40 4 case5Block24CoordinatesPrefix40 case5Block24CoordChunk10

theorem case5Block24CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 44 4 case5Block24CoordinatesPrefix44 case5Block24CoordChunk11

theorem case5Block24CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 48 4 case5Block24CoordinatesPrefix48 case5Block24CoordChunk12

theorem case5Block24CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 52 4 case5Block24CoordinatesPrefix52 case5Block24CoordChunk13

theorem case5Block24CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 56 4 case5Block24CoordinatesPrefix56 case5Block24CoordChunk14

theorem case5Block24CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 60 4 case5Block24CoordinatesPrefix60 case5Block24CoordChunk15

theorem case5Block24CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 64 4 case5Block24CoordinatesPrefix64 case5Block24CoordChunk16

theorem case5Block24Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 24) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 24) 0 68 2 case5Block24CoordinatesPrefix68 case5Block24CoordChunk17

theorem case5Block24CacheLength :
    (case5LookupBlock case5BlockCache 24).length = 70 := by decide

theorem case5BlockChunk24 : case5RangeCheck case5BlockOk 24 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 24 case5Block24CacheLength case5Block24Coordinates)

private theorem case5Block25FastCheck : case5BlockOk 25 = true :=
  case5FastBlock_sound 25 (by decide +kernel)

theorem case5Block25CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 4 = true :=
  case5Coordinates_of_block 25 0 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 25) 4 4 = true :=
  case5Coordinates_of_block 25 4 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 25) 8 4 = true :=
  case5Coordinates_of_block 25 8 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 25) 12 4 = true :=
  case5Coordinates_of_block 25 12 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 25) 16 4 = true :=
  case5Coordinates_of_block 25 16 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 25) 20 4 = true :=
  case5Coordinates_of_block 25 20 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 25) 24 4 = true :=
  case5Coordinates_of_block 25 24 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 25) 28 4 = true :=
  case5Coordinates_of_block 25 28 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 25) 32 4 = true :=
  case5Coordinates_of_block 25 32 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 25) 36 4 = true :=
  case5Coordinates_of_block 25 36 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 25) 40 4 = true :=
  case5Coordinates_of_block 25 40 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 25) 44 4 = true :=
  case5Coordinates_of_block 25 44 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 25) 48 4 = true :=
  case5Coordinates_of_block 25 48 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 25) 52 4 = true :=
  case5Coordinates_of_block 25 52 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 25) 56 4 = true :=
  case5Coordinates_of_block 25 56 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 25) 60 4 = true :=
  case5Coordinates_of_block 25 60 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 25) 64 4 = true :=
  case5Coordinates_of_block 25 64 4 case5Block25FastCheck (by decide)

theorem case5Block25CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 25) 68 2 = true :=
  case5Coordinates_of_block 25 68 2 case5Block25FastCheck (by decide)

theorem case5Block25CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 4 4 case5Block25CoordChunk0 case5Block25CoordChunk1

theorem case5Block25CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 8 4 case5Block25CoordinatesPrefix8 case5Block25CoordChunk2

theorem case5Block25CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 12 4 case5Block25CoordinatesPrefix12 case5Block25CoordChunk3

theorem case5Block25CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 16 4 case5Block25CoordinatesPrefix16 case5Block25CoordChunk4

theorem case5Block25CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 20 4 case5Block25CoordinatesPrefix20 case5Block25CoordChunk5

theorem case5Block25CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 24 4 case5Block25CoordinatesPrefix24 case5Block25CoordChunk6

theorem case5Block25CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 28 4 case5Block25CoordinatesPrefix28 case5Block25CoordChunk7

theorem case5Block25CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 32 4 case5Block25CoordinatesPrefix32 case5Block25CoordChunk8

theorem case5Block25CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 36 4 case5Block25CoordinatesPrefix36 case5Block25CoordChunk9

theorem case5Block25CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 40 4 case5Block25CoordinatesPrefix40 case5Block25CoordChunk10

theorem case5Block25CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 44 4 case5Block25CoordinatesPrefix44 case5Block25CoordChunk11

theorem case5Block25CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 48 4 case5Block25CoordinatesPrefix48 case5Block25CoordChunk12

theorem case5Block25CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 52 4 case5Block25CoordinatesPrefix52 case5Block25CoordChunk13

theorem case5Block25CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 56 4 case5Block25CoordinatesPrefix56 case5Block25CoordChunk14

theorem case5Block25CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 60 4 case5Block25CoordinatesPrefix60 case5Block25CoordChunk15

theorem case5Block25CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 64 4 case5Block25CoordinatesPrefix64 case5Block25CoordChunk16

theorem case5Block25Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 25) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 25) 0 68 2 case5Block25CoordinatesPrefix68 case5Block25CoordChunk17

theorem case5Block25CacheLength :
    (case5LookupBlock case5BlockCache 25).length = 70 := by decide

theorem case5BlockChunk25 : case5RangeCheck case5BlockOk 25 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 25 case5Block25CacheLength case5Block25Coordinates)

private theorem case5Block26FastCheck : case5BlockOk 26 = true :=
  case5FastBlock_sound 26 (by decide +kernel)

theorem case5Block26CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 4 = true :=
  case5Coordinates_of_block 26 0 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 26) 4 4 = true :=
  case5Coordinates_of_block 26 4 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 26) 8 4 = true :=
  case5Coordinates_of_block 26 8 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 26) 12 4 = true :=
  case5Coordinates_of_block 26 12 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 26) 16 4 = true :=
  case5Coordinates_of_block 26 16 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 26) 20 4 = true :=
  case5Coordinates_of_block 26 20 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 26) 24 4 = true :=
  case5Coordinates_of_block 26 24 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 26) 28 4 = true :=
  case5Coordinates_of_block 26 28 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 26) 32 4 = true :=
  case5Coordinates_of_block 26 32 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 26) 36 4 = true :=
  case5Coordinates_of_block 26 36 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 26) 40 4 = true :=
  case5Coordinates_of_block 26 40 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 26) 44 4 = true :=
  case5Coordinates_of_block 26 44 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 26) 48 4 = true :=
  case5Coordinates_of_block 26 48 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 26) 52 4 = true :=
  case5Coordinates_of_block 26 52 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 26) 56 4 = true :=
  case5Coordinates_of_block 26 56 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 26) 60 4 = true :=
  case5Coordinates_of_block 26 60 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 26) 64 4 = true :=
  case5Coordinates_of_block 26 64 4 case5Block26FastCheck (by decide)

theorem case5Block26CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 26) 68 2 = true :=
  case5Coordinates_of_block 26 68 2 case5Block26FastCheck (by decide)

theorem case5Block26CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 4 4 case5Block26CoordChunk0 case5Block26CoordChunk1

theorem case5Block26CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 8 4 case5Block26CoordinatesPrefix8 case5Block26CoordChunk2

theorem case5Block26CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 12 4 case5Block26CoordinatesPrefix12 case5Block26CoordChunk3

theorem case5Block26CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 16 4 case5Block26CoordinatesPrefix16 case5Block26CoordChunk4

theorem case5Block26CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 20 4 case5Block26CoordinatesPrefix20 case5Block26CoordChunk5

theorem case5Block26CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 24 4 case5Block26CoordinatesPrefix24 case5Block26CoordChunk6

theorem case5Block26CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 28 4 case5Block26CoordinatesPrefix28 case5Block26CoordChunk7

theorem case5Block26CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 32 4 case5Block26CoordinatesPrefix32 case5Block26CoordChunk8

theorem case5Block26CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 36 4 case5Block26CoordinatesPrefix36 case5Block26CoordChunk9

theorem case5Block26CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 40 4 case5Block26CoordinatesPrefix40 case5Block26CoordChunk10

theorem case5Block26CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 44 4 case5Block26CoordinatesPrefix44 case5Block26CoordChunk11

theorem case5Block26CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 48 4 case5Block26CoordinatesPrefix48 case5Block26CoordChunk12

theorem case5Block26CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 52 4 case5Block26CoordinatesPrefix52 case5Block26CoordChunk13

theorem case5Block26CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 56 4 case5Block26CoordinatesPrefix56 case5Block26CoordChunk14

theorem case5Block26CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 60 4 case5Block26CoordinatesPrefix60 case5Block26CoordChunk15

theorem case5Block26CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 64 4 case5Block26CoordinatesPrefix64 case5Block26CoordChunk16

theorem case5Block26Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 26) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 26) 0 68 2 case5Block26CoordinatesPrefix68 case5Block26CoordChunk17

theorem case5Block26CacheLength :
    (case5LookupBlock case5BlockCache 26).length = 70 := by decide

theorem case5BlockChunk26 : case5RangeCheck case5BlockOk 26 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 26 case5Block26CacheLength case5Block26Coordinates)

private theorem case5Block27FastCheck : case5BlockOk 27 = true :=
  case5FastBlock_sound 27 (by decide +kernel)

theorem case5Block27CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 4 = true :=
  case5Coordinates_of_block 27 0 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 27) 4 4 = true :=
  case5Coordinates_of_block 27 4 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 27) 8 4 = true :=
  case5Coordinates_of_block 27 8 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 27) 12 4 = true :=
  case5Coordinates_of_block 27 12 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 27) 16 4 = true :=
  case5Coordinates_of_block 27 16 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 27) 20 4 = true :=
  case5Coordinates_of_block 27 20 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 27) 24 4 = true :=
  case5Coordinates_of_block 27 24 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 27) 28 4 = true :=
  case5Coordinates_of_block 27 28 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 27) 32 4 = true :=
  case5Coordinates_of_block 27 32 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 27) 36 4 = true :=
  case5Coordinates_of_block 27 36 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 27) 40 4 = true :=
  case5Coordinates_of_block 27 40 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 27) 44 4 = true :=
  case5Coordinates_of_block 27 44 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 27) 48 4 = true :=
  case5Coordinates_of_block 27 48 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 27) 52 4 = true :=
  case5Coordinates_of_block 27 52 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 27) 56 4 = true :=
  case5Coordinates_of_block 27 56 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 27) 60 4 = true :=
  case5Coordinates_of_block 27 60 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 27) 64 4 = true :=
  case5Coordinates_of_block 27 64 4 case5Block27FastCheck (by decide)

theorem case5Block27CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 27) 68 2 = true :=
  case5Coordinates_of_block 27 68 2 case5Block27FastCheck (by decide)

theorem case5Block27CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 4 4 case5Block27CoordChunk0 case5Block27CoordChunk1

theorem case5Block27CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 8 4 case5Block27CoordinatesPrefix8 case5Block27CoordChunk2

theorem case5Block27CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 12 4 case5Block27CoordinatesPrefix12 case5Block27CoordChunk3

theorem case5Block27CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 16 4 case5Block27CoordinatesPrefix16 case5Block27CoordChunk4

theorem case5Block27CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 20 4 case5Block27CoordinatesPrefix20 case5Block27CoordChunk5

theorem case5Block27CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 24 4 case5Block27CoordinatesPrefix24 case5Block27CoordChunk6

theorem case5Block27CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 28 4 case5Block27CoordinatesPrefix28 case5Block27CoordChunk7

theorem case5Block27CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 32 4 case5Block27CoordinatesPrefix32 case5Block27CoordChunk8

theorem case5Block27CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 36 4 case5Block27CoordinatesPrefix36 case5Block27CoordChunk9

theorem case5Block27CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 40 4 case5Block27CoordinatesPrefix40 case5Block27CoordChunk10

theorem case5Block27CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 44 4 case5Block27CoordinatesPrefix44 case5Block27CoordChunk11

theorem case5Block27CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 48 4 case5Block27CoordinatesPrefix48 case5Block27CoordChunk12

theorem case5Block27CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 52 4 case5Block27CoordinatesPrefix52 case5Block27CoordChunk13

theorem case5Block27CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 56 4 case5Block27CoordinatesPrefix56 case5Block27CoordChunk14

theorem case5Block27CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 60 4 case5Block27CoordinatesPrefix60 case5Block27CoordChunk15

theorem case5Block27CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 64 4 case5Block27CoordinatesPrefix64 case5Block27CoordChunk16

theorem case5Block27Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 27) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 27) 0 68 2 case5Block27CoordinatesPrefix68 case5Block27CoordChunk17

theorem case5Block27CacheLength :
    (case5LookupBlock case5BlockCache 27).length = 70 := by decide

theorem case5BlockChunk27 : case5RangeCheck case5BlockOk 27 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 27 case5Block27CacheLength case5Block27Coordinates)

private theorem case5Block28FastCheck : case5BlockOk 28 = true :=
  case5FastBlock_sound 28 (by decide +kernel)

theorem case5Block28CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 4 = true :=
  case5Coordinates_of_block 28 0 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 28) 4 4 = true :=
  case5Coordinates_of_block 28 4 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 28) 8 4 = true :=
  case5Coordinates_of_block 28 8 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 28) 12 4 = true :=
  case5Coordinates_of_block 28 12 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 28) 16 4 = true :=
  case5Coordinates_of_block 28 16 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 28) 20 4 = true :=
  case5Coordinates_of_block 28 20 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 28) 24 4 = true :=
  case5Coordinates_of_block 28 24 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 28) 28 4 = true :=
  case5Coordinates_of_block 28 28 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 28) 32 4 = true :=
  case5Coordinates_of_block 28 32 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 28) 36 4 = true :=
  case5Coordinates_of_block 28 36 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 28) 40 4 = true :=
  case5Coordinates_of_block 28 40 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 28) 44 4 = true :=
  case5Coordinates_of_block 28 44 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 28) 48 4 = true :=
  case5Coordinates_of_block 28 48 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 28) 52 4 = true :=
  case5Coordinates_of_block 28 52 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 28) 56 4 = true :=
  case5Coordinates_of_block 28 56 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 28) 60 4 = true :=
  case5Coordinates_of_block 28 60 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 28) 64 4 = true :=
  case5Coordinates_of_block 28 64 4 case5Block28FastCheck (by decide)

theorem case5Block28CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 28) 68 2 = true :=
  case5Coordinates_of_block 28 68 2 case5Block28FastCheck (by decide)

theorem case5Block28CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 4 4 case5Block28CoordChunk0 case5Block28CoordChunk1

theorem case5Block28CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 8 4 case5Block28CoordinatesPrefix8 case5Block28CoordChunk2

theorem case5Block28CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 12 4 case5Block28CoordinatesPrefix12 case5Block28CoordChunk3

theorem case5Block28CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 16 4 case5Block28CoordinatesPrefix16 case5Block28CoordChunk4

theorem case5Block28CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 20 4 case5Block28CoordinatesPrefix20 case5Block28CoordChunk5

theorem case5Block28CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 24 4 case5Block28CoordinatesPrefix24 case5Block28CoordChunk6

theorem case5Block28CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 28 4 case5Block28CoordinatesPrefix28 case5Block28CoordChunk7

theorem case5Block28CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 32 4 case5Block28CoordinatesPrefix32 case5Block28CoordChunk8

theorem case5Block28CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 36 4 case5Block28CoordinatesPrefix36 case5Block28CoordChunk9

theorem case5Block28CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 40 4 case5Block28CoordinatesPrefix40 case5Block28CoordChunk10

theorem case5Block28CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 44 4 case5Block28CoordinatesPrefix44 case5Block28CoordChunk11

theorem case5Block28CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 48 4 case5Block28CoordinatesPrefix48 case5Block28CoordChunk12

theorem case5Block28CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 52 4 case5Block28CoordinatesPrefix52 case5Block28CoordChunk13

theorem case5Block28CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 56 4 case5Block28CoordinatesPrefix56 case5Block28CoordChunk14

theorem case5Block28CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 60 4 case5Block28CoordinatesPrefix60 case5Block28CoordChunk15

theorem case5Block28CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 64 4 case5Block28CoordinatesPrefix64 case5Block28CoordChunk16

theorem case5Block28Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 28) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 28) 0 68 2 case5Block28CoordinatesPrefix68 case5Block28CoordChunk17

theorem case5Block28CacheLength :
    (case5LookupBlock case5BlockCache 28).length = 70 := by decide

theorem case5BlockChunk28 : case5RangeCheck case5BlockOk 28 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 28 case5Block28CacheLength case5Block28Coordinates)

private theorem case5Block29FastCheck : case5BlockOk 29 = true :=
  case5FastBlock_sound 29 (by decide +kernel)

theorem case5Block29CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 4 = true :=
  case5Coordinates_of_block 29 0 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 29) 4 4 = true :=
  case5Coordinates_of_block 29 4 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 29) 8 4 = true :=
  case5Coordinates_of_block 29 8 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 29) 12 4 = true :=
  case5Coordinates_of_block 29 12 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 29) 16 4 = true :=
  case5Coordinates_of_block 29 16 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 29) 20 4 = true :=
  case5Coordinates_of_block 29 20 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 29) 24 4 = true :=
  case5Coordinates_of_block 29 24 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 29) 28 4 = true :=
  case5Coordinates_of_block 29 28 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 29) 32 4 = true :=
  case5Coordinates_of_block 29 32 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 29) 36 4 = true :=
  case5Coordinates_of_block 29 36 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 29) 40 4 = true :=
  case5Coordinates_of_block 29 40 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 29) 44 4 = true :=
  case5Coordinates_of_block 29 44 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 29) 48 4 = true :=
  case5Coordinates_of_block 29 48 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 29) 52 4 = true :=
  case5Coordinates_of_block 29 52 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 29) 56 4 = true :=
  case5Coordinates_of_block 29 56 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 29) 60 4 = true :=
  case5Coordinates_of_block 29 60 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 29) 64 4 = true :=
  case5Coordinates_of_block 29 64 4 case5Block29FastCheck (by decide)

theorem case5Block29CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 29) 68 2 = true :=
  case5Coordinates_of_block 29 68 2 case5Block29FastCheck (by decide)

theorem case5Block29CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 4 4 case5Block29CoordChunk0 case5Block29CoordChunk1

theorem case5Block29CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 8 4 case5Block29CoordinatesPrefix8 case5Block29CoordChunk2

theorem case5Block29CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 12 4 case5Block29CoordinatesPrefix12 case5Block29CoordChunk3

theorem case5Block29CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 16 4 case5Block29CoordinatesPrefix16 case5Block29CoordChunk4

theorem case5Block29CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 20 4 case5Block29CoordinatesPrefix20 case5Block29CoordChunk5

theorem case5Block29CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 24 4 case5Block29CoordinatesPrefix24 case5Block29CoordChunk6

theorem case5Block29CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 28 4 case5Block29CoordinatesPrefix28 case5Block29CoordChunk7

theorem case5Block29CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 32 4 case5Block29CoordinatesPrefix32 case5Block29CoordChunk8

theorem case5Block29CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 36 4 case5Block29CoordinatesPrefix36 case5Block29CoordChunk9

theorem case5Block29CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 40 4 case5Block29CoordinatesPrefix40 case5Block29CoordChunk10

theorem case5Block29CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 44 4 case5Block29CoordinatesPrefix44 case5Block29CoordChunk11

theorem case5Block29CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 48 4 case5Block29CoordinatesPrefix48 case5Block29CoordChunk12

theorem case5Block29CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 52 4 case5Block29CoordinatesPrefix52 case5Block29CoordChunk13

theorem case5Block29CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 56 4 case5Block29CoordinatesPrefix56 case5Block29CoordChunk14

theorem case5Block29CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 60 4 case5Block29CoordinatesPrefix60 case5Block29CoordChunk15

theorem case5Block29CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 64 4 case5Block29CoordinatesPrefix64 case5Block29CoordChunk16

theorem case5Block29Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 29) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 29) 0 68 2 case5Block29CoordinatesPrefix68 case5Block29CoordChunk17

theorem case5Block29CacheLength :
    (case5LookupBlock case5BlockCache 29).length = 70 := by decide

theorem case5BlockChunk29 : case5RangeCheck case5BlockOk 29 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 29 case5Block29CacheLength case5Block29Coordinates)

private theorem case5Block30FastCheck : case5BlockOk 30 = true :=
  case5FastBlock_sound 30 (by decide +kernel)

theorem case5Block30CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 4 = true :=
  case5Coordinates_of_block 30 0 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 30) 4 4 = true :=
  case5Coordinates_of_block 30 4 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 30) 8 4 = true :=
  case5Coordinates_of_block 30 8 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 30) 12 4 = true :=
  case5Coordinates_of_block 30 12 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 30) 16 4 = true :=
  case5Coordinates_of_block 30 16 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 30) 20 4 = true :=
  case5Coordinates_of_block 30 20 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 30) 24 4 = true :=
  case5Coordinates_of_block 30 24 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 30) 28 4 = true :=
  case5Coordinates_of_block 30 28 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 30) 32 4 = true :=
  case5Coordinates_of_block 30 32 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 30) 36 4 = true :=
  case5Coordinates_of_block 30 36 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 30) 40 4 = true :=
  case5Coordinates_of_block 30 40 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 30) 44 4 = true :=
  case5Coordinates_of_block 30 44 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 30) 48 4 = true :=
  case5Coordinates_of_block 30 48 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 30) 52 4 = true :=
  case5Coordinates_of_block 30 52 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 30) 56 4 = true :=
  case5Coordinates_of_block 30 56 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 30) 60 4 = true :=
  case5Coordinates_of_block 30 60 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 30) 64 4 = true :=
  case5Coordinates_of_block 30 64 4 case5Block30FastCheck (by decide)

theorem case5Block30CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 30) 68 2 = true :=
  case5Coordinates_of_block 30 68 2 case5Block30FastCheck (by decide)

theorem case5Block30CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 4 4 case5Block30CoordChunk0 case5Block30CoordChunk1

theorem case5Block30CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 8 4 case5Block30CoordinatesPrefix8 case5Block30CoordChunk2

theorem case5Block30CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 12 4 case5Block30CoordinatesPrefix12 case5Block30CoordChunk3

theorem case5Block30CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 16 4 case5Block30CoordinatesPrefix16 case5Block30CoordChunk4

theorem case5Block30CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 20 4 case5Block30CoordinatesPrefix20 case5Block30CoordChunk5

theorem case5Block30CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 24 4 case5Block30CoordinatesPrefix24 case5Block30CoordChunk6

theorem case5Block30CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 28 4 case5Block30CoordinatesPrefix28 case5Block30CoordChunk7

theorem case5Block30CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 32 4 case5Block30CoordinatesPrefix32 case5Block30CoordChunk8

theorem case5Block30CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 36 4 case5Block30CoordinatesPrefix36 case5Block30CoordChunk9

theorem case5Block30CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 40 4 case5Block30CoordinatesPrefix40 case5Block30CoordChunk10

theorem case5Block30CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 44 4 case5Block30CoordinatesPrefix44 case5Block30CoordChunk11

theorem case5Block30CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 48 4 case5Block30CoordinatesPrefix48 case5Block30CoordChunk12

theorem case5Block30CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 52 4 case5Block30CoordinatesPrefix52 case5Block30CoordChunk13

theorem case5Block30CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 56 4 case5Block30CoordinatesPrefix56 case5Block30CoordChunk14

theorem case5Block30CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 60 4 case5Block30CoordinatesPrefix60 case5Block30CoordChunk15

theorem case5Block30CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 64 4 case5Block30CoordinatesPrefix64 case5Block30CoordChunk16

theorem case5Block30Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 30) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 30) 0 68 2 case5Block30CoordinatesPrefix68 case5Block30CoordChunk17

theorem case5Block30CacheLength :
    (case5LookupBlock case5BlockCache 30).length = 70 := by decide

theorem case5BlockChunk30 : case5RangeCheck case5BlockOk 30 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 30 case5Block30CacheLength case5Block30Coordinates)

private theorem case5Block31FastCheck : case5BlockOk 31 = true :=
  case5FastBlock_sound 31 (by decide +kernel)

theorem case5Block31CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 4 = true :=
  case5Coordinates_of_block 31 0 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 31) 4 4 = true :=
  case5Coordinates_of_block 31 4 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 31) 8 4 = true :=
  case5Coordinates_of_block 31 8 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 31) 12 4 = true :=
  case5Coordinates_of_block 31 12 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 31) 16 4 = true :=
  case5Coordinates_of_block 31 16 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 31) 20 4 = true :=
  case5Coordinates_of_block 31 20 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 31) 24 4 = true :=
  case5Coordinates_of_block 31 24 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 31) 28 4 = true :=
  case5Coordinates_of_block 31 28 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 31) 32 4 = true :=
  case5Coordinates_of_block 31 32 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 31) 36 4 = true :=
  case5Coordinates_of_block 31 36 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 31) 40 4 = true :=
  case5Coordinates_of_block 31 40 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 31) 44 4 = true :=
  case5Coordinates_of_block 31 44 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 31) 48 4 = true :=
  case5Coordinates_of_block 31 48 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 31) 52 4 = true :=
  case5Coordinates_of_block 31 52 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 31) 56 4 = true :=
  case5Coordinates_of_block 31 56 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 31) 60 4 = true :=
  case5Coordinates_of_block 31 60 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 31) 64 4 = true :=
  case5Coordinates_of_block 31 64 4 case5Block31FastCheck (by decide)

theorem case5Block31CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 31) 68 2 = true :=
  case5Coordinates_of_block 31 68 2 case5Block31FastCheck (by decide)

theorem case5Block31CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 4 4 case5Block31CoordChunk0 case5Block31CoordChunk1

theorem case5Block31CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 8 4 case5Block31CoordinatesPrefix8 case5Block31CoordChunk2

theorem case5Block31CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 12 4 case5Block31CoordinatesPrefix12 case5Block31CoordChunk3

theorem case5Block31CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 16 4 case5Block31CoordinatesPrefix16 case5Block31CoordChunk4

theorem case5Block31CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 20 4 case5Block31CoordinatesPrefix20 case5Block31CoordChunk5

theorem case5Block31CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 24 4 case5Block31CoordinatesPrefix24 case5Block31CoordChunk6

theorem case5Block31CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 28 4 case5Block31CoordinatesPrefix28 case5Block31CoordChunk7

theorem case5Block31CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 32 4 case5Block31CoordinatesPrefix32 case5Block31CoordChunk8

theorem case5Block31CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 36 4 case5Block31CoordinatesPrefix36 case5Block31CoordChunk9

theorem case5Block31CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 40 4 case5Block31CoordinatesPrefix40 case5Block31CoordChunk10

theorem case5Block31CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 44 4 case5Block31CoordinatesPrefix44 case5Block31CoordChunk11

theorem case5Block31CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 48 4 case5Block31CoordinatesPrefix48 case5Block31CoordChunk12

theorem case5Block31CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 52 4 case5Block31CoordinatesPrefix52 case5Block31CoordChunk13

theorem case5Block31CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 56 4 case5Block31CoordinatesPrefix56 case5Block31CoordChunk14

theorem case5Block31CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 60 4 case5Block31CoordinatesPrefix60 case5Block31CoordChunk15

theorem case5Block31CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 64 4 case5Block31CoordinatesPrefix64 case5Block31CoordChunk16

theorem case5Block31Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 31) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 31) 0 68 2 case5Block31CoordinatesPrefix68 case5Block31CoordChunk17

theorem case5Block31CacheLength :
    (case5LookupBlock case5BlockCache 31).length = 70 := by decide

theorem case5BlockChunk31 : case5RangeCheck case5BlockOk 31 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 31 case5Block31CacheLength case5Block31Coordinates)

private theorem case5Block32FastCheck : case5BlockOk 32 = true :=
  case5FastBlock_sound 32 (by decide +kernel)

theorem case5Block32CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 4 = true :=
  case5Coordinates_of_block 32 0 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 32) 4 4 = true :=
  case5Coordinates_of_block 32 4 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 32) 8 4 = true :=
  case5Coordinates_of_block 32 8 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 32) 12 4 = true :=
  case5Coordinates_of_block 32 12 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 32) 16 4 = true :=
  case5Coordinates_of_block 32 16 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 32) 20 4 = true :=
  case5Coordinates_of_block 32 20 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 32) 24 4 = true :=
  case5Coordinates_of_block 32 24 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 32) 28 4 = true :=
  case5Coordinates_of_block 32 28 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 32) 32 4 = true :=
  case5Coordinates_of_block 32 32 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 32) 36 4 = true :=
  case5Coordinates_of_block 32 36 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 32) 40 4 = true :=
  case5Coordinates_of_block 32 40 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 32) 44 4 = true :=
  case5Coordinates_of_block 32 44 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 32) 48 4 = true :=
  case5Coordinates_of_block 32 48 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 32) 52 4 = true :=
  case5Coordinates_of_block 32 52 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 32) 56 4 = true :=
  case5Coordinates_of_block 32 56 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 32) 60 4 = true :=
  case5Coordinates_of_block 32 60 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 32) 64 4 = true :=
  case5Coordinates_of_block 32 64 4 case5Block32FastCheck (by decide)

theorem case5Block32CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 32) 68 2 = true :=
  case5Coordinates_of_block 32 68 2 case5Block32FastCheck (by decide)

theorem case5Block32CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 4 4 case5Block32CoordChunk0 case5Block32CoordChunk1

theorem case5Block32CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 8 4 case5Block32CoordinatesPrefix8 case5Block32CoordChunk2

theorem case5Block32CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 12 4 case5Block32CoordinatesPrefix12 case5Block32CoordChunk3

theorem case5Block32CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 16 4 case5Block32CoordinatesPrefix16 case5Block32CoordChunk4

theorem case5Block32CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 20 4 case5Block32CoordinatesPrefix20 case5Block32CoordChunk5

theorem case5Block32CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 24 4 case5Block32CoordinatesPrefix24 case5Block32CoordChunk6

theorem case5Block32CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 28 4 case5Block32CoordinatesPrefix28 case5Block32CoordChunk7

theorem case5Block32CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 32 4 case5Block32CoordinatesPrefix32 case5Block32CoordChunk8

theorem case5Block32CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 36 4 case5Block32CoordinatesPrefix36 case5Block32CoordChunk9

theorem case5Block32CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 40 4 case5Block32CoordinatesPrefix40 case5Block32CoordChunk10

theorem case5Block32CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 44 4 case5Block32CoordinatesPrefix44 case5Block32CoordChunk11

theorem case5Block32CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 48 4 case5Block32CoordinatesPrefix48 case5Block32CoordChunk12

theorem case5Block32CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 52 4 case5Block32CoordinatesPrefix52 case5Block32CoordChunk13

theorem case5Block32CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 56 4 case5Block32CoordinatesPrefix56 case5Block32CoordChunk14

theorem case5Block32CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 60 4 case5Block32CoordinatesPrefix60 case5Block32CoordChunk15

theorem case5Block32CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 64 4 case5Block32CoordinatesPrefix64 case5Block32CoordChunk16

theorem case5Block32Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 32) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 32) 0 68 2 case5Block32CoordinatesPrefix68 case5Block32CoordChunk17

theorem case5Block32CacheLength :
    (case5LookupBlock case5BlockCache 32).length = 70 := by decide

theorem case5BlockChunk32 : case5RangeCheck case5BlockOk 32 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 32 case5Block32CacheLength case5Block32Coordinates)

private theorem case5Block33FastCheck : case5BlockOk 33 = true :=
  case5FastBlock_sound 33 (by decide +kernel)

theorem case5Block33CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 4 = true :=
  case5Coordinates_of_block 33 0 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 33) 4 4 = true :=
  case5Coordinates_of_block 33 4 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 33) 8 4 = true :=
  case5Coordinates_of_block 33 8 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 33) 12 4 = true :=
  case5Coordinates_of_block 33 12 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 33) 16 4 = true :=
  case5Coordinates_of_block 33 16 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 33) 20 4 = true :=
  case5Coordinates_of_block 33 20 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 33) 24 4 = true :=
  case5Coordinates_of_block 33 24 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 33) 28 4 = true :=
  case5Coordinates_of_block 33 28 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 33) 32 4 = true :=
  case5Coordinates_of_block 33 32 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 33) 36 4 = true :=
  case5Coordinates_of_block 33 36 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 33) 40 4 = true :=
  case5Coordinates_of_block 33 40 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 33) 44 4 = true :=
  case5Coordinates_of_block 33 44 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 33) 48 4 = true :=
  case5Coordinates_of_block 33 48 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 33) 52 4 = true :=
  case5Coordinates_of_block 33 52 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 33) 56 4 = true :=
  case5Coordinates_of_block 33 56 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 33) 60 4 = true :=
  case5Coordinates_of_block 33 60 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 33) 64 4 = true :=
  case5Coordinates_of_block 33 64 4 case5Block33FastCheck (by decide)

theorem case5Block33CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 33) 68 2 = true :=
  case5Coordinates_of_block 33 68 2 case5Block33FastCheck (by decide)

theorem case5Block33CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 4 4 case5Block33CoordChunk0 case5Block33CoordChunk1

theorem case5Block33CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 8 4 case5Block33CoordinatesPrefix8 case5Block33CoordChunk2

theorem case5Block33CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 12 4 case5Block33CoordinatesPrefix12 case5Block33CoordChunk3

theorem case5Block33CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 16 4 case5Block33CoordinatesPrefix16 case5Block33CoordChunk4

theorem case5Block33CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 20 4 case5Block33CoordinatesPrefix20 case5Block33CoordChunk5

theorem case5Block33CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 24 4 case5Block33CoordinatesPrefix24 case5Block33CoordChunk6

theorem case5Block33CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 28 4 case5Block33CoordinatesPrefix28 case5Block33CoordChunk7

theorem case5Block33CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 32 4 case5Block33CoordinatesPrefix32 case5Block33CoordChunk8

theorem case5Block33CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 36 4 case5Block33CoordinatesPrefix36 case5Block33CoordChunk9

theorem case5Block33CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 40 4 case5Block33CoordinatesPrefix40 case5Block33CoordChunk10

theorem case5Block33CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 44 4 case5Block33CoordinatesPrefix44 case5Block33CoordChunk11

theorem case5Block33CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 48 4 case5Block33CoordinatesPrefix48 case5Block33CoordChunk12

theorem case5Block33CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 52 4 case5Block33CoordinatesPrefix52 case5Block33CoordChunk13

theorem case5Block33CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 56 4 case5Block33CoordinatesPrefix56 case5Block33CoordChunk14

theorem case5Block33CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 60 4 case5Block33CoordinatesPrefix60 case5Block33CoordChunk15

theorem case5Block33CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 64 4 case5Block33CoordinatesPrefix64 case5Block33CoordChunk16

theorem case5Block33Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 33) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 33) 0 68 2 case5Block33CoordinatesPrefix68 case5Block33CoordChunk17

theorem case5Block33CacheLength :
    (case5LookupBlock case5BlockCache 33).length = 70 := by decide

theorem case5BlockChunk33 : case5RangeCheck case5BlockOk 33 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 33 case5Block33CacheLength case5Block33Coordinates)

private theorem case5Block34FastCheck : case5BlockOk 34 = true :=
  case5FastBlock_sound 34 (by decide +kernel)

theorem case5Block34CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 4 = true :=
  case5Coordinates_of_block 34 0 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 34) 4 4 = true :=
  case5Coordinates_of_block 34 4 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 34) 8 4 = true :=
  case5Coordinates_of_block 34 8 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 34) 12 4 = true :=
  case5Coordinates_of_block 34 12 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 34) 16 4 = true :=
  case5Coordinates_of_block 34 16 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 34) 20 4 = true :=
  case5Coordinates_of_block 34 20 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 34) 24 4 = true :=
  case5Coordinates_of_block 34 24 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 34) 28 4 = true :=
  case5Coordinates_of_block 34 28 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 34) 32 4 = true :=
  case5Coordinates_of_block 34 32 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 34) 36 4 = true :=
  case5Coordinates_of_block 34 36 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 34) 40 4 = true :=
  case5Coordinates_of_block 34 40 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 34) 44 4 = true :=
  case5Coordinates_of_block 34 44 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 34) 48 4 = true :=
  case5Coordinates_of_block 34 48 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 34) 52 4 = true :=
  case5Coordinates_of_block 34 52 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 34) 56 4 = true :=
  case5Coordinates_of_block 34 56 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 34) 60 4 = true :=
  case5Coordinates_of_block 34 60 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 34) 64 4 = true :=
  case5Coordinates_of_block 34 64 4 case5Block34FastCheck (by decide)

theorem case5Block34CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 34) 68 2 = true :=
  case5Coordinates_of_block 34 68 2 case5Block34FastCheck (by decide)

theorem case5Block34CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 4 4 case5Block34CoordChunk0 case5Block34CoordChunk1

theorem case5Block34CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 8 4 case5Block34CoordinatesPrefix8 case5Block34CoordChunk2

theorem case5Block34CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 12 4 case5Block34CoordinatesPrefix12 case5Block34CoordChunk3

theorem case5Block34CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 16 4 case5Block34CoordinatesPrefix16 case5Block34CoordChunk4

theorem case5Block34CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 20 4 case5Block34CoordinatesPrefix20 case5Block34CoordChunk5

theorem case5Block34CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 24 4 case5Block34CoordinatesPrefix24 case5Block34CoordChunk6

theorem case5Block34CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 28 4 case5Block34CoordinatesPrefix28 case5Block34CoordChunk7

theorem case5Block34CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 32 4 case5Block34CoordinatesPrefix32 case5Block34CoordChunk8

theorem case5Block34CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 36 4 case5Block34CoordinatesPrefix36 case5Block34CoordChunk9

theorem case5Block34CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 40 4 case5Block34CoordinatesPrefix40 case5Block34CoordChunk10

theorem case5Block34CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 44 4 case5Block34CoordinatesPrefix44 case5Block34CoordChunk11

theorem case5Block34CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 48 4 case5Block34CoordinatesPrefix48 case5Block34CoordChunk12

theorem case5Block34CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 52 4 case5Block34CoordinatesPrefix52 case5Block34CoordChunk13

theorem case5Block34CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 56 4 case5Block34CoordinatesPrefix56 case5Block34CoordChunk14

theorem case5Block34CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 60 4 case5Block34CoordinatesPrefix60 case5Block34CoordChunk15

theorem case5Block34CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 64 4 case5Block34CoordinatesPrefix64 case5Block34CoordChunk16

theorem case5Block34Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 34) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 34) 0 68 2 case5Block34CoordinatesPrefix68 case5Block34CoordChunk17

theorem case5Block34CacheLength :
    (case5LookupBlock case5BlockCache 34).length = 70 := by decide

theorem case5BlockChunk34 : case5RangeCheck case5BlockOk 34 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 34 case5Block34CacheLength case5Block34Coordinates)

private theorem case5Block35FastCheck : case5BlockOk 35 = true :=
  case5FastBlock_sound 35 (by decide +kernel)

theorem case5Block35CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 4 = true :=
  case5Coordinates_of_block 35 0 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 35) 4 4 = true :=
  case5Coordinates_of_block 35 4 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 35) 8 4 = true :=
  case5Coordinates_of_block 35 8 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 35) 12 4 = true :=
  case5Coordinates_of_block 35 12 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 35) 16 4 = true :=
  case5Coordinates_of_block 35 16 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 35) 20 4 = true :=
  case5Coordinates_of_block 35 20 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 35) 24 4 = true :=
  case5Coordinates_of_block 35 24 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 35) 28 4 = true :=
  case5Coordinates_of_block 35 28 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 35) 32 4 = true :=
  case5Coordinates_of_block 35 32 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 35) 36 4 = true :=
  case5Coordinates_of_block 35 36 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 35) 40 4 = true :=
  case5Coordinates_of_block 35 40 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 35) 44 4 = true :=
  case5Coordinates_of_block 35 44 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 35) 48 4 = true :=
  case5Coordinates_of_block 35 48 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 35) 52 4 = true :=
  case5Coordinates_of_block 35 52 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 35) 56 4 = true :=
  case5Coordinates_of_block 35 56 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 35) 60 4 = true :=
  case5Coordinates_of_block 35 60 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 35) 64 4 = true :=
  case5Coordinates_of_block 35 64 4 case5Block35FastCheck (by decide)

theorem case5Block35CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 35) 68 2 = true :=
  case5Coordinates_of_block 35 68 2 case5Block35FastCheck (by decide)

theorem case5Block35CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 4 4 case5Block35CoordChunk0 case5Block35CoordChunk1

theorem case5Block35CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 8 4 case5Block35CoordinatesPrefix8 case5Block35CoordChunk2

theorem case5Block35CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 12 4 case5Block35CoordinatesPrefix12 case5Block35CoordChunk3

theorem case5Block35CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 16 4 case5Block35CoordinatesPrefix16 case5Block35CoordChunk4

theorem case5Block35CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 20 4 case5Block35CoordinatesPrefix20 case5Block35CoordChunk5

theorem case5Block35CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 24 4 case5Block35CoordinatesPrefix24 case5Block35CoordChunk6

theorem case5Block35CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 28 4 case5Block35CoordinatesPrefix28 case5Block35CoordChunk7

theorem case5Block35CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 32 4 case5Block35CoordinatesPrefix32 case5Block35CoordChunk8

theorem case5Block35CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 36 4 case5Block35CoordinatesPrefix36 case5Block35CoordChunk9

theorem case5Block35CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 40 4 case5Block35CoordinatesPrefix40 case5Block35CoordChunk10

theorem case5Block35CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 44 4 case5Block35CoordinatesPrefix44 case5Block35CoordChunk11

theorem case5Block35CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 48 4 case5Block35CoordinatesPrefix48 case5Block35CoordChunk12

theorem case5Block35CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 52 4 case5Block35CoordinatesPrefix52 case5Block35CoordChunk13

theorem case5Block35CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 56 4 case5Block35CoordinatesPrefix56 case5Block35CoordChunk14

theorem case5Block35CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 60 4 case5Block35CoordinatesPrefix60 case5Block35CoordChunk15

theorem case5Block35CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 64 4 case5Block35CoordinatesPrefix64 case5Block35CoordChunk16

theorem case5Block35Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 35) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 35) 0 68 2 case5Block35CoordinatesPrefix68 case5Block35CoordChunk17

theorem case5Block35CacheLength :
    (case5LookupBlock case5BlockCache 35).length = 70 := by decide

theorem case5BlockChunk35 : case5RangeCheck case5BlockOk 35 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 35 case5Block35CacheLength case5Block35Coordinates)

end Conjectures.Erdos.P931.FourThree
