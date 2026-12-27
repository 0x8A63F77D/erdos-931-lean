module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block12FastCheck : case5BlockOk 12 = true :=
  case5FastBlock_sound 12 (by decide +kernel)

theorem case5Block12CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 4 = true :=
  case5Coordinates_of_block 12 0 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 12) 4 4 = true :=
  case5Coordinates_of_block 12 4 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 12) 8 4 = true :=
  case5Coordinates_of_block 12 8 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 12) 12 4 = true :=
  case5Coordinates_of_block 12 12 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 12) 16 4 = true :=
  case5Coordinates_of_block 12 16 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 12) 20 4 = true :=
  case5Coordinates_of_block 12 20 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 12) 24 4 = true :=
  case5Coordinates_of_block 12 24 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 12) 28 4 = true :=
  case5Coordinates_of_block 12 28 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 12) 32 4 = true :=
  case5Coordinates_of_block 12 32 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 12) 36 4 = true :=
  case5Coordinates_of_block 12 36 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 12) 40 4 = true :=
  case5Coordinates_of_block 12 40 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 12) 44 4 = true :=
  case5Coordinates_of_block 12 44 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 12) 48 4 = true :=
  case5Coordinates_of_block 12 48 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 12) 52 4 = true :=
  case5Coordinates_of_block 12 52 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 12) 56 4 = true :=
  case5Coordinates_of_block 12 56 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 12) 60 4 = true :=
  case5Coordinates_of_block 12 60 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 12) 64 4 = true :=
  case5Coordinates_of_block 12 64 4 case5Block12FastCheck (by decide)

theorem case5Block12CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 12) 68 2 = true :=
  case5Coordinates_of_block 12 68 2 case5Block12FastCheck (by decide)

theorem case5Block12CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 4 4 case5Block12CoordChunk0 case5Block12CoordChunk1

theorem case5Block12CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 8 4 case5Block12CoordinatesPrefix8 case5Block12CoordChunk2

theorem case5Block12CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 12 4 case5Block12CoordinatesPrefix12 case5Block12CoordChunk3

theorem case5Block12CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 16 4 case5Block12CoordinatesPrefix16 case5Block12CoordChunk4

theorem case5Block12CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 20 4 case5Block12CoordinatesPrefix20 case5Block12CoordChunk5

theorem case5Block12CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 24 4 case5Block12CoordinatesPrefix24 case5Block12CoordChunk6

theorem case5Block12CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 28 4 case5Block12CoordinatesPrefix28 case5Block12CoordChunk7

theorem case5Block12CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 32 4 case5Block12CoordinatesPrefix32 case5Block12CoordChunk8

theorem case5Block12CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 36 4 case5Block12CoordinatesPrefix36 case5Block12CoordChunk9

theorem case5Block12CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 40 4 case5Block12CoordinatesPrefix40 case5Block12CoordChunk10

theorem case5Block12CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 44 4 case5Block12CoordinatesPrefix44 case5Block12CoordChunk11

theorem case5Block12CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 48 4 case5Block12CoordinatesPrefix48 case5Block12CoordChunk12

theorem case5Block12CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 52 4 case5Block12CoordinatesPrefix52 case5Block12CoordChunk13

theorem case5Block12CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 56 4 case5Block12CoordinatesPrefix56 case5Block12CoordChunk14

theorem case5Block12CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 60 4 case5Block12CoordinatesPrefix60 case5Block12CoordChunk15

theorem case5Block12CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 64 4 case5Block12CoordinatesPrefix64 case5Block12CoordChunk16

theorem case5Block12Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 12) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 12) 0 68 2 case5Block12CoordinatesPrefix68 case5Block12CoordChunk17

theorem case5Block12CacheLength :
    (case5LookupBlock case5BlockCache 12).length = 70 := by decide

theorem case5BlockChunk12 : case5RangeCheck case5BlockOk 12 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 12 case5Block12CacheLength case5Block12Coordinates)

private theorem case5Block13FastCheck : case5BlockOk 13 = true :=
  case5FastBlock_sound 13 (by decide +kernel)

theorem case5Block13CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 4 = true :=
  case5Coordinates_of_block 13 0 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 13) 4 4 = true :=
  case5Coordinates_of_block 13 4 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 13) 8 4 = true :=
  case5Coordinates_of_block 13 8 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 13) 12 4 = true :=
  case5Coordinates_of_block 13 12 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 13) 16 4 = true :=
  case5Coordinates_of_block 13 16 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 13) 20 4 = true :=
  case5Coordinates_of_block 13 20 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 13) 24 4 = true :=
  case5Coordinates_of_block 13 24 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 13) 28 4 = true :=
  case5Coordinates_of_block 13 28 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 13) 32 4 = true :=
  case5Coordinates_of_block 13 32 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 13) 36 4 = true :=
  case5Coordinates_of_block 13 36 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 13) 40 4 = true :=
  case5Coordinates_of_block 13 40 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 13) 44 4 = true :=
  case5Coordinates_of_block 13 44 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 13) 48 4 = true :=
  case5Coordinates_of_block 13 48 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 13) 52 4 = true :=
  case5Coordinates_of_block 13 52 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 13) 56 4 = true :=
  case5Coordinates_of_block 13 56 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 13) 60 4 = true :=
  case5Coordinates_of_block 13 60 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 13) 64 4 = true :=
  case5Coordinates_of_block 13 64 4 case5Block13FastCheck (by decide)

theorem case5Block13CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 13) 68 2 = true :=
  case5Coordinates_of_block 13 68 2 case5Block13FastCheck (by decide)

theorem case5Block13CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 4 4 case5Block13CoordChunk0 case5Block13CoordChunk1

theorem case5Block13CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 8 4 case5Block13CoordinatesPrefix8 case5Block13CoordChunk2

theorem case5Block13CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 12 4 case5Block13CoordinatesPrefix12 case5Block13CoordChunk3

theorem case5Block13CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 16 4 case5Block13CoordinatesPrefix16 case5Block13CoordChunk4

theorem case5Block13CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 20 4 case5Block13CoordinatesPrefix20 case5Block13CoordChunk5

theorem case5Block13CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 24 4 case5Block13CoordinatesPrefix24 case5Block13CoordChunk6

theorem case5Block13CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 28 4 case5Block13CoordinatesPrefix28 case5Block13CoordChunk7

theorem case5Block13CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 32 4 case5Block13CoordinatesPrefix32 case5Block13CoordChunk8

theorem case5Block13CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 36 4 case5Block13CoordinatesPrefix36 case5Block13CoordChunk9

theorem case5Block13CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 40 4 case5Block13CoordinatesPrefix40 case5Block13CoordChunk10

theorem case5Block13CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 44 4 case5Block13CoordinatesPrefix44 case5Block13CoordChunk11

theorem case5Block13CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 48 4 case5Block13CoordinatesPrefix48 case5Block13CoordChunk12

theorem case5Block13CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 52 4 case5Block13CoordinatesPrefix52 case5Block13CoordChunk13

theorem case5Block13CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 56 4 case5Block13CoordinatesPrefix56 case5Block13CoordChunk14

theorem case5Block13CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 60 4 case5Block13CoordinatesPrefix60 case5Block13CoordChunk15

theorem case5Block13CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 64 4 case5Block13CoordinatesPrefix64 case5Block13CoordChunk16

theorem case5Block13Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 13) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 13) 0 68 2 case5Block13CoordinatesPrefix68 case5Block13CoordChunk17

theorem case5Block13CacheLength :
    (case5LookupBlock case5BlockCache 13).length = 70 := by decide

theorem case5BlockChunk13 : case5RangeCheck case5BlockOk 13 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 13 case5Block13CacheLength case5Block13Coordinates)

private theorem case5Block14FastCheck : case5BlockOk 14 = true :=
  case5FastBlock_sound 14 (by decide +kernel)

theorem case5Block14CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 4 = true :=
  case5Coordinates_of_block 14 0 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 14) 4 4 = true :=
  case5Coordinates_of_block 14 4 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 14) 8 4 = true :=
  case5Coordinates_of_block 14 8 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 14) 12 4 = true :=
  case5Coordinates_of_block 14 12 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 14) 16 4 = true :=
  case5Coordinates_of_block 14 16 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 14) 20 4 = true :=
  case5Coordinates_of_block 14 20 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 14) 24 4 = true :=
  case5Coordinates_of_block 14 24 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 14) 28 4 = true :=
  case5Coordinates_of_block 14 28 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 14) 32 4 = true :=
  case5Coordinates_of_block 14 32 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 14) 36 4 = true :=
  case5Coordinates_of_block 14 36 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 14) 40 4 = true :=
  case5Coordinates_of_block 14 40 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 14) 44 4 = true :=
  case5Coordinates_of_block 14 44 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 14) 48 4 = true :=
  case5Coordinates_of_block 14 48 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 14) 52 4 = true :=
  case5Coordinates_of_block 14 52 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 14) 56 4 = true :=
  case5Coordinates_of_block 14 56 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 14) 60 4 = true :=
  case5Coordinates_of_block 14 60 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 14) 64 4 = true :=
  case5Coordinates_of_block 14 64 4 case5Block14FastCheck (by decide)

theorem case5Block14CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 14) 68 2 = true :=
  case5Coordinates_of_block 14 68 2 case5Block14FastCheck (by decide)

theorem case5Block14CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 4 4 case5Block14CoordChunk0 case5Block14CoordChunk1

theorem case5Block14CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 8 4 case5Block14CoordinatesPrefix8 case5Block14CoordChunk2

theorem case5Block14CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 12 4 case5Block14CoordinatesPrefix12 case5Block14CoordChunk3

theorem case5Block14CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 16 4 case5Block14CoordinatesPrefix16 case5Block14CoordChunk4

theorem case5Block14CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 20 4 case5Block14CoordinatesPrefix20 case5Block14CoordChunk5

theorem case5Block14CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 24 4 case5Block14CoordinatesPrefix24 case5Block14CoordChunk6

theorem case5Block14CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 28 4 case5Block14CoordinatesPrefix28 case5Block14CoordChunk7

theorem case5Block14CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 32 4 case5Block14CoordinatesPrefix32 case5Block14CoordChunk8

theorem case5Block14CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 36 4 case5Block14CoordinatesPrefix36 case5Block14CoordChunk9

theorem case5Block14CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 40 4 case5Block14CoordinatesPrefix40 case5Block14CoordChunk10

theorem case5Block14CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 44 4 case5Block14CoordinatesPrefix44 case5Block14CoordChunk11

theorem case5Block14CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 48 4 case5Block14CoordinatesPrefix48 case5Block14CoordChunk12

theorem case5Block14CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 52 4 case5Block14CoordinatesPrefix52 case5Block14CoordChunk13

theorem case5Block14CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 56 4 case5Block14CoordinatesPrefix56 case5Block14CoordChunk14

theorem case5Block14CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 60 4 case5Block14CoordinatesPrefix60 case5Block14CoordChunk15

theorem case5Block14CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 64 4 case5Block14CoordinatesPrefix64 case5Block14CoordChunk16

theorem case5Block14Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 14) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 14) 0 68 2 case5Block14CoordinatesPrefix68 case5Block14CoordChunk17

theorem case5Block14CacheLength :
    (case5LookupBlock case5BlockCache 14).length = 70 := by decide

theorem case5BlockChunk14 : case5RangeCheck case5BlockOk 14 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 14 case5Block14CacheLength case5Block14Coordinates)

private theorem case5Block15FastCheck : case5BlockOk 15 = true :=
  case5FastBlock_sound 15 (by decide +kernel)

theorem case5Block15CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 4 = true :=
  case5Coordinates_of_block 15 0 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 15) 4 4 = true :=
  case5Coordinates_of_block 15 4 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 15) 8 4 = true :=
  case5Coordinates_of_block 15 8 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 15) 12 4 = true :=
  case5Coordinates_of_block 15 12 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 15) 16 4 = true :=
  case5Coordinates_of_block 15 16 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 15) 20 4 = true :=
  case5Coordinates_of_block 15 20 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 15) 24 4 = true :=
  case5Coordinates_of_block 15 24 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 15) 28 4 = true :=
  case5Coordinates_of_block 15 28 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 15) 32 4 = true :=
  case5Coordinates_of_block 15 32 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 15) 36 4 = true :=
  case5Coordinates_of_block 15 36 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 15) 40 4 = true :=
  case5Coordinates_of_block 15 40 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 15) 44 4 = true :=
  case5Coordinates_of_block 15 44 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 15) 48 4 = true :=
  case5Coordinates_of_block 15 48 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 15) 52 4 = true :=
  case5Coordinates_of_block 15 52 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 15) 56 4 = true :=
  case5Coordinates_of_block 15 56 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 15) 60 4 = true :=
  case5Coordinates_of_block 15 60 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 15) 64 4 = true :=
  case5Coordinates_of_block 15 64 4 case5Block15FastCheck (by decide)

theorem case5Block15CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 15) 68 2 = true :=
  case5Coordinates_of_block 15 68 2 case5Block15FastCheck (by decide)

theorem case5Block15CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 4 4 case5Block15CoordChunk0 case5Block15CoordChunk1

theorem case5Block15CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 8 4 case5Block15CoordinatesPrefix8 case5Block15CoordChunk2

theorem case5Block15CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 12 4 case5Block15CoordinatesPrefix12 case5Block15CoordChunk3

theorem case5Block15CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 16 4 case5Block15CoordinatesPrefix16 case5Block15CoordChunk4

theorem case5Block15CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 20 4 case5Block15CoordinatesPrefix20 case5Block15CoordChunk5

theorem case5Block15CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 24 4 case5Block15CoordinatesPrefix24 case5Block15CoordChunk6

theorem case5Block15CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 28 4 case5Block15CoordinatesPrefix28 case5Block15CoordChunk7

theorem case5Block15CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 32 4 case5Block15CoordinatesPrefix32 case5Block15CoordChunk8

theorem case5Block15CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 36 4 case5Block15CoordinatesPrefix36 case5Block15CoordChunk9

theorem case5Block15CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 40 4 case5Block15CoordinatesPrefix40 case5Block15CoordChunk10

theorem case5Block15CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 44 4 case5Block15CoordinatesPrefix44 case5Block15CoordChunk11

theorem case5Block15CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 48 4 case5Block15CoordinatesPrefix48 case5Block15CoordChunk12

theorem case5Block15CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 52 4 case5Block15CoordinatesPrefix52 case5Block15CoordChunk13

theorem case5Block15CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 56 4 case5Block15CoordinatesPrefix56 case5Block15CoordChunk14

theorem case5Block15CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 60 4 case5Block15CoordinatesPrefix60 case5Block15CoordChunk15

theorem case5Block15CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 64 4 case5Block15CoordinatesPrefix64 case5Block15CoordChunk16

theorem case5Block15Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 15) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 15) 0 68 2 case5Block15CoordinatesPrefix68 case5Block15CoordChunk17

theorem case5Block15CacheLength :
    (case5LookupBlock case5BlockCache 15).length = 70 := by decide

theorem case5BlockChunk15 : case5RangeCheck case5BlockOk 15 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 15 case5Block15CacheLength case5Block15Coordinates)

private theorem case5Block16FastCheck : case5BlockOk 16 = true :=
  case5FastBlock_sound 16 (by decide +kernel)

theorem case5Block16CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 4 = true :=
  case5Coordinates_of_block 16 0 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 16) 4 4 = true :=
  case5Coordinates_of_block 16 4 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 16) 8 4 = true :=
  case5Coordinates_of_block 16 8 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 16) 12 4 = true :=
  case5Coordinates_of_block 16 12 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 16) 16 4 = true :=
  case5Coordinates_of_block 16 16 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 16) 20 4 = true :=
  case5Coordinates_of_block 16 20 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 16) 24 4 = true :=
  case5Coordinates_of_block 16 24 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 16) 28 4 = true :=
  case5Coordinates_of_block 16 28 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 16) 32 4 = true :=
  case5Coordinates_of_block 16 32 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 16) 36 4 = true :=
  case5Coordinates_of_block 16 36 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 16) 40 4 = true :=
  case5Coordinates_of_block 16 40 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 16) 44 4 = true :=
  case5Coordinates_of_block 16 44 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 16) 48 4 = true :=
  case5Coordinates_of_block 16 48 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 16) 52 4 = true :=
  case5Coordinates_of_block 16 52 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 16) 56 4 = true :=
  case5Coordinates_of_block 16 56 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 16) 60 4 = true :=
  case5Coordinates_of_block 16 60 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 16) 64 4 = true :=
  case5Coordinates_of_block 16 64 4 case5Block16FastCheck (by decide)

theorem case5Block16CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 16) 68 2 = true :=
  case5Coordinates_of_block 16 68 2 case5Block16FastCheck (by decide)

theorem case5Block16CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 4 4 case5Block16CoordChunk0 case5Block16CoordChunk1

theorem case5Block16CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 8 4 case5Block16CoordinatesPrefix8 case5Block16CoordChunk2

theorem case5Block16CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 12 4 case5Block16CoordinatesPrefix12 case5Block16CoordChunk3

theorem case5Block16CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 16 4 case5Block16CoordinatesPrefix16 case5Block16CoordChunk4

theorem case5Block16CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 20 4 case5Block16CoordinatesPrefix20 case5Block16CoordChunk5

theorem case5Block16CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 24 4 case5Block16CoordinatesPrefix24 case5Block16CoordChunk6

theorem case5Block16CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 28 4 case5Block16CoordinatesPrefix28 case5Block16CoordChunk7

theorem case5Block16CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 32 4 case5Block16CoordinatesPrefix32 case5Block16CoordChunk8

theorem case5Block16CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 36 4 case5Block16CoordinatesPrefix36 case5Block16CoordChunk9

theorem case5Block16CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 40 4 case5Block16CoordinatesPrefix40 case5Block16CoordChunk10

theorem case5Block16CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 44 4 case5Block16CoordinatesPrefix44 case5Block16CoordChunk11

theorem case5Block16CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 48 4 case5Block16CoordinatesPrefix48 case5Block16CoordChunk12

theorem case5Block16CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 52 4 case5Block16CoordinatesPrefix52 case5Block16CoordChunk13

theorem case5Block16CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 56 4 case5Block16CoordinatesPrefix56 case5Block16CoordChunk14

theorem case5Block16CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 60 4 case5Block16CoordinatesPrefix60 case5Block16CoordChunk15

theorem case5Block16CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 64 4 case5Block16CoordinatesPrefix64 case5Block16CoordChunk16

theorem case5Block16Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 16) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 16) 0 68 2 case5Block16CoordinatesPrefix68 case5Block16CoordChunk17

theorem case5Block16CacheLength :
    (case5LookupBlock case5BlockCache 16).length = 70 := by decide

theorem case5BlockChunk16 : case5RangeCheck case5BlockOk 16 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 16 case5Block16CacheLength case5Block16Coordinates)

private theorem case5Block17FastCheck : case5BlockOk 17 = true :=
  case5FastBlock_sound 17 (by decide +kernel)

theorem case5Block17CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 4 = true :=
  case5Coordinates_of_block 17 0 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 17) 4 4 = true :=
  case5Coordinates_of_block 17 4 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 17) 8 4 = true :=
  case5Coordinates_of_block 17 8 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 17) 12 4 = true :=
  case5Coordinates_of_block 17 12 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 17) 16 4 = true :=
  case5Coordinates_of_block 17 16 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 17) 20 4 = true :=
  case5Coordinates_of_block 17 20 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 17) 24 4 = true :=
  case5Coordinates_of_block 17 24 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 17) 28 4 = true :=
  case5Coordinates_of_block 17 28 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 17) 32 4 = true :=
  case5Coordinates_of_block 17 32 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 17) 36 4 = true :=
  case5Coordinates_of_block 17 36 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 17) 40 4 = true :=
  case5Coordinates_of_block 17 40 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 17) 44 4 = true :=
  case5Coordinates_of_block 17 44 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 17) 48 4 = true :=
  case5Coordinates_of_block 17 48 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 17) 52 4 = true :=
  case5Coordinates_of_block 17 52 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 17) 56 4 = true :=
  case5Coordinates_of_block 17 56 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 17) 60 4 = true :=
  case5Coordinates_of_block 17 60 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 17) 64 4 = true :=
  case5Coordinates_of_block 17 64 4 case5Block17FastCheck (by decide)

theorem case5Block17CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 17) 68 2 = true :=
  case5Coordinates_of_block 17 68 2 case5Block17FastCheck (by decide)

theorem case5Block17CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 4 4 case5Block17CoordChunk0 case5Block17CoordChunk1

theorem case5Block17CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 8 4 case5Block17CoordinatesPrefix8 case5Block17CoordChunk2

theorem case5Block17CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 12 4 case5Block17CoordinatesPrefix12 case5Block17CoordChunk3

theorem case5Block17CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 16 4 case5Block17CoordinatesPrefix16 case5Block17CoordChunk4

theorem case5Block17CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 20 4 case5Block17CoordinatesPrefix20 case5Block17CoordChunk5

theorem case5Block17CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 24 4 case5Block17CoordinatesPrefix24 case5Block17CoordChunk6

theorem case5Block17CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 28 4 case5Block17CoordinatesPrefix28 case5Block17CoordChunk7

theorem case5Block17CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 32 4 case5Block17CoordinatesPrefix32 case5Block17CoordChunk8

theorem case5Block17CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 36 4 case5Block17CoordinatesPrefix36 case5Block17CoordChunk9

theorem case5Block17CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 40 4 case5Block17CoordinatesPrefix40 case5Block17CoordChunk10

theorem case5Block17CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 44 4 case5Block17CoordinatesPrefix44 case5Block17CoordChunk11

theorem case5Block17CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 48 4 case5Block17CoordinatesPrefix48 case5Block17CoordChunk12

theorem case5Block17CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 52 4 case5Block17CoordinatesPrefix52 case5Block17CoordChunk13

theorem case5Block17CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 56 4 case5Block17CoordinatesPrefix56 case5Block17CoordChunk14

theorem case5Block17CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 60 4 case5Block17CoordinatesPrefix60 case5Block17CoordChunk15

theorem case5Block17CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 64 4 case5Block17CoordinatesPrefix64 case5Block17CoordChunk16

theorem case5Block17Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 17) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 17) 0 68 2 case5Block17CoordinatesPrefix68 case5Block17CoordChunk17

theorem case5Block17CacheLength :
    (case5LookupBlock case5BlockCache 17).length = 70 := by decide

theorem case5BlockChunk17 : case5RangeCheck case5BlockOk 17 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 17 case5Block17CacheLength case5Block17Coordinates)

private theorem case5Block18FastCheck : case5BlockOk 18 = true :=
  case5FastBlock_sound 18 (by decide +kernel)

theorem case5Block18CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 4 = true :=
  case5Coordinates_of_block 18 0 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 18) 4 4 = true :=
  case5Coordinates_of_block 18 4 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 18) 8 4 = true :=
  case5Coordinates_of_block 18 8 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 18) 12 4 = true :=
  case5Coordinates_of_block 18 12 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 18) 16 4 = true :=
  case5Coordinates_of_block 18 16 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 18) 20 4 = true :=
  case5Coordinates_of_block 18 20 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 18) 24 4 = true :=
  case5Coordinates_of_block 18 24 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 18) 28 4 = true :=
  case5Coordinates_of_block 18 28 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 18) 32 4 = true :=
  case5Coordinates_of_block 18 32 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 18) 36 4 = true :=
  case5Coordinates_of_block 18 36 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 18) 40 4 = true :=
  case5Coordinates_of_block 18 40 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 18) 44 4 = true :=
  case5Coordinates_of_block 18 44 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 18) 48 4 = true :=
  case5Coordinates_of_block 18 48 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 18) 52 4 = true :=
  case5Coordinates_of_block 18 52 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 18) 56 4 = true :=
  case5Coordinates_of_block 18 56 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 18) 60 4 = true :=
  case5Coordinates_of_block 18 60 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 18) 64 4 = true :=
  case5Coordinates_of_block 18 64 4 case5Block18FastCheck (by decide)

theorem case5Block18CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 18) 68 2 = true :=
  case5Coordinates_of_block 18 68 2 case5Block18FastCheck (by decide)

theorem case5Block18CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 4 4 case5Block18CoordChunk0 case5Block18CoordChunk1

theorem case5Block18CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 8 4 case5Block18CoordinatesPrefix8 case5Block18CoordChunk2

theorem case5Block18CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 12 4 case5Block18CoordinatesPrefix12 case5Block18CoordChunk3

theorem case5Block18CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 16 4 case5Block18CoordinatesPrefix16 case5Block18CoordChunk4

theorem case5Block18CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 20 4 case5Block18CoordinatesPrefix20 case5Block18CoordChunk5

theorem case5Block18CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 24 4 case5Block18CoordinatesPrefix24 case5Block18CoordChunk6

theorem case5Block18CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 28 4 case5Block18CoordinatesPrefix28 case5Block18CoordChunk7

theorem case5Block18CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 32 4 case5Block18CoordinatesPrefix32 case5Block18CoordChunk8

theorem case5Block18CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 36 4 case5Block18CoordinatesPrefix36 case5Block18CoordChunk9

theorem case5Block18CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 40 4 case5Block18CoordinatesPrefix40 case5Block18CoordChunk10

theorem case5Block18CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 44 4 case5Block18CoordinatesPrefix44 case5Block18CoordChunk11

theorem case5Block18CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 48 4 case5Block18CoordinatesPrefix48 case5Block18CoordChunk12

theorem case5Block18CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 52 4 case5Block18CoordinatesPrefix52 case5Block18CoordChunk13

theorem case5Block18CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 56 4 case5Block18CoordinatesPrefix56 case5Block18CoordChunk14

theorem case5Block18CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 60 4 case5Block18CoordinatesPrefix60 case5Block18CoordChunk15

theorem case5Block18CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 64 4 case5Block18CoordinatesPrefix64 case5Block18CoordChunk16

theorem case5Block18Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 18) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 18) 0 68 2 case5Block18CoordinatesPrefix68 case5Block18CoordChunk17

theorem case5Block18CacheLength :
    (case5LookupBlock case5BlockCache 18).length = 70 := by decide

theorem case5BlockChunk18 : case5RangeCheck case5BlockOk 18 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 18 case5Block18CacheLength case5Block18Coordinates)

private theorem case5Block19FastCheck : case5BlockOk 19 = true :=
  case5FastBlock_sound 19 (by decide +kernel)

theorem case5Block19CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 4 = true :=
  case5Coordinates_of_block 19 0 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 19) 4 4 = true :=
  case5Coordinates_of_block 19 4 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 19) 8 4 = true :=
  case5Coordinates_of_block 19 8 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 19) 12 4 = true :=
  case5Coordinates_of_block 19 12 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 19) 16 4 = true :=
  case5Coordinates_of_block 19 16 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 19) 20 4 = true :=
  case5Coordinates_of_block 19 20 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 19) 24 4 = true :=
  case5Coordinates_of_block 19 24 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 19) 28 4 = true :=
  case5Coordinates_of_block 19 28 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 19) 32 4 = true :=
  case5Coordinates_of_block 19 32 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 19) 36 4 = true :=
  case5Coordinates_of_block 19 36 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 19) 40 4 = true :=
  case5Coordinates_of_block 19 40 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 19) 44 4 = true :=
  case5Coordinates_of_block 19 44 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 19) 48 4 = true :=
  case5Coordinates_of_block 19 48 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 19) 52 4 = true :=
  case5Coordinates_of_block 19 52 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 19) 56 4 = true :=
  case5Coordinates_of_block 19 56 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 19) 60 4 = true :=
  case5Coordinates_of_block 19 60 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 19) 64 4 = true :=
  case5Coordinates_of_block 19 64 4 case5Block19FastCheck (by decide)

theorem case5Block19CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 19) 68 2 = true :=
  case5Coordinates_of_block 19 68 2 case5Block19FastCheck (by decide)

theorem case5Block19CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 4 4 case5Block19CoordChunk0 case5Block19CoordChunk1

theorem case5Block19CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 8 4 case5Block19CoordinatesPrefix8 case5Block19CoordChunk2

theorem case5Block19CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 12 4 case5Block19CoordinatesPrefix12 case5Block19CoordChunk3

theorem case5Block19CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 16 4 case5Block19CoordinatesPrefix16 case5Block19CoordChunk4

theorem case5Block19CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 20 4 case5Block19CoordinatesPrefix20 case5Block19CoordChunk5

theorem case5Block19CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 24 4 case5Block19CoordinatesPrefix24 case5Block19CoordChunk6

theorem case5Block19CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 28 4 case5Block19CoordinatesPrefix28 case5Block19CoordChunk7

theorem case5Block19CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 32 4 case5Block19CoordinatesPrefix32 case5Block19CoordChunk8

theorem case5Block19CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 36 4 case5Block19CoordinatesPrefix36 case5Block19CoordChunk9

theorem case5Block19CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 40 4 case5Block19CoordinatesPrefix40 case5Block19CoordChunk10

theorem case5Block19CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 44 4 case5Block19CoordinatesPrefix44 case5Block19CoordChunk11

theorem case5Block19CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 48 4 case5Block19CoordinatesPrefix48 case5Block19CoordChunk12

theorem case5Block19CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 52 4 case5Block19CoordinatesPrefix52 case5Block19CoordChunk13

theorem case5Block19CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 56 4 case5Block19CoordinatesPrefix56 case5Block19CoordChunk14

theorem case5Block19CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 60 4 case5Block19CoordinatesPrefix60 case5Block19CoordChunk15

theorem case5Block19CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 64 4 case5Block19CoordinatesPrefix64 case5Block19CoordChunk16

theorem case5Block19Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 19) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 19) 0 68 2 case5Block19CoordinatesPrefix68 case5Block19CoordChunk17

theorem case5Block19CacheLength :
    (case5LookupBlock case5BlockCache 19).length = 70 := by decide

theorem case5BlockChunk19 : case5RangeCheck case5BlockOk 19 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 19 case5Block19CacheLength case5Block19Coordinates)

private theorem case5Block20FastCheck : case5BlockOk 20 = true :=
  case5FastBlock_sound 20 (by decide +kernel)

theorem case5Block20CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 4 = true :=
  case5Coordinates_of_block 20 0 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 20) 4 4 = true :=
  case5Coordinates_of_block 20 4 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 20) 8 4 = true :=
  case5Coordinates_of_block 20 8 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 20) 12 4 = true :=
  case5Coordinates_of_block 20 12 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 20) 16 4 = true :=
  case5Coordinates_of_block 20 16 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 20) 20 4 = true :=
  case5Coordinates_of_block 20 20 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 20) 24 4 = true :=
  case5Coordinates_of_block 20 24 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 20) 28 4 = true :=
  case5Coordinates_of_block 20 28 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 20) 32 4 = true :=
  case5Coordinates_of_block 20 32 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 20) 36 4 = true :=
  case5Coordinates_of_block 20 36 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 20) 40 4 = true :=
  case5Coordinates_of_block 20 40 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 20) 44 4 = true :=
  case5Coordinates_of_block 20 44 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 20) 48 4 = true :=
  case5Coordinates_of_block 20 48 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 20) 52 4 = true :=
  case5Coordinates_of_block 20 52 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 20) 56 4 = true :=
  case5Coordinates_of_block 20 56 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 20) 60 4 = true :=
  case5Coordinates_of_block 20 60 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 20) 64 4 = true :=
  case5Coordinates_of_block 20 64 4 case5Block20FastCheck (by decide)

theorem case5Block20CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 20) 68 2 = true :=
  case5Coordinates_of_block 20 68 2 case5Block20FastCheck (by decide)

theorem case5Block20CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 4 4 case5Block20CoordChunk0 case5Block20CoordChunk1

theorem case5Block20CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 8 4 case5Block20CoordinatesPrefix8 case5Block20CoordChunk2

theorem case5Block20CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 12 4 case5Block20CoordinatesPrefix12 case5Block20CoordChunk3

theorem case5Block20CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 16 4 case5Block20CoordinatesPrefix16 case5Block20CoordChunk4

theorem case5Block20CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 20 4 case5Block20CoordinatesPrefix20 case5Block20CoordChunk5

theorem case5Block20CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 24 4 case5Block20CoordinatesPrefix24 case5Block20CoordChunk6

theorem case5Block20CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 28 4 case5Block20CoordinatesPrefix28 case5Block20CoordChunk7

theorem case5Block20CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 32 4 case5Block20CoordinatesPrefix32 case5Block20CoordChunk8

theorem case5Block20CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 36 4 case5Block20CoordinatesPrefix36 case5Block20CoordChunk9

theorem case5Block20CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 40 4 case5Block20CoordinatesPrefix40 case5Block20CoordChunk10

theorem case5Block20CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 44 4 case5Block20CoordinatesPrefix44 case5Block20CoordChunk11

theorem case5Block20CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 48 4 case5Block20CoordinatesPrefix48 case5Block20CoordChunk12

theorem case5Block20CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 52 4 case5Block20CoordinatesPrefix52 case5Block20CoordChunk13

theorem case5Block20CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 56 4 case5Block20CoordinatesPrefix56 case5Block20CoordChunk14

theorem case5Block20CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 60 4 case5Block20CoordinatesPrefix60 case5Block20CoordChunk15

theorem case5Block20CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 64 4 case5Block20CoordinatesPrefix64 case5Block20CoordChunk16

theorem case5Block20Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 20) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 20) 0 68 2 case5Block20CoordinatesPrefix68 case5Block20CoordChunk17

theorem case5Block20CacheLength :
    (case5LookupBlock case5BlockCache 20).length = 70 := by decide

theorem case5BlockChunk20 : case5RangeCheck case5BlockOk 20 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 20 case5Block20CacheLength case5Block20Coordinates)

private theorem case5Block21FastCheck : case5BlockOk 21 = true :=
  case5FastBlock_sound 21 (by decide +kernel)

theorem case5Block21CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 4 = true :=
  case5Coordinates_of_block 21 0 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 21) 4 4 = true :=
  case5Coordinates_of_block 21 4 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 21) 8 4 = true :=
  case5Coordinates_of_block 21 8 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 21) 12 4 = true :=
  case5Coordinates_of_block 21 12 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 21) 16 4 = true :=
  case5Coordinates_of_block 21 16 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 21) 20 4 = true :=
  case5Coordinates_of_block 21 20 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 21) 24 4 = true :=
  case5Coordinates_of_block 21 24 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 21) 28 4 = true :=
  case5Coordinates_of_block 21 28 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 21) 32 4 = true :=
  case5Coordinates_of_block 21 32 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 21) 36 4 = true :=
  case5Coordinates_of_block 21 36 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 21) 40 4 = true :=
  case5Coordinates_of_block 21 40 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 21) 44 4 = true :=
  case5Coordinates_of_block 21 44 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 21) 48 4 = true :=
  case5Coordinates_of_block 21 48 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 21) 52 4 = true :=
  case5Coordinates_of_block 21 52 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 21) 56 4 = true :=
  case5Coordinates_of_block 21 56 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 21) 60 4 = true :=
  case5Coordinates_of_block 21 60 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 21) 64 4 = true :=
  case5Coordinates_of_block 21 64 4 case5Block21FastCheck (by decide)

theorem case5Block21CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 21) 68 2 = true :=
  case5Coordinates_of_block 21 68 2 case5Block21FastCheck (by decide)

theorem case5Block21CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 4 4 case5Block21CoordChunk0 case5Block21CoordChunk1

theorem case5Block21CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 8 4 case5Block21CoordinatesPrefix8 case5Block21CoordChunk2

theorem case5Block21CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 12 4 case5Block21CoordinatesPrefix12 case5Block21CoordChunk3

theorem case5Block21CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 16 4 case5Block21CoordinatesPrefix16 case5Block21CoordChunk4

theorem case5Block21CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 20 4 case5Block21CoordinatesPrefix20 case5Block21CoordChunk5

theorem case5Block21CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 24 4 case5Block21CoordinatesPrefix24 case5Block21CoordChunk6

theorem case5Block21CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 28 4 case5Block21CoordinatesPrefix28 case5Block21CoordChunk7

theorem case5Block21CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 32 4 case5Block21CoordinatesPrefix32 case5Block21CoordChunk8

theorem case5Block21CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 36 4 case5Block21CoordinatesPrefix36 case5Block21CoordChunk9

theorem case5Block21CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 40 4 case5Block21CoordinatesPrefix40 case5Block21CoordChunk10

theorem case5Block21CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 44 4 case5Block21CoordinatesPrefix44 case5Block21CoordChunk11

theorem case5Block21CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 48 4 case5Block21CoordinatesPrefix48 case5Block21CoordChunk12

theorem case5Block21CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 52 4 case5Block21CoordinatesPrefix52 case5Block21CoordChunk13

theorem case5Block21CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 56 4 case5Block21CoordinatesPrefix56 case5Block21CoordChunk14

theorem case5Block21CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 60 4 case5Block21CoordinatesPrefix60 case5Block21CoordChunk15

theorem case5Block21CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 64 4 case5Block21CoordinatesPrefix64 case5Block21CoordChunk16

theorem case5Block21Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 21) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 21) 0 68 2 case5Block21CoordinatesPrefix68 case5Block21CoordChunk17

theorem case5Block21CacheLength :
    (case5LookupBlock case5BlockCache 21).length = 70 := by decide

theorem case5BlockChunk21 : case5RangeCheck case5BlockOk 21 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 21 case5Block21CacheLength case5Block21Coordinates)

private theorem case5Block22FastCheck : case5BlockOk 22 = true :=
  case5FastBlock_sound 22 (by decide +kernel)

theorem case5Block22CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 4 = true :=
  case5Coordinates_of_block 22 0 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 22) 4 4 = true :=
  case5Coordinates_of_block 22 4 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 22) 8 4 = true :=
  case5Coordinates_of_block 22 8 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 22) 12 4 = true :=
  case5Coordinates_of_block 22 12 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 22) 16 4 = true :=
  case5Coordinates_of_block 22 16 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 22) 20 4 = true :=
  case5Coordinates_of_block 22 20 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 22) 24 4 = true :=
  case5Coordinates_of_block 22 24 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 22) 28 4 = true :=
  case5Coordinates_of_block 22 28 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 22) 32 4 = true :=
  case5Coordinates_of_block 22 32 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 22) 36 4 = true :=
  case5Coordinates_of_block 22 36 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 22) 40 4 = true :=
  case5Coordinates_of_block 22 40 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 22) 44 4 = true :=
  case5Coordinates_of_block 22 44 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 22) 48 4 = true :=
  case5Coordinates_of_block 22 48 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 22) 52 4 = true :=
  case5Coordinates_of_block 22 52 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 22) 56 4 = true :=
  case5Coordinates_of_block 22 56 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 22) 60 4 = true :=
  case5Coordinates_of_block 22 60 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 22) 64 4 = true :=
  case5Coordinates_of_block 22 64 4 case5Block22FastCheck (by decide)

theorem case5Block22CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 22) 68 2 = true :=
  case5Coordinates_of_block 22 68 2 case5Block22FastCheck (by decide)

theorem case5Block22CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 4 4 case5Block22CoordChunk0 case5Block22CoordChunk1

theorem case5Block22CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 8 4 case5Block22CoordinatesPrefix8 case5Block22CoordChunk2

theorem case5Block22CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 12 4 case5Block22CoordinatesPrefix12 case5Block22CoordChunk3

theorem case5Block22CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 16 4 case5Block22CoordinatesPrefix16 case5Block22CoordChunk4

theorem case5Block22CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 20 4 case5Block22CoordinatesPrefix20 case5Block22CoordChunk5

theorem case5Block22CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 24 4 case5Block22CoordinatesPrefix24 case5Block22CoordChunk6

theorem case5Block22CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 28 4 case5Block22CoordinatesPrefix28 case5Block22CoordChunk7

theorem case5Block22CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 32 4 case5Block22CoordinatesPrefix32 case5Block22CoordChunk8

theorem case5Block22CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 36 4 case5Block22CoordinatesPrefix36 case5Block22CoordChunk9

theorem case5Block22CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 40 4 case5Block22CoordinatesPrefix40 case5Block22CoordChunk10

theorem case5Block22CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 44 4 case5Block22CoordinatesPrefix44 case5Block22CoordChunk11

theorem case5Block22CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 48 4 case5Block22CoordinatesPrefix48 case5Block22CoordChunk12

theorem case5Block22CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 52 4 case5Block22CoordinatesPrefix52 case5Block22CoordChunk13

theorem case5Block22CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 56 4 case5Block22CoordinatesPrefix56 case5Block22CoordChunk14

theorem case5Block22CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 60 4 case5Block22CoordinatesPrefix60 case5Block22CoordChunk15

theorem case5Block22CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 64 4 case5Block22CoordinatesPrefix64 case5Block22CoordChunk16

theorem case5Block22Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 22) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 22) 0 68 2 case5Block22CoordinatesPrefix68 case5Block22CoordChunk17

theorem case5Block22CacheLength :
    (case5LookupBlock case5BlockCache 22).length = 70 := by decide

theorem case5BlockChunk22 : case5RangeCheck case5BlockOk 22 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 22 case5Block22CacheLength case5Block22Coordinates)

private theorem case5Block23FastCheck : case5BlockOk 23 = true :=
  case5FastBlock_sound 23 (by decide +kernel)

theorem case5Block23CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 4 = true :=
  case5Coordinates_of_block 23 0 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 23) 4 4 = true :=
  case5Coordinates_of_block 23 4 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 23) 8 4 = true :=
  case5Coordinates_of_block 23 8 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 23) 12 4 = true :=
  case5Coordinates_of_block 23 12 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 23) 16 4 = true :=
  case5Coordinates_of_block 23 16 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 23) 20 4 = true :=
  case5Coordinates_of_block 23 20 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 23) 24 4 = true :=
  case5Coordinates_of_block 23 24 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 23) 28 4 = true :=
  case5Coordinates_of_block 23 28 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 23) 32 4 = true :=
  case5Coordinates_of_block 23 32 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 23) 36 4 = true :=
  case5Coordinates_of_block 23 36 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 23) 40 4 = true :=
  case5Coordinates_of_block 23 40 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 23) 44 4 = true :=
  case5Coordinates_of_block 23 44 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 23) 48 4 = true :=
  case5Coordinates_of_block 23 48 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 23) 52 4 = true :=
  case5Coordinates_of_block 23 52 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 23) 56 4 = true :=
  case5Coordinates_of_block 23 56 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 23) 60 4 = true :=
  case5Coordinates_of_block 23 60 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 23) 64 4 = true :=
  case5Coordinates_of_block 23 64 4 case5Block23FastCheck (by decide)

theorem case5Block23CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 23) 68 2 = true :=
  case5Coordinates_of_block 23 68 2 case5Block23FastCheck (by decide)

theorem case5Block23CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 4 4 case5Block23CoordChunk0 case5Block23CoordChunk1

theorem case5Block23CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 8 4 case5Block23CoordinatesPrefix8 case5Block23CoordChunk2

theorem case5Block23CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 12 4 case5Block23CoordinatesPrefix12 case5Block23CoordChunk3

theorem case5Block23CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 16 4 case5Block23CoordinatesPrefix16 case5Block23CoordChunk4

theorem case5Block23CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 20 4 case5Block23CoordinatesPrefix20 case5Block23CoordChunk5

theorem case5Block23CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 24 4 case5Block23CoordinatesPrefix24 case5Block23CoordChunk6

theorem case5Block23CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 28 4 case5Block23CoordinatesPrefix28 case5Block23CoordChunk7

theorem case5Block23CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 32 4 case5Block23CoordinatesPrefix32 case5Block23CoordChunk8

theorem case5Block23CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 36 4 case5Block23CoordinatesPrefix36 case5Block23CoordChunk9

theorem case5Block23CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 40 4 case5Block23CoordinatesPrefix40 case5Block23CoordChunk10

theorem case5Block23CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 44 4 case5Block23CoordinatesPrefix44 case5Block23CoordChunk11

theorem case5Block23CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 48 4 case5Block23CoordinatesPrefix48 case5Block23CoordChunk12

theorem case5Block23CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 52 4 case5Block23CoordinatesPrefix52 case5Block23CoordChunk13

theorem case5Block23CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 56 4 case5Block23CoordinatesPrefix56 case5Block23CoordChunk14

theorem case5Block23CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 60 4 case5Block23CoordinatesPrefix60 case5Block23CoordChunk15

theorem case5Block23CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 64 4 case5Block23CoordinatesPrefix64 case5Block23CoordChunk16

theorem case5Block23Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 23) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 23) 0 68 2 case5Block23CoordinatesPrefix68 case5Block23CoordChunk17

theorem case5Block23CacheLength :
    (case5LookupBlock case5BlockCache 23).length = 70 := by decide

theorem case5BlockChunk23 : case5RangeCheck case5BlockOk 23 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 23 case5Block23CacheLength case5Block23Coordinates)

end Conjectures.Erdos.P931.FourThree
