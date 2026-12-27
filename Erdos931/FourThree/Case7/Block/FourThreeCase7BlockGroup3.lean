module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block30FastCheck : case7BlockOk 30 = true :=
  case7FastBlock_sound 30 (by decide +kernel)

theorem case7Block30CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 4 = true :=
  case7Coordinates_of_block 30 0 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 30) 4 4 = true :=
  case7Coordinates_of_block 30 4 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 30) 8 4 = true :=
  case7Coordinates_of_block 30 8 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 30) 12 4 = true :=
  case7Coordinates_of_block 30 12 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 30) 16 4 = true :=
  case7Coordinates_of_block 30 16 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 30) 20 4 = true :=
  case7Coordinates_of_block 30 20 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 30) 24 4 = true :=
  case7Coordinates_of_block 30 24 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 30) 28 4 = true :=
  case7Coordinates_of_block 30 28 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 30) 32 4 = true :=
  case7Coordinates_of_block 30 32 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 30) 36 4 = true :=
  case7Coordinates_of_block 30 36 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 30) 40 4 = true :=
  case7Coordinates_of_block 30 40 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 30) 44 4 = true :=
  case7Coordinates_of_block 30 44 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 30) 48 4 = true :=
  case7Coordinates_of_block 30 48 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 30) 52 4 = true :=
  case7Coordinates_of_block 30 52 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 30) 56 4 = true :=
  case7Coordinates_of_block 30 56 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 30) 60 4 = true :=
  case7Coordinates_of_block 30 60 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 30) 64 4 = true :=
  case7Coordinates_of_block 30 64 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 30) 68 4 = true :=
  case7Coordinates_of_block 30 68 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 30) 72 4 = true :=
  case7Coordinates_of_block 30 72 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 30) 76 4 = true :=
  case7Coordinates_of_block 30 76 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 30) 80 4 = true :=
  case7Coordinates_of_block 30 80 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 30) 84 4 = true :=
  case7Coordinates_of_block 30 84 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 30) 88 4 = true :=
  case7Coordinates_of_block 30 88 4 case7Block30FastCheck (by decide)

theorem case7Block30CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 4 4 case7Block30CoordChunk0 case7Block30CoordChunk1

theorem case7Block30CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 8 4 case7Block30CoordinatesPrefix8 case7Block30CoordChunk2

theorem case7Block30CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 12 4 case7Block30CoordinatesPrefix12 case7Block30CoordChunk3

theorem case7Block30CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 16 4 case7Block30CoordinatesPrefix16 case7Block30CoordChunk4

theorem case7Block30CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 20 4 case7Block30CoordinatesPrefix20 case7Block30CoordChunk5

theorem case7Block30CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 24 4 case7Block30CoordinatesPrefix24 case7Block30CoordChunk6

theorem case7Block30CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 28 4 case7Block30CoordinatesPrefix28 case7Block30CoordChunk7

theorem case7Block30CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 32 4 case7Block30CoordinatesPrefix32 case7Block30CoordChunk8

theorem case7Block30CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 36 4 case7Block30CoordinatesPrefix36 case7Block30CoordChunk9

theorem case7Block30CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 40 4 case7Block30CoordinatesPrefix40 case7Block30CoordChunk10

theorem case7Block30CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 44 4 case7Block30CoordinatesPrefix44 case7Block30CoordChunk11

theorem case7Block30CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 48 4 case7Block30CoordinatesPrefix48 case7Block30CoordChunk12

theorem case7Block30CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 52 4 case7Block30CoordinatesPrefix52 case7Block30CoordChunk13

theorem case7Block30CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 56 4 case7Block30CoordinatesPrefix56 case7Block30CoordChunk14

theorem case7Block30CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 60 4 case7Block30CoordinatesPrefix60 case7Block30CoordChunk15

theorem case7Block30CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 64 4 case7Block30CoordinatesPrefix64 case7Block30CoordChunk16

theorem case7Block30CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 68 4 case7Block30CoordinatesPrefix68 case7Block30CoordChunk17

theorem case7Block30CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 72 4 case7Block30CoordinatesPrefix72 case7Block30CoordChunk18

theorem case7Block30CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 76 4 case7Block30CoordinatesPrefix76 case7Block30CoordChunk19

theorem case7Block30CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 80 4 case7Block30CoordinatesPrefix80 case7Block30CoordChunk20

theorem case7Block30CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 84 4 case7Block30CoordinatesPrefix84 case7Block30CoordChunk21

theorem case7Block30Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 30) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 30) 0 88 4 case7Block30CoordinatesPrefix88 case7Block30CoordChunk22

theorem case7Block30CacheLength :
    (case7LookupBlock case7BlockCache 30).length = 92 := by decide

theorem case7BlockChunk30 : case7RangeCheck case7BlockOk 30 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 30 case7Block30CacheLength case7Block30Coordinates)

private theorem case7Block31FastCheck : case7BlockOk 31 = true :=
  case7FastBlock_sound 31 (by decide +kernel)

theorem case7Block31CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 4 = true :=
  case7Coordinates_of_block 31 0 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 31) 4 4 = true :=
  case7Coordinates_of_block 31 4 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 31) 8 4 = true :=
  case7Coordinates_of_block 31 8 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 31) 12 4 = true :=
  case7Coordinates_of_block 31 12 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 31) 16 4 = true :=
  case7Coordinates_of_block 31 16 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 31) 20 4 = true :=
  case7Coordinates_of_block 31 20 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 31) 24 4 = true :=
  case7Coordinates_of_block 31 24 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 31) 28 4 = true :=
  case7Coordinates_of_block 31 28 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 31) 32 4 = true :=
  case7Coordinates_of_block 31 32 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 31) 36 4 = true :=
  case7Coordinates_of_block 31 36 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 31) 40 4 = true :=
  case7Coordinates_of_block 31 40 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 31) 44 4 = true :=
  case7Coordinates_of_block 31 44 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 31) 48 4 = true :=
  case7Coordinates_of_block 31 48 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 31) 52 4 = true :=
  case7Coordinates_of_block 31 52 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 31) 56 4 = true :=
  case7Coordinates_of_block 31 56 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 31) 60 4 = true :=
  case7Coordinates_of_block 31 60 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 31) 64 4 = true :=
  case7Coordinates_of_block 31 64 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 31) 68 4 = true :=
  case7Coordinates_of_block 31 68 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 31) 72 4 = true :=
  case7Coordinates_of_block 31 72 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 31) 76 4 = true :=
  case7Coordinates_of_block 31 76 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 31) 80 4 = true :=
  case7Coordinates_of_block 31 80 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 31) 84 4 = true :=
  case7Coordinates_of_block 31 84 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 31) 88 4 = true :=
  case7Coordinates_of_block 31 88 4 case7Block31FastCheck (by decide)

theorem case7Block31CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 4 4 case7Block31CoordChunk0 case7Block31CoordChunk1

theorem case7Block31CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 8 4 case7Block31CoordinatesPrefix8 case7Block31CoordChunk2

theorem case7Block31CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 12 4 case7Block31CoordinatesPrefix12 case7Block31CoordChunk3

theorem case7Block31CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 16 4 case7Block31CoordinatesPrefix16 case7Block31CoordChunk4

theorem case7Block31CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 20 4 case7Block31CoordinatesPrefix20 case7Block31CoordChunk5

theorem case7Block31CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 24 4 case7Block31CoordinatesPrefix24 case7Block31CoordChunk6

theorem case7Block31CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 28 4 case7Block31CoordinatesPrefix28 case7Block31CoordChunk7

theorem case7Block31CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 32 4 case7Block31CoordinatesPrefix32 case7Block31CoordChunk8

theorem case7Block31CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 36 4 case7Block31CoordinatesPrefix36 case7Block31CoordChunk9

theorem case7Block31CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 40 4 case7Block31CoordinatesPrefix40 case7Block31CoordChunk10

theorem case7Block31CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 44 4 case7Block31CoordinatesPrefix44 case7Block31CoordChunk11

theorem case7Block31CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 48 4 case7Block31CoordinatesPrefix48 case7Block31CoordChunk12

theorem case7Block31CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 52 4 case7Block31CoordinatesPrefix52 case7Block31CoordChunk13

theorem case7Block31CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 56 4 case7Block31CoordinatesPrefix56 case7Block31CoordChunk14

theorem case7Block31CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 60 4 case7Block31CoordinatesPrefix60 case7Block31CoordChunk15

theorem case7Block31CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 64 4 case7Block31CoordinatesPrefix64 case7Block31CoordChunk16

theorem case7Block31CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 68 4 case7Block31CoordinatesPrefix68 case7Block31CoordChunk17

theorem case7Block31CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 72 4 case7Block31CoordinatesPrefix72 case7Block31CoordChunk18

theorem case7Block31CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 76 4 case7Block31CoordinatesPrefix76 case7Block31CoordChunk19

theorem case7Block31CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 80 4 case7Block31CoordinatesPrefix80 case7Block31CoordChunk20

theorem case7Block31CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 84 4 case7Block31CoordinatesPrefix84 case7Block31CoordChunk21

theorem case7Block31Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 31) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 31) 0 88 4 case7Block31CoordinatesPrefix88 case7Block31CoordChunk22

theorem case7Block31CacheLength :
    (case7LookupBlock case7BlockCache 31).length = 92 := by decide

theorem case7BlockChunk31 : case7RangeCheck case7BlockOk 31 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 31 case7Block31CacheLength case7Block31Coordinates)

private theorem case7Block32FastCheck : case7BlockOk 32 = true :=
  case7FastBlock_sound 32 (by decide +kernel)

theorem case7Block32CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 4 = true :=
  case7Coordinates_of_block 32 0 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 32) 4 4 = true :=
  case7Coordinates_of_block 32 4 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 32) 8 4 = true :=
  case7Coordinates_of_block 32 8 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 32) 12 4 = true :=
  case7Coordinates_of_block 32 12 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 32) 16 4 = true :=
  case7Coordinates_of_block 32 16 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 32) 20 4 = true :=
  case7Coordinates_of_block 32 20 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 32) 24 4 = true :=
  case7Coordinates_of_block 32 24 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 32) 28 4 = true :=
  case7Coordinates_of_block 32 28 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 32) 32 4 = true :=
  case7Coordinates_of_block 32 32 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 32) 36 4 = true :=
  case7Coordinates_of_block 32 36 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 32) 40 4 = true :=
  case7Coordinates_of_block 32 40 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 32) 44 4 = true :=
  case7Coordinates_of_block 32 44 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 32) 48 4 = true :=
  case7Coordinates_of_block 32 48 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 32) 52 4 = true :=
  case7Coordinates_of_block 32 52 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 32) 56 4 = true :=
  case7Coordinates_of_block 32 56 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 32) 60 4 = true :=
  case7Coordinates_of_block 32 60 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 32) 64 4 = true :=
  case7Coordinates_of_block 32 64 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 32) 68 4 = true :=
  case7Coordinates_of_block 32 68 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 32) 72 4 = true :=
  case7Coordinates_of_block 32 72 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 32) 76 4 = true :=
  case7Coordinates_of_block 32 76 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 32) 80 4 = true :=
  case7Coordinates_of_block 32 80 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 32) 84 4 = true :=
  case7Coordinates_of_block 32 84 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 32) 88 4 = true :=
  case7Coordinates_of_block 32 88 4 case7Block32FastCheck (by decide)

theorem case7Block32CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 4 4 case7Block32CoordChunk0 case7Block32CoordChunk1

theorem case7Block32CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 8 4 case7Block32CoordinatesPrefix8 case7Block32CoordChunk2

theorem case7Block32CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 12 4 case7Block32CoordinatesPrefix12 case7Block32CoordChunk3

theorem case7Block32CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 16 4 case7Block32CoordinatesPrefix16 case7Block32CoordChunk4

theorem case7Block32CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 20 4 case7Block32CoordinatesPrefix20 case7Block32CoordChunk5

theorem case7Block32CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 24 4 case7Block32CoordinatesPrefix24 case7Block32CoordChunk6

theorem case7Block32CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 28 4 case7Block32CoordinatesPrefix28 case7Block32CoordChunk7

theorem case7Block32CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 32 4 case7Block32CoordinatesPrefix32 case7Block32CoordChunk8

theorem case7Block32CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 36 4 case7Block32CoordinatesPrefix36 case7Block32CoordChunk9

theorem case7Block32CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 40 4 case7Block32CoordinatesPrefix40 case7Block32CoordChunk10

theorem case7Block32CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 44 4 case7Block32CoordinatesPrefix44 case7Block32CoordChunk11

theorem case7Block32CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 48 4 case7Block32CoordinatesPrefix48 case7Block32CoordChunk12

theorem case7Block32CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 52 4 case7Block32CoordinatesPrefix52 case7Block32CoordChunk13

theorem case7Block32CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 56 4 case7Block32CoordinatesPrefix56 case7Block32CoordChunk14

theorem case7Block32CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 60 4 case7Block32CoordinatesPrefix60 case7Block32CoordChunk15

theorem case7Block32CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 64 4 case7Block32CoordinatesPrefix64 case7Block32CoordChunk16

theorem case7Block32CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 68 4 case7Block32CoordinatesPrefix68 case7Block32CoordChunk17

theorem case7Block32CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 72 4 case7Block32CoordinatesPrefix72 case7Block32CoordChunk18

theorem case7Block32CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 76 4 case7Block32CoordinatesPrefix76 case7Block32CoordChunk19

theorem case7Block32CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 80 4 case7Block32CoordinatesPrefix80 case7Block32CoordChunk20

theorem case7Block32CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 84 4 case7Block32CoordinatesPrefix84 case7Block32CoordChunk21

theorem case7Block32Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 32) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 32) 0 88 4 case7Block32CoordinatesPrefix88 case7Block32CoordChunk22

theorem case7Block32CacheLength :
    (case7LookupBlock case7BlockCache 32).length = 92 := by decide

theorem case7BlockChunk32 : case7RangeCheck case7BlockOk 32 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 32 case7Block32CacheLength case7Block32Coordinates)

private theorem case7Block33FastCheck : case7BlockOk 33 = true :=
  case7FastBlock_sound 33 (by decide +kernel)

theorem case7Block33CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 4 = true :=
  case7Coordinates_of_block 33 0 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 33) 4 4 = true :=
  case7Coordinates_of_block 33 4 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 33) 8 4 = true :=
  case7Coordinates_of_block 33 8 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 33) 12 4 = true :=
  case7Coordinates_of_block 33 12 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 33) 16 4 = true :=
  case7Coordinates_of_block 33 16 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 33) 20 4 = true :=
  case7Coordinates_of_block 33 20 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 33) 24 4 = true :=
  case7Coordinates_of_block 33 24 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 33) 28 4 = true :=
  case7Coordinates_of_block 33 28 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 33) 32 4 = true :=
  case7Coordinates_of_block 33 32 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 33) 36 4 = true :=
  case7Coordinates_of_block 33 36 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 33) 40 4 = true :=
  case7Coordinates_of_block 33 40 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 33) 44 4 = true :=
  case7Coordinates_of_block 33 44 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 33) 48 4 = true :=
  case7Coordinates_of_block 33 48 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 33) 52 4 = true :=
  case7Coordinates_of_block 33 52 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 33) 56 4 = true :=
  case7Coordinates_of_block 33 56 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 33) 60 4 = true :=
  case7Coordinates_of_block 33 60 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 33) 64 4 = true :=
  case7Coordinates_of_block 33 64 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 33) 68 4 = true :=
  case7Coordinates_of_block 33 68 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 33) 72 4 = true :=
  case7Coordinates_of_block 33 72 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 33) 76 4 = true :=
  case7Coordinates_of_block 33 76 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 33) 80 4 = true :=
  case7Coordinates_of_block 33 80 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 33) 84 4 = true :=
  case7Coordinates_of_block 33 84 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 33) 88 4 = true :=
  case7Coordinates_of_block 33 88 4 case7Block33FastCheck (by decide)

theorem case7Block33CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 4 4 case7Block33CoordChunk0 case7Block33CoordChunk1

theorem case7Block33CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 8 4 case7Block33CoordinatesPrefix8 case7Block33CoordChunk2

theorem case7Block33CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 12 4 case7Block33CoordinatesPrefix12 case7Block33CoordChunk3

theorem case7Block33CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 16 4 case7Block33CoordinatesPrefix16 case7Block33CoordChunk4

theorem case7Block33CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 20 4 case7Block33CoordinatesPrefix20 case7Block33CoordChunk5

theorem case7Block33CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 24 4 case7Block33CoordinatesPrefix24 case7Block33CoordChunk6

theorem case7Block33CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 28 4 case7Block33CoordinatesPrefix28 case7Block33CoordChunk7

theorem case7Block33CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 32 4 case7Block33CoordinatesPrefix32 case7Block33CoordChunk8

theorem case7Block33CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 36 4 case7Block33CoordinatesPrefix36 case7Block33CoordChunk9

theorem case7Block33CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 40 4 case7Block33CoordinatesPrefix40 case7Block33CoordChunk10

theorem case7Block33CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 44 4 case7Block33CoordinatesPrefix44 case7Block33CoordChunk11

theorem case7Block33CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 48 4 case7Block33CoordinatesPrefix48 case7Block33CoordChunk12

theorem case7Block33CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 52 4 case7Block33CoordinatesPrefix52 case7Block33CoordChunk13

theorem case7Block33CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 56 4 case7Block33CoordinatesPrefix56 case7Block33CoordChunk14

theorem case7Block33CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 60 4 case7Block33CoordinatesPrefix60 case7Block33CoordChunk15

theorem case7Block33CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 64 4 case7Block33CoordinatesPrefix64 case7Block33CoordChunk16

theorem case7Block33CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 68 4 case7Block33CoordinatesPrefix68 case7Block33CoordChunk17

theorem case7Block33CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 72 4 case7Block33CoordinatesPrefix72 case7Block33CoordChunk18

theorem case7Block33CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 76 4 case7Block33CoordinatesPrefix76 case7Block33CoordChunk19

theorem case7Block33CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 80 4 case7Block33CoordinatesPrefix80 case7Block33CoordChunk20

theorem case7Block33CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 84 4 case7Block33CoordinatesPrefix84 case7Block33CoordChunk21

theorem case7Block33Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 33) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 33) 0 88 4 case7Block33CoordinatesPrefix88 case7Block33CoordChunk22

theorem case7Block33CacheLength :
    (case7LookupBlock case7BlockCache 33).length = 92 := by decide

theorem case7BlockChunk33 : case7RangeCheck case7BlockOk 33 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 33 case7Block33CacheLength case7Block33Coordinates)

private theorem case7Block34FastCheck : case7BlockOk 34 = true :=
  case7FastBlock_sound 34 (by decide +kernel)

theorem case7Block34CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 4 = true :=
  case7Coordinates_of_block 34 0 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 34) 4 4 = true :=
  case7Coordinates_of_block 34 4 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 34) 8 4 = true :=
  case7Coordinates_of_block 34 8 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 34) 12 4 = true :=
  case7Coordinates_of_block 34 12 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 34) 16 4 = true :=
  case7Coordinates_of_block 34 16 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 34) 20 4 = true :=
  case7Coordinates_of_block 34 20 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 34) 24 4 = true :=
  case7Coordinates_of_block 34 24 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 34) 28 4 = true :=
  case7Coordinates_of_block 34 28 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 34) 32 4 = true :=
  case7Coordinates_of_block 34 32 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 34) 36 4 = true :=
  case7Coordinates_of_block 34 36 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 34) 40 4 = true :=
  case7Coordinates_of_block 34 40 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 34) 44 4 = true :=
  case7Coordinates_of_block 34 44 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 34) 48 4 = true :=
  case7Coordinates_of_block 34 48 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 34) 52 4 = true :=
  case7Coordinates_of_block 34 52 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 34) 56 4 = true :=
  case7Coordinates_of_block 34 56 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 34) 60 4 = true :=
  case7Coordinates_of_block 34 60 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 34) 64 4 = true :=
  case7Coordinates_of_block 34 64 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 34) 68 4 = true :=
  case7Coordinates_of_block 34 68 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 34) 72 4 = true :=
  case7Coordinates_of_block 34 72 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 34) 76 4 = true :=
  case7Coordinates_of_block 34 76 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 34) 80 4 = true :=
  case7Coordinates_of_block 34 80 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 34) 84 4 = true :=
  case7Coordinates_of_block 34 84 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 34) 88 4 = true :=
  case7Coordinates_of_block 34 88 4 case7Block34FastCheck (by decide)

theorem case7Block34CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 4 4 case7Block34CoordChunk0 case7Block34CoordChunk1

theorem case7Block34CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 8 4 case7Block34CoordinatesPrefix8 case7Block34CoordChunk2

theorem case7Block34CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 12 4 case7Block34CoordinatesPrefix12 case7Block34CoordChunk3

theorem case7Block34CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 16 4 case7Block34CoordinatesPrefix16 case7Block34CoordChunk4

theorem case7Block34CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 20 4 case7Block34CoordinatesPrefix20 case7Block34CoordChunk5

theorem case7Block34CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 24 4 case7Block34CoordinatesPrefix24 case7Block34CoordChunk6

theorem case7Block34CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 28 4 case7Block34CoordinatesPrefix28 case7Block34CoordChunk7

theorem case7Block34CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 32 4 case7Block34CoordinatesPrefix32 case7Block34CoordChunk8

theorem case7Block34CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 36 4 case7Block34CoordinatesPrefix36 case7Block34CoordChunk9

theorem case7Block34CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 40 4 case7Block34CoordinatesPrefix40 case7Block34CoordChunk10

theorem case7Block34CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 44 4 case7Block34CoordinatesPrefix44 case7Block34CoordChunk11

theorem case7Block34CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 48 4 case7Block34CoordinatesPrefix48 case7Block34CoordChunk12

theorem case7Block34CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 52 4 case7Block34CoordinatesPrefix52 case7Block34CoordChunk13

theorem case7Block34CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 56 4 case7Block34CoordinatesPrefix56 case7Block34CoordChunk14

theorem case7Block34CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 60 4 case7Block34CoordinatesPrefix60 case7Block34CoordChunk15

theorem case7Block34CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 64 4 case7Block34CoordinatesPrefix64 case7Block34CoordChunk16

theorem case7Block34CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 68 4 case7Block34CoordinatesPrefix68 case7Block34CoordChunk17

theorem case7Block34CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 72 4 case7Block34CoordinatesPrefix72 case7Block34CoordChunk18

theorem case7Block34CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 76 4 case7Block34CoordinatesPrefix76 case7Block34CoordChunk19

theorem case7Block34CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 80 4 case7Block34CoordinatesPrefix80 case7Block34CoordChunk20

theorem case7Block34CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 84 4 case7Block34CoordinatesPrefix84 case7Block34CoordChunk21

theorem case7Block34Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 34) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 34) 0 88 4 case7Block34CoordinatesPrefix88 case7Block34CoordChunk22

theorem case7Block34CacheLength :
    (case7LookupBlock case7BlockCache 34).length = 92 := by decide

theorem case7BlockChunk34 : case7RangeCheck case7BlockOk 34 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 34 case7Block34CacheLength case7Block34Coordinates)

private theorem case7Block35FastCheck : case7BlockOk 35 = true :=
  case7FastBlock_sound 35 (by decide +kernel)

theorem case7Block35CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 4 = true :=
  case7Coordinates_of_block 35 0 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 35) 4 4 = true :=
  case7Coordinates_of_block 35 4 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 35) 8 4 = true :=
  case7Coordinates_of_block 35 8 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 35) 12 4 = true :=
  case7Coordinates_of_block 35 12 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 35) 16 4 = true :=
  case7Coordinates_of_block 35 16 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 35) 20 4 = true :=
  case7Coordinates_of_block 35 20 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 35) 24 4 = true :=
  case7Coordinates_of_block 35 24 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 35) 28 4 = true :=
  case7Coordinates_of_block 35 28 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 35) 32 4 = true :=
  case7Coordinates_of_block 35 32 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 35) 36 4 = true :=
  case7Coordinates_of_block 35 36 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 35) 40 4 = true :=
  case7Coordinates_of_block 35 40 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 35) 44 4 = true :=
  case7Coordinates_of_block 35 44 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 35) 48 4 = true :=
  case7Coordinates_of_block 35 48 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 35) 52 4 = true :=
  case7Coordinates_of_block 35 52 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 35) 56 4 = true :=
  case7Coordinates_of_block 35 56 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 35) 60 4 = true :=
  case7Coordinates_of_block 35 60 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 35) 64 4 = true :=
  case7Coordinates_of_block 35 64 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 35) 68 4 = true :=
  case7Coordinates_of_block 35 68 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 35) 72 4 = true :=
  case7Coordinates_of_block 35 72 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 35) 76 4 = true :=
  case7Coordinates_of_block 35 76 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 35) 80 4 = true :=
  case7Coordinates_of_block 35 80 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 35) 84 4 = true :=
  case7Coordinates_of_block 35 84 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 35) 88 4 = true :=
  case7Coordinates_of_block 35 88 4 case7Block35FastCheck (by decide)

theorem case7Block35CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 4 4 case7Block35CoordChunk0 case7Block35CoordChunk1

theorem case7Block35CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 8 4 case7Block35CoordinatesPrefix8 case7Block35CoordChunk2

theorem case7Block35CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 12 4 case7Block35CoordinatesPrefix12 case7Block35CoordChunk3

theorem case7Block35CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 16 4 case7Block35CoordinatesPrefix16 case7Block35CoordChunk4

theorem case7Block35CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 20 4 case7Block35CoordinatesPrefix20 case7Block35CoordChunk5

theorem case7Block35CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 24 4 case7Block35CoordinatesPrefix24 case7Block35CoordChunk6

theorem case7Block35CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 28 4 case7Block35CoordinatesPrefix28 case7Block35CoordChunk7

theorem case7Block35CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 32 4 case7Block35CoordinatesPrefix32 case7Block35CoordChunk8

theorem case7Block35CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 36 4 case7Block35CoordinatesPrefix36 case7Block35CoordChunk9

theorem case7Block35CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 40 4 case7Block35CoordinatesPrefix40 case7Block35CoordChunk10

theorem case7Block35CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 44 4 case7Block35CoordinatesPrefix44 case7Block35CoordChunk11

theorem case7Block35CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 48 4 case7Block35CoordinatesPrefix48 case7Block35CoordChunk12

theorem case7Block35CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 52 4 case7Block35CoordinatesPrefix52 case7Block35CoordChunk13

theorem case7Block35CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 56 4 case7Block35CoordinatesPrefix56 case7Block35CoordChunk14

theorem case7Block35CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 60 4 case7Block35CoordinatesPrefix60 case7Block35CoordChunk15

theorem case7Block35CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 64 4 case7Block35CoordinatesPrefix64 case7Block35CoordChunk16

theorem case7Block35CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 68 4 case7Block35CoordinatesPrefix68 case7Block35CoordChunk17

theorem case7Block35CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 72 4 case7Block35CoordinatesPrefix72 case7Block35CoordChunk18

theorem case7Block35CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 76 4 case7Block35CoordinatesPrefix76 case7Block35CoordChunk19

theorem case7Block35CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 80 4 case7Block35CoordinatesPrefix80 case7Block35CoordChunk20

theorem case7Block35CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 84 4 case7Block35CoordinatesPrefix84 case7Block35CoordChunk21

theorem case7Block35Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 35) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 35) 0 88 4 case7Block35CoordinatesPrefix88 case7Block35CoordChunk22

theorem case7Block35CacheLength :
    (case7LookupBlock case7BlockCache 35).length = 92 := by decide

theorem case7BlockChunk35 : case7RangeCheck case7BlockOk 35 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 35 case7Block35CacheLength case7Block35Coordinates)

private theorem case7Block36FastCheck : case7BlockOk 36 = true :=
  case7FastBlock_sound 36 (by decide +kernel)

theorem case7Block36CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 4 = true :=
  case7Coordinates_of_block 36 0 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 36) 4 4 = true :=
  case7Coordinates_of_block 36 4 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 36) 8 4 = true :=
  case7Coordinates_of_block 36 8 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 36) 12 4 = true :=
  case7Coordinates_of_block 36 12 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 36) 16 4 = true :=
  case7Coordinates_of_block 36 16 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 36) 20 4 = true :=
  case7Coordinates_of_block 36 20 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 36) 24 4 = true :=
  case7Coordinates_of_block 36 24 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 36) 28 4 = true :=
  case7Coordinates_of_block 36 28 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 36) 32 4 = true :=
  case7Coordinates_of_block 36 32 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 36) 36 4 = true :=
  case7Coordinates_of_block 36 36 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 36) 40 4 = true :=
  case7Coordinates_of_block 36 40 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 36) 44 4 = true :=
  case7Coordinates_of_block 36 44 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 36) 48 4 = true :=
  case7Coordinates_of_block 36 48 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 36) 52 4 = true :=
  case7Coordinates_of_block 36 52 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 36) 56 4 = true :=
  case7Coordinates_of_block 36 56 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 36) 60 4 = true :=
  case7Coordinates_of_block 36 60 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 36) 64 4 = true :=
  case7Coordinates_of_block 36 64 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 36) 68 4 = true :=
  case7Coordinates_of_block 36 68 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 36) 72 4 = true :=
  case7Coordinates_of_block 36 72 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 36) 76 4 = true :=
  case7Coordinates_of_block 36 76 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 36) 80 4 = true :=
  case7Coordinates_of_block 36 80 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 36) 84 4 = true :=
  case7Coordinates_of_block 36 84 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 36) 88 4 = true :=
  case7Coordinates_of_block 36 88 4 case7Block36FastCheck (by decide)

theorem case7Block36CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 4 4 case7Block36CoordChunk0 case7Block36CoordChunk1

theorem case7Block36CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 8 4 case7Block36CoordinatesPrefix8 case7Block36CoordChunk2

theorem case7Block36CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 12 4 case7Block36CoordinatesPrefix12 case7Block36CoordChunk3

theorem case7Block36CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 16 4 case7Block36CoordinatesPrefix16 case7Block36CoordChunk4

theorem case7Block36CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 20 4 case7Block36CoordinatesPrefix20 case7Block36CoordChunk5

theorem case7Block36CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 24 4 case7Block36CoordinatesPrefix24 case7Block36CoordChunk6

theorem case7Block36CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 28 4 case7Block36CoordinatesPrefix28 case7Block36CoordChunk7

theorem case7Block36CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 32 4 case7Block36CoordinatesPrefix32 case7Block36CoordChunk8

theorem case7Block36CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 36 4 case7Block36CoordinatesPrefix36 case7Block36CoordChunk9

theorem case7Block36CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 40 4 case7Block36CoordinatesPrefix40 case7Block36CoordChunk10

theorem case7Block36CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 44 4 case7Block36CoordinatesPrefix44 case7Block36CoordChunk11

theorem case7Block36CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 48 4 case7Block36CoordinatesPrefix48 case7Block36CoordChunk12

theorem case7Block36CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 52 4 case7Block36CoordinatesPrefix52 case7Block36CoordChunk13

theorem case7Block36CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 56 4 case7Block36CoordinatesPrefix56 case7Block36CoordChunk14

theorem case7Block36CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 60 4 case7Block36CoordinatesPrefix60 case7Block36CoordChunk15

theorem case7Block36CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 64 4 case7Block36CoordinatesPrefix64 case7Block36CoordChunk16

theorem case7Block36CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 68 4 case7Block36CoordinatesPrefix68 case7Block36CoordChunk17

theorem case7Block36CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 72 4 case7Block36CoordinatesPrefix72 case7Block36CoordChunk18

theorem case7Block36CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 76 4 case7Block36CoordinatesPrefix76 case7Block36CoordChunk19

theorem case7Block36CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 80 4 case7Block36CoordinatesPrefix80 case7Block36CoordChunk20

theorem case7Block36CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 84 4 case7Block36CoordinatesPrefix84 case7Block36CoordChunk21

theorem case7Block36Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 36) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 36) 0 88 4 case7Block36CoordinatesPrefix88 case7Block36CoordChunk22

theorem case7Block36CacheLength :
    (case7LookupBlock case7BlockCache 36).length = 92 := by decide

theorem case7BlockChunk36 : case7RangeCheck case7BlockOk 36 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 36 case7Block36CacheLength case7Block36Coordinates)

private theorem case7Block37FastCheck : case7BlockOk 37 = true :=
  case7FastBlock_sound 37 (by decide +kernel)

theorem case7Block37CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 4 = true :=
  case7Coordinates_of_block 37 0 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 37) 4 4 = true :=
  case7Coordinates_of_block 37 4 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 37) 8 4 = true :=
  case7Coordinates_of_block 37 8 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 37) 12 4 = true :=
  case7Coordinates_of_block 37 12 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 37) 16 4 = true :=
  case7Coordinates_of_block 37 16 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 37) 20 4 = true :=
  case7Coordinates_of_block 37 20 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 37) 24 4 = true :=
  case7Coordinates_of_block 37 24 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 37) 28 4 = true :=
  case7Coordinates_of_block 37 28 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 37) 32 4 = true :=
  case7Coordinates_of_block 37 32 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 37) 36 4 = true :=
  case7Coordinates_of_block 37 36 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 37) 40 4 = true :=
  case7Coordinates_of_block 37 40 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 37) 44 4 = true :=
  case7Coordinates_of_block 37 44 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 37) 48 4 = true :=
  case7Coordinates_of_block 37 48 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 37) 52 4 = true :=
  case7Coordinates_of_block 37 52 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 37) 56 4 = true :=
  case7Coordinates_of_block 37 56 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 37) 60 4 = true :=
  case7Coordinates_of_block 37 60 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 37) 64 4 = true :=
  case7Coordinates_of_block 37 64 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 37) 68 4 = true :=
  case7Coordinates_of_block 37 68 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 37) 72 4 = true :=
  case7Coordinates_of_block 37 72 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 37) 76 4 = true :=
  case7Coordinates_of_block 37 76 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 37) 80 4 = true :=
  case7Coordinates_of_block 37 80 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 37) 84 4 = true :=
  case7Coordinates_of_block 37 84 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 37) 88 4 = true :=
  case7Coordinates_of_block 37 88 4 case7Block37FastCheck (by decide)

theorem case7Block37CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 4 4 case7Block37CoordChunk0 case7Block37CoordChunk1

theorem case7Block37CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 8 4 case7Block37CoordinatesPrefix8 case7Block37CoordChunk2

theorem case7Block37CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 12 4 case7Block37CoordinatesPrefix12 case7Block37CoordChunk3

theorem case7Block37CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 16 4 case7Block37CoordinatesPrefix16 case7Block37CoordChunk4

theorem case7Block37CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 20 4 case7Block37CoordinatesPrefix20 case7Block37CoordChunk5

theorem case7Block37CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 24 4 case7Block37CoordinatesPrefix24 case7Block37CoordChunk6

theorem case7Block37CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 28 4 case7Block37CoordinatesPrefix28 case7Block37CoordChunk7

theorem case7Block37CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 32 4 case7Block37CoordinatesPrefix32 case7Block37CoordChunk8

theorem case7Block37CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 36 4 case7Block37CoordinatesPrefix36 case7Block37CoordChunk9

theorem case7Block37CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 40 4 case7Block37CoordinatesPrefix40 case7Block37CoordChunk10

theorem case7Block37CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 44 4 case7Block37CoordinatesPrefix44 case7Block37CoordChunk11

theorem case7Block37CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 48 4 case7Block37CoordinatesPrefix48 case7Block37CoordChunk12

theorem case7Block37CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 52 4 case7Block37CoordinatesPrefix52 case7Block37CoordChunk13

theorem case7Block37CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 56 4 case7Block37CoordinatesPrefix56 case7Block37CoordChunk14

theorem case7Block37CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 60 4 case7Block37CoordinatesPrefix60 case7Block37CoordChunk15

theorem case7Block37CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 64 4 case7Block37CoordinatesPrefix64 case7Block37CoordChunk16

theorem case7Block37CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 68 4 case7Block37CoordinatesPrefix68 case7Block37CoordChunk17

theorem case7Block37CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 72 4 case7Block37CoordinatesPrefix72 case7Block37CoordChunk18

theorem case7Block37CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 76 4 case7Block37CoordinatesPrefix76 case7Block37CoordChunk19

theorem case7Block37CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 80 4 case7Block37CoordinatesPrefix80 case7Block37CoordChunk20

theorem case7Block37CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 84 4 case7Block37CoordinatesPrefix84 case7Block37CoordChunk21

theorem case7Block37Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 37) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 37) 0 88 4 case7Block37CoordinatesPrefix88 case7Block37CoordChunk22

theorem case7Block37CacheLength :
    (case7LookupBlock case7BlockCache 37).length = 92 := by decide

theorem case7BlockChunk37 : case7RangeCheck case7BlockOk 37 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 37 case7Block37CacheLength case7Block37Coordinates)

private theorem case7Block38FastCheck : case7BlockOk 38 = true :=
  case7FastBlock_sound 38 (by decide +kernel)

theorem case7Block38CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 4 = true :=
  case7Coordinates_of_block 38 0 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 38) 4 4 = true :=
  case7Coordinates_of_block 38 4 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 38) 8 4 = true :=
  case7Coordinates_of_block 38 8 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 38) 12 4 = true :=
  case7Coordinates_of_block 38 12 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 38) 16 4 = true :=
  case7Coordinates_of_block 38 16 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 38) 20 4 = true :=
  case7Coordinates_of_block 38 20 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 38) 24 4 = true :=
  case7Coordinates_of_block 38 24 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 38) 28 4 = true :=
  case7Coordinates_of_block 38 28 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 38) 32 4 = true :=
  case7Coordinates_of_block 38 32 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 38) 36 4 = true :=
  case7Coordinates_of_block 38 36 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 38) 40 4 = true :=
  case7Coordinates_of_block 38 40 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 38) 44 4 = true :=
  case7Coordinates_of_block 38 44 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 38) 48 4 = true :=
  case7Coordinates_of_block 38 48 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 38) 52 4 = true :=
  case7Coordinates_of_block 38 52 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 38) 56 4 = true :=
  case7Coordinates_of_block 38 56 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 38) 60 4 = true :=
  case7Coordinates_of_block 38 60 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 38) 64 4 = true :=
  case7Coordinates_of_block 38 64 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 38) 68 4 = true :=
  case7Coordinates_of_block 38 68 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 38) 72 4 = true :=
  case7Coordinates_of_block 38 72 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 38) 76 4 = true :=
  case7Coordinates_of_block 38 76 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 38) 80 4 = true :=
  case7Coordinates_of_block 38 80 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 38) 84 4 = true :=
  case7Coordinates_of_block 38 84 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 38) 88 4 = true :=
  case7Coordinates_of_block 38 88 4 case7Block38FastCheck (by decide)

theorem case7Block38CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 4 4 case7Block38CoordChunk0 case7Block38CoordChunk1

theorem case7Block38CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 8 4 case7Block38CoordinatesPrefix8 case7Block38CoordChunk2

theorem case7Block38CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 12 4 case7Block38CoordinatesPrefix12 case7Block38CoordChunk3

theorem case7Block38CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 16 4 case7Block38CoordinatesPrefix16 case7Block38CoordChunk4

theorem case7Block38CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 20 4 case7Block38CoordinatesPrefix20 case7Block38CoordChunk5

theorem case7Block38CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 24 4 case7Block38CoordinatesPrefix24 case7Block38CoordChunk6

theorem case7Block38CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 28 4 case7Block38CoordinatesPrefix28 case7Block38CoordChunk7

theorem case7Block38CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 32 4 case7Block38CoordinatesPrefix32 case7Block38CoordChunk8

theorem case7Block38CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 36 4 case7Block38CoordinatesPrefix36 case7Block38CoordChunk9

theorem case7Block38CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 40 4 case7Block38CoordinatesPrefix40 case7Block38CoordChunk10

theorem case7Block38CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 44 4 case7Block38CoordinatesPrefix44 case7Block38CoordChunk11

theorem case7Block38CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 48 4 case7Block38CoordinatesPrefix48 case7Block38CoordChunk12

theorem case7Block38CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 52 4 case7Block38CoordinatesPrefix52 case7Block38CoordChunk13

theorem case7Block38CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 56 4 case7Block38CoordinatesPrefix56 case7Block38CoordChunk14

theorem case7Block38CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 60 4 case7Block38CoordinatesPrefix60 case7Block38CoordChunk15

theorem case7Block38CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 64 4 case7Block38CoordinatesPrefix64 case7Block38CoordChunk16

theorem case7Block38CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 68 4 case7Block38CoordinatesPrefix68 case7Block38CoordChunk17

theorem case7Block38CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 72 4 case7Block38CoordinatesPrefix72 case7Block38CoordChunk18

theorem case7Block38CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 76 4 case7Block38CoordinatesPrefix76 case7Block38CoordChunk19

theorem case7Block38CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 80 4 case7Block38CoordinatesPrefix80 case7Block38CoordChunk20

theorem case7Block38CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 84 4 case7Block38CoordinatesPrefix84 case7Block38CoordChunk21

theorem case7Block38Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 38) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 38) 0 88 4 case7Block38CoordinatesPrefix88 case7Block38CoordChunk22

theorem case7Block38CacheLength :
    (case7LookupBlock case7BlockCache 38).length = 92 := by decide

theorem case7BlockChunk38 : case7RangeCheck case7BlockOk 38 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 38 case7Block38CacheLength case7Block38Coordinates)

private theorem case7Block39FastCheck : case7BlockOk 39 = true :=
  case7FastBlock_sound 39 (by decide +kernel)

theorem case7Block39CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 4 = true :=
  case7Coordinates_of_block 39 0 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 39) 4 4 = true :=
  case7Coordinates_of_block 39 4 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 39) 8 4 = true :=
  case7Coordinates_of_block 39 8 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 39) 12 4 = true :=
  case7Coordinates_of_block 39 12 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 39) 16 4 = true :=
  case7Coordinates_of_block 39 16 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 39) 20 4 = true :=
  case7Coordinates_of_block 39 20 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 39) 24 4 = true :=
  case7Coordinates_of_block 39 24 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 39) 28 4 = true :=
  case7Coordinates_of_block 39 28 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 39) 32 4 = true :=
  case7Coordinates_of_block 39 32 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 39) 36 4 = true :=
  case7Coordinates_of_block 39 36 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 39) 40 4 = true :=
  case7Coordinates_of_block 39 40 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 39) 44 4 = true :=
  case7Coordinates_of_block 39 44 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 39) 48 4 = true :=
  case7Coordinates_of_block 39 48 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 39) 52 4 = true :=
  case7Coordinates_of_block 39 52 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 39) 56 4 = true :=
  case7Coordinates_of_block 39 56 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 39) 60 4 = true :=
  case7Coordinates_of_block 39 60 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 39) 64 4 = true :=
  case7Coordinates_of_block 39 64 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 39) 68 4 = true :=
  case7Coordinates_of_block 39 68 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 39) 72 4 = true :=
  case7Coordinates_of_block 39 72 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 39) 76 4 = true :=
  case7Coordinates_of_block 39 76 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 39) 80 4 = true :=
  case7Coordinates_of_block 39 80 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 39) 84 4 = true :=
  case7Coordinates_of_block 39 84 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 39) 88 4 = true :=
  case7Coordinates_of_block 39 88 4 case7Block39FastCheck (by decide)

theorem case7Block39CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 4 4 case7Block39CoordChunk0 case7Block39CoordChunk1

theorem case7Block39CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 8 4 case7Block39CoordinatesPrefix8 case7Block39CoordChunk2

theorem case7Block39CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 12 4 case7Block39CoordinatesPrefix12 case7Block39CoordChunk3

theorem case7Block39CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 16 4 case7Block39CoordinatesPrefix16 case7Block39CoordChunk4

theorem case7Block39CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 20 4 case7Block39CoordinatesPrefix20 case7Block39CoordChunk5

theorem case7Block39CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 24 4 case7Block39CoordinatesPrefix24 case7Block39CoordChunk6

theorem case7Block39CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 28 4 case7Block39CoordinatesPrefix28 case7Block39CoordChunk7

theorem case7Block39CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 32 4 case7Block39CoordinatesPrefix32 case7Block39CoordChunk8

theorem case7Block39CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 36 4 case7Block39CoordinatesPrefix36 case7Block39CoordChunk9

theorem case7Block39CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 40 4 case7Block39CoordinatesPrefix40 case7Block39CoordChunk10

theorem case7Block39CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 44 4 case7Block39CoordinatesPrefix44 case7Block39CoordChunk11

theorem case7Block39CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 48 4 case7Block39CoordinatesPrefix48 case7Block39CoordChunk12

theorem case7Block39CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 52 4 case7Block39CoordinatesPrefix52 case7Block39CoordChunk13

theorem case7Block39CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 56 4 case7Block39CoordinatesPrefix56 case7Block39CoordChunk14

theorem case7Block39CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 60 4 case7Block39CoordinatesPrefix60 case7Block39CoordChunk15

theorem case7Block39CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 64 4 case7Block39CoordinatesPrefix64 case7Block39CoordChunk16

theorem case7Block39CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 68 4 case7Block39CoordinatesPrefix68 case7Block39CoordChunk17

theorem case7Block39CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 72 4 case7Block39CoordinatesPrefix72 case7Block39CoordChunk18

theorem case7Block39CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 76 4 case7Block39CoordinatesPrefix76 case7Block39CoordChunk19

theorem case7Block39CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 80 4 case7Block39CoordinatesPrefix80 case7Block39CoordChunk20

theorem case7Block39CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 84 4 case7Block39CoordinatesPrefix84 case7Block39CoordChunk21

theorem case7Block39Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 39) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 39) 0 88 4 case7Block39CoordinatesPrefix88 case7Block39CoordChunk22

theorem case7Block39CacheLength :
    (case7LookupBlock case7BlockCache 39).length = 92 := by decide

theorem case7BlockChunk39 : case7RangeCheck case7BlockOk 39 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 39 case7Block39CacheLength case7Block39Coordinates)

end Conjectures.Erdos.P931.FourThree
