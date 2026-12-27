module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block100FastCheck : case7BlockOk 100 = true :=
  case7FastBlock_sound 100 (by decide +kernel)

theorem case7Block100CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 4 = true :=
  case7Coordinates_of_block 100 0 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 100) 4 4 = true :=
  case7Coordinates_of_block 100 4 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 100) 8 4 = true :=
  case7Coordinates_of_block 100 8 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 100) 12 4 = true :=
  case7Coordinates_of_block 100 12 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 100) 16 4 = true :=
  case7Coordinates_of_block 100 16 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 100) 20 4 = true :=
  case7Coordinates_of_block 100 20 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 100) 24 4 = true :=
  case7Coordinates_of_block 100 24 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 100) 28 4 = true :=
  case7Coordinates_of_block 100 28 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 100) 32 4 = true :=
  case7Coordinates_of_block 100 32 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 100) 36 4 = true :=
  case7Coordinates_of_block 100 36 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 100) 40 4 = true :=
  case7Coordinates_of_block 100 40 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 100) 44 4 = true :=
  case7Coordinates_of_block 100 44 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 100) 48 4 = true :=
  case7Coordinates_of_block 100 48 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 100) 52 4 = true :=
  case7Coordinates_of_block 100 52 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 100) 56 4 = true :=
  case7Coordinates_of_block 100 56 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 100) 60 4 = true :=
  case7Coordinates_of_block 100 60 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 100) 64 4 = true :=
  case7Coordinates_of_block 100 64 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 100) 68 4 = true :=
  case7Coordinates_of_block 100 68 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 100) 72 4 = true :=
  case7Coordinates_of_block 100 72 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 100) 76 4 = true :=
  case7Coordinates_of_block 100 76 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 100) 80 4 = true :=
  case7Coordinates_of_block 100 80 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 100) 84 4 = true :=
  case7Coordinates_of_block 100 84 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 100) 88 4 = true :=
  case7Coordinates_of_block 100 88 4 case7Block100FastCheck (by decide)

theorem case7Block100CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 4 4 case7Block100CoordChunk0 case7Block100CoordChunk1

theorem case7Block100CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 8 4 case7Block100CoordinatesPrefix8 case7Block100CoordChunk2

theorem case7Block100CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 12 4 case7Block100CoordinatesPrefix12 case7Block100CoordChunk3

theorem case7Block100CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 16 4 case7Block100CoordinatesPrefix16 case7Block100CoordChunk4

theorem case7Block100CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 20 4 case7Block100CoordinatesPrefix20 case7Block100CoordChunk5

theorem case7Block100CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 24 4 case7Block100CoordinatesPrefix24 case7Block100CoordChunk6

theorem case7Block100CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 28 4 case7Block100CoordinatesPrefix28 case7Block100CoordChunk7

theorem case7Block100CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 32 4 case7Block100CoordinatesPrefix32 case7Block100CoordChunk8

theorem case7Block100CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 36 4 case7Block100CoordinatesPrefix36 case7Block100CoordChunk9

theorem case7Block100CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 40 4 case7Block100CoordinatesPrefix40 case7Block100CoordChunk10

theorem case7Block100CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 44 4 case7Block100CoordinatesPrefix44 case7Block100CoordChunk11

theorem case7Block100CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 48 4 case7Block100CoordinatesPrefix48 case7Block100CoordChunk12

theorem case7Block100CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 52 4 case7Block100CoordinatesPrefix52 case7Block100CoordChunk13

theorem case7Block100CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 56 4 case7Block100CoordinatesPrefix56 case7Block100CoordChunk14

theorem case7Block100CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 60 4 case7Block100CoordinatesPrefix60 case7Block100CoordChunk15

theorem case7Block100CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 64 4 case7Block100CoordinatesPrefix64 case7Block100CoordChunk16

theorem case7Block100CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 68 4 case7Block100CoordinatesPrefix68 case7Block100CoordChunk17

theorem case7Block100CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 72 4 case7Block100CoordinatesPrefix72 case7Block100CoordChunk18

theorem case7Block100CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 76 4 case7Block100CoordinatesPrefix76 case7Block100CoordChunk19

theorem case7Block100CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 80 4 case7Block100CoordinatesPrefix80 case7Block100CoordChunk20

theorem case7Block100CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 84 4 case7Block100CoordinatesPrefix84 case7Block100CoordChunk21

theorem case7Block100Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 100) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 100) 0 88 4 case7Block100CoordinatesPrefix88 case7Block100CoordChunk22

theorem case7Block100CacheLength :
    (case7LookupBlock case7BlockCache 100).length = 92 := by decide

theorem case7BlockChunk100 : case7RangeCheck case7BlockOk 100 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 100 case7Block100CacheLength case7Block100Coordinates)

private theorem case7Block101FastCheck : case7BlockOk 101 = true :=
  case7FastBlock_sound 101 (by decide +kernel)

theorem case7Block101CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 4 = true :=
  case7Coordinates_of_block 101 0 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 101) 4 4 = true :=
  case7Coordinates_of_block 101 4 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 101) 8 4 = true :=
  case7Coordinates_of_block 101 8 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 101) 12 4 = true :=
  case7Coordinates_of_block 101 12 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 101) 16 4 = true :=
  case7Coordinates_of_block 101 16 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 101) 20 4 = true :=
  case7Coordinates_of_block 101 20 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 101) 24 4 = true :=
  case7Coordinates_of_block 101 24 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 101) 28 4 = true :=
  case7Coordinates_of_block 101 28 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 101) 32 4 = true :=
  case7Coordinates_of_block 101 32 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 101) 36 4 = true :=
  case7Coordinates_of_block 101 36 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 101) 40 4 = true :=
  case7Coordinates_of_block 101 40 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 101) 44 4 = true :=
  case7Coordinates_of_block 101 44 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 101) 48 4 = true :=
  case7Coordinates_of_block 101 48 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 101) 52 4 = true :=
  case7Coordinates_of_block 101 52 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 101) 56 4 = true :=
  case7Coordinates_of_block 101 56 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 101) 60 4 = true :=
  case7Coordinates_of_block 101 60 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 101) 64 4 = true :=
  case7Coordinates_of_block 101 64 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 101) 68 4 = true :=
  case7Coordinates_of_block 101 68 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 101) 72 4 = true :=
  case7Coordinates_of_block 101 72 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 101) 76 4 = true :=
  case7Coordinates_of_block 101 76 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 101) 80 4 = true :=
  case7Coordinates_of_block 101 80 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 101) 84 4 = true :=
  case7Coordinates_of_block 101 84 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 101) 88 4 = true :=
  case7Coordinates_of_block 101 88 4 case7Block101FastCheck (by decide)

theorem case7Block101CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 4 4 case7Block101CoordChunk0 case7Block101CoordChunk1

theorem case7Block101CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 8 4 case7Block101CoordinatesPrefix8 case7Block101CoordChunk2

theorem case7Block101CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 12 4 case7Block101CoordinatesPrefix12 case7Block101CoordChunk3

theorem case7Block101CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 16 4 case7Block101CoordinatesPrefix16 case7Block101CoordChunk4

theorem case7Block101CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 20 4 case7Block101CoordinatesPrefix20 case7Block101CoordChunk5

theorem case7Block101CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 24 4 case7Block101CoordinatesPrefix24 case7Block101CoordChunk6

theorem case7Block101CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 28 4 case7Block101CoordinatesPrefix28 case7Block101CoordChunk7

theorem case7Block101CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 32 4 case7Block101CoordinatesPrefix32 case7Block101CoordChunk8

theorem case7Block101CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 36 4 case7Block101CoordinatesPrefix36 case7Block101CoordChunk9

theorem case7Block101CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 40 4 case7Block101CoordinatesPrefix40 case7Block101CoordChunk10

theorem case7Block101CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 44 4 case7Block101CoordinatesPrefix44 case7Block101CoordChunk11

theorem case7Block101CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 48 4 case7Block101CoordinatesPrefix48 case7Block101CoordChunk12

theorem case7Block101CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 52 4 case7Block101CoordinatesPrefix52 case7Block101CoordChunk13

theorem case7Block101CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 56 4 case7Block101CoordinatesPrefix56 case7Block101CoordChunk14

theorem case7Block101CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 60 4 case7Block101CoordinatesPrefix60 case7Block101CoordChunk15

theorem case7Block101CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 64 4 case7Block101CoordinatesPrefix64 case7Block101CoordChunk16

theorem case7Block101CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 68 4 case7Block101CoordinatesPrefix68 case7Block101CoordChunk17

theorem case7Block101CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 72 4 case7Block101CoordinatesPrefix72 case7Block101CoordChunk18

theorem case7Block101CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 76 4 case7Block101CoordinatesPrefix76 case7Block101CoordChunk19

theorem case7Block101CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 80 4 case7Block101CoordinatesPrefix80 case7Block101CoordChunk20

theorem case7Block101CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 84 4 case7Block101CoordinatesPrefix84 case7Block101CoordChunk21

theorem case7Block101Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 101) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 101) 0 88 4 case7Block101CoordinatesPrefix88 case7Block101CoordChunk22

theorem case7Block101CacheLength :
    (case7LookupBlock case7BlockCache 101).length = 92 := by decide

theorem case7BlockChunk101 : case7RangeCheck case7BlockOk 101 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 101 case7Block101CacheLength case7Block101Coordinates)

private theorem case7Block102FastCheck : case7BlockOk 102 = true :=
  case7FastBlock_sound 102 (by decide +kernel)

theorem case7Block102CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 4 = true :=
  case7Coordinates_of_block 102 0 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 102) 4 4 = true :=
  case7Coordinates_of_block 102 4 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 102) 8 4 = true :=
  case7Coordinates_of_block 102 8 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 102) 12 4 = true :=
  case7Coordinates_of_block 102 12 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 102) 16 4 = true :=
  case7Coordinates_of_block 102 16 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 102) 20 4 = true :=
  case7Coordinates_of_block 102 20 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 102) 24 4 = true :=
  case7Coordinates_of_block 102 24 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 102) 28 4 = true :=
  case7Coordinates_of_block 102 28 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 102) 32 4 = true :=
  case7Coordinates_of_block 102 32 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 102) 36 4 = true :=
  case7Coordinates_of_block 102 36 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 102) 40 4 = true :=
  case7Coordinates_of_block 102 40 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 102) 44 4 = true :=
  case7Coordinates_of_block 102 44 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 102) 48 4 = true :=
  case7Coordinates_of_block 102 48 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 102) 52 4 = true :=
  case7Coordinates_of_block 102 52 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 102) 56 4 = true :=
  case7Coordinates_of_block 102 56 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 102) 60 4 = true :=
  case7Coordinates_of_block 102 60 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 102) 64 4 = true :=
  case7Coordinates_of_block 102 64 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 102) 68 4 = true :=
  case7Coordinates_of_block 102 68 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 102) 72 4 = true :=
  case7Coordinates_of_block 102 72 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 102) 76 4 = true :=
  case7Coordinates_of_block 102 76 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 102) 80 4 = true :=
  case7Coordinates_of_block 102 80 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 102) 84 4 = true :=
  case7Coordinates_of_block 102 84 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 102) 88 4 = true :=
  case7Coordinates_of_block 102 88 4 case7Block102FastCheck (by decide)

theorem case7Block102CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 4 4 case7Block102CoordChunk0 case7Block102CoordChunk1

theorem case7Block102CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 8 4 case7Block102CoordinatesPrefix8 case7Block102CoordChunk2

theorem case7Block102CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 12 4 case7Block102CoordinatesPrefix12 case7Block102CoordChunk3

theorem case7Block102CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 16 4 case7Block102CoordinatesPrefix16 case7Block102CoordChunk4

theorem case7Block102CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 20 4 case7Block102CoordinatesPrefix20 case7Block102CoordChunk5

theorem case7Block102CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 24 4 case7Block102CoordinatesPrefix24 case7Block102CoordChunk6

theorem case7Block102CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 28 4 case7Block102CoordinatesPrefix28 case7Block102CoordChunk7

theorem case7Block102CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 32 4 case7Block102CoordinatesPrefix32 case7Block102CoordChunk8

theorem case7Block102CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 36 4 case7Block102CoordinatesPrefix36 case7Block102CoordChunk9

theorem case7Block102CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 40 4 case7Block102CoordinatesPrefix40 case7Block102CoordChunk10

theorem case7Block102CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 44 4 case7Block102CoordinatesPrefix44 case7Block102CoordChunk11

theorem case7Block102CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 48 4 case7Block102CoordinatesPrefix48 case7Block102CoordChunk12

theorem case7Block102CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 52 4 case7Block102CoordinatesPrefix52 case7Block102CoordChunk13

theorem case7Block102CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 56 4 case7Block102CoordinatesPrefix56 case7Block102CoordChunk14

theorem case7Block102CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 60 4 case7Block102CoordinatesPrefix60 case7Block102CoordChunk15

theorem case7Block102CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 64 4 case7Block102CoordinatesPrefix64 case7Block102CoordChunk16

theorem case7Block102CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 68 4 case7Block102CoordinatesPrefix68 case7Block102CoordChunk17

theorem case7Block102CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 72 4 case7Block102CoordinatesPrefix72 case7Block102CoordChunk18

theorem case7Block102CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 76 4 case7Block102CoordinatesPrefix76 case7Block102CoordChunk19

theorem case7Block102CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 80 4 case7Block102CoordinatesPrefix80 case7Block102CoordChunk20

theorem case7Block102CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 84 4 case7Block102CoordinatesPrefix84 case7Block102CoordChunk21

theorem case7Block102Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 102) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 102) 0 88 4 case7Block102CoordinatesPrefix88 case7Block102CoordChunk22

theorem case7Block102CacheLength :
    (case7LookupBlock case7BlockCache 102).length = 92 := by decide

theorem case7BlockChunk102 : case7RangeCheck case7BlockOk 102 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 102 case7Block102CacheLength case7Block102Coordinates)

private theorem case7Block103FastCheck : case7BlockOk 103 = true :=
  case7FastBlock_sound 103 (by decide +kernel)

theorem case7Block103CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 4 = true :=
  case7Coordinates_of_block 103 0 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 103) 4 4 = true :=
  case7Coordinates_of_block 103 4 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 103) 8 4 = true :=
  case7Coordinates_of_block 103 8 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 103) 12 4 = true :=
  case7Coordinates_of_block 103 12 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 103) 16 4 = true :=
  case7Coordinates_of_block 103 16 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 103) 20 4 = true :=
  case7Coordinates_of_block 103 20 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 103) 24 4 = true :=
  case7Coordinates_of_block 103 24 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 103) 28 4 = true :=
  case7Coordinates_of_block 103 28 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 103) 32 4 = true :=
  case7Coordinates_of_block 103 32 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 103) 36 4 = true :=
  case7Coordinates_of_block 103 36 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 103) 40 4 = true :=
  case7Coordinates_of_block 103 40 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 103) 44 4 = true :=
  case7Coordinates_of_block 103 44 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 103) 48 4 = true :=
  case7Coordinates_of_block 103 48 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 103) 52 4 = true :=
  case7Coordinates_of_block 103 52 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 103) 56 4 = true :=
  case7Coordinates_of_block 103 56 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 103) 60 4 = true :=
  case7Coordinates_of_block 103 60 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 103) 64 4 = true :=
  case7Coordinates_of_block 103 64 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 103) 68 4 = true :=
  case7Coordinates_of_block 103 68 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 103) 72 4 = true :=
  case7Coordinates_of_block 103 72 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 103) 76 4 = true :=
  case7Coordinates_of_block 103 76 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 103) 80 4 = true :=
  case7Coordinates_of_block 103 80 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 103) 84 4 = true :=
  case7Coordinates_of_block 103 84 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 103) 88 4 = true :=
  case7Coordinates_of_block 103 88 4 case7Block103FastCheck (by decide)

theorem case7Block103CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 4 4 case7Block103CoordChunk0 case7Block103CoordChunk1

theorem case7Block103CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 8 4 case7Block103CoordinatesPrefix8 case7Block103CoordChunk2

theorem case7Block103CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 12 4 case7Block103CoordinatesPrefix12 case7Block103CoordChunk3

theorem case7Block103CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 16 4 case7Block103CoordinatesPrefix16 case7Block103CoordChunk4

theorem case7Block103CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 20 4 case7Block103CoordinatesPrefix20 case7Block103CoordChunk5

theorem case7Block103CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 24 4 case7Block103CoordinatesPrefix24 case7Block103CoordChunk6

theorem case7Block103CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 28 4 case7Block103CoordinatesPrefix28 case7Block103CoordChunk7

theorem case7Block103CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 32 4 case7Block103CoordinatesPrefix32 case7Block103CoordChunk8

theorem case7Block103CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 36 4 case7Block103CoordinatesPrefix36 case7Block103CoordChunk9

theorem case7Block103CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 40 4 case7Block103CoordinatesPrefix40 case7Block103CoordChunk10

theorem case7Block103CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 44 4 case7Block103CoordinatesPrefix44 case7Block103CoordChunk11

theorem case7Block103CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 48 4 case7Block103CoordinatesPrefix48 case7Block103CoordChunk12

theorem case7Block103CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 52 4 case7Block103CoordinatesPrefix52 case7Block103CoordChunk13

theorem case7Block103CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 56 4 case7Block103CoordinatesPrefix56 case7Block103CoordChunk14

theorem case7Block103CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 60 4 case7Block103CoordinatesPrefix60 case7Block103CoordChunk15

theorem case7Block103CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 64 4 case7Block103CoordinatesPrefix64 case7Block103CoordChunk16

theorem case7Block103CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 68 4 case7Block103CoordinatesPrefix68 case7Block103CoordChunk17

theorem case7Block103CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 72 4 case7Block103CoordinatesPrefix72 case7Block103CoordChunk18

theorem case7Block103CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 76 4 case7Block103CoordinatesPrefix76 case7Block103CoordChunk19

theorem case7Block103CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 80 4 case7Block103CoordinatesPrefix80 case7Block103CoordChunk20

theorem case7Block103CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 84 4 case7Block103CoordinatesPrefix84 case7Block103CoordChunk21

theorem case7Block103Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 103) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 103) 0 88 4 case7Block103CoordinatesPrefix88 case7Block103CoordChunk22

theorem case7Block103CacheLength :
    (case7LookupBlock case7BlockCache 103).length = 92 := by decide

theorem case7BlockChunk103 : case7RangeCheck case7BlockOk 103 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 103 case7Block103CacheLength case7Block103Coordinates)

private theorem case7Block104FastCheck : case7BlockOk 104 = true :=
  case7FastBlock_sound 104 (by decide +kernel)

theorem case7Block104CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 4 = true :=
  case7Coordinates_of_block 104 0 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 104) 4 4 = true :=
  case7Coordinates_of_block 104 4 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 104) 8 4 = true :=
  case7Coordinates_of_block 104 8 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 104) 12 4 = true :=
  case7Coordinates_of_block 104 12 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 104) 16 4 = true :=
  case7Coordinates_of_block 104 16 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 104) 20 4 = true :=
  case7Coordinates_of_block 104 20 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 104) 24 4 = true :=
  case7Coordinates_of_block 104 24 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 104) 28 4 = true :=
  case7Coordinates_of_block 104 28 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 104) 32 4 = true :=
  case7Coordinates_of_block 104 32 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 104) 36 4 = true :=
  case7Coordinates_of_block 104 36 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 104) 40 4 = true :=
  case7Coordinates_of_block 104 40 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 104) 44 4 = true :=
  case7Coordinates_of_block 104 44 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 104) 48 4 = true :=
  case7Coordinates_of_block 104 48 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 104) 52 4 = true :=
  case7Coordinates_of_block 104 52 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 104) 56 4 = true :=
  case7Coordinates_of_block 104 56 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 104) 60 4 = true :=
  case7Coordinates_of_block 104 60 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 104) 64 4 = true :=
  case7Coordinates_of_block 104 64 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 104) 68 4 = true :=
  case7Coordinates_of_block 104 68 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 104) 72 4 = true :=
  case7Coordinates_of_block 104 72 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 104) 76 4 = true :=
  case7Coordinates_of_block 104 76 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 104) 80 4 = true :=
  case7Coordinates_of_block 104 80 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 104) 84 4 = true :=
  case7Coordinates_of_block 104 84 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 104) 88 4 = true :=
  case7Coordinates_of_block 104 88 4 case7Block104FastCheck (by decide)

theorem case7Block104CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 4 4 case7Block104CoordChunk0 case7Block104CoordChunk1

theorem case7Block104CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 8 4 case7Block104CoordinatesPrefix8 case7Block104CoordChunk2

theorem case7Block104CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 12 4 case7Block104CoordinatesPrefix12 case7Block104CoordChunk3

theorem case7Block104CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 16 4 case7Block104CoordinatesPrefix16 case7Block104CoordChunk4

theorem case7Block104CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 20 4 case7Block104CoordinatesPrefix20 case7Block104CoordChunk5

theorem case7Block104CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 24 4 case7Block104CoordinatesPrefix24 case7Block104CoordChunk6

theorem case7Block104CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 28 4 case7Block104CoordinatesPrefix28 case7Block104CoordChunk7

theorem case7Block104CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 32 4 case7Block104CoordinatesPrefix32 case7Block104CoordChunk8

theorem case7Block104CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 36 4 case7Block104CoordinatesPrefix36 case7Block104CoordChunk9

theorem case7Block104CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 40 4 case7Block104CoordinatesPrefix40 case7Block104CoordChunk10

theorem case7Block104CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 44 4 case7Block104CoordinatesPrefix44 case7Block104CoordChunk11

theorem case7Block104CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 48 4 case7Block104CoordinatesPrefix48 case7Block104CoordChunk12

theorem case7Block104CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 52 4 case7Block104CoordinatesPrefix52 case7Block104CoordChunk13

theorem case7Block104CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 56 4 case7Block104CoordinatesPrefix56 case7Block104CoordChunk14

theorem case7Block104CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 60 4 case7Block104CoordinatesPrefix60 case7Block104CoordChunk15

theorem case7Block104CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 64 4 case7Block104CoordinatesPrefix64 case7Block104CoordChunk16

theorem case7Block104CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 68 4 case7Block104CoordinatesPrefix68 case7Block104CoordChunk17

theorem case7Block104CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 72 4 case7Block104CoordinatesPrefix72 case7Block104CoordChunk18

theorem case7Block104CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 76 4 case7Block104CoordinatesPrefix76 case7Block104CoordChunk19

theorem case7Block104CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 80 4 case7Block104CoordinatesPrefix80 case7Block104CoordChunk20

theorem case7Block104CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 84 4 case7Block104CoordinatesPrefix84 case7Block104CoordChunk21

theorem case7Block104Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 104) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 104) 0 88 4 case7Block104CoordinatesPrefix88 case7Block104CoordChunk22

theorem case7Block104CacheLength :
    (case7LookupBlock case7BlockCache 104).length = 92 := by decide

theorem case7BlockChunk104 : case7RangeCheck case7BlockOk 104 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 104 case7Block104CacheLength case7Block104Coordinates)

private theorem case7Block105FastCheck : case7BlockOk 105 = true :=
  case7FastBlock_sound 105 (by decide +kernel)

theorem case7Block105CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 4 = true :=
  case7Coordinates_of_block 105 0 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 105) 4 4 = true :=
  case7Coordinates_of_block 105 4 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 105) 8 4 = true :=
  case7Coordinates_of_block 105 8 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 105) 12 4 = true :=
  case7Coordinates_of_block 105 12 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 105) 16 4 = true :=
  case7Coordinates_of_block 105 16 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 105) 20 4 = true :=
  case7Coordinates_of_block 105 20 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 105) 24 4 = true :=
  case7Coordinates_of_block 105 24 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 105) 28 4 = true :=
  case7Coordinates_of_block 105 28 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 105) 32 4 = true :=
  case7Coordinates_of_block 105 32 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 105) 36 4 = true :=
  case7Coordinates_of_block 105 36 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 105) 40 4 = true :=
  case7Coordinates_of_block 105 40 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 105) 44 4 = true :=
  case7Coordinates_of_block 105 44 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 105) 48 4 = true :=
  case7Coordinates_of_block 105 48 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 105) 52 4 = true :=
  case7Coordinates_of_block 105 52 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 105) 56 4 = true :=
  case7Coordinates_of_block 105 56 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 105) 60 4 = true :=
  case7Coordinates_of_block 105 60 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 105) 64 4 = true :=
  case7Coordinates_of_block 105 64 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 105) 68 4 = true :=
  case7Coordinates_of_block 105 68 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 105) 72 4 = true :=
  case7Coordinates_of_block 105 72 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 105) 76 4 = true :=
  case7Coordinates_of_block 105 76 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 105) 80 4 = true :=
  case7Coordinates_of_block 105 80 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 105) 84 4 = true :=
  case7Coordinates_of_block 105 84 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 105) 88 4 = true :=
  case7Coordinates_of_block 105 88 4 case7Block105FastCheck (by decide)

theorem case7Block105CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 4 4 case7Block105CoordChunk0 case7Block105CoordChunk1

theorem case7Block105CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 8 4 case7Block105CoordinatesPrefix8 case7Block105CoordChunk2

theorem case7Block105CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 12 4 case7Block105CoordinatesPrefix12 case7Block105CoordChunk3

theorem case7Block105CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 16 4 case7Block105CoordinatesPrefix16 case7Block105CoordChunk4

theorem case7Block105CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 20 4 case7Block105CoordinatesPrefix20 case7Block105CoordChunk5

theorem case7Block105CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 24 4 case7Block105CoordinatesPrefix24 case7Block105CoordChunk6

theorem case7Block105CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 28 4 case7Block105CoordinatesPrefix28 case7Block105CoordChunk7

theorem case7Block105CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 32 4 case7Block105CoordinatesPrefix32 case7Block105CoordChunk8

theorem case7Block105CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 36 4 case7Block105CoordinatesPrefix36 case7Block105CoordChunk9

theorem case7Block105CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 40 4 case7Block105CoordinatesPrefix40 case7Block105CoordChunk10

theorem case7Block105CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 44 4 case7Block105CoordinatesPrefix44 case7Block105CoordChunk11

theorem case7Block105CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 48 4 case7Block105CoordinatesPrefix48 case7Block105CoordChunk12

theorem case7Block105CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 52 4 case7Block105CoordinatesPrefix52 case7Block105CoordChunk13

theorem case7Block105CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 56 4 case7Block105CoordinatesPrefix56 case7Block105CoordChunk14

theorem case7Block105CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 60 4 case7Block105CoordinatesPrefix60 case7Block105CoordChunk15

theorem case7Block105CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 64 4 case7Block105CoordinatesPrefix64 case7Block105CoordChunk16

theorem case7Block105CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 68 4 case7Block105CoordinatesPrefix68 case7Block105CoordChunk17

theorem case7Block105CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 72 4 case7Block105CoordinatesPrefix72 case7Block105CoordChunk18

theorem case7Block105CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 76 4 case7Block105CoordinatesPrefix76 case7Block105CoordChunk19

theorem case7Block105CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 80 4 case7Block105CoordinatesPrefix80 case7Block105CoordChunk20

theorem case7Block105CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 84 4 case7Block105CoordinatesPrefix84 case7Block105CoordChunk21

theorem case7Block105Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 105) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 105) 0 88 4 case7Block105CoordinatesPrefix88 case7Block105CoordChunk22

theorem case7Block105CacheLength :
    (case7LookupBlock case7BlockCache 105).length = 92 := by decide

theorem case7BlockChunk105 : case7RangeCheck case7BlockOk 105 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 105 case7Block105CacheLength case7Block105Coordinates)

private theorem case7Block106FastCheck : case7BlockOk 106 = true :=
  case7FastBlock_sound 106 (by decide +kernel)

theorem case7Block106CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 4 = true :=
  case7Coordinates_of_block 106 0 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 106) 4 4 = true :=
  case7Coordinates_of_block 106 4 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 106) 8 4 = true :=
  case7Coordinates_of_block 106 8 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 106) 12 4 = true :=
  case7Coordinates_of_block 106 12 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 106) 16 4 = true :=
  case7Coordinates_of_block 106 16 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 106) 20 4 = true :=
  case7Coordinates_of_block 106 20 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 106) 24 4 = true :=
  case7Coordinates_of_block 106 24 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 106) 28 4 = true :=
  case7Coordinates_of_block 106 28 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 106) 32 4 = true :=
  case7Coordinates_of_block 106 32 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 106) 36 4 = true :=
  case7Coordinates_of_block 106 36 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 106) 40 4 = true :=
  case7Coordinates_of_block 106 40 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 106) 44 4 = true :=
  case7Coordinates_of_block 106 44 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 106) 48 4 = true :=
  case7Coordinates_of_block 106 48 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 106) 52 4 = true :=
  case7Coordinates_of_block 106 52 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 106) 56 4 = true :=
  case7Coordinates_of_block 106 56 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 106) 60 4 = true :=
  case7Coordinates_of_block 106 60 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 106) 64 4 = true :=
  case7Coordinates_of_block 106 64 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 106) 68 4 = true :=
  case7Coordinates_of_block 106 68 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 106) 72 4 = true :=
  case7Coordinates_of_block 106 72 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 106) 76 4 = true :=
  case7Coordinates_of_block 106 76 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 106) 80 4 = true :=
  case7Coordinates_of_block 106 80 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 106) 84 4 = true :=
  case7Coordinates_of_block 106 84 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 106) 88 4 = true :=
  case7Coordinates_of_block 106 88 4 case7Block106FastCheck (by decide)

theorem case7Block106CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 4 4 case7Block106CoordChunk0 case7Block106CoordChunk1

theorem case7Block106CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 8 4 case7Block106CoordinatesPrefix8 case7Block106CoordChunk2

theorem case7Block106CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 12 4 case7Block106CoordinatesPrefix12 case7Block106CoordChunk3

theorem case7Block106CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 16 4 case7Block106CoordinatesPrefix16 case7Block106CoordChunk4

theorem case7Block106CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 20 4 case7Block106CoordinatesPrefix20 case7Block106CoordChunk5

theorem case7Block106CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 24 4 case7Block106CoordinatesPrefix24 case7Block106CoordChunk6

theorem case7Block106CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 28 4 case7Block106CoordinatesPrefix28 case7Block106CoordChunk7

theorem case7Block106CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 32 4 case7Block106CoordinatesPrefix32 case7Block106CoordChunk8

theorem case7Block106CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 36 4 case7Block106CoordinatesPrefix36 case7Block106CoordChunk9

theorem case7Block106CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 40 4 case7Block106CoordinatesPrefix40 case7Block106CoordChunk10

theorem case7Block106CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 44 4 case7Block106CoordinatesPrefix44 case7Block106CoordChunk11

theorem case7Block106CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 48 4 case7Block106CoordinatesPrefix48 case7Block106CoordChunk12

theorem case7Block106CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 52 4 case7Block106CoordinatesPrefix52 case7Block106CoordChunk13

theorem case7Block106CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 56 4 case7Block106CoordinatesPrefix56 case7Block106CoordChunk14

theorem case7Block106CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 60 4 case7Block106CoordinatesPrefix60 case7Block106CoordChunk15

theorem case7Block106CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 64 4 case7Block106CoordinatesPrefix64 case7Block106CoordChunk16

theorem case7Block106CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 68 4 case7Block106CoordinatesPrefix68 case7Block106CoordChunk17

theorem case7Block106CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 72 4 case7Block106CoordinatesPrefix72 case7Block106CoordChunk18

theorem case7Block106CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 76 4 case7Block106CoordinatesPrefix76 case7Block106CoordChunk19

theorem case7Block106CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 80 4 case7Block106CoordinatesPrefix80 case7Block106CoordChunk20

theorem case7Block106CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 84 4 case7Block106CoordinatesPrefix84 case7Block106CoordChunk21

theorem case7Block106Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 106) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 106) 0 88 4 case7Block106CoordinatesPrefix88 case7Block106CoordChunk22

theorem case7Block106CacheLength :
    (case7LookupBlock case7BlockCache 106).length = 92 := by decide

theorem case7BlockChunk106 : case7RangeCheck case7BlockOk 106 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 106 case7Block106CacheLength case7Block106Coordinates)

private theorem case7Block107FastCheck : case7BlockOk 107 = true :=
  case7FastBlock_sound 107 (by decide +kernel)

theorem case7Block107CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 4 = true :=
  case7Coordinates_of_block 107 0 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 107) 4 4 = true :=
  case7Coordinates_of_block 107 4 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 107) 8 4 = true :=
  case7Coordinates_of_block 107 8 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 107) 12 4 = true :=
  case7Coordinates_of_block 107 12 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 107) 16 4 = true :=
  case7Coordinates_of_block 107 16 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 107) 20 4 = true :=
  case7Coordinates_of_block 107 20 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 107) 24 4 = true :=
  case7Coordinates_of_block 107 24 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 107) 28 4 = true :=
  case7Coordinates_of_block 107 28 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 107) 32 4 = true :=
  case7Coordinates_of_block 107 32 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 107) 36 4 = true :=
  case7Coordinates_of_block 107 36 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 107) 40 4 = true :=
  case7Coordinates_of_block 107 40 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 107) 44 4 = true :=
  case7Coordinates_of_block 107 44 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 107) 48 4 = true :=
  case7Coordinates_of_block 107 48 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 107) 52 4 = true :=
  case7Coordinates_of_block 107 52 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 107) 56 4 = true :=
  case7Coordinates_of_block 107 56 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 107) 60 4 = true :=
  case7Coordinates_of_block 107 60 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 107) 64 4 = true :=
  case7Coordinates_of_block 107 64 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 107) 68 4 = true :=
  case7Coordinates_of_block 107 68 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 107) 72 4 = true :=
  case7Coordinates_of_block 107 72 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 107) 76 4 = true :=
  case7Coordinates_of_block 107 76 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 107) 80 4 = true :=
  case7Coordinates_of_block 107 80 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 107) 84 4 = true :=
  case7Coordinates_of_block 107 84 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 107) 88 4 = true :=
  case7Coordinates_of_block 107 88 4 case7Block107FastCheck (by decide)

theorem case7Block107CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 4 4 case7Block107CoordChunk0 case7Block107CoordChunk1

theorem case7Block107CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 8 4 case7Block107CoordinatesPrefix8 case7Block107CoordChunk2

theorem case7Block107CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 12 4 case7Block107CoordinatesPrefix12 case7Block107CoordChunk3

theorem case7Block107CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 16 4 case7Block107CoordinatesPrefix16 case7Block107CoordChunk4

theorem case7Block107CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 20 4 case7Block107CoordinatesPrefix20 case7Block107CoordChunk5

theorem case7Block107CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 24 4 case7Block107CoordinatesPrefix24 case7Block107CoordChunk6

theorem case7Block107CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 28 4 case7Block107CoordinatesPrefix28 case7Block107CoordChunk7

theorem case7Block107CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 32 4 case7Block107CoordinatesPrefix32 case7Block107CoordChunk8

theorem case7Block107CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 36 4 case7Block107CoordinatesPrefix36 case7Block107CoordChunk9

theorem case7Block107CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 40 4 case7Block107CoordinatesPrefix40 case7Block107CoordChunk10

theorem case7Block107CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 44 4 case7Block107CoordinatesPrefix44 case7Block107CoordChunk11

theorem case7Block107CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 48 4 case7Block107CoordinatesPrefix48 case7Block107CoordChunk12

theorem case7Block107CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 52 4 case7Block107CoordinatesPrefix52 case7Block107CoordChunk13

theorem case7Block107CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 56 4 case7Block107CoordinatesPrefix56 case7Block107CoordChunk14

theorem case7Block107CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 60 4 case7Block107CoordinatesPrefix60 case7Block107CoordChunk15

theorem case7Block107CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 64 4 case7Block107CoordinatesPrefix64 case7Block107CoordChunk16

theorem case7Block107CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 68 4 case7Block107CoordinatesPrefix68 case7Block107CoordChunk17

theorem case7Block107CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 72 4 case7Block107CoordinatesPrefix72 case7Block107CoordChunk18

theorem case7Block107CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 76 4 case7Block107CoordinatesPrefix76 case7Block107CoordChunk19

theorem case7Block107CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 80 4 case7Block107CoordinatesPrefix80 case7Block107CoordChunk20

theorem case7Block107CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 84 4 case7Block107CoordinatesPrefix84 case7Block107CoordChunk21

theorem case7Block107Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 107) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 107) 0 88 4 case7Block107CoordinatesPrefix88 case7Block107CoordChunk22

theorem case7Block107CacheLength :
    (case7LookupBlock case7BlockCache 107).length = 92 := by decide

theorem case7BlockChunk107 : case7RangeCheck case7BlockOk 107 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 107 case7Block107CacheLength case7Block107Coordinates)

private theorem case7Block108FastCheck : case7BlockOk 108 = true :=
  case7FastBlock_sound 108 (by decide +kernel)

theorem case7Block108CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 4 = true :=
  case7Coordinates_of_block 108 0 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 108) 4 4 = true :=
  case7Coordinates_of_block 108 4 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 108) 8 4 = true :=
  case7Coordinates_of_block 108 8 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 108) 12 4 = true :=
  case7Coordinates_of_block 108 12 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 108) 16 4 = true :=
  case7Coordinates_of_block 108 16 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 108) 20 4 = true :=
  case7Coordinates_of_block 108 20 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 108) 24 4 = true :=
  case7Coordinates_of_block 108 24 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 108) 28 4 = true :=
  case7Coordinates_of_block 108 28 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 108) 32 4 = true :=
  case7Coordinates_of_block 108 32 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 108) 36 4 = true :=
  case7Coordinates_of_block 108 36 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 108) 40 4 = true :=
  case7Coordinates_of_block 108 40 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 108) 44 4 = true :=
  case7Coordinates_of_block 108 44 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 108) 48 4 = true :=
  case7Coordinates_of_block 108 48 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 108) 52 4 = true :=
  case7Coordinates_of_block 108 52 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 108) 56 4 = true :=
  case7Coordinates_of_block 108 56 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 108) 60 4 = true :=
  case7Coordinates_of_block 108 60 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 108) 64 4 = true :=
  case7Coordinates_of_block 108 64 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 108) 68 4 = true :=
  case7Coordinates_of_block 108 68 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 108) 72 4 = true :=
  case7Coordinates_of_block 108 72 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 108) 76 4 = true :=
  case7Coordinates_of_block 108 76 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 108) 80 4 = true :=
  case7Coordinates_of_block 108 80 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 108) 84 4 = true :=
  case7Coordinates_of_block 108 84 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 108) 88 4 = true :=
  case7Coordinates_of_block 108 88 4 case7Block108FastCheck (by decide)

theorem case7Block108CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 4 4 case7Block108CoordChunk0 case7Block108CoordChunk1

theorem case7Block108CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 8 4 case7Block108CoordinatesPrefix8 case7Block108CoordChunk2

theorem case7Block108CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 12 4 case7Block108CoordinatesPrefix12 case7Block108CoordChunk3

theorem case7Block108CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 16 4 case7Block108CoordinatesPrefix16 case7Block108CoordChunk4

theorem case7Block108CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 20 4 case7Block108CoordinatesPrefix20 case7Block108CoordChunk5

theorem case7Block108CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 24 4 case7Block108CoordinatesPrefix24 case7Block108CoordChunk6

theorem case7Block108CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 28 4 case7Block108CoordinatesPrefix28 case7Block108CoordChunk7

theorem case7Block108CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 32 4 case7Block108CoordinatesPrefix32 case7Block108CoordChunk8

theorem case7Block108CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 36 4 case7Block108CoordinatesPrefix36 case7Block108CoordChunk9

theorem case7Block108CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 40 4 case7Block108CoordinatesPrefix40 case7Block108CoordChunk10

theorem case7Block108CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 44 4 case7Block108CoordinatesPrefix44 case7Block108CoordChunk11

theorem case7Block108CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 48 4 case7Block108CoordinatesPrefix48 case7Block108CoordChunk12

theorem case7Block108CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 52 4 case7Block108CoordinatesPrefix52 case7Block108CoordChunk13

theorem case7Block108CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 56 4 case7Block108CoordinatesPrefix56 case7Block108CoordChunk14

theorem case7Block108CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 60 4 case7Block108CoordinatesPrefix60 case7Block108CoordChunk15

theorem case7Block108CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 64 4 case7Block108CoordinatesPrefix64 case7Block108CoordChunk16

theorem case7Block108CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 68 4 case7Block108CoordinatesPrefix68 case7Block108CoordChunk17

theorem case7Block108CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 72 4 case7Block108CoordinatesPrefix72 case7Block108CoordChunk18

theorem case7Block108CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 76 4 case7Block108CoordinatesPrefix76 case7Block108CoordChunk19

theorem case7Block108CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 80 4 case7Block108CoordinatesPrefix80 case7Block108CoordChunk20

theorem case7Block108CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 84 4 case7Block108CoordinatesPrefix84 case7Block108CoordChunk21

theorem case7Block108Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 108) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 108) 0 88 4 case7Block108CoordinatesPrefix88 case7Block108CoordChunk22

theorem case7Block108CacheLength :
    (case7LookupBlock case7BlockCache 108).length = 92 := by decide

theorem case7BlockChunk108 : case7RangeCheck case7BlockOk 108 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 108 case7Block108CacheLength case7Block108Coordinates)

private theorem case7Block109FastCheck : case7BlockOk 109 = true :=
  case7FastBlock_sound 109 (by decide +kernel)

theorem case7Block109CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 4 = true :=
  case7Coordinates_of_block 109 0 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 109) 4 4 = true :=
  case7Coordinates_of_block 109 4 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 109) 8 4 = true :=
  case7Coordinates_of_block 109 8 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 109) 12 4 = true :=
  case7Coordinates_of_block 109 12 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 109) 16 4 = true :=
  case7Coordinates_of_block 109 16 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 109) 20 4 = true :=
  case7Coordinates_of_block 109 20 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 109) 24 4 = true :=
  case7Coordinates_of_block 109 24 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 109) 28 4 = true :=
  case7Coordinates_of_block 109 28 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 109) 32 4 = true :=
  case7Coordinates_of_block 109 32 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 109) 36 4 = true :=
  case7Coordinates_of_block 109 36 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 109) 40 4 = true :=
  case7Coordinates_of_block 109 40 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 109) 44 4 = true :=
  case7Coordinates_of_block 109 44 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 109) 48 4 = true :=
  case7Coordinates_of_block 109 48 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 109) 52 4 = true :=
  case7Coordinates_of_block 109 52 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 109) 56 4 = true :=
  case7Coordinates_of_block 109 56 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 109) 60 4 = true :=
  case7Coordinates_of_block 109 60 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 109) 64 4 = true :=
  case7Coordinates_of_block 109 64 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 109) 68 4 = true :=
  case7Coordinates_of_block 109 68 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 109) 72 4 = true :=
  case7Coordinates_of_block 109 72 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 109) 76 4 = true :=
  case7Coordinates_of_block 109 76 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 109) 80 4 = true :=
  case7Coordinates_of_block 109 80 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 109) 84 4 = true :=
  case7Coordinates_of_block 109 84 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 109) 88 4 = true :=
  case7Coordinates_of_block 109 88 4 case7Block109FastCheck (by decide)

theorem case7Block109CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 4 4 case7Block109CoordChunk0 case7Block109CoordChunk1

theorem case7Block109CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 8 4 case7Block109CoordinatesPrefix8 case7Block109CoordChunk2

theorem case7Block109CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 12 4 case7Block109CoordinatesPrefix12 case7Block109CoordChunk3

theorem case7Block109CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 16 4 case7Block109CoordinatesPrefix16 case7Block109CoordChunk4

theorem case7Block109CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 20 4 case7Block109CoordinatesPrefix20 case7Block109CoordChunk5

theorem case7Block109CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 24 4 case7Block109CoordinatesPrefix24 case7Block109CoordChunk6

theorem case7Block109CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 28 4 case7Block109CoordinatesPrefix28 case7Block109CoordChunk7

theorem case7Block109CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 32 4 case7Block109CoordinatesPrefix32 case7Block109CoordChunk8

theorem case7Block109CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 36 4 case7Block109CoordinatesPrefix36 case7Block109CoordChunk9

theorem case7Block109CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 40 4 case7Block109CoordinatesPrefix40 case7Block109CoordChunk10

theorem case7Block109CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 44 4 case7Block109CoordinatesPrefix44 case7Block109CoordChunk11

theorem case7Block109CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 48 4 case7Block109CoordinatesPrefix48 case7Block109CoordChunk12

theorem case7Block109CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 52 4 case7Block109CoordinatesPrefix52 case7Block109CoordChunk13

theorem case7Block109CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 56 4 case7Block109CoordinatesPrefix56 case7Block109CoordChunk14

theorem case7Block109CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 60 4 case7Block109CoordinatesPrefix60 case7Block109CoordChunk15

theorem case7Block109CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 64 4 case7Block109CoordinatesPrefix64 case7Block109CoordChunk16

theorem case7Block109CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 68 4 case7Block109CoordinatesPrefix68 case7Block109CoordChunk17

theorem case7Block109CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 72 4 case7Block109CoordinatesPrefix72 case7Block109CoordChunk18

theorem case7Block109CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 76 4 case7Block109CoordinatesPrefix76 case7Block109CoordChunk19

theorem case7Block109CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 80 4 case7Block109CoordinatesPrefix80 case7Block109CoordChunk20

theorem case7Block109CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 84 4 case7Block109CoordinatesPrefix84 case7Block109CoordChunk21

theorem case7Block109Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 109) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 109) 0 88 4 case7Block109CoordinatesPrefix88 case7Block109CoordChunk22

theorem case7Block109CacheLength :
    (case7LookupBlock case7BlockCache 109).length = 92 := by decide

theorem case7BlockChunk109 : case7RangeCheck case7BlockOk 109 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 109 case7Block109CacheLength case7Block109Coordinates)

end Conjectures.Erdos.P931.FourThree
