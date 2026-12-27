module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block30FastCheck : case4BlockOk 30 = true :=
  case4FastBlock_sound 30 (by decide +kernel)

theorem case4Block30CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 4 = true :=
  case4Coordinates_of_block 30 0 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 30) 4 4 = true :=
  case4Coordinates_of_block 30 4 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 30) 8 4 = true :=
  case4Coordinates_of_block 30 8 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 30) 12 4 = true :=
  case4Coordinates_of_block 30 12 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 30) 16 4 = true :=
  case4Coordinates_of_block 30 16 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 30) 20 4 = true :=
  case4Coordinates_of_block 30 20 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 30) 24 4 = true :=
  case4Coordinates_of_block 30 24 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 30) 28 4 = true :=
  case4Coordinates_of_block 30 28 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 30) 32 4 = true :=
  case4Coordinates_of_block 30 32 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 30) 36 4 = true :=
  case4Coordinates_of_block 30 36 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 30) 40 4 = true :=
  case4Coordinates_of_block 30 40 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 30) 44 4 = true :=
  case4Coordinates_of_block 30 44 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 30) 48 4 = true :=
  case4Coordinates_of_block 30 48 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 30) 52 4 = true :=
  case4Coordinates_of_block 30 52 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 30) 56 4 = true :=
  case4Coordinates_of_block 30 56 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 30) 60 4 = true :=
  case4Coordinates_of_block 30 60 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 30) 64 4 = true :=
  case4Coordinates_of_block 30 64 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 30) 68 4 = true :=
  case4Coordinates_of_block 30 68 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 30) 72 4 = true :=
  case4Coordinates_of_block 30 72 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 30) 76 4 = true :=
  case4Coordinates_of_block 30 76 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 30) 80 4 = true :=
  case4Coordinates_of_block 30 80 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 30) 84 4 = true :=
  case4Coordinates_of_block 30 84 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 30) 88 4 = true :=
  case4Coordinates_of_block 30 88 4 case4Block30FastCheck (by decide)

theorem case4Block30CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 4 4 case4Block30CoordChunk0 case4Block30CoordChunk1

theorem case4Block30CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 8 4 case4Block30CoordinatesPrefix8 case4Block30CoordChunk2

theorem case4Block30CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 12 4 case4Block30CoordinatesPrefix12 case4Block30CoordChunk3

theorem case4Block30CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 16 4 case4Block30CoordinatesPrefix16 case4Block30CoordChunk4

theorem case4Block30CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 20 4 case4Block30CoordinatesPrefix20 case4Block30CoordChunk5

theorem case4Block30CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 24 4 case4Block30CoordinatesPrefix24 case4Block30CoordChunk6

theorem case4Block30CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 28 4 case4Block30CoordinatesPrefix28 case4Block30CoordChunk7

theorem case4Block30CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 32 4 case4Block30CoordinatesPrefix32 case4Block30CoordChunk8

theorem case4Block30CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 36 4 case4Block30CoordinatesPrefix36 case4Block30CoordChunk9

theorem case4Block30CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 40 4 case4Block30CoordinatesPrefix40 case4Block30CoordChunk10

theorem case4Block30CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 44 4 case4Block30CoordinatesPrefix44 case4Block30CoordChunk11

theorem case4Block30CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 48 4 case4Block30CoordinatesPrefix48 case4Block30CoordChunk12

theorem case4Block30CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 52 4 case4Block30CoordinatesPrefix52 case4Block30CoordChunk13

theorem case4Block30CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 56 4 case4Block30CoordinatesPrefix56 case4Block30CoordChunk14

theorem case4Block30CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 60 4 case4Block30CoordinatesPrefix60 case4Block30CoordChunk15

theorem case4Block30CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 64 4 case4Block30CoordinatesPrefix64 case4Block30CoordChunk16

theorem case4Block30CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 68 4 case4Block30CoordinatesPrefix68 case4Block30CoordChunk17

theorem case4Block30CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 72 4 case4Block30CoordinatesPrefix72 case4Block30CoordChunk18

theorem case4Block30CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 76 4 case4Block30CoordinatesPrefix76 case4Block30CoordChunk19

theorem case4Block30CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 80 4 case4Block30CoordinatesPrefix80 case4Block30CoordChunk20

theorem case4Block30CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 84 4 case4Block30CoordinatesPrefix84 case4Block30CoordChunk21

theorem case4Block30Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 30) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 30) 0 88 4 case4Block30CoordinatesPrefix88 case4Block30CoordChunk22

theorem case4Block30CacheLength :
    (case4LookupBlock case4BlockCache 30).length = 92 := by decide

theorem case4BlockChunk30 : case4RangeCheck case4BlockOk 30 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 30 case4Block30CacheLength case4Block30Coordinates)

private theorem case4Block31FastCheck : case4BlockOk 31 = true :=
  case4FastBlock_sound 31 (by decide +kernel)

theorem case4Block31CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 4 = true :=
  case4Coordinates_of_block 31 0 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 31) 4 4 = true :=
  case4Coordinates_of_block 31 4 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 31) 8 4 = true :=
  case4Coordinates_of_block 31 8 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 31) 12 4 = true :=
  case4Coordinates_of_block 31 12 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 31) 16 4 = true :=
  case4Coordinates_of_block 31 16 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 31) 20 4 = true :=
  case4Coordinates_of_block 31 20 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 31) 24 4 = true :=
  case4Coordinates_of_block 31 24 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 31) 28 4 = true :=
  case4Coordinates_of_block 31 28 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 31) 32 4 = true :=
  case4Coordinates_of_block 31 32 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 31) 36 4 = true :=
  case4Coordinates_of_block 31 36 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 31) 40 4 = true :=
  case4Coordinates_of_block 31 40 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 31) 44 4 = true :=
  case4Coordinates_of_block 31 44 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 31) 48 4 = true :=
  case4Coordinates_of_block 31 48 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 31) 52 4 = true :=
  case4Coordinates_of_block 31 52 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 31) 56 4 = true :=
  case4Coordinates_of_block 31 56 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 31) 60 4 = true :=
  case4Coordinates_of_block 31 60 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 31) 64 4 = true :=
  case4Coordinates_of_block 31 64 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 31) 68 4 = true :=
  case4Coordinates_of_block 31 68 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 31) 72 4 = true :=
  case4Coordinates_of_block 31 72 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 31) 76 4 = true :=
  case4Coordinates_of_block 31 76 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 31) 80 4 = true :=
  case4Coordinates_of_block 31 80 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 31) 84 4 = true :=
  case4Coordinates_of_block 31 84 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 31) 88 4 = true :=
  case4Coordinates_of_block 31 88 4 case4Block31FastCheck (by decide)

theorem case4Block31CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 4 4 case4Block31CoordChunk0 case4Block31CoordChunk1

theorem case4Block31CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 8 4 case4Block31CoordinatesPrefix8 case4Block31CoordChunk2

theorem case4Block31CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 12 4 case4Block31CoordinatesPrefix12 case4Block31CoordChunk3

theorem case4Block31CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 16 4 case4Block31CoordinatesPrefix16 case4Block31CoordChunk4

theorem case4Block31CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 20 4 case4Block31CoordinatesPrefix20 case4Block31CoordChunk5

theorem case4Block31CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 24 4 case4Block31CoordinatesPrefix24 case4Block31CoordChunk6

theorem case4Block31CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 28 4 case4Block31CoordinatesPrefix28 case4Block31CoordChunk7

theorem case4Block31CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 32 4 case4Block31CoordinatesPrefix32 case4Block31CoordChunk8

theorem case4Block31CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 36 4 case4Block31CoordinatesPrefix36 case4Block31CoordChunk9

theorem case4Block31CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 40 4 case4Block31CoordinatesPrefix40 case4Block31CoordChunk10

theorem case4Block31CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 44 4 case4Block31CoordinatesPrefix44 case4Block31CoordChunk11

theorem case4Block31CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 48 4 case4Block31CoordinatesPrefix48 case4Block31CoordChunk12

theorem case4Block31CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 52 4 case4Block31CoordinatesPrefix52 case4Block31CoordChunk13

theorem case4Block31CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 56 4 case4Block31CoordinatesPrefix56 case4Block31CoordChunk14

theorem case4Block31CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 60 4 case4Block31CoordinatesPrefix60 case4Block31CoordChunk15

theorem case4Block31CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 64 4 case4Block31CoordinatesPrefix64 case4Block31CoordChunk16

theorem case4Block31CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 68 4 case4Block31CoordinatesPrefix68 case4Block31CoordChunk17

theorem case4Block31CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 72 4 case4Block31CoordinatesPrefix72 case4Block31CoordChunk18

theorem case4Block31CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 76 4 case4Block31CoordinatesPrefix76 case4Block31CoordChunk19

theorem case4Block31CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 80 4 case4Block31CoordinatesPrefix80 case4Block31CoordChunk20

theorem case4Block31CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 84 4 case4Block31CoordinatesPrefix84 case4Block31CoordChunk21

theorem case4Block31Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 31) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 31) 0 88 4 case4Block31CoordinatesPrefix88 case4Block31CoordChunk22

theorem case4Block31CacheLength :
    (case4LookupBlock case4BlockCache 31).length = 92 := by decide

theorem case4BlockChunk31 : case4RangeCheck case4BlockOk 31 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 31 case4Block31CacheLength case4Block31Coordinates)

private theorem case4Block32FastCheck : case4BlockOk 32 = true :=
  case4FastBlock_sound 32 (by decide +kernel)

theorem case4Block32CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 4 = true :=
  case4Coordinates_of_block 32 0 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 32) 4 4 = true :=
  case4Coordinates_of_block 32 4 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 32) 8 4 = true :=
  case4Coordinates_of_block 32 8 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 32) 12 4 = true :=
  case4Coordinates_of_block 32 12 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 32) 16 4 = true :=
  case4Coordinates_of_block 32 16 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 32) 20 4 = true :=
  case4Coordinates_of_block 32 20 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 32) 24 4 = true :=
  case4Coordinates_of_block 32 24 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 32) 28 4 = true :=
  case4Coordinates_of_block 32 28 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 32) 32 4 = true :=
  case4Coordinates_of_block 32 32 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 32) 36 4 = true :=
  case4Coordinates_of_block 32 36 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 32) 40 4 = true :=
  case4Coordinates_of_block 32 40 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 32) 44 4 = true :=
  case4Coordinates_of_block 32 44 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 32) 48 4 = true :=
  case4Coordinates_of_block 32 48 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 32) 52 4 = true :=
  case4Coordinates_of_block 32 52 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 32) 56 4 = true :=
  case4Coordinates_of_block 32 56 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 32) 60 4 = true :=
  case4Coordinates_of_block 32 60 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 32) 64 4 = true :=
  case4Coordinates_of_block 32 64 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 32) 68 4 = true :=
  case4Coordinates_of_block 32 68 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 32) 72 4 = true :=
  case4Coordinates_of_block 32 72 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 32) 76 4 = true :=
  case4Coordinates_of_block 32 76 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 32) 80 4 = true :=
  case4Coordinates_of_block 32 80 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 32) 84 4 = true :=
  case4Coordinates_of_block 32 84 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 32) 88 4 = true :=
  case4Coordinates_of_block 32 88 4 case4Block32FastCheck (by decide)

theorem case4Block32CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 4 4 case4Block32CoordChunk0 case4Block32CoordChunk1

theorem case4Block32CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 8 4 case4Block32CoordinatesPrefix8 case4Block32CoordChunk2

theorem case4Block32CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 12 4 case4Block32CoordinatesPrefix12 case4Block32CoordChunk3

theorem case4Block32CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 16 4 case4Block32CoordinatesPrefix16 case4Block32CoordChunk4

theorem case4Block32CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 20 4 case4Block32CoordinatesPrefix20 case4Block32CoordChunk5

theorem case4Block32CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 24 4 case4Block32CoordinatesPrefix24 case4Block32CoordChunk6

theorem case4Block32CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 28 4 case4Block32CoordinatesPrefix28 case4Block32CoordChunk7

theorem case4Block32CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 32 4 case4Block32CoordinatesPrefix32 case4Block32CoordChunk8

theorem case4Block32CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 36 4 case4Block32CoordinatesPrefix36 case4Block32CoordChunk9

theorem case4Block32CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 40 4 case4Block32CoordinatesPrefix40 case4Block32CoordChunk10

theorem case4Block32CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 44 4 case4Block32CoordinatesPrefix44 case4Block32CoordChunk11

theorem case4Block32CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 48 4 case4Block32CoordinatesPrefix48 case4Block32CoordChunk12

theorem case4Block32CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 52 4 case4Block32CoordinatesPrefix52 case4Block32CoordChunk13

theorem case4Block32CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 56 4 case4Block32CoordinatesPrefix56 case4Block32CoordChunk14

theorem case4Block32CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 60 4 case4Block32CoordinatesPrefix60 case4Block32CoordChunk15

theorem case4Block32CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 64 4 case4Block32CoordinatesPrefix64 case4Block32CoordChunk16

theorem case4Block32CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 68 4 case4Block32CoordinatesPrefix68 case4Block32CoordChunk17

theorem case4Block32CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 72 4 case4Block32CoordinatesPrefix72 case4Block32CoordChunk18

theorem case4Block32CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 76 4 case4Block32CoordinatesPrefix76 case4Block32CoordChunk19

theorem case4Block32CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 80 4 case4Block32CoordinatesPrefix80 case4Block32CoordChunk20

theorem case4Block32CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 84 4 case4Block32CoordinatesPrefix84 case4Block32CoordChunk21

theorem case4Block32Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 32) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 32) 0 88 4 case4Block32CoordinatesPrefix88 case4Block32CoordChunk22

theorem case4Block32CacheLength :
    (case4LookupBlock case4BlockCache 32).length = 92 := by decide

theorem case4BlockChunk32 : case4RangeCheck case4BlockOk 32 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 32 case4Block32CacheLength case4Block32Coordinates)

private theorem case4Block33FastCheck : case4BlockOk 33 = true :=
  case4FastBlock_sound 33 (by decide +kernel)

theorem case4Block33CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 4 = true :=
  case4Coordinates_of_block 33 0 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 33) 4 4 = true :=
  case4Coordinates_of_block 33 4 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 33) 8 4 = true :=
  case4Coordinates_of_block 33 8 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 33) 12 4 = true :=
  case4Coordinates_of_block 33 12 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 33) 16 4 = true :=
  case4Coordinates_of_block 33 16 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 33) 20 4 = true :=
  case4Coordinates_of_block 33 20 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 33) 24 4 = true :=
  case4Coordinates_of_block 33 24 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 33) 28 4 = true :=
  case4Coordinates_of_block 33 28 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 33) 32 4 = true :=
  case4Coordinates_of_block 33 32 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 33) 36 4 = true :=
  case4Coordinates_of_block 33 36 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 33) 40 4 = true :=
  case4Coordinates_of_block 33 40 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 33) 44 4 = true :=
  case4Coordinates_of_block 33 44 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 33) 48 4 = true :=
  case4Coordinates_of_block 33 48 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 33) 52 4 = true :=
  case4Coordinates_of_block 33 52 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 33) 56 4 = true :=
  case4Coordinates_of_block 33 56 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 33) 60 4 = true :=
  case4Coordinates_of_block 33 60 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 33) 64 4 = true :=
  case4Coordinates_of_block 33 64 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 33) 68 4 = true :=
  case4Coordinates_of_block 33 68 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 33) 72 4 = true :=
  case4Coordinates_of_block 33 72 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 33) 76 4 = true :=
  case4Coordinates_of_block 33 76 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 33) 80 4 = true :=
  case4Coordinates_of_block 33 80 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 33) 84 4 = true :=
  case4Coordinates_of_block 33 84 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 33) 88 4 = true :=
  case4Coordinates_of_block 33 88 4 case4Block33FastCheck (by decide)

theorem case4Block33CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 4 4 case4Block33CoordChunk0 case4Block33CoordChunk1

theorem case4Block33CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 8 4 case4Block33CoordinatesPrefix8 case4Block33CoordChunk2

theorem case4Block33CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 12 4 case4Block33CoordinatesPrefix12 case4Block33CoordChunk3

theorem case4Block33CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 16 4 case4Block33CoordinatesPrefix16 case4Block33CoordChunk4

theorem case4Block33CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 20 4 case4Block33CoordinatesPrefix20 case4Block33CoordChunk5

theorem case4Block33CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 24 4 case4Block33CoordinatesPrefix24 case4Block33CoordChunk6

theorem case4Block33CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 28 4 case4Block33CoordinatesPrefix28 case4Block33CoordChunk7

theorem case4Block33CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 32 4 case4Block33CoordinatesPrefix32 case4Block33CoordChunk8

theorem case4Block33CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 36 4 case4Block33CoordinatesPrefix36 case4Block33CoordChunk9

theorem case4Block33CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 40 4 case4Block33CoordinatesPrefix40 case4Block33CoordChunk10

theorem case4Block33CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 44 4 case4Block33CoordinatesPrefix44 case4Block33CoordChunk11

theorem case4Block33CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 48 4 case4Block33CoordinatesPrefix48 case4Block33CoordChunk12

theorem case4Block33CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 52 4 case4Block33CoordinatesPrefix52 case4Block33CoordChunk13

theorem case4Block33CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 56 4 case4Block33CoordinatesPrefix56 case4Block33CoordChunk14

theorem case4Block33CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 60 4 case4Block33CoordinatesPrefix60 case4Block33CoordChunk15

theorem case4Block33CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 64 4 case4Block33CoordinatesPrefix64 case4Block33CoordChunk16

theorem case4Block33CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 68 4 case4Block33CoordinatesPrefix68 case4Block33CoordChunk17

theorem case4Block33CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 72 4 case4Block33CoordinatesPrefix72 case4Block33CoordChunk18

theorem case4Block33CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 76 4 case4Block33CoordinatesPrefix76 case4Block33CoordChunk19

theorem case4Block33CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 80 4 case4Block33CoordinatesPrefix80 case4Block33CoordChunk20

theorem case4Block33CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 84 4 case4Block33CoordinatesPrefix84 case4Block33CoordChunk21

theorem case4Block33Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 33) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 33) 0 88 4 case4Block33CoordinatesPrefix88 case4Block33CoordChunk22

theorem case4Block33CacheLength :
    (case4LookupBlock case4BlockCache 33).length = 92 := by decide

theorem case4BlockChunk33 : case4RangeCheck case4BlockOk 33 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 33 case4Block33CacheLength case4Block33Coordinates)

private theorem case4Block34FastCheck : case4BlockOk 34 = true :=
  case4FastBlock_sound 34 (by decide +kernel)

theorem case4Block34CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 4 = true :=
  case4Coordinates_of_block 34 0 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 34) 4 4 = true :=
  case4Coordinates_of_block 34 4 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 34) 8 4 = true :=
  case4Coordinates_of_block 34 8 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 34) 12 4 = true :=
  case4Coordinates_of_block 34 12 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 34) 16 4 = true :=
  case4Coordinates_of_block 34 16 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 34) 20 4 = true :=
  case4Coordinates_of_block 34 20 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 34) 24 4 = true :=
  case4Coordinates_of_block 34 24 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 34) 28 4 = true :=
  case4Coordinates_of_block 34 28 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 34) 32 4 = true :=
  case4Coordinates_of_block 34 32 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 34) 36 4 = true :=
  case4Coordinates_of_block 34 36 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 34) 40 4 = true :=
  case4Coordinates_of_block 34 40 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 34) 44 4 = true :=
  case4Coordinates_of_block 34 44 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 34) 48 4 = true :=
  case4Coordinates_of_block 34 48 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 34) 52 4 = true :=
  case4Coordinates_of_block 34 52 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 34) 56 4 = true :=
  case4Coordinates_of_block 34 56 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 34) 60 4 = true :=
  case4Coordinates_of_block 34 60 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 34) 64 4 = true :=
  case4Coordinates_of_block 34 64 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 34) 68 4 = true :=
  case4Coordinates_of_block 34 68 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 34) 72 4 = true :=
  case4Coordinates_of_block 34 72 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 34) 76 4 = true :=
  case4Coordinates_of_block 34 76 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 34) 80 4 = true :=
  case4Coordinates_of_block 34 80 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 34) 84 4 = true :=
  case4Coordinates_of_block 34 84 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 34) 88 4 = true :=
  case4Coordinates_of_block 34 88 4 case4Block34FastCheck (by decide)

theorem case4Block34CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 4 4 case4Block34CoordChunk0 case4Block34CoordChunk1

theorem case4Block34CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 8 4 case4Block34CoordinatesPrefix8 case4Block34CoordChunk2

theorem case4Block34CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 12 4 case4Block34CoordinatesPrefix12 case4Block34CoordChunk3

theorem case4Block34CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 16 4 case4Block34CoordinatesPrefix16 case4Block34CoordChunk4

theorem case4Block34CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 20 4 case4Block34CoordinatesPrefix20 case4Block34CoordChunk5

theorem case4Block34CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 24 4 case4Block34CoordinatesPrefix24 case4Block34CoordChunk6

theorem case4Block34CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 28 4 case4Block34CoordinatesPrefix28 case4Block34CoordChunk7

theorem case4Block34CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 32 4 case4Block34CoordinatesPrefix32 case4Block34CoordChunk8

theorem case4Block34CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 36 4 case4Block34CoordinatesPrefix36 case4Block34CoordChunk9

theorem case4Block34CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 40 4 case4Block34CoordinatesPrefix40 case4Block34CoordChunk10

theorem case4Block34CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 44 4 case4Block34CoordinatesPrefix44 case4Block34CoordChunk11

theorem case4Block34CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 48 4 case4Block34CoordinatesPrefix48 case4Block34CoordChunk12

theorem case4Block34CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 52 4 case4Block34CoordinatesPrefix52 case4Block34CoordChunk13

theorem case4Block34CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 56 4 case4Block34CoordinatesPrefix56 case4Block34CoordChunk14

theorem case4Block34CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 60 4 case4Block34CoordinatesPrefix60 case4Block34CoordChunk15

theorem case4Block34CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 64 4 case4Block34CoordinatesPrefix64 case4Block34CoordChunk16

theorem case4Block34CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 68 4 case4Block34CoordinatesPrefix68 case4Block34CoordChunk17

theorem case4Block34CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 72 4 case4Block34CoordinatesPrefix72 case4Block34CoordChunk18

theorem case4Block34CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 76 4 case4Block34CoordinatesPrefix76 case4Block34CoordChunk19

theorem case4Block34CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 80 4 case4Block34CoordinatesPrefix80 case4Block34CoordChunk20

theorem case4Block34CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 84 4 case4Block34CoordinatesPrefix84 case4Block34CoordChunk21

theorem case4Block34Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 34) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 34) 0 88 4 case4Block34CoordinatesPrefix88 case4Block34CoordChunk22

theorem case4Block34CacheLength :
    (case4LookupBlock case4BlockCache 34).length = 92 := by decide

theorem case4BlockChunk34 : case4RangeCheck case4BlockOk 34 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 34 case4Block34CacheLength case4Block34Coordinates)

private theorem case4Block35FastCheck : case4BlockOk 35 = true :=
  case4FastBlock_sound 35 (by decide +kernel)

theorem case4Block35CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 4 = true :=
  case4Coordinates_of_block 35 0 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 35) 4 4 = true :=
  case4Coordinates_of_block 35 4 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 35) 8 4 = true :=
  case4Coordinates_of_block 35 8 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 35) 12 4 = true :=
  case4Coordinates_of_block 35 12 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 35) 16 4 = true :=
  case4Coordinates_of_block 35 16 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 35) 20 4 = true :=
  case4Coordinates_of_block 35 20 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 35) 24 4 = true :=
  case4Coordinates_of_block 35 24 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 35) 28 4 = true :=
  case4Coordinates_of_block 35 28 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 35) 32 4 = true :=
  case4Coordinates_of_block 35 32 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 35) 36 4 = true :=
  case4Coordinates_of_block 35 36 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 35) 40 4 = true :=
  case4Coordinates_of_block 35 40 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 35) 44 4 = true :=
  case4Coordinates_of_block 35 44 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 35) 48 4 = true :=
  case4Coordinates_of_block 35 48 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 35) 52 4 = true :=
  case4Coordinates_of_block 35 52 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 35) 56 4 = true :=
  case4Coordinates_of_block 35 56 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 35) 60 4 = true :=
  case4Coordinates_of_block 35 60 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 35) 64 4 = true :=
  case4Coordinates_of_block 35 64 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 35) 68 4 = true :=
  case4Coordinates_of_block 35 68 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 35) 72 4 = true :=
  case4Coordinates_of_block 35 72 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 35) 76 4 = true :=
  case4Coordinates_of_block 35 76 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 35) 80 4 = true :=
  case4Coordinates_of_block 35 80 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 35) 84 4 = true :=
  case4Coordinates_of_block 35 84 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 35) 88 4 = true :=
  case4Coordinates_of_block 35 88 4 case4Block35FastCheck (by decide)

theorem case4Block35CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 4 4 case4Block35CoordChunk0 case4Block35CoordChunk1

theorem case4Block35CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 8 4 case4Block35CoordinatesPrefix8 case4Block35CoordChunk2

theorem case4Block35CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 12 4 case4Block35CoordinatesPrefix12 case4Block35CoordChunk3

theorem case4Block35CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 16 4 case4Block35CoordinatesPrefix16 case4Block35CoordChunk4

theorem case4Block35CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 20 4 case4Block35CoordinatesPrefix20 case4Block35CoordChunk5

theorem case4Block35CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 24 4 case4Block35CoordinatesPrefix24 case4Block35CoordChunk6

theorem case4Block35CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 28 4 case4Block35CoordinatesPrefix28 case4Block35CoordChunk7

theorem case4Block35CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 32 4 case4Block35CoordinatesPrefix32 case4Block35CoordChunk8

theorem case4Block35CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 36 4 case4Block35CoordinatesPrefix36 case4Block35CoordChunk9

theorem case4Block35CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 40 4 case4Block35CoordinatesPrefix40 case4Block35CoordChunk10

theorem case4Block35CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 44 4 case4Block35CoordinatesPrefix44 case4Block35CoordChunk11

theorem case4Block35CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 48 4 case4Block35CoordinatesPrefix48 case4Block35CoordChunk12

theorem case4Block35CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 52 4 case4Block35CoordinatesPrefix52 case4Block35CoordChunk13

theorem case4Block35CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 56 4 case4Block35CoordinatesPrefix56 case4Block35CoordChunk14

theorem case4Block35CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 60 4 case4Block35CoordinatesPrefix60 case4Block35CoordChunk15

theorem case4Block35CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 64 4 case4Block35CoordinatesPrefix64 case4Block35CoordChunk16

theorem case4Block35CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 68 4 case4Block35CoordinatesPrefix68 case4Block35CoordChunk17

theorem case4Block35CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 72 4 case4Block35CoordinatesPrefix72 case4Block35CoordChunk18

theorem case4Block35CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 76 4 case4Block35CoordinatesPrefix76 case4Block35CoordChunk19

theorem case4Block35CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 80 4 case4Block35CoordinatesPrefix80 case4Block35CoordChunk20

theorem case4Block35CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 84 4 case4Block35CoordinatesPrefix84 case4Block35CoordChunk21

theorem case4Block35Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 35) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 35) 0 88 4 case4Block35CoordinatesPrefix88 case4Block35CoordChunk22

theorem case4Block35CacheLength :
    (case4LookupBlock case4BlockCache 35).length = 92 := by decide

theorem case4BlockChunk35 : case4RangeCheck case4BlockOk 35 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 35 case4Block35CacheLength case4Block35Coordinates)

private theorem case4Block36FastCheck : case4BlockOk 36 = true :=
  case4FastBlock_sound 36 (by decide +kernel)

theorem case4Block36CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 4 = true :=
  case4Coordinates_of_block 36 0 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 36) 4 4 = true :=
  case4Coordinates_of_block 36 4 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 36) 8 4 = true :=
  case4Coordinates_of_block 36 8 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 36) 12 4 = true :=
  case4Coordinates_of_block 36 12 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 36) 16 4 = true :=
  case4Coordinates_of_block 36 16 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 36) 20 4 = true :=
  case4Coordinates_of_block 36 20 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 36) 24 4 = true :=
  case4Coordinates_of_block 36 24 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 36) 28 4 = true :=
  case4Coordinates_of_block 36 28 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 36) 32 4 = true :=
  case4Coordinates_of_block 36 32 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 36) 36 4 = true :=
  case4Coordinates_of_block 36 36 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 36) 40 4 = true :=
  case4Coordinates_of_block 36 40 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 36) 44 4 = true :=
  case4Coordinates_of_block 36 44 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 36) 48 4 = true :=
  case4Coordinates_of_block 36 48 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 36) 52 4 = true :=
  case4Coordinates_of_block 36 52 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 36) 56 4 = true :=
  case4Coordinates_of_block 36 56 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 36) 60 4 = true :=
  case4Coordinates_of_block 36 60 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 36) 64 4 = true :=
  case4Coordinates_of_block 36 64 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 36) 68 4 = true :=
  case4Coordinates_of_block 36 68 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 36) 72 4 = true :=
  case4Coordinates_of_block 36 72 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 36) 76 4 = true :=
  case4Coordinates_of_block 36 76 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 36) 80 4 = true :=
  case4Coordinates_of_block 36 80 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 36) 84 4 = true :=
  case4Coordinates_of_block 36 84 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 36) 88 4 = true :=
  case4Coordinates_of_block 36 88 4 case4Block36FastCheck (by decide)

theorem case4Block36CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 4 4 case4Block36CoordChunk0 case4Block36CoordChunk1

theorem case4Block36CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 8 4 case4Block36CoordinatesPrefix8 case4Block36CoordChunk2

theorem case4Block36CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 12 4 case4Block36CoordinatesPrefix12 case4Block36CoordChunk3

theorem case4Block36CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 16 4 case4Block36CoordinatesPrefix16 case4Block36CoordChunk4

theorem case4Block36CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 20 4 case4Block36CoordinatesPrefix20 case4Block36CoordChunk5

theorem case4Block36CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 24 4 case4Block36CoordinatesPrefix24 case4Block36CoordChunk6

theorem case4Block36CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 28 4 case4Block36CoordinatesPrefix28 case4Block36CoordChunk7

theorem case4Block36CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 32 4 case4Block36CoordinatesPrefix32 case4Block36CoordChunk8

theorem case4Block36CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 36 4 case4Block36CoordinatesPrefix36 case4Block36CoordChunk9

theorem case4Block36CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 40 4 case4Block36CoordinatesPrefix40 case4Block36CoordChunk10

theorem case4Block36CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 44 4 case4Block36CoordinatesPrefix44 case4Block36CoordChunk11

theorem case4Block36CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 48 4 case4Block36CoordinatesPrefix48 case4Block36CoordChunk12

theorem case4Block36CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 52 4 case4Block36CoordinatesPrefix52 case4Block36CoordChunk13

theorem case4Block36CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 56 4 case4Block36CoordinatesPrefix56 case4Block36CoordChunk14

theorem case4Block36CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 60 4 case4Block36CoordinatesPrefix60 case4Block36CoordChunk15

theorem case4Block36CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 64 4 case4Block36CoordinatesPrefix64 case4Block36CoordChunk16

theorem case4Block36CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 68 4 case4Block36CoordinatesPrefix68 case4Block36CoordChunk17

theorem case4Block36CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 72 4 case4Block36CoordinatesPrefix72 case4Block36CoordChunk18

theorem case4Block36CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 76 4 case4Block36CoordinatesPrefix76 case4Block36CoordChunk19

theorem case4Block36CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 80 4 case4Block36CoordinatesPrefix80 case4Block36CoordChunk20

theorem case4Block36CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 84 4 case4Block36CoordinatesPrefix84 case4Block36CoordChunk21

theorem case4Block36Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 36) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 36) 0 88 4 case4Block36CoordinatesPrefix88 case4Block36CoordChunk22

theorem case4Block36CacheLength :
    (case4LookupBlock case4BlockCache 36).length = 92 := by decide

theorem case4BlockChunk36 : case4RangeCheck case4BlockOk 36 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 36 case4Block36CacheLength case4Block36Coordinates)

private theorem case4Block37FastCheck : case4BlockOk 37 = true :=
  case4FastBlock_sound 37 (by decide +kernel)

theorem case4Block37CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 4 = true :=
  case4Coordinates_of_block 37 0 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 37) 4 4 = true :=
  case4Coordinates_of_block 37 4 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 37) 8 4 = true :=
  case4Coordinates_of_block 37 8 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 37) 12 4 = true :=
  case4Coordinates_of_block 37 12 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 37) 16 4 = true :=
  case4Coordinates_of_block 37 16 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 37) 20 4 = true :=
  case4Coordinates_of_block 37 20 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 37) 24 4 = true :=
  case4Coordinates_of_block 37 24 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 37) 28 4 = true :=
  case4Coordinates_of_block 37 28 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 37) 32 4 = true :=
  case4Coordinates_of_block 37 32 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 37) 36 4 = true :=
  case4Coordinates_of_block 37 36 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 37) 40 4 = true :=
  case4Coordinates_of_block 37 40 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 37) 44 4 = true :=
  case4Coordinates_of_block 37 44 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 37) 48 4 = true :=
  case4Coordinates_of_block 37 48 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 37) 52 4 = true :=
  case4Coordinates_of_block 37 52 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 37) 56 4 = true :=
  case4Coordinates_of_block 37 56 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 37) 60 4 = true :=
  case4Coordinates_of_block 37 60 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 37) 64 4 = true :=
  case4Coordinates_of_block 37 64 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 37) 68 4 = true :=
  case4Coordinates_of_block 37 68 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 37) 72 4 = true :=
  case4Coordinates_of_block 37 72 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 37) 76 4 = true :=
  case4Coordinates_of_block 37 76 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 37) 80 4 = true :=
  case4Coordinates_of_block 37 80 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 37) 84 4 = true :=
  case4Coordinates_of_block 37 84 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 37) 88 4 = true :=
  case4Coordinates_of_block 37 88 4 case4Block37FastCheck (by decide)

theorem case4Block37CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 4 4 case4Block37CoordChunk0 case4Block37CoordChunk1

theorem case4Block37CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 8 4 case4Block37CoordinatesPrefix8 case4Block37CoordChunk2

theorem case4Block37CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 12 4 case4Block37CoordinatesPrefix12 case4Block37CoordChunk3

theorem case4Block37CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 16 4 case4Block37CoordinatesPrefix16 case4Block37CoordChunk4

theorem case4Block37CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 20 4 case4Block37CoordinatesPrefix20 case4Block37CoordChunk5

theorem case4Block37CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 24 4 case4Block37CoordinatesPrefix24 case4Block37CoordChunk6

theorem case4Block37CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 28 4 case4Block37CoordinatesPrefix28 case4Block37CoordChunk7

theorem case4Block37CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 32 4 case4Block37CoordinatesPrefix32 case4Block37CoordChunk8

theorem case4Block37CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 36 4 case4Block37CoordinatesPrefix36 case4Block37CoordChunk9

theorem case4Block37CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 40 4 case4Block37CoordinatesPrefix40 case4Block37CoordChunk10

theorem case4Block37CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 44 4 case4Block37CoordinatesPrefix44 case4Block37CoordChunk11

theorem case4Block37CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 48 4 case4Block37CoordinatesPrefix48 case4Block37CoordChunk12

theorem case4Block37CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 52 4 case4Block37CoordinatesPrefix52 case4Block37CoordChunk13

theorem case4Block37CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 56 4 case4Block37CoordinatesPrefix56 case4Block37CoordChunk14

theorem case4Block37CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 60 4 case4Block37CoordinatesPrefix60 case4Block37CoordChunk15

theorem case4Block37CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 64 4 case4Block37CoordinatesPrefix64 case4Block37CoordChunk16

theorem case4Block37CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 68 4 case4Block37CoordinatesPrefix68 case4Block37CoordChunk17

theorem case4Block37CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 72 4 case4Block37CoordinatesPrefix72 case4Block37CoordChunk18

theorem case4Block37CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 76 4 case4Block37CoordinatesPrefix76 case4Block37CoordChunk19

theorem case4Block37CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 80 4 case4Block37CoordinatesPrefix80 case4Block37CoordChunk20

theorem case4Block37CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 84 4 case4Block37CoordinatesPrefix84 case4Block37CoordChunk21

theorem case4Block37Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 37) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 37) 0 88 4 case4Block37CoordinatesPrefix88 case4Block37CoordChunk22

theorem case4Block37CacheLength :
    (case4LookupBlock case4BlockCache 37).length = 92 := by decide

theorem case4BlockChunk37 : case4RangeCheck case4BlockOk 37 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 37 case4Block37CacheLength case4Block37Coordinates)

private theorem case4Block38FastCheck : case4BlockOk 38 = true :=
  case4FastBlock_sound 38 (by decide +kernel)

theorem case4Block38CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 4 = true :=
  case4Coordinates_of_block 38 0 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 38) 4 4 = true :=
  case4Coordinates_of_block 38 4 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 38) 8 4 = true :=
  case4Coordinates_of_block 38 8 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 38) 12 4 = true :=
  case4Coordinates_of_block 38 12 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 38) 16 4 = true :=
  case4Coordinates_of_block 38 16 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 38) 20 4 = true :=
  case4Coordinates_of_block 38 20 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 38) 24 4 = true :=
  case4Coordinates_of_block 38 24 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 38) 28 4 = true :=
  case4Coordinates_of_block 38 28 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 38) 32 4 = true :=
  case4Coordinates_of_block 38 32 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 38) 36 4 = true :=
  case4Coordinates_of_block 38 36 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 38) 40 4 = true :=
  case4Coordinates_of_block 38 40 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 38) 44 4 = true :=
  case4Coordinates_of_block 38 44 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 38) 48 4 = true :=
  case4Coordinates_of_block 38 48 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 38) 52 4 = true :=
  case4Coordinates_of_block 38 52 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 38) 56 4 = true :=
  case4Coordinates_of_block 38 56 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 38) 60 4 = true :=
  case4Coordinates_of_block 38 60 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 38) 64 4 = true :=
  case4Coordinates_of_block 38 64 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 38) 68 4 = true :=
  case4Coordinates_of_block 38 68 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 38) 72 4 = true :=
  case4Coordinates_of_block 38 72 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 38) 76 4 = true :=
  case4Coordinates_of_block 38 76 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 38) 80 4 = true :=
  case4Coordinates_of_block 38 80 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 38) 84 4 = true :=
  case4Coordinates_of_block 38 84 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 38) 88 4 = true :=
  case4Coordinates_of_block 38 88 4 case4Block38FastCheck (by decide)

theorem case4Block38CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 4 4 case4Block38CoordChunk0 case4Block38CoordChunk1

theorem case4Block38CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 8 4 case4Block38CoordinatesPrefix8 case4Block38CoordChunk2

theorem case4Block38CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 12 4 case4Block38CoordinatesPrefix12 case4Block38CoordChunk3

theorem case4Block38CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 16 4 case4Block38CoordinatesPrefix16 case4Block38CoordChunk4

theorem case4Block38CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 20 4 case4Block38CoordinatesPrefix20 case4Block38CoordChunk5

theorem case4Block38CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 24 4 case4Block38CoordinatesPrefix24 case4Block38CoordChunk6

theorem case4Block38CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 28 4 case4Block38CoordinatesPrefix28 case4Block38CoordChunk7

theorem case4Block38CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 32 4 case4Block38CoordinatesPrefix32 case4Block38CoordChunk8

theorem case4Block38CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 36 4 case4Block38CoordinatesPrefix36 case4Block38CoordChunk9

theorem case4Block38CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 40 4 case4Block38CoordinatesPrefix40 case4Block38CoordChunk10

theorem case4Block38CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 44 4 case4Block38CoordinatesPrefix44 case4Block38CoordChunk11

theorem case4Block38CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 48 4 case4Block38CoordinatesPrefix48 case4Block38CoordChunk12

theorem case4Block38CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 52 4 case4Block38CoordinatesPrefix52 case4Block38CoordChunk13

theorem case4Block38CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 56 4 case4Block38CoordinatesPrefix56 case4Block38CoordChunk14

theorem case4Block38CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 60 4 case4Block38CoordinatesPrefix60 case4Block38CoordChunk15

theorem case4Block38CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 64 4 case4Block38CoordinatesPrefix64 case4Block38CoordChunk16

theorem case4Block38CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 68 4 case4Block38CoordinatesPrefix68 case4Block38CoordChunk17

theorem case4Block38CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 72 4 case4Block38CoordinatesPrefix72 case4Block38CoordChunk18

theorem case4Block38CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 76 4 case4Block38CoordinatesPrefix76 case4Block38CoordChunk19

theorem case4Block38CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 80 4 case4Block38CoordinatesPrefix80 case4Block38CoordChunk20

theorem case4Block38CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 84 4 case4Block38CoordinatesPrefix84 case4Block38CoordChunk21

theorem case4Block38Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 38) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 38) 0 88 4 case4Block38CoordinatesPrefix88 case4Block38CoordChunk22

theorem case4Block38CacheLength :
    (case4LookupBlock case4BlockCache 38).length = 92 := by decide

theorem case4BlockChunk38 : case4RangeCheck case4BlockOk 38 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 38 case4Block38CacheLength case4Block38Coordinates)

private theorem case4Block39FastCheck : case4BlockOk 39 = true :=
  case4FastBlock_sound 39 (by decide +kernel)

theorem case4Block39CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 4 = true :=
  case4Coordinates_of_block 39 0 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 39) 4 4 = true :=
  case4Coordinates_of_block 39 4 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 39) 8 4 = true :=
  case4Coordinates_of_block 39 8 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 39) 12 4 = true :=
  case4Coordinates_of_block 39 12 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 39) 16 4 = true :=
  case4Coordinates_of_block 39 16 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 39) 20 4 = true :=
  case4Coordinates_of_block 39 20 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 39) 24 4 = true :=
  case4Coordinates_of_block 39 24 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 39) 28 4 = true :=
  case4Coordinates_of_block 39 28 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 39) 32 4 = true :=
  case4Coordinates_of_block 39 32 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 39) 36 4 = true :=
  case4Coordinates_of_block 39 36 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 39) 40 4 = true :=
  case4Coordinates_of_block 39 40 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 39) 44 4 = true :=
  case4Coordinates_of_block 39 44 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 39) 48 4 = true :=
  case4Coordinates_of_block 39 48 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 39) 52 4 = true :=
  case4Coordinates_of_block 39 52 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 39) 56 4 = true :=
  case4Coordinates_of_block 39 56 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 39) 60 4 = true :=
  case4Coordinates_of_block 39 60 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 39) 64 4 = true :=
  case4Coordinates_of_block 39 64 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 39) 68 4 = true :=
  case4Coordinates_of_block 39 68 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 39) 72 4 = true :=
  case4Coordinates_of_block 39 72 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 39) 76 4 = true :=
  case4Coordinates_of_block 39 76 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 39) 80 4 = true :=
  case4Coordinates_of_block 39 80 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 39) 84 4 = true :=
  case4Coordinates_of_block 39 84 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 39) 88 4 = true :=
  case4Coordinates_of_block 39 88 4 case4Block39FastCheck (by decide)

theorem case4Block39CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 4 4 case4Block39CoordChunk0 case4Block39CoordChunk1

theorem case4Block39CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 8 4 case4Block39CoordinatesPrefix8 case4Block39CoordChunk2

theorem case4Block39CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 12 4 case4Block39CoordinatesPrefix12 case4Block39CoordChunk3

theorem case4Block39CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 16 4 case4Block39CoordinatesPrefix16 case4Block39CoordChunk4

theorem case4Block39CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 20 4 case4Block39CoordinatesPrefix20 case4Block39CoordChunk5

theorem case4Block39CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 24 4 case4Block39CoordinatesPrefix24 case4Block39CoordChunk6

theorem case4Block39CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 28 4 case4Block39CoordinatesPrefix28 case4Block39CoordChunk7

theorem case4Block39CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 32 4 case4Block39CoordinatesPrefix32 case4Block39CoordChunk8

theorem case4Block39CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 36 4 case4Block39CoordinatesPrefix36 case4Block39CoordChunk9

theorem case4Block39CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 40 4 case4Block39CoordinatesPrefix40 case4Block39CoordChunk10

theorem case4Block39CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 44 4 case4Block39CoordinatesPrefix44 case4Block39CoordChunk11

theorem case4Block39CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 48 4 case4Block39CoordinatesPrefix48 case4Block39CoordChunk12

theorem case4Block39CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 52 4 case4Block39CoordinatesPrefix52 case4Block39CoordChunk13

theorem case4Block39CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 56 4 case4Block39CoordinatesPrefix56 case4Block39CoordChunk14

theorem case4Block39CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 60 4 case4Block39CoordinatesPrefix60 case4Block39CoordChunk15

theorem case4Block39CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 64 4 case4Block39CoordinatesPrefix64 case4Block39CoordChunk16

theorem case4Block39CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 68 4 case4Block39CoordinatesPrefix68 case4Block39CoordChunk17

theorem case4Block39CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 72 4 case4Block39CoordinatesPrefix72 case4Block39CoordChunk18

theorem case4Block39CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 76 4 case4Block39CoordinatesPrefix76 case4Block39CoordChunk19

theorem case4Block39CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 80 4 case4Block39CoordinatesPrefix80 case4Block39CoordChunk20

theorem case4Block39CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 84 4 case4Block39CoordinatesPrefix84 case4Block39CoordChunk21

theorem case4Block39Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 39) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 39) 0 88 4 case4Block39CoordinatesPrefix88 case4Block39CoordChunk22

theorem case4Block39CacheLength :
    (case4LookupBlock case4BlockCache 39).length = 92 := by decide

theorem case4BlockChunk39 : case4RangeCheck case4BlockOk 39 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 39 case4Block39CacheLength case4Block39Coordinates)

end Conjectures.Erdos.P931.FourThree
