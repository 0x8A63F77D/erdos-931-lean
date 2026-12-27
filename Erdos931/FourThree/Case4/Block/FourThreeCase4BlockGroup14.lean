module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block140FastCheck : case4BlockOk 140 = true :=
  case4FastBlock_sound 140 (by decide +kernel)

theorem case4Block140CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 4 = true :=
  case4Coordinates_of_block 140 0 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 140) 4 4 = true :=
  case4Coordinates_of_block 140 4 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 140) 8 4 = true :=
  case4Coordinates_of_block 140 8 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 140) 12 4 = true :=
  case4Coordinates_of_block 140 12 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 140) 16 4 = true :=
  case4Coordinates_of_block 140 16 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 140) 20 4 = true :=
  case4Coordinates_of_block 140 20 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 140) 24 4 = true :=
  case4Coordinates_of_block 140 24 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 140) 28 4 = true :=
  case4Coordinates_of_block 140 28 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 140) 32 4 = true :=
  case4Coordinates_of_block 140 32 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 140) 36 4 = true :=
  case4Coordinates_of_block 140 36 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 140) 40 4 = true :=
  case4Coordinates_of_block 140 40 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 140) 44 4 = true :=
  case4Coordinates_of_block 140 44 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 140) 48 4 = true :=
  case4Coordinates_of_block 140 48 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 140) 52 4 = true :=
  case4Coordinates_of_block 140 52 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 140) 56 4 = true :=
  case4Coordinates_of_block 140 56 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 140) 60 4 = true :=
  case4Coordinates_of_block 140 60 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 140) 64 4 = true :=
  case4Coordinates_of_block 140 64 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 140) 68 4 = true :=
  case4Coordinates_of_block 140 68 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 140) 72 4 = true :=
  case4Coordinates_of_block 140 72 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 140) 76 4 = true :=
  case4Coordinates_of_block 140 76 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 140) 80 4 = true :=
  case4Coordinates_of_block 140 80 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 140) 84 4 = true :=
  case4Coordinates_of_block 140 84 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 140) 88 4 = true :=
  case4Coordinates_of_block 140 88 4 case4Block140FastCheck (by decide)

theorem case4Block140CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 4 4 case4Block140CoordChunk0 case4Block140CoordChunk1

theorem case4Block140CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 8 4 case4Block140CoordinatesPrefix8 case4Block140CoordChunk2

theorem case4Block140CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 12 4 case4Block140CoordinatesPrefix12 case4Block140CoordChunk3

theorem case4Block140CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 16 4 case4Block140CoordinatesPrefix16 case4Block140CoordChunk4

theorem case4Block140CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 20 4 case4Block140CoordinatesPrefix20 case4Block140CoordChunk5

theorem case4Block140CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 24 4 case4Block140CoordinatesPrefix24 case4Block140CoordChunk6

theorem case4Block140CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 28 4 case4Block140CoordinatesPrefix28 case4Block140CoordChunk7

theorem case4Block140CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 32 4 case4Block140CoordinatesPrefix32 case4Block140CoordChunk8

theorem case4Block140CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 36 4 case4Block140CoordinatesPrefix36 case4Block140CoordChunk9

theorem case4Block140CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 40 4 case4Block140CoordinatesPrefix40 case4Block140CoordChunk10

theorem case4Block140CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 44 4 case4Block140CoordinatesPrefix44 case4Block140CoordChunk11

theorem case4Block140CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 48 4 case4Block140CoordinatesPrefix48 case4Block140CoordChunk12

theorem case4Block140CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 52 4 case4Block140CoordinatesPrefix52 case4Block140CoordChunk13

theorem case4Block140CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 56 4 case4Block140CoordinatesPrefix56 case4Block140CoordChunk14

theorem case4Block140CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 60 4 case4Block140CoordinatesPrefix60 case4Block140CoordChunk15

theorem case4Block140CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 64 4 case4Block140CoordinatesPrefix64 case4Block140CoordChunk16

theorem case4Block140CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 68 4 case4Block140CoordinatesPrefix68 case4Block140CoordChunk17

theorem case4Block140CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 72 4 case4Block140CoordinatesPrefix72 case4Block140CoordChunk18

theorem case4Block140CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 76 4 case4Block140CoordinatesPrefix76 case4Block140CoordChunk19

theorem case4Block140CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 80 4 case4Block140CoordinatesPrefix80 case4Block140CoordChunk20

theorem case4Block140CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 84 4 case4Block140CoordinatesPrefix84 case4Block140CoordChunk21

theorem case4Block140Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 140) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 140) 0 88 4 case4Block140CoordinatesPrefix88 case4Block140CoordChunk22

theorem case4Block140CacheLength :
    (case4LookupBlock case4BlockCache 140).length = 92 := by decide

theorem case4BlockChunk140 : case4RangeCheck case4BlockOk 140 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 140 case4Block140CacheLength case4Block140Coordinates)

private theorem case4Block141FastCheck : case4BlockOk 141 = true :=
  case4FastBlock_sound 141 (by decide +kernel)

theorem case4Block141CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 4 = true :=
  case4Coordinates_of_block 141 0 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 141) 4 4 = true :=
  case4Coordinates_of_block 141 4 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 141) 8 4 = true :=
  case4Coordinates_of_block 141 8 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 141) 12 4 = true :=
  case4Coordinates_of_block 141 12 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 141) 16 4 = true :=
  case4Coordinates_of_block 141 16 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 141) 20 4 = true :=
  case4Coordinates_of_block 141 20 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 141) 24 4 = true :=
  case4Coordinates_of_block 141 24 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 141) 28 4 = true :=
  case4Coordinates_of_block 141 28 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 141) 32 4 = true :=
  case4Coordinates_of_block 141 32 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 141) 36 4 = true :=
  case4Coordinates_of_block 141 36 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 141) 40 4 = true :=
  case4Coordinates_of_block 141 40 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 141) 44 4 = true :=
  case4Coordinates_of_block 141 44 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 141) 48 4 = true :=
  case4Coordinates_of_block 141 48 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 141) 52 4 = true :=
  case4Coordinates_of_block 141 52 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 141) 56 4 = true :=
  case4Coordinates_of_block 141 56 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 141) 60 4 = true :=
  case4Coordinates_of_block 141 60 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 141) 64 4 = true :=
  case4Coordinates_of_block 141 64 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 141) 68 4 = true :=
  case4Coordinates_of_block 141 68 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 141) 72 4 = true :=
  case4Coordinates_of_block 141 72 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 141) 76 4 = true :=
  case4Coordinates_of_block 141 76 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 141) 80 4 = true :=
  case4Coordinates_of_block 141 80 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 141) 84 4 = true :=
  case4Coordinates_of_block 141 84 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 141) 88 4 = true :=
  case4Coordinates_of_block 141 88 4 case4Block141FastCheck (by decide)

theorem case4Block141CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 4 4 case4Block141CoordChunk0 case4Block141CoordChunk1

theorem case4Block141CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 8 4 case4Block141CoordinatesPrefix8 case4Block141CoordChunk2

theorem case4Block141CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 12 4 case4Block141CoordinatesPrefix12 case4Block141CoordChunk3

theorem case4Block141CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 16 4 case4Block141CoordinatesPrefix16 case4Block141CoordChunk4

theorem case4Block141CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 20 4 case4Block141CoordinatesPrefix20 case4Block141CoordChunk5

theorem case4Block141CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 24 4 case4Block141CoordinatesPrefix24 case4Block141CoordChunk6

theorem case4Block141CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 28 4 case4Block141CoordinatesPrefix28 case4Block141CoordChunk7

theorem case4Block141CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 32 4 case4Block141CoordinatesPrefix32 case4Block141CoordChunk8

theorem case4Block141CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 36 4 case4Block141CoordinatesPrefix36 case4Block141CoordChunk9

theorem case4Block141CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 40 4 case4Block141CoordinatesPrefix40 case4Block141CoordChunk10

theorem case4Block141CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 44 4 case4Block141CoordinatesPrefix44 case4Block141CoordChunk11

theorem case4Block141CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 48 4 case4Block141CoordinatesPrefix48 case4Block141CoordChunk12

theorem case4Block141CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 52 4 case4Block141CoordinatesPrefix52 case4Block141CoordChunk13

theorem case4Block141CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 56 4 case4Block141CoordinatesPrefix56 case4Block141CoordChunk14

theorem case4Block141CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 60 4 case4Block141CoordinatesPrefix60 case4Block141CoordChunk15

theorem case4Block141CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 64 4 case4Block141CoordinatesPrefix64 case4Block141CoordChunk16

theorem case4Block141CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 68 4 case4Block141CoordinatesPrefix68 case4Block141CoordChunk17

theorem case4Block141CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 72 4 case4Block141CoordinatesPrefix72 case4Block141CoordChunk18

theorem case4Block141CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 76 4 case4Block141CoordinatesPrefix76 case4Block141CoordChunk19

theorem case4Block141CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 80 4 case4Block141CoordinatesPrefix80 case4Block141CoordChunk20

theorem case4Block141CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 84 4 case4Block141CoordinatesPrefix84 case4Block141CoordChunk21

theorem case4Block141Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 141) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 141) 0 88 4 case4Block141CoordinatesPrefix88 case4Block141CoordChunk22

theorem case4Block141CacheLength :
    (case4LookupBlock case4BlockCache 141).length = 92 := by decide

theorem case4BlockChunk141 : case4RangeCheck case4BlockOk 141 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 141 case4Block141CacheLength case4Block141Coordinates)

private theorem case4Block142FastCheck : case4BlockOk 142 = true :=
  case4FastBlock_sound 142 (by decide +kernel)

theorem case4Block142CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 4 = true :=
  case4Coordinates_of_block 142 0 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 142) 4 4 = true :=
  case4Coordinates_of_block 142 4 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 142) 8 4 = true :=
  case4Coordinates_of_block 142 8 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 142) 12 4 = true :=
  case4Coordinates_of_block 142 12 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 142) 16 4 = true :=
  case4Coordinates_of_block 142 16 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 142) 20 4 = true :=
  case4Coordinates_of_block 142 20 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 142) 24 4 = true :=
  case4Coordinates_of_block 142 24 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 142) 28 4 = true :=
  case4Coordinates_of_block 142 28 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 142) 32 4 = true :=
  case4Coordinates_of_block 142 32 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 142) 36 4 = true :=
  case4Coordinates_of_block 142 36 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 142) 40 4 = true :=
  case4Coordinates_of_block 142 40 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 142) 44 4 = true :=
  case4Coordinates_of_block 142 44 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 142) 48 4 = true :=
  case4Coordinates_of_block 142 48 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 142) 52 4 = true :=
  case4Coordinates_of_block 142 52 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 142) 56 4 = true :=
  case4Coordinates_of_block 142 56 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 142) 60 4 = true :=
  case4Coordinates_of_block 142 60 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 142) 64 4 = true :=
  case4Coordinates_of_block 142 64 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 142) 68 4 = true :=
  case4Coordinates_of_block 142 68 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 142) 72 4 = true :=
  case4Coordinates_of_block 142 72 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 142) 76 4 = true :=
  case4Coordinates_of_block 142 76 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 142) 80 4 = true :=
  case4Coordinates_of_block 142 80 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 142) 84 4 = true :=
  case4Coordinates_of_block 142 84 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 142) 88 4 = true :=
  case4Coordinates_of_block 142 88 4 case4Block142FastCheck (by decide)

theorem case4Block142CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 4 4 case4Block142CoordChunk0 case4Block142CoordChunk1

theorem case4Block142CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 8 4 case4Block142CoordinatesPrefix8 case4Block142CoordChunk2

theorem case4Block142CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 12 4 case4Block142CoordinatesPrefix12 case4Block142CoordChunk3

theorem case4Block142CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 16 4 case4Block142CoordinatesPrefix16 case4Block142CoordChunk4

theorem case4Block142CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 20 4 case4Block142CoordinatesPrefix20 case4Block142CoordChunk5

theorem case4Block142CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 24 4 case4Block142CoordinatesPrefix24 case4Block142CoordChunk6

theorem case4Block142CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 28 4 case4Block142CoordinatesPrefix28 case4Block142CoordChunk7

theorem case4Block142CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 32 4 case4Block142CoordinatesPrefix32 case4Block142CoordChunk8

theorem case4Block142CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 36 4 case4Block142CoordinatesPrefix36 case4Block142CoordChunk9

theorem case4Block142CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 40 4 case4Block142CoordinatesPrefix40 case4Block142CoordChunk10

theorem case4Block142CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 44 4 case4Block142CoordinatesPrefix44 case4Block142CoordChunk11

theorem case4Block142CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 48 4 case4Block142CoordinatesPrefix48 case4Block142CoordChunk12

theorem case4Block142CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 52 4 case4Block142CoordinatesPrefix52 case4Block142CoordChunk13

theorem case4Block142CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 56 4 case4Block142CoordinatesPrefix56 case4Block142CoordChunk14

theorem case4Block142CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 60 4 case4Block142CoordinatesPrefix60 case4Block142CoordChunk15

theorem case4Block142CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 64 4 case4Block142CoordinatesPrefix64 case4Block142CoordChunk16

theorem case4Block142CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 68 4 case4Block142CoordinatesPrefix68 case4Block142CoordChunk17

theorem case4Block142CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 72 4 case4Block142CoordinatesPrefix72 case4Block142CoordChunk18

theorem case4Block142CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 76 4 case4Block142CoordinatesPrefix76 case4Block142CoordChunk19

theorem case4Block142CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 80 4 case4Block142CoordinatesPrefix80 case4Block142CoordChunk20

theorem case4Block142CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 84 4 case4Block142CoordinatesPrefix84 case4Block142CoordChunk21

theorem case4Block142Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 142) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 142) 0 88 4 case4Block142CoordinatesPrefix88 case4Block142CoordChunk22

theorem case4Block142CacheLength :
    (case4LookupBlock case4BlockCache 142).length = 92 := by decide

theorem case4BlockChunk142 : case4RangeCheck case4BlockOk 142 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 142 case4Block142CacheLength case4Block142Coordinates)

private theorem case4Block143FastCheck : case4BlockOk 143 = true :=
  case4FastBlock_sound 143 (by decide +kernel)

theorem case4Block143CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 4 = true :=
  case4Coordinates_of_block 143 0 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 143) 4 4 = true :=
  case4Coordinates_of_block 143 4 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 143) 8 4 = true :=
  case4Coordinates_of_block 143 8 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 143) 12 4 = true :=
  case4Coordinates_of_block 143 12 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 143) 16 4 = true :=
  case4Coordinates_of_block 143 16 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 143) 20 4 = true :=
  case4Coordinates_of_block 143 20 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 143) 24 4 = true :=
  case4Coordinates_of_block 143 24 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 143) 28 4 = true :=
  case4Coordinates_of_block 143 28 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 143) 32 4 = true :=
  case4Coordinates_of_block 143 32 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 143) 36 4 = true :=
  case4Coordinates_of_block 143 36 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 143) 40 4 = true :=
  case4Coordinates_of_block 143 40 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 143) 44 4 = true :=
  case4Coordinates_of_block 143 44 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 143) 48 4 = true :=
  case4Coordinates_of_block 143 48 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 143) 52 4 = true :=
  case4Coordinates_of_block 143 52 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 143) 56 4 = true :=
  case4Coordinates_of_block 143 56 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 143) 60 4 = true :=
  case4Coordinates_of_block 143 60 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 143) 64 4 = true :=
  case4Coordinates_of_block 143 64 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 143) 68 4 = true :=
  case4Coordinates_of_block 143 68 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 143) 72 4 = true :=
  case4Coordinates_of_block 143 72 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 143) 76 4 = true :=
  case4Coordinates_of_block 143 76 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 143) 80 4 = true :=
  case4Coordinates_of_block 143 80 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 143) 84 4 = true :=
  case4Coordinates_of_block 143 84 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 143) 88 4 = true :=
  case4Coordinates_of_block 143 88 4 case4Block143FastCheck (by decide)

theorem case4Block143CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 4 4 case4Block143CoordChunk0 case4Block143CoordChunk1

theorem case4Block143CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 8 4 case4Block143CoordinatesPrefix8 case4Block143CoordChunk2

theorem case4Block143CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 12 4 case4Block143CoordinatesPrefix12 case4Block143CoordChunk3

theorem case4Block143CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 16 4 case4Block143CoordinatesPrefix16 case4Block143CoordChunk4

theorem case4Block143CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 20 4 case4Block143CoordinatesPrefix20 case4Block143CoordChunk5

theorem case4Block143CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 24 4 case4Block143CoordinatesPrefix24 case4Block143CoordChunk6

theorem case4Block143CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 28 4 case4Block143CoordinatesPrefix28 case4Block143CoordChunk7

theorem case4Block143CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 32 4 case4Block143CoordinatesPrefix32 case4Block143CoordChunk8

theorem case4Block143CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 36 4 case4Block143CoordinatesPrefix36 case4Block143CoordChunk9

theorem case4Block143CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 40 4 case4Block143CoordinatesPrefix40 case4Block143CoordChunk10

theorem case4Block143CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 44 4 case4Block143CoordinatesPrefix44 case4Block143CoordChunk11

theorem case4Block143CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 48 4 case4Block143CoordinatesPrefix48 case4Block143CoordChunk12

theorem case4Block143CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 52 4 case4Block143CoordinatesPrefix52 case4Block143CoordChunk13

theorem case4Block143CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 56 4 case4Block143CoordinatesPrefix56 case4Block143CoordChunk14

theorem case4Block143CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 60 4 case4Block143CoordinatesPrefix60 case4Block143CoordChunk15

theorem case4Block143CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 64 4 case4Block143CoordinatesPrefix64 case4Block143CoordChunk16

theorem case4Block143CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 68 4 case4Block143CoordinatesPrefix68 case4Block143CoordChunk17

theorem case4Block143CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 72 4 case4Block143CoordinatesPrefix72 case4Block143CoordChunk18

theorem case4Block143CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 76 4 case4Block143CoordinatesPrefix76 case4Block143CoordChunk19

theorem case4Block143CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 80 4 case4Block143CoordinatesPrefix80 case4Block143CoordChunk20

theorem case4Block143CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 84 4 case4Block143CoordinatesPrefix84 case4Block143CoordChunk21

theorem case4Block143Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 143) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 143) 0 88 4 case4Block143CoordinatesPrefix88 case4Block143CoordChunk22

theorem case4Block143CacheLength :
    (case4LookupBlock case4BlockCache 143).length = 92 := by decide

theorem case4BlockChunk143 : case4RangeCheck case4BlockOk 143 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 143 case4Block143CacheLength case4Block143Coordinates)

end Conjectures.Erdos.P931.FourThree
