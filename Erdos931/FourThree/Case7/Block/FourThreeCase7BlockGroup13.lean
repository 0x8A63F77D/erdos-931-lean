module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block130FastCheck : case7BlockOk 130 = true :=
  case7FastBlock_sound 130 (by decide +kernel)

theorem case7Block130CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 4 = true :=
  case7Coordinates_of_block 130 0 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 130) 4 4 = true :=
  case7Coordinates_of_block 130 4 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 130) 8 4 = true :=
  case7Coordinates_of_block 130 8 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 130) 12 4 = true :=
  case7Coordinates_of_block 130 12 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 130) 16 4 = true :=
  case7Coordinates_of_block 130 16 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 130) 20 4 = true :=
  case7Coordinates_of_block 130 20 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 130) 24 4 = true :=
  case7Coordinates_of_block 130 24 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 130) 28 4 = true :=
  case7Coordinates_of_block 130 28 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 130) 32 4 = true :=
  case7Coordinates_of_block 130 32 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 130) 36 4 = true :=
  case7Coordinates_of_block 130 36 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 130) 40 4 = true :=
  case7Coordinates_of_block 130 40 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 130) 44 4 = true :=
  case7Coordinates_of_block 130 44 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 130) 48 4 = true :=
  case7Coordinates_of_block 130 48 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 130) 52 4 = true :=
  case7Coordinates_of_block 130 52 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 130) 56 4 = true :=
  case7Coordinates_of_block 130 56 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 130) 60 4 = true :=
  case7Coordinates_of_block 130 60 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 130) 64 4 = true :=
  case7Coordinates_of_block 130 64 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 130) 68 4 = true :=
  case7Coordinates_of_block 130 68 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 130) 72 4 = true :=
  case7Coordinates_of_block 130 72 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 130) 76 4 = true :=
  case7Coordinates_of_block 130 76 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 130) 80 4 = true :=
  case7Coordinates_of_block 130 80 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 130) 84 4 = true :=
  case7Coordinates_of_block 130 84 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 130) 88 4 = true :=
  case7Coordinates_of_block 130 88 4 case7Block130FastCheck (by decide)

theorem case7Block130CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 4 4 case7Block130CoordChunk0 case7Block130CoordChunk1

theorem case7Block130CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 8 4 case7Block130CoordinatesPrefix8 case7Block130CoordChunk2

theorem case7Block130CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 12 4 case7Block130CoordinatesPrefix12 case7Block130CoordChunk3

theorem case7Block130CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 16 4 case7Block130CoordinatesPrefix16 case7Block130CoordChunk4

theorem case7Block130CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 20 4 case7Block130CoordinatesPrefix20 case7Block130CoordChunk5

theorem case7Block130CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 24 4 case7Block130CoordinatesPrefix24 case7Block130CoordChunk6

theorem case7Block130CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 28 4 case7Block130CoordinatesPrefix28 case7Block130CoordChunk7

theorem case7Block130CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 32 4 case7Block130CoordinatesPrefix32 case7Block130CoordChunk8

theorem case7Block130CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 36 4 case7Block130CoordinatesPrefix36 case7Block130CoordChunk9

theorem case7Block130CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 40 4 case7Block130CoordinatesPrefix40 case7Block130CoordChunk10

theorem case7Block130CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 44 4 case7Block130CoordinatesPrefix44 case7Block130CoordChunk11

theorem case7Block130CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 48 4 case7Block130CoordinatesPrefix48 case7Block130CoordChunk12

theorem case7Block130CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 52 4 case7Block130CoordinatesPrefix52 case7Block130CoordChunk13

theorem case7Block130CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 56 4 case7Block130CoordinatesPrefix56 case7Block130CoordChunk14

theorem case7Block130CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 60 4 case7Block130CoordinatesPrefix60 case7Block130CoordChunk15

theorem case7Block130CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 64 4 case7Block130CoordinatesPrefix64 case7Block130CoordChunk16

theorem case7Block130CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 68 4 case7Block130CoordinatesPrefix68 case7Block130CoordChunk17

theorem case7Block130CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 72 4 case7Block130CoordinatesPrefix72 case7Block130CoordChunk18

theorem case7Block130CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 76 4 case7Block130CoordinatesPrefix76 case7Block130CoordChunk19

theorem case7Block130CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 80 4 case7Block130CoordinatesPrefix80 case7Block130CoordChunk20

theorem case7Block130CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 84 4 case7Block130CoordinatesPrefix84 case7Block130CoordChunk21

theorem case7Block130Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 130) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 130) 0 88 4 case7Block130CoordinatesPrefix88 case7Block130CoordChunk22

theorem case7Block130CacheLength :
    (case7LookupBlock case7BlockCache 130).length = 92 := by decide

theorem case7BlockChunk130 : case7RangeCheck case7BlockOk 130 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 130 case7Block130CacheLength case7Block130Coordinates)

private theorem case7Block131FastCheck : case7BlockOk 131 = true :=
  case7FastBlock_sound 131 (by decide +kernel)

theorem case7Block131CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 4 = true :=
  case7Coordinates_of_block 131 0 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 131) 4 4 = true :=
  case7Coordinates_of_block 131 4 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 131) 8 4 = true :=
  case7Coordinates_of_block 131 8 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 131) 12 4 = true :=
  case7Coordinates_of_block 131 12 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 131) 16 4 = true :=
  case7Coordinates_of_block 131 16 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 131) 20 4 = true :=
  case7Coordinates_of_block 131 20 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 131) 24 4 = true :=
  case7Coordinates_of_block 131 24 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 131) 28 4 = true :=
  case7Coordinates_of_block 131 28 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 131) 32 4 = true :=
  case7Coordinates_of_block 131 32 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 131) 36 4 = true :=
  case7Coordinates_of_block 131 36 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 131) 40 4 = true :=
  case7Coordinates_of_block 131 40 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 131) 44 4 = true :=
  case7Coordinates_of_block 131 44 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 131) 48 4 = true :=
  case7Coordinates_of_block 131 48 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 131) 52 4 = true :=
  case7Coordinates_of_block 131 52 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 131) 56 4 = true :=
  case7Coordinates_of_block 131 56 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 131) 60 4 = true :=
  case7Coordinates_of_block 131 60 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 131) 64 4 = true :=
  case7Coordinates_of_block 131 64 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 131) 68 4 = true :=
  case7Coordinates_of_block 131 68 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 131) 72 4 = true :=
  case7Coordinates_of_block 131 72 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 131) 76 4 = true :=
  case7Coordinates_of_block 131 76 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 131) 80 4 = true :=
  case7Coordinates_of_block 131 80 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 131) 84 4 = true :=
  case7Coordinates_of_block 131 84 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 131) 88 4 = true :=
  case7Coordinates_of_block 131 88 4 case7Block131FastCheck (by decide)

theorem case7Block131CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 4 4 case7Block131CoordChunk0 case7Block131CoordChunk1

theorem case7Block131CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 8 4 case7Block131CoordinatesPrefix8 case7Block131CoordChunk2

theorem case7Block131CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 12 4 case7Block131CoordinatesPrefix12 case7Block131CoordChunk3

theorem case7Block131CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 16 4 case7Block131CoordinatesPrefix16 case7Block131CoordChunk4

theorem case7Block131CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 20 4 case7Block131CoordinatesPrefix20 case7Block131CoordChunk5

theorem case7Block131CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 24 4 case7Block131CoordinatesPrefix24 case7Block131CoordChunk6

theorem case7Block131CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 28 4 case7Block131CoordinatesPrefix28 case7Block131CoordChunk7

theorem case7Block131CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 32 4 case7Block131CoordinatesPrefix32 case7Block131CoordChunk8

theorem case7Block131CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 36 4 case7Block131CoordinatesPrefix36 case7Block131CoordChunk9

theorem case7Block131CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 40 4 case7Block131CoordinatesPrefix40 case7Block131CoordChunk10

theorem case7Block131CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 44 4 case7Block131CoordinatesPrefix44 case7Block131CoordChunk11

theorem case7Block131CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 48 4 case7Block131CoordinatesPrefix48 case7Block131CoordChunk12

theorem case7Block131CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 52 4 case7Block131CoordinatesPrefix52 case7Block131CoordChunk13

theorem case7Block131CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 56 4 case7Block131CoordinatesPrefix56 case7Block131CoordChunk14

theorem case7Block131CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 60 4 case7Block131CoordinatesPrefix60 case7Block131CoordChunk15

theorem case7Block131CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 64 4 case7Block131CoordinatesPrefix64 case7Block131CoordChunk16

theorem case7Block131CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 68 4 case7Block131CoordinatesPrefix68 case7Block131CoordChunk17

theorem case7Block131CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 72 4 case7Block131CoordinatesPrefix72 case7Block131CoordChunk18

theorem case7Block131CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 76 4 case7Block131CoordinatesPrefix76 case7Block131CoordChunk19

theorem case7Block131CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 80 4 case7Block131CoordinatesPrefix80 case7Block131CoordChunk20

theorem case7Block131CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 84 4 case7Block131CoordinatesPrefix84 case7Block131CoordChunk21

theorem case7Block131Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 131) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 131) 0 88 4 case7Block131CoordinatesPrefix88 case7Block131CoordChunk22

theorem case7Block131CacheLength :
    (case7LookupBlock case7BlockCache 131).length = 92 := by decide

theorem case7BlockChunk131 : case7RangeCheck case7BlockOk 131 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 131 case7Block131CacheLength case7Block131Coordinates)

private theorem case7Block132FastCheck : case7BlockOk 132 = true :=
  case7FastBlock_sound 132 (by decide +kernel)

theorem case7Block132CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 4 = true :=
  case7Coordinates_of_block 132 0 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 132) 4 4 = true :=
  case7Coordinates_of_block 132 4 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 132) 8 4 = true :=
  case7Coordinates_of_block 132 8 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 132) 12 4 = true :=
  case7Coordinates_of_block 132 12 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 132) 16 4 = true :=
  case7Coordinates_of_block 132 16 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 132) 20 4 = true :=
  case7Coordinates_of_block 132 20 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 132) 24 4 = true :=
  case7Coordinates_of_block 132 24 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 132) 28 4 = true :=
  case7Coordinates_of_block 132 28 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 132) 32 4 = true :=
  case7Coordinates_of_block 132 32 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 132) 36 4 = true :=
  case7Coordinates_of_block 132 36 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 132) 40 4 = true :=
  case7Coordinates_of_block 132 40 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 132) 44 4 = true :=
  case7Coordinates_of_block 132 44 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 132) 48 4 = true :=
  case7Coordinates_of_block 132 48 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 132) 52 4 = true :=
  case7Coordinates_of_block 132 52 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 132) 56 4 = true :=
  case7Coordinates_of_block 132 56 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 132) 60 4 = true :=
  case7Coordinates_of_block 132 60 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 132) 64 4 = true :=
  case7Coordinates_of_block 132 64 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 132) 68 4 = true :=
  case7Coordinates_of_block 132 68 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 132) 72 4 = true :=
  case7Coordinates_of_block 132 72 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 132) 76 4 = true :=
  case7Coordinates_of_block 132 76 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 132) 80 4 = true :=
  case7Coordinates_of_block 132 80 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 132) 84 4 = true :=
  case7Coordinates_of_block 132 84 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 132) 88 4 = true :=
  case7Coordinates_of_block 132 88 4 case7Block132FastCheck (by decide)

theorem case7Block132CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 4 4 case7Block132CoordChunk0 case7Block132CoordChunk1

theorem case7Block132CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 8 4 case7Block132CoordinatesPrefix8 case7Block132CoordChunk2

theorem case7Block132CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 12 4 case7Block132CoordinatesPrefix12 case7Block132CoordChunk3

theorem case7Block132CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 16 4 case7Block132CoordinatesPrefix16 case7Block132CoordChunk4

theorem case7Block132CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 20 4 case7Block132CoordinatesPrefix20 case7Block132CoordChunk5

theorem case7Block132CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 24 4 case7Block132CoordinatesPrefix24 case7Block132CoordChunk6

theorem case7Block132CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 28 4 case7Block132CoordinatesPrefix28 case7Block132CoordChunk7

theorem case7Block132CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 32 4 case7Block132CoordinatesPrefix32 case7Block132CoordChunk8

theorem case7Block132CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 36 4 case7Block132CoordinatesPrefix36 case7Block132CoordChunk9

theorem case7Block132CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 40 4 case7Block132CoordinatesPrefix40 case7Block132CoordChunk10

theorem case7Block132CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 44 4 case7Block132CoordinatesPrefix44 case7Block132CoordChunk11

theorem case7Block132CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 48 4 case7Block132CoordinatesPrefix48 case7Block132CoordChunk12

theorem case7Block132CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 52 4 case7Block132CoordinatesPrefix52 case7Block132CoordChunk13

theorem case7Block132CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 56 4 case7Block132CoordinatesPrefix56 case7Block132CoordChunk14

theorem case7Block132CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 60 4 case7Block132CoordinatesPrefix60 case7Block132CoordChunk15

theorem case7Block132CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 64 4 case7Block132CoordinatesPrefix64 case7Block132CoordChunk16

theorem case7Block132CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 68 4 case7Block132CoordinatesPrefix68 case7Block132CoordChunk17

theorem case7Block132CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 72 4 case7Block132CoordinatesPrefix72 case7Block132CoordChunk18

theorem case7Block132CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 76 4 case7Block132CoordinatesPrefix76 case7Block132CoordChunk19

theorem case7Block132CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 80 4 case7Block132CoordinatesPrefix80 case7Block132CoordChunk20

theorem case7Block132CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 84 4 case7Block132CoordinatesPrefix84 case7Block132CoordChunk21

theorem case7Block132Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 132) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 132) 0 88 4 case7Block132CoordinatesPrefix88 case7Block132CoordChunk22

theorem case7Block132CacheLength :
    (case7LookupBlock case7BlockCache 132).length = 92 := by decide

theorem case7BlockChunk132 : case7RangeCheck case7BlockOk 132 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 132 case7Block132CacheLength case7Block132Coordinates)

private theorem case7Block133FastCheck : case7BlockOk 133 = true :=
  case7FastBlock_sound 133 (by decide +kernel)

theorem case7Block133CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 4 = true :=
  case7Coordinates_of_block 133 0 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 133) 4 4 = true :=
  case7Coordinates_of_block 133 4 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 133) 8 4 = true :=
  case7Coordinates_of_block 133 8 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 133) 12 4 = true :=
  case7Coordinates_of_block 133 12 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 133) 16 4 = true :=
  case7Coordinates_of_block 133 16 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 133) 20 4 = true :=
  case7Coordinates_of_block 133 20 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 133) 24 4 = true :=
  case7Coordinates_of_block 133 24 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 133) 28 4 = true :=
  case7Coordinates_of_block 133 28 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 133) 32 4 = true :=
  case7Coordinates_of_block 133 32 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 133) 36 4 = true :=
  case7Coordinates_of_block 133 36 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 133) 40 4 = true :=
  case7Coordinates_of_block 133 40 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 133) 44 4 = true :=
  case7Coordinates_of_block 133 44 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 133) 48 4 = true :=
  case7Coordinates_of_block 133 48 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 133) 52 4 = true :=
  case7Coordinates_of_block 133 52 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 133) 56 4 = true :=
  case7Coordinates_of_block 133 56 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 133) 60 4 = true :=
  case7Coordinates_of_block 133 60 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 133) 64 4 = true :=
  case7Coordinates_of_block 133 64 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 133) 68 4 = true :=
  case7Coordinates_of_block 133 68 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 133) 72 4 = true :=
  case7Coordinates_of_block 133 72 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 133) 76 4 = true :=
  case7Coordinates_of_block 133 76 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 133) 80 4 = true :=
  case7Coordinates_of_block 133 80 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 133) 84 4 = true :=
  case7Coordinates_of_block 133 84 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 133) 88 4 = true :=
  case7Coordinates_of_block 133 88 4 case7Block133FastCheck (by decide)

theorem case7Block133CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 4 4 case7Block133CoordChunk0 case7Block133CoordChunk1

theorem case7Block133CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 8 4 case7Block133CoordinatesPrefix8 case7Block133CoordChunk2

theorem case7Block133CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 12 4 case7Block133CoordinatesPrefix12 case7Block133CoordChunk3

theorem case7Block133CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 16 4 case7Block133CoordinatesPrefix16 case7Block133CoordChunk4

theorem case7Block133CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 20 4 case7Block133CoordinatesPrefix20 case7Block133CoordChunk5

theorem case7Block133CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 24 4 case7Block133CoordinatesPrefix24 case7Block133CoordChunk6

theorem case7Block133CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 28 4 case7Block133CoordinatesPrefix28 case7Block133CoordChunk7

theorem case7Block133CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 32 4 case7Block133CoordinatesPrefix32 case7Block133CoordChunk8

theorem case7Block133CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 36 4 case7Block133CoordinatesPrefix36 case7Block133CoordChunk9

theorem case7Block133CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 40 4 case7Block133CoordinatesPrefix40 case7Block133CoordChunk10

theorem case7Block133CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 44 4 case7Block133CoordinatesPrefix44 case7Block133CoordChunk11

theorem case7Block133CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 48 4 case7Block133CoordinatesPrefix48 case7Block133CoordChunk12

theorem case7Block133CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 52 4 case7Block133CoordinatesPrefix52 case7Block133CoordChunk13

theorem case7Block133CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 56 4 case7Block133CoordinatesPrefix56 case7Block133CoordChunk14

theorem case7Block133CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 60 4 case7Block133CoordinatesPrefix60 case7Block133CoordChunk15

theorem case7Block133CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 64 4 case7Block133CoordinatesPrefix64 case7Block133CoordChunk16

theorem case7Block133CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 68 4 case7Block133CoordinatesPrefix68 case7Block133CoordChunk17

theorem case7Block133CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 72 4 case7Block133CoordinatesPrefix72 case7Block133CoordChunk18

theorem case7Block133CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 76 4 case7Block133CoordinatesPrefix76 case7Block133CoordChunk19

theorem case7Block133CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 80 4 case7Block133CoordinatesPrefix80 case7Block133CoordChunk20

theorem case7Block133CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 84 4 case7Block133CoordinatesPrefix84 case7Block133CoordChunk21

theorem case7Block133Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 133) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 133) 0 88 4 case7Block133CoordinatesPrefix88 case7Block133CoordChunk22

theorem case7Block133CacheLength :
    (case7LookupBlock case7BlockCache 133).length = 92 := by decide

theorem case7BlockChunk133 : case7RangeCheck case7BlockOk 133 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 133 case7Block133CacheLength case7Block133Coordinates)

private theorem case7Block134FastCheck : case7BlockOk 134 = true :=
  case7FastBlock_sound 134 (by decide +kernel)

theorem case7Block134CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 4 = true :=
  case7Coordinates_of_block 134 0 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 134) 4 4 = true :=
  case7Coordinates_of_block 134 4 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 134) 8 4 = true :=
  case7Coordinates_of_block 134 8 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 134) 12 4 = true :=
  case7Coordinates_of_block 134 12 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 134) 16 4 = true :=
  case7Coordinates_of_block 134 16 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 134) 20 4 = true :=
  case7Coordinates_of_block 134 20 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 134) 24 4 = true :=
  case7Coordinates_of_block 134 24 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 134) 28 4 = true :=
  case7Coordinates_of_block 134 28 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 134) 32 4 = true :=
  case7Coordinates_of_block 134 32 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 134) 36 4 = true :=
  case7Coordinates_of_block 134 36 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 134) 40 4 = true :=
  case7Coordinates_of_block 134 40 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 134) 44 4 = true :=
  case7Coordinates_of_block 134 44 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 134) 48 4 = true :=
  case7Coordinates_of_block 134 48 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 134) 52 4 = true :=
  case7Coordinates_of_block 134 52 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 134) 56 4 = true :=
  case7Coordinates_of_block 134 56 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 134) 60 4 = true :=
  case7Coordinates_of_block 134 60 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 134) 64 4 = true :=
  case7Coordinates_of_block 134 64 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 134) 68 4 = true :=
  case7Coordinates_of_block 134 68 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 134) 72 4 = true :=
  case7Coordinates_of_block 134 72 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 134) 76 4 = true :=
  case7Coordinates_of_block 134 76 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 134) 80 4 = true :=
  case7Coordinates_of_block 134 80 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 134) 84 4 = true :=
  case7Coordinates_of_block 134 84 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 134) 88 4 = true :=
  case7Coordinates_of_block 134 88 4 case7Block134FastCheck (by decide)

theorem case7Block134CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 4 4 case7Block134CoordChunk0 case7Block134CoordChunk1

theorem case7Block134CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 8 4 case7Block134CoordinatesPrefix8 case7Block134CoordChunk2

theorem case7Block134CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 12 4 case7Block134CoordinatesPrefix12 case7Block134CoordChunk3

theorem case7Block134CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 16 4 case7Block134CoordinatesPrefix16 case7Block134CoordChunk4

theorem case7Block134CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 20 4 case7Block134CoordinatesPrefix20 case7Block134CoordChunk5

theorem case7Block134CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 24 4 case7Block134CoordinatesPrefix24 case7Block134CoordChunk6

theorem case7Block134CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 28 4 case7Block134CoordinatesPrefix28 case7Block134CoordChunk7

theorem case7Block134CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 32 4 case7Block134CoordinatesPrefix32 case7Block134CoordChunk8

theorem case7Block134CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 36 4 case7Block134CoordinatesPrefix36 case7Block134CoordChunk9

theorem case7Block134CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 40 4 case7Block134CoordinatesPrefix40 case7Block134CoordChunk10

theorem case7Block134CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 44 4 case7Block134CoordinatesPrefix44 case7Block134CoordChunk11

theorem case7Block134CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 48 4 case7Block134CoordinatesPrefix48 case7Block134CoordChunk12

theorem case7Block134CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 52 4 case7Block134CoordinatesPrefix52 case7Block134CoordChunk13

theorem case7Block134CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 56 4 case7Block134CoordinatesPrefix56 case7Block134CoordChunk14

theorem case7Block134CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 60 4 case7Block134CoordinatesPrefix60 case7Block134CoordChunk15

theorem case7Block134CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 64 4 case7Block134CoordinatesPrefix64 case7Block134CoordChunk16

theorem case7Block134CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 68 4 case7Block134CoordinatesPrefix68 case7Block134CoordChunk17

theorem case7Block134CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 72 4 case7Block134CoordinatesPrefix72 case7Block134CoordChunk18

theorem case7Block134CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 76 4 case7Block134CoordinatesPrefix76 case7Block134CoordChunk19

theorem case7Block134CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 80 4 case7Block134CoordinatesPrefix80 case7Block134CoordChunk20

theorem case7Block134CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 84 4 case7Block134CoordinatesPrefix84 case7Block134CoordChunk21

theorem case7Block134Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 134) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 134) 0 88 4 case7Block134CoordinatesPrefix88 case7Block134CoordChunk22

theorem case7Block134CacheLength :
    (case7LookupBlock case7BlockCache 134).length = 92 := by decide

theorem case7BlockChunk134 : case7RangeCheck case7BlockOk 134 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 134 case7Block134CacheLength case7Block134Coordinates)

private theorem case7Block135FastCheck : case7BlockOk 135 = true :=
  case7FastBlock_sound 135 (by decide +kernel)

theorem case7Block135CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 4 = true :=
  case7Coordinates_of_block 135 0 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 135) 4 4 = true :=
  case7Coordinates_of_block 135 4 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 135) 8 4 = true :=
  case7Coordinates_of_block 135 8 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 135) 12 4 = true :=
  case7Coordinates_of_block 135 12 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 135) 16 4 = true :=
  case7Coordinates_of_block 135 16 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 135) 20 4 = true :=
  case7Coordinates_of_block 135 20 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 135) 24 4 = true :=
  case7Coordinates_of_block 135 24 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 135) 28 4 = true :=
  case7Coordinates_of_block 135 28 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 135) 32 4 = true :=
  case7Coordinates_of_block 135 32 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 135) 36 4 = true :=
  case7Coordinates_of_block 135 36 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 135) 40 4 = true :=
  case7Coordinates_of_block 135 40 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 135) 44 4 = true :=
  case7Coordinates_of_block 135 44 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 135) 48 4 = true :=
  case7Coordinates_of_block 135 48 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 135) 52 4 = true :=
  case7Coordinates_of_block 135 52 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 135) 56 4 = true :=
  case7Coordinates_of_block 135 56 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 135) 60 4 = true :=
  case7Coordinates_of_block 135 60 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 135) 64 4 = true :=
  case7Coordinates_of_block 135 64 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 135) 68 4 = true :=
  case7Coordinates_of_block 135 68 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 135) 72 4 = true :=
  case7Coordinates_of_block 135 72 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 135) 76 4 = true :=
  case7Coordinates_of_block 135 76 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 135) 80 4 = true :=
  case7Coordinates_of_block 135 80 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 135) 84 4 = true :=
  case7Coordinates_of_block 135 84 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 135) 88 4 = true :=
  case7Coordinates_of_block 135 88 4 case7Block135FastCheck (by decide)

theorem case7Block135CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 4 4 case7Block135CoordChunk0 case7Block135CoordChunk1

theorem case7Block135CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 8 4 case7Block135CoordinatesPrefix8 case7Block135CoordChunk2

theorem case7Block135CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 12 4 case7Block135CoordinatesPrefix12 case7Block135CoordChunk3

theorem case7Block135CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 16 4 case7Block135CoordinatesPrefix16 case7Block135CoordChunk4

theorem case7Block135CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 20 4 case7Block135CoordinatesPrefix20 case7Block135CoordChunk5

theorem case7Block135CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 24 4 case7Block135CoordinatesPrefix24 case7Block135CoordChunk6

theorem case7Block135CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 28 4 case7Block135CoordinatesPrefix28 case7Block135CoordChunk7

theorem case7Block135CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 32 4 case7Block135CoordinatesPrefix32 case7Block135CoordChunk8

theorem case7Block135CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 36 4 case7Block135CoordinatesPrefix36 case7Block135CoordChunk9

theorem case7Block135CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 40 4 case7Block135CoordinatesPrefix40 case7Block135CoordChunk10

theorem case7Block135CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 44 4 case7Block135CoordinatesPrefix44 case7Block135CoordChunk11

theorem case7Block135CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 48 4 case7Block135CoordinatesPrefix48 case7Block135CoordChunk12

theorem case7Block135CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 52 4 case7Block135CoordinatesPrefix52 case7Block135CoordChunk13

theorem case7Block135CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 56 4 case7Block135CoordinatesPrefix56 case7Block135CoordChunk14

theorem case7Block135CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 60 4 case7Block135CoordinatesPrefix60 case7Block135CoordChunk15

theorem case7Block135CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 64 4 case7Block135CoordinatesPrefix64 case7Block135CoordChunk16

theorem case7Block135CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 68 4 case7Block135CoordinatesPrefix68 case7Block135CoordChunk17

theorem case7Block135CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 72 4 case7Block135CoordinatesPrefix72 case7Block135CoordChunk18

theorem case7Block135CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 76 4 case7Block135CoordinatesPrefix76 case7Block135CoordChunk19

theorem case7Block135CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 80 4 case7Block135CoordinatesPrefix80 case7Block135CoordChunk20

theorem case7Block135CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 84 4 case7Block135CoordinatesPrefix84 case7Block135CoordChunk21

theorem case7Block135Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 135) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 135) 0 88 4 case7Block135CoordinatesPrefix88 case7Block135CoordChunk22

theorem case7Block135CacheLength :
    (case7LookupBlock case7BlockCache 135).length = 92 := by decide

theorem case7BlockChunk135 : case7RangeCheck case7BlockOk 135 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 135 case7Block135CacheLength case7Block135Coordinates)

private theorem case7Block136FastCheck : case7BlockOk 136 = true :=
  case7FastBlock_sound 136 (by decide +kernel)

theorem case7Block136CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 4 = true :=
  case7Coordinates_of_block 136 0 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 136) 4 4 = true :=
  case7Coordinates_of_block 136 4 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 136) 8 4 = true :=
  case7Coordinates_of_block 136 8 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 136) 12 4 = true :=
  case7Coordinates_of_block 136 12 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 136) 16 4 = true :=
  case7Coordinates_of_block 136 16 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 136) 20 4 = true :=
  case7Coordinates_of_block 136 20 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 136) 24 4 = true :=
  case7Coordinates_of_block 136 24 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 136) 28 4 = true :=
  case7Coordinates_of_block 136 28 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 136) 32 4 = true :=
  case7Coordinates_of_block 136 32 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 136) 36 4 = true :=
  case7Coordinates_of_block 136 36 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 136) 40 4 = true :=
  case7Coordinates_of_block 136 40 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 136) 44 4 = true :=
  case7Coordinates_of_block 136 44 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 136) 48 4 = true :=
  case7Coordinates_of_block 136 48 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 136) 52 4 = true :=
  case7Coordinates_of_block 136 52 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 136) 56 4 = true :=
  case7Coordinates_of_block 136 56 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 136) 60 4 = true :=
  case7Coordinates_of_block 136 60 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 136) 64 4 = true :=
  case7Coordinates_of_block 136 64 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 136) 68 4 = true :=
  case7Coordinates_of_block 136 68 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 136) 72 4 = true :=
  case7Coordinates_of_block 136 72 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 136) 76 4 = true :=
  case7Coordinates_of_block 136 76 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 136) 80 4 = true :=
  case7Coordinates_of_block 136 80 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 136) 84 4 = true :=
  case7Coordinates_of_block 136 84 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 136) 88 4 = true :=
  case7Coordinates_of_block 136 88 4 case7Block136FastCheck (by decide)

theorem case7Block136CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 4 4 case7Block136CoordChunk0 case7Block136CoordChunk1

theorem case7Block136CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 8 4 case7Block136CoordinatesPrefix8 case7Block136CoordChunk2

theorem case7Block136CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 12 4 case7Block136CoordinatesPrefix12 case7Block136CoordChunk3

theorem case7Block136CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 16 4 case7Block136CoordinatesPrefix16 case7Block136CoordChunk4

theorem case7Block136CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 20 4 case7Block136CoordinatesPrefix20 case7Block136CoordChunk5

theorem case7Block136CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 24 4 case7Block136CoordinatesPrefix24 case7Block136CoordChunk6

theorem case7Block136CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 28 4 case7Block136CoordinatesPrefix28 case7Block136CoordChunk7

theorem case7Block136CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 32 4 case7Block136CoordinatesPrefix32 case7Block136CoordChunk8

theorem case7Block136CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 36 4 case7Block136CoordinatesPrefix36 case7Block136CoordChunk9

theorem case7Block136CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 40 4 case7Block136CoordinatesPrefix40 case7Block136CoordChunk10

theorem case7Block136CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 44 4 case7Block136CoordinatesPrefix44 case7Block136CoordChunk11

theorem case7Block136CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 48 4 case7Block136CoordinatesPrefix48 case7Block136CoordChunk12

theorem case7Block136CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 52 4 case7Block136CoordinatesPrefix52 case7Block136CoordChunk13

theorem case7Block136CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 56 4 case7Block136CoordinatesPrefix56 case7Block136CoordChunk14

theorem case7Block136CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 60 4 case7Block136CoordinatesPrefix60 case7Block136CoordChunk15

theorem case7Block136CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 64 4 case7Block136CoordinatesPrefix64 case7Block136CoordChunk16

theorem case7Block136CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 68 4 case7Block136CoordinatesPrefix68 case7Block136CoordChunk17

theorem case7Block136CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 72 4 case7Block136CoordinatesPrefix72 case7Block136CoordChunk18

theorem case7Block136CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 76 4 case7Block136CoordinatesPrefix76 case7Block136CoordChunk19

theorem case7Block136CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 80 4 case7Block136CoordinatesPrefix80 case7Block136CoordChunk20

theorem case7Block136CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 84 4 case7Block136CoordinatesPrefix84 case7Block136CoordChunk21

theorem case7Block136Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 136) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 136) 0 88 4 case7Block136CoordinatesPrefix88 case7Block136CoordChunk22

theorem case7Block136CacheLength :
    (case7LookupBlock case7BlockCache 136).length = 92 := by decide

theorem case7BlockChunk136 : case7RangeCheck case7BlockOk 136 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 136 case7Block136CacheLength case7Block136Coordinates)

private theorem case7Block137FastCheck : case7BlockOk 137 = true :=
  case7FastBlock_sound 137 (by decide +kernel)

theorem case7Block137CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 4 = true :=
  case7Coordinates_of_block 137 0 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 137) 4 4 = true :=
  case7Coordinates_of_block 137 4 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 137) 8 4 = true :=
  case7Coordinates_of_block 137 8 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 137) 12 4 = true :=
  case7Coordinates_of_block 137 12 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 137) 16 4 = true :=
  case7Coordinates_of_block 137 16 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 137) 20 4 = true :=
  case7Coordinates_of_block 137 20 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 137) 24 4 = true :=
  case7Coordinates_of_block 137 24 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 137) 28 4 = true :=
  case7Coordinates_of_block 137 28 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 137) 32 4 = true :=
  case7Coordinates_of_block 137 32 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 137) 36 4 = true :=
  case7Coordinates_of_block 137 36 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 137) 40 4 = true :=
  case7Coordinates_of_block 137 40 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 137) 44 4 = true :=
  case7Coordinates_of_block 137 44 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 137) 48 4 = true :=
  case7Coordinates_of_block 137 48 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 137) 52 4 = true :=
  case7Coordinates_of_block 137 52 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 137) 56 4 = true :=
  case7Coordinates_of_block 137 56 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 137) 60 4 = true :=
  case7Coordinates_of_block 137 60 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 137) 64 4 = true :=
  case7Coordinates_of_block 137 64 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 137) 68 4 = true :=
  case7Coordinates_of_block 137 68 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 137) 72 4 = true :=
  case7Coordinates_of_block 137 72 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 137) 76 4 = true :=
  case7Coordinates_of_block 137 76 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 137) 80 4 = true :=
  case7Coordinates_of_block 137 80 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 137) 84 4 = true :=
  case7Coordinates_of_block 137 84 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 137) 88 4 = true :=
  case7Coordinates_of_block 137 88 4 case7Block137FastCheck (by decide)

theorem case7Block137CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 4 4 case7Block137CoordChunk0 case7Block137CoordChunk1

theorem case7Block137CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 8 4 case7Block137CoordinatesPrefix8 case7Block137CoordChunk2

theorem case7Block137CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 12 4 case7Block137CoordinatesPrefix12 case7Block137CoordChunk3

theorem case7Block137CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 16 4 case7Block137CoordinatesPrefix16 case7Block137CoordChunk4

theorem case7Block137CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 20 4 case7Block137CoordinatesPrefix20 case7Block137CoordChunk5

theorem case7Block137CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 24 4 case7Block137CoordinatesPrefix24 case7Block137CoordChunk6

theorem case7Block137CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 28 4 case7Block137CoordinatesPrefix28 case7Block137CoordChunk7

theorem case7Block137CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 32 4 case7Block137CoordinatesPrefix32 case7Block137CoordChunk8

theorem case7Block137CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 36 4 case7Block137CoordinatesPrefix36 case7Block137CoordChunk9

theorem case7Block137CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 40 4 case7Block137CoordinatesPrefix40 case7Block137CoordChunk10

theorem case7Block137CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 44 4 case7Block137CoordinatesPrefix44 case7Block137CoordChunk11

theorem case7Block137CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 48 4 case7Block137CoordinatesPrefix48 case7Block137CoordChunk12

theorem case7Block137CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 52 4 case7Block137CoordinatesPrefix52 case7Block137CoordChunk13

theorem case7Block137CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 56 4 case7Block137CoordinatesPrefix56 case7Block137CoordChunk14

theorem case7Block137CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 60 4 case7Block137CoordinatesPrefix60 case7Block137CoordChunk15

theorem case7Block137CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 64 4 case7Block137CoordinatesPrefix64 case7Block137CoordChunk16

theorem case7Block137CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 68 4 case7Block137CoordinatesPrefix68 case7Block137CoordChunk17

theorem case7Block137CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 72 4 case7Block137CoordinatesPrefix72 case7Block137CoordChunk18

theorem case7Block137CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 76 4 case7Block137CoordinatesPrefix76 case7Block137CoordChunk19

theorem case7Block137CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 80 4 case7Block137CoordinatesPrefix80 case7Block137CoordChunk20

theorem case7Block137CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 84 4 case7Block137CoordinatesPrefix84 case7Block137CoordChunk21

theorem case7Block137Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 137) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 137) 0 88 4 case7Block137CoordinatesPrefix88 case7Block137CoordChunk22

theorem case7Block137CacheLength :
    (case7LookupBlock case7BlockCache 137).length = 92 := by decide

theorem case7BlockChunk137 : case7RangeCheck case7BlockOk 137 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 137 case7Block137CacheLength case7Block137Coordinates)

private theorem case7Block138FastCheck : case7BlockOk 138 = true :=
  case7FastBlock_sound 138 (by decide +kernel)

theorem case7Block138CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 4 = true :=
  case7Coordinates_of_block 138 0 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 138) 4 4 = true :=
  case7Coordinates_of_block 138 4 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 138) 8 4 = true :=
  case7Coordinates_of_block 138 8 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 138) 12 4 = true :=
  case7Coordinates_of_block 138 12 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 138) 16 4 = true :=
  case7Coordinates_of_block 138 16 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 138) 20 4 = true :=
  case7Coordinates_of_block 138 20 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 138) 24 4 = true :=
  case7Coordinates_of_block 138 24 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 138) 28 4 = true :=
  case7Coordinates_of_block 138 28 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 138) 32 4 = true :=
  case7Coordinates_of_block 138 32 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 138) 36 4 = true :=
  case7Coordinates_of_block 138 36 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 138) 40 4 = true :=
  case7Coordinates_of_block 138 40 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 138) 44 4 = true :=
  case7Coordinates_of_block 138 44 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 138) 48 4 = true :=
  case7Coordinates_of_block 138 48 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 138) 52 4 = true :=
  case7Coordinates_of_block 138 52 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 138) 56 4 = true :=
  case7Coordinates_of_block 138 56 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 138) 60 4 = true :=
  case7Coordinates_of_block 138 60 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 138) 64 4 = true :=
  case7Coordinates_of_block 138 64 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 138) 68 4 = true :=
  case7Coordinates_of_block 138 68 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 138) 72 4 = true :=
  case7Coordinates_of_block 138 72 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 138) 76 4 = true :=
  case7Coordinates_of_block 138 76 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 138) 80 4 = true :=
  case7Coordinates_of_block 138 80 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 138) 84 4 = true :=
  case7Coordinates_of_block 138 84 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 138) 88 4 = true :=
  case7Coordinates_of_block 138 88 4 case7Block138FastCheck (by decide)

theorem case7Block138CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 4 4 case7Block138CoordChunk0 case7Block138CoordChunk1

theorem case7Block138CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 8 4 case7Block138CoordinatesPrefix8 case7Block138CoordChunk2

theorem case7Block138CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 12 4 case7Block138CoordinatesPrefix12 case7Block138CoordChunk3

theorem case7Block138CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 16 4 case7Block138CoordinatesPrefix16 case7Block138CoordChunk4

theorem case7Block138CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 20 4 case7Block138CoordinatesPrefix20 case7Block138CoordChunk5

theorem case7Block138CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 24 4 case7Block138CoordinatesPrefix24 case7Block138CoordChunk6

theorem case7Block138CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 28 4 case7Block138CoordinatesPrefix28 case7Block138CoordChunk7

theorem case7Block138CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 32 4 case7Block138CoordinatesPrefix32 case7Block138CoordChunk8

theorem case7Block138CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 36 4 case7Block138CoordinatesPrefix36 case7Block138CoordChunk9

theorem case7Block138CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 40 4 case7Block138CoordinatesPrefix40 case7Block138CoordChunk10

theorem case7Block138CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 44 4 case7Block138CoordinatesPrefix44 case7Block138CoordChunk11

theorem case7Block138CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 48 4 case7Block138CoordinatesPrefix48 case7Block138CoordChunk12

theorem case7Block138CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 52 4 case7Block138CoordinatesPrefix52 case7Block138CoordChunk13

theorem case7Block138CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 56 4 case7Block138CoordinatesPrefix56 case7Block138CoordChunk14

theorem case7Block138CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 60 4 case7Block138CoordinatesPrefix60 case7Block138CoordChunk15

theorem case7Block138CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 64 4 case7Block138CoordinatesPrefix64 case7Block138CoordChunk16

theorem case7Block138CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 68 4 case7Block138CoordinatesPrefix68 case7Block138CoordChunk17

theorem case7Block138CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 72 4 case7Block138CoordinatesPrefix72 case7Block138CoordChunk18

theorem case7Block138CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 76 4 case7Block138CoordinatesPrefix76 case7Block138CoordChunk19

theorem case7Block138CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 80 4 case7Block138CoordinatesPrefix80 case7Block138CoordChunk20

theorem case7Block138CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 84 4 case7Block138CoordinatesPrefix84 case7Block138CoordChunk21

theorem case7Block138Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 138) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 138) 0 88 4 case7Block138CoordinatesPrefix88 case7Block138CoordChunk22

theorem case7Block138CacheLength :
    (case7LookupBlock case7BlockCache 138).length = 92 := by decide

theorem case7BlockChunk138 : case7RangeCheck case7BlockOk 138 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 138 case7Block138CacheLength case7Block138Coordinates)

private theorem case7Block139FastCheck : case7BlockOk 139 = true :=
  case7FastBlock_sound 139 (by decide +kernel)

theorem case7Block139CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 4 = true :=
  case7Coordinates_of_block 139 0 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 139) 4 4 = true :=
  case7Coordinates_of_block 139 4 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 139) 8 4 = true :=
  case7Coordinates_of_block 139 8 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 139) 12 4 = true :=
  case7Coordinates_of_block 139 12 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 139) 16 4 = true :=
  case7Coordinates_of_block 139 16 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 139) 20 4 = true :=
  case7Coordinates_of_block 139 20 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 139) 24 4 = true :=
  case7Coordinates_of_block 139 24 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 139) 28 4 = true :=
  case7Coordinates_of_block 139 28 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 139) 32 4 = true :=
  case7Coordinates_of_block 139 32 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 139) 36 4 = true :=
  case7Coordinates_of_block 139 36 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 139) 40 4 = true :=
  case7Coordinates_of_block 139 40 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 139) 44 4 = true :=
  case7Coordinates_of_block 139 44 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 139) 48 4 = true :=
  case7Coordinates_of_block 139 48 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 139) 52 4 = true :=
  case7Coordinates_of_block 139 52 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 139) 56 4 = true :=
  case7Coordinates_of_block 139 56 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 139) 60 4 = true :=
  case7Coordinates_of_block 139 60 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 139) 64 4 = true :=
  case7Coordinates_of_block 139 64 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 139) 68 4 = true :=
  case7Coordinates_of_block 139 68 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 139) 72 4 = true :=
  case7Coordinates_of_block 139 72 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 139) 76 4 = true :=
  case7Coordinates_of_block 139 76 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 139) 80 4 = true :=
  case7Coordinates_of_block 139 80 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 139) 84 4 = true :=
  case7Coordinates_of_block 139 84 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 139) 88 4 = true :=
  case7Coordinates_of_block 139 88 4 case7Block139FastCheck (by decide)

theorem case7Block139CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 4 4 case7Block139CoordChunk0 case7Block139CoordChunk1

theorem case7Block139CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 8 4 case7Block139CoordinatesPrefix8 case7Block139CoordChunk2

theorem case7Block139CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 12 4 case7Block139CoordinatesPrefix12 case7Block139CoordChunk3

theorem case7Block139CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 16 4 case7Block139CoordinatesPrefix16 case7Block139CoordChunk4

theorem case7Block139CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 20 4 case7Block139CoordinatesPrefix20 case7Block139CoordChunk5

theorem case7Block139CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 24 4 case7Block139CoordinatesPrefix24 case7Block139CoordChunk6

theorem case7Block139CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 28 4 case7Block139CoordinatesPrefix28 case7Block139CoordChunk7

theorem case7Block139CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 32 4 case7Block139CoordinatesPrefix32 case7Block139CoordChunk8

theorem case7Block139CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 36 4 case7Block139CoordinatesPrefix36 case7Block139CoordChunk9

theorem case7Block139CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 40 4 case7Block139CoordinatesPrefix40 case7Block139CoordChunk10

theorem case7Block139CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 44 4 case7Block139CoordinatesPrefix44 case7Block139CoordChunk11

theorem case7Block139CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 48 4 case7Block139CoordinatesPrefix48 case7Block139CoordChunk12

theorem case7Block139CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 52 4 case7Block139CoordinatesPrefix52 case7Block139CoordChunk13

theorem case7Block139CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 56 4 case7Block139CoordinatesPrefix56 case7Block139CoordChunk14

theorem case7Block139CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 60 4 case7Block139CoordinatesPrefix60 case7Block139CoordChunk15

theorem case7Block139CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 64 4 case7Block139CoordinatesPrefix64 case7Block139CoordChunk16

theorem case7Block139CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 68 4 case7Block139CoordinatesPrefix68 case7Block139CoordChunk17

theorem case7Block139CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 72 4 case7Block139CoordinatesPrefix72 case7Block139CoordChunk18

theorem case7Block139CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 76 4 case7Block139CoordinatesPrefix76 case7Block139CoordChunk19

theorem case7Block139CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 80 4 case7Block139CoordinatesPrefix80 case7Block139CoordChunk20

theorem case7Block139CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 84 4 case7Block139CoordinatesPrefix84 case7Block139CoordChunk21

theorem case7Block139Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 139) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 139) 0 88 4 case7Block139CoordinatesPrefix88 case7Block139CoordChunk22

theorem case7Block139CacheLength :
    (case7LookupBlock case7BlockCache 139).length = 92 := by decide

theorem case7BlockChunk139 : case7RangeCheck case7BlockOk 139 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 139 case7Block139CacheLength case7Block139Coordinates)

end Conjectures.Erdos.P931.FourThree
