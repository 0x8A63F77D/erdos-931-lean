module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block130FastCheck : case4BlockOk 130 = true :=
  case4FastBlock_sound 130 (by decide +kernel)

theorem case4Block130CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 4 = true :=
  case4Coordinates_of_block 130 0 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 130) 4 4 = true :=
  case4Coordinates_of_block 130 4 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 130) 8 4 = true :=
  case4Coordinates_of_block 130 8 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 130) 12 4 = true :=
  case4Coordinates_of_block 130 12 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 130) 16 4 = true :=
  case4Coordinates_of_block 130 16 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 130) 20 4 = true :=
  case4Coordinates_of_block 130 20 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 130) 24 4 = true :=
  case4Coordinates_of_block 130 24 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 130) 28 4 = true :=
  case4Coordinates_of_block 130 28 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 130) 32 4 = true :=
  case4Coordinates_of_block 130 32 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 130) 36 4 = true :=
  case4Coordinates_of_block 130 36 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 130) 40 4 = true :=
  case4Coordinates_of_block 130 40 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 130) 44 4 = true :=
  case4Coordinates_of_block 130 44 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 130) 48 4 = true :=
  case4Coordinates_of_block 130 48 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 130) 52 4 = true :=
  case4Coordinates_of_block 130 52 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 130) 56 4 = true :=
  case4Coordinates_of_block 130 56 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 130) 60 4 = true :=
  case4Coordinates_of_block 130 60 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 130) 64 4 = true :=
  case4Coordinates_of_block 130 64 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 130) 68 4 = true :=
  case4Coordinates_of_block 130 68 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 130) 72 4 = true :=
  case4Coordinates_of_block 130 72 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 130) 76 4 = true :=
  case4Coordinates_of_block 130 76 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 130) 80 4 = true :=
  case4Coordinates_of_block 130 80 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 130) 84 4 = true :=
  case4Coordinates_of_block 130 84 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 130) 88 4 = true :=
  case4Coordinates_of_block 130 88 4 case4Block130FastCheck (by decide)

theorem case4Block130CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 4 4 case4Block130CoordChunk0 case4Block130CoordChunk1

theorem case4Block130CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 8 4 case4Block130CoordinatesPrefix8 case4Block130CoordChunk2

theorem case4Block130CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 12 4 case4Block130CoordinatesPrefix12 case4Block130CoordChunk3

theorem case4Block130CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 16 4 case4Block130CoordinatesPrefix16 case4Block130CoordChunk4

theorem case4Block130CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 20 4 case4Block130CoordinatesPrefix20 case4Block130CoordChunk5

theorem case4Block130CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 24 4 case4Block130CoordinatesPrefix24 case4Block130CoordChunk6

theorem case4Block130CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 28 4 case4Block130CoordinatesPrefix28 case4Block130CoordChunk7

theorem case4Block130CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 32 4 case4Block130CoordinatesPrefix32 case4Block130CoordChunk8

theorem case4Block130CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 36 4 case4Block130CoordinatesPrefix36 case4Block130CoordChunk9

theorem case4Block130CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 40 4 case4Block130CoordinatesPrefix40 case4Block130CoordChunk10

theorem case4Block130CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 44 4 case4Block130CoordinatesPrefix44 case4Block130CoordChunk11

theorem case4Block130CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 48 4 case4Block130CoordinatesPrefix48 case4Block130CoordChunk12

theorem case4Block130CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 52 4 case4Block130CoordinatesPrefix52 case4Block130CoordChunk13

theorem case4Block130CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 56 4 case4Block130CoordinatesPrefix56 case4Block130CoordChunk14

theorem case4Block130CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 60 4 case4Block130CoordinatesPrefix60 case4Block130CoordChunk15

theorem case4Block130CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 64 4 case4Block130CoordinatesPrefix64 case4Block130CoordChunk16

theorem case4Block130CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 68 4 case4Block130CoordinatesPrefix68 case4Block130CoordChunk17

theorem case4Block130CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 72 4 case4Block130CoordinatesPrefix72 case4Block130CoordChunk18

theorem case4Block130CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 76 4 case4Block130CoordinatesPrefix76 case4Block130CoordChunk19

theorem case4Block130CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 80 4 case4Block130CoordinatesPrefix80 case4Block130CoordChunk20

theorem case4Block130CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 84 4 case4Block130CoordinatesPrefix84 case4Block130CoordChunk21

theorem case4Block130Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 130) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 130) 0 88 4 case4Block130CoordinatesPrefix88 case4Block130CoordChunk22

theorem case4Block130CacheLength :
    (case4LookupBlock case4BlockCache 130).length = 92 := by decide

theorem case4BlockChunk130 : case4RangeCheck case4BlockOk 130 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 130 case4Block130CacheLength case4Block130Coordinates)

private theorem case4Block131FastCheck : case4BlockOk 131 = true :=
  case4FastBlock_sound 131 (by decide +kernel)

theorem case4Block131CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 4 = true :=
  case4Coordinates_of_block 131 0 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 131) 4 4 = true :=
  case4Coordinates_of_block 131 4 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 131) 8 4 = true :=
  case4Coordinates_of_block 131 8 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 131) 12 4 = true :=
  case4Coordinates_of_block 131 12 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 131) 16 4 = true :=
  case4Coordinates_of_block 131 16 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 131) 20 4 = true :=
  case4Coordinates_of_block 131 20 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 131) 24 4 = true :=
  case4Coordinates_of_block 131 24 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 131) 28 4 = true :=
  case4Coordinates_of_block 131 28 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 131) 32 4 = true :=
  case4Coordinates_of_block 131 32 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 131) 36 4 = true :=
  case4Coordinates_of_block 131 36 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 131) 40 4 = true :=
  case4Coordinates_of_block 131 40 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 131) 44 4 = true :=
  case4Coordinates_of_block 131 44 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 131) 48 4 = true :=
  case4Coordinates_of_block 131 48 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 131) 52 4 = true :=
  case4Coordinates_of_block 131 52 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 131) 56 4 = true :=
  case4Coordinates_of_block 131 56 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 131) 60 4 = true :=
  case4Coordinates_of_block 131 60 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 131) 64 4 = true :=
  case4Coordinates_of_block 131 64 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 131) 68 4 = true :=
  case4Coordinates_of_block 131 68 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 131) 72 4 = true :=
  case4Coordinates_of_block 131 72 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 131) 76 4 = true :=
  case4Coordinates_of_block 131 76 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 131) 80 4 = true :=
  case4Coordinates_of_block 131 80 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 131) 84 4 = true :=
  case4Coordinates_of_block 131 84 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 131) 88 4 = true :=
  case4Coordinates_of_block 131 88 4 case4Block131FastCheck (by decide)

theorem case4Block131CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 4 4 case4Block131CoordChunk0 case4Block131CoordChunk1

theorem case4Block131CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 8 4 case4Block131CoordinatesPrefix8 case4Block131CoordChunk2

theorem case4Block131CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 12 4 case4Block131CoordinatesPrefix12 case4Block131CoordChunk3

theorem case4Block131CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 16 4 case4Block131CoordinatesPrefix16 case4Block131CoordChunk4

theorem case4Block131CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 20 4 case4Block131CoordinatesPrefix20 case4Block131CoordChunk5

theorem case4Block131CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 24 4 case4Block131CoordinatesPrefix24 case4Block131CoordChunk6

theorem case4Block131CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 28 4 case4Block131CoordinatesPrefix28 case4Block131CoordChunk7

theorem case4Block131CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 32 4 case4Block131CoordinatesPrefix32 case4Block131CoordChunk8

theorem case4Block131CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 36 4 case4Block131CoordinatesPrefix36 case4Block131CoordChunk9

theorem case4Block131CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 40 4 case4Block131CoordinatesPrefix40 case4Block131CoordChunk10

theorem case4Block131CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 44 4 case4Block131CoordinatesPrefix44 case4Block131CoordChunk11

theorem case4Block131CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 48 4 case4Block131CoordinatesPrefix48 case4Block131CoordChunk12

theorem case4Block131CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 52 4 case4Block131CoordinatesPrefix52 case4Block131CoordChunk13

theorem case4Block131CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 56 4 case4Block131CoordinatesPrefix56 case4Block131CoordChunk14

theorem case4Block131CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 60 4 case4Block131CoordinatesPrefix60 case4Block131CoordChunk15

theorem case4Block131CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 64 4 case4Block131CoordinatesPrefix64 case4Block131CoordChunk16

theorem case4Block131CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 68 4 case4Block131CoordinatesPrefix68 case4Block131CoordChunk17

theorem case4Block131CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 72 4 case4Block131CoordinatesPrefix72 case4Block131CoordChunk18

theorem case4Block131CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 76 4 case4Block131CoordinatesPrefix76 case4Block131CoordChunk19

theorem case4Block131CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 80 4 case4Block131CoordinatesPrefix80 case4Block131CoordChunk20

theorem case4Block131CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 84 4 case4Block131CoordinatesPrefix84 case4Block131CoordChunk21

theorem case4Block131Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 131) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 131) 0 88 4 case4Block131CoordinatesPrefix88 case4Block131CoordChunk22

theorem case4Block131CacheLength :
    (case4LookupBlock case4BlockCache 131).length = 92 := by decide

theorem case4BlockChunk131 : case4RangeCheck case4BlockOk 131 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 131 case4Block131CacheLength case4Block131Coordinates)

private theorem case4Block132FastCheck : case4BlockOk 132 = true :=
  case4FastBlock_sound 132 (by decide +kernel)

theorem case4Block132CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 4 = true :=
  case4Coordinates_of_block 132 0 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 132) 4 4 = true :=
  case4Coordinates_of_block 132 4 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 132) 8 4 = true :=
  case4Coordinates_of_block 132 8 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 132) 12 4 = true :=
  case4Coordinates_of_block 132 12 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 132) 16 4 = true :=
  case4Coordinates_of_block 132 16 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 132) 20 4 = true :=
  case4Coordinates_of_block 132 20 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 132) 24 4 = true :=
  case4Coordinates_of_block 132 24 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 132) 28 4 = true :=
  case4Coordinates_of_block 132 28 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 132) 32 4 = true :=
  case4Coordinates_of_block 132 32 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 132) 36 4 = true :=
  case4Coordinates_of_block 132 36 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 132) 40 4 = true :=
  case4Coordinates_of_block 132 40 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 132) 44 4 = true :=
  case4Coordinates_of_block 132 44 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 132) 48 4 = true :=
  case4Coordinates_of_block 132 48 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 132) 52 4 = true :=
  case4Coordinates_of_block 132 52 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 132) 56 4 = true :=
  case4Coordinates_of_block 132 56 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 132) 60 4 = true :=
  case4Coordinates_of_block 132 60 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 132) 64 4 = true :=
  case4Coordinates_of_block 132 64 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 132) 68 4 = true :=
  case4Coordinates_of_block 132 68 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 132) 72 4 = true :=
  case4Coordinates_of_block 132 72 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 132) 76 4 = true :=
  case4Coordinates_of_block 132 76 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 132) 80 4 = true :=
  case4Coordinates_of_block 132 80 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 132) 84 4 = true :=
  case4Coordinates_of_block 132 84 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 132) 88 4 = true :=
  case4Coordinates_of_block 132 88 4 case4Block132FastCheck (by decide)

theorem case4Block132CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 4 4 case4Block132CoordChunk0 case4Block132CoordChunk1

theorem case4Block132CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 8 4 case4Block132CoordinatesPrefix8 case4Block132CoordChunk2

theorem case4Block132CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 12 4 case4Block132CoordinatesPrefix12 case4Block132CoordChunk3

theorem case4Block132CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 16 4 case4Block132CoordinatesPrefix16 case4Block132CoordChunk4

theorem case4Block132CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 20 4 case4Block132CoordinatesPrefix20 case4Block132CoordChunk5

theorem case4Block132CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 24 4 case4Block132CoordinatesPrefix24 case4Block132CoordChunk6

theorem case4Block132CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 28 4 case4Block132CoordinatesPrefix28 case4Block132CoordChunk7

theorem case4Block132CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 32 4 case4Block132CoordinatesPrefix32 case4Block132CoordChunk8

theorem case4Block132CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 36 4 case4Block132CoordinatesPrefix36 case4Block132CoordChunk9

theorem case4Block132CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 40 4 case4Block132CoordinatesPrefix40 case4Block132CoordChunk10

theorem case4Block132CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 44 4 case4Block132CoordinatesPrefix44 case4Block132CoordChunk11

theorem case4Block132CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 48 4 case4Block132CoordinatesPrefix48 case4Block132CoordChunk12

theorem case4Block132CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 52 4 case4Block132CoordinatesPrefix52 case4Block132CoordChunk13

theorem case4Block132CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 56 4 case4Block132CoordinatesPrefix56 case4Block132CoordChunk14

theorem case4Block132CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 60 4 case4Block132CoordinatesPrefix60 case4Block132CoordChunk15

theorem case4Block132CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 64 4 case4Block132CoordinatesPrefix64 case4Block132CoordChunk16

theorem case4Block132CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 68 4 case4Block132CoordinatesPrefix68 case4Block132CoordChunk17

theorem case4Block132CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 72 4 case4Block132CoordinatesPrefix72 case4Block132CoordChunk18

theorem case4Block132CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 76 4 case4Block132CoordinatesPrefix76 case4Block132CoordChunk19

theorem case4Block132CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 80 4 case4Block132CoordinatesPrefix80 case4Block132CoordChunk20

theorem case4Block132CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 84 4 case4Block132CoordinatesPrefix84 case4Block132CoordChunk21

theorem case4Block132Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 132) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 132) 0 88 4 case4Block132CoordinatesPrefix88 case4Block132CoordChunk22

theorem case4Block132CacheLength :
    (case4LookupBlock case4BlockCache 132).length = 92 := by decide

theorem case4BlockChunk132 : case4RangeCheck case4BlockOk 132 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 132 case4Block132CacheLength case4Block132Coordinates)

private theorem case4Block133FastCheck : case4BlockOk 133 = true :=
  case4FastBlock_sound 133 (by decide +kernel)

theorem case4Block133CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 4 = true :=
  case4Coordinates_of_block 133 0 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 133) 4 4 = true :=
  case4Coordinates_of_block 133 4 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 133) 8 4 = true :=
  case4Coordinates_of_block 133 8 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 133) 12 4 = true :=
  case4Coordinates_of_block 133 12 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 133) 16 4 = true :=
  case4Coordinates_of_block 133 16 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 133) 20 4 = true :=
  case4Coordinates_of_block 133 20 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 133) 24 4 = true :=
  case4Coordinates_of_block 133 24 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 133) 28 4 = true :=
  case4Coordinates_of_block 133 28 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 133) 32 4 = true :=
  case4Coordinates_of_block 133 32 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 133) 36 4 = true :=
  case4Coordinates_of_block 133 36 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 133) 40 4 = true :=
  case4Coordinates_of_block 133 40 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 133) 44 4 = true :=
  case4Coordinates_of_block 133 44 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 133) 48 4 = true :=
  case4Coordinates_of_block 133 48 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 133) 52 4 = true :=
  case4Coordinates_of_block 133 52 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 133) 56 4 = true :=
  case4Coordinates_of_block 133 56 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 133) 60 4 = true :=
  case4Coordinates_of_block 133 60 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 133) 64 4 = true :=
  case4Coordinates_of_block 133 64 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 133) 68 4 = true :=
  case4Coordinates_of_block 133 68 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 133) 72 4 = true :=
  case4Coordinates_of_block 133 72 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 133) 76 4 = true :=
  case4Coordinates_of_block 133 76 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 133) 80 4 = true :=
  case4Coordinates_of_block 133 80 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 133) 84 4 = true :=
  case4Coordinates_of_block 133 84 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 133) 88 4 = true :=
  case4Coordinates_of_block 133 88 4 case4Block133FastCheck (by decide)

theorem case4Block133CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 4 4 case4Block133CoordChunk0 case4Block133CoordChunk1

theorem case4Block133CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 8 4 case4Block133CoordinatesPrefix8 case4Block133CoordChunk2

theorem case4Block133CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 12 4 case4Block133CoordinatesPrefix12 case4Block133CoordChunk3

theorem case4Block133CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 16 4 case4Block133CoordinatesPrefix16 case4Block133CoordChunk4

theorem case4Block133CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 20 4 case4Block133CoordinatesPrefix20 case4Block133CoordChunk5

theorem case4Block133CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 24 4 case4Block133CoordinatesPrefix24 case4Block133CoordChunk6

theorem case4Block133CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 28 4 case4Block133CoordinatesPrefix28 case4Block133CoordChunk7

theorem case4Block133CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 32 4 case4Block133CoordinatesPrefix32 case4Block133CoordChunk8

theorem case4Block133CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 36 4 case4Block133CoordinatesPrefix36 case4Block133CoordChunk9

theorem case4Block133CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 40 4 case4Block133CoordinatesPrefix40 case4Block133CoordChunk10

theorem case4Block133CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 44 4 case4Block133CoordinatesPrefix44 case4Block133CoordChunk11

theorem case4Block133CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 48 4 case4Block133CoordinatesPrefix48 case4Block133CoordChunk12

theorem case4Block133CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 52 4 case4Block133CoordinatesPrefix52 case4Block133CoordChunk13

theorem case4Block133CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 56 4 case4Block133CoordinatesPrefix56 case4Block133CoordChunk14

theorem case4Block133CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 60 4 case4Block133CoordinatesPrefix60 case4Block133CoordChunk15

theorem case4Block133CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 64 4 case4Block133CoordinatesPrefix64 case4Block133CoordChunk16

theorem case4Block133CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 68 4 case4Block133CoordinatesPrefix68 case4Block133CoordChunk17

theorem case4Block133CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 72 4 case4Block133CoordinatesPrefix72 case4Block133CoordChunk18

theorem case4Block133CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 76 4 case4Block133CoordinatesPrefix76 case4Block133CoordChunk19

theorem case4Block133CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 80 4 case4Block133CoordinatesPrefix80 case4Block133CoordChunk20

theorem case4Block133CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 84 4 case4Block133CoordinatesPrefix84 case4Block133CoordChunk21

theorem case4Block133Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 133) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 133) 0 88 4 case4Block133CoordinatesPrefix88 case4Block133CoordChunk22

theorem case4Block133CacheLength :
    (case4LookupBlock case4BlockCache 133).length = 92 := by decide

theorem case4BlockChunk133 : case4RangeCheck case4BlockOk 133 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 133 case4Block133CacheLength case4Block133Coordinates)

private theorem case4Block134FastCheck : case4BlockOk 134 = true :=
  case4FastBlock_sound 134 (by decide +kernel)

theorem case4Block134CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 4 = true :=
  case4Coordinates_of_block 134 0 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 134) 4 4 = true :=
  case4Coordinates_of_block 134 4 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 134) 8 4 = true :=
  case4Coordinates_of_block 134 8 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 134) 12 4 = true :=
  case4Coordinates_of_block 134 12 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 134) 16 4 = true :=
  case4Coordinates_of_block 134 16 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 134) 20 4 = true :=
  case4Coordinates_of_block 134 20 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 134) 24 4 = true :=
  case4Coordinates_of_block 134 24 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 134) 28 4 = true :=
  case4Coordinates_of_block 134 28 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 134) 32 4 = true :=
  case4Coordinates_of_block 134 32 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 134) 36 4 = true :=
  case4Coordinates_of_block 134 36 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 134) 40 4 = true :=
  case4Coordinates_of_block 134 40 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 134) 44 4 = true :=
  case4Coordinates_of_block 134 44 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 134) 48 4 = true :=
  case4Coordinates_of_block 134 48 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 134) 52 4 = true :=
  case4Coordinates_of_block 134 52 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 134) 56 4 = true :=
  case4Coordinates_of_block 134 56 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 134) 60 4 = true :=
  case4Coordinates_of_block 134 60 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 134) 64 4 = true :=
  case4Coordinates_of_block 134 64 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 134) 68 4 = true :=
  case4Coordinates_of_block 134 68 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 134) 72 4 = true :=
  case4Coordinates_of_block 134 72 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 134) 76 4 = true :=
  case4Coordinates_of_block 134 76 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 134) 80 4 = true :=
  case4Coordinates_of_block 134 80 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 134) 84 4 = true :=
  case4Coordinates_of_block 134 84 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 134) 88 4 = true :=
  case4Coordinates_of_block 134 88 4 case4Block134FastCheck (by decide)

theorem case4Block134CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 4 4 case4Block134CoordChunk0 case4Block134CoordChunk1

theorem case4Block134CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 8 4 case4Block134CoordinatesPrefix8 case4Block134CoordChunk2

theorem case4Block134CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 12 4 case4Block134CoordinatesPrefix12 case4Block134CoordChunk3

theorem case4Block134CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 16 4 case4Block134CoordinatesPrefix16 case4Block134CoordChunk4

theorem case4Block134CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 20 4 case4Block134CoordinatesPrefix20 case4Block134CoordChunk5

theorem case4Block134CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 24 4 case4Block134CoordinatesPrefix24 case4Block134CoordChunk6

theorem case4Block134CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 28 4 case4Block134CoordinatesPrefix28 case4Block134CoordChunk7

theorem case4Block134CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 32 4 case4Block134CoordinatesPrefix32 case4Block134CoordChunk8

theorem case4Block134CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 36 4 case4Block134CoordinatesPrefix36 case4Block134CoordChunk9

theorem case4Block134CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 40 4 case4Block134CoordinatesPrefix40 case4Block134CoordChunk10

theorem case4Block134CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 44 4 case4Block134CoordinatesPrefix44 case4Block134CoordChunk11

theorem case4Block134CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 48 4 case4Block134CoordinatesPrefix48 case4Block134CoordChunk12

theorem case4Block134CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 52 4 case4Block134CoordinatesPrefix52 case4Block134CoordChunk13

theorem case4Block134CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 56 4 case4Block134CoordinatesPrefix56 case4Block134CoordChunk14

theorem case4Block134CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 60 4 case4Block134CoordinatesPrefix60 case4Block134CoordChunk15

theorem case4Block134CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 64 4 case4Block134CoordinatesPrefix64 case4Block134CoordChunk16

theorem case4Block134CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 68 4 case4Block134CoordinatesPrefix68 case4Block134CoordChunk17

theorem case4Block134CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 72 4 case4Block134CoordinatesPrefix72 case4Block134CoordChunk18

theorem case4Block134CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 76 4 case4Block134CoordinatesPrefix76 case4Block134CoordChunk19

theorem case4Block134CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 80 4 case4Block134CoordinatesPrefix80 case4Block134CoordChunk20

theorem case4Block134CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 84 4 case4Block134CoordinatesPrefix84 case4Block134CoordChunk21

theorem case4Block134Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 134) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 134) 0 88 4 case4Block134CoordinatesPrefix88 case4Block134CoordChunk22

theorem case4Block134CacheLength :
    (case4LookupBlock case4BlockCache 134).length = 92 := by decide

theorem case4BlockChunk134 : case4RangeCheck case4BlockOk 134 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 134 case4Block134CacheLength case4Block134Coordinates)

private theorem case4Block135FastCheck : case4BlockOk 135 = true :=
  case4FastBlock_sound 135 (by decide +kernel)

theorem case4Block135CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 4 = true :=
  case4Coordinates_of_block 135 0 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 135) 4 4 = true :=
  case4Coordinates_of_block 135 4 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 135) 8 4 = true :=
  case4Coordinates_of_block 135 8 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 135) 12 4 = true :=
  case4Coordinates_of_block 135 12 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 135) 16 4 = true :=
  case4Coordinates_of_block 135 16 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 135) 20 4 = true :=
  case4Coordinates_of_block 135 20 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 135) 24 4 = true :=
  case4Coordinates_of_block 135 24 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 135) 28 4 = true :=
  case4Coordinates_of_block 135 28 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 135) 32 4 = true :=
  case4Coordinates_of_block 135 32 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 135) 36 4 = true :=
  case4Coordinates_of_block 135 36 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 135) 40 4 = true :=
  case4Coordinates_of_block 135 40 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 135) 44 4 = true :=
  case4Coordinates_of_block 135 44 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 135) 48 4 = true :=
  case4Coordinates_of_block 135 48 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 135) 52 4 = true :=
  case4Coordinates_of_block 135 52 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 135) 56 4 = true :=
  case4Coordinates_of_block 135 56 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 135) 60 4 = true :=
  case4Coordinates_of_block 135 60 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 135) 64 4 = true :=
  case4Coordinates_of_block 135 64 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 135) 68 4 = true :=
  case4Coordinates_of_block 135 68 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 135) 72 4 = true :=
  case4Coordinates_of_block 135 72 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 135) 76 4 = true :=
  case4Coordinates_of_block 135 76 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 135) 80 4 = true :=
  case4Coordinates_of_block 135 80 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 135) 84 4 = true :=
  case4Coordinates_of_block 135 84 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 135) 88 4 = true :=
  case4Coordinates_of_block 135 88 4 case4Block135FastCheck (by decide)

theorem case4Block135CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 4 4 case4Block135CoordChunk0 case4Block135CoordChunk1

theorem case4Block135CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 8 4 case4Block135CoordinatesPrefix8 case4Block135CoordChunk2

theorem case4Block135CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 12 4 case4Block135CoordinatesPrefix12 case4Block135CoordChunk3

theorem case4Block135CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 16 4 case4Block135CoordinatesPrefix16 case4Block135CoordChunk4

theorem case4Block135CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 20 4 case4Block135CoordinatesPrefix20 case4Block135CoordChunk5

theorem case4Block135CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 24 4 case4Block135CoordinatesPrefix24 case4Block135CoordChunk6

theorem case4Block135CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 28 4 case4Block135CoordinatesPrefix28 case4Block135CoordChunk7

theorem case4Block135CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 32 4 case4Block135CoordinatesPrefix32 case4Block135CoordChunk8

theorem case4Block135CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 36 4 case4Block135CoordinatesPrefix36 case4Block135CoordChunk9

theorem case4Block135CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 40 4 case4Block135CoordinatesPrefix40 case4Block135CoordChunk10

theorem case4Block135CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 44 4 case4Block135CoordinatesPrefix44 case4Block135CoordChunk11

theorem case4Block135CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 48 4 case4Block135CoordinatesPrefix48 case4Block135CoordChunk12

theorem case4Block135CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 52 4 case4Block135CoordinatesPrefix52 case4Block135CoordChunk13

theorem case4Block135CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 56 4 case4Block135CoordinatesPrefix56 case4Block135CoordChunk14

theorem case4Block135CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 60 4 case4Block135CoordinatesPrefix60 case4Block135CoordChunk15

theorem case4Block135CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 64 4 case4Block135CoordinatesPrefix64 case4Block135CoordChunk16

theorem case4Block135CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 68 4 case4Block135CoordinatesPrefix68 case4Block135CoordChunk17

theorem case4Block135CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 72 4 case4Block135CoordinatesPrefix72 case4Block135CoordChunk18

theorem case4Block135CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 76 4 case4Block135CoordinatesPrefix76 case4Block135CoordChunk19

theorem case4Block135CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 80 4 case4Block135CoordinatesPrefix80 case4Block135CoordChunk20

theorem case4Block135CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 84 4 case4Block135CoordinatesPrefix84 case4Block135CoordChunk21

theorem case4Block135Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 135) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 135) 0 88 4 case4Block135CoordinatesPrefix88 case4Block135CoordChunk22

theorem case4Block135CacheLength :
    (case4LookupBlock case4BlockCache 135).length = 92 := by decide

theorem case4BlockChunk135 : case4RangeCheck case4BlockOk 135 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 135 case4Block135CacheLength case4Block135Coordinates)

private theorem case4Block136FastCheck : case4BlockOk 136 = true :=
  case4FastBlock_sound 136 (by decide +kernel)

theorem case4Block136CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 4 = true :=
  case4Coordinates_of_block 136 0 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 136) 4 4 = true :=
  case4Coordinates_of_block 136 4 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 136) 8 4 = true :=
  case4Coordinates_of_block 136 8 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 136) 12 4 = true :=
  case4Coordinates_of_block 136 12 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 136) 16 4 = true :=
  case4Coordinates_of_block 136 16 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 136) 20 4 = true :=
  case4Coordinates_of_block 136 20 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 136) 24 4 = true :=
  case4Coordinates_of_block 136 24 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 136) 28 4 = true :=
  case4Coordinates_of_block 136 28 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 136) 32 4 = true :=
  case4Coordinates_of_block 136 32 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 136) 36 4 = true :=
  case4Coordinates_of_block 136 36 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 136) 40 4 = true :=
  case4Coordinates_of_block 136 40 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 136) 44 4 = true :=
  case4Coordinates_of_block 136 44 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 136) 48 4 = true :=
  case4Coordinates_of_block 136 48 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 136) 52 4 = true :=
  case4Coordinates_of_block 136 52 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 136) 56 4 = true :=
  case4Coordinates_of_block 136 56 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 136) 60 4 = true :=
  case4Coordinates_of_block 136 60 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 136) 64 4 = true :=
  case4Coordinates_of_block 136 64 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 136) 68 4 = true :=
  case4Coordinates_of_block 136 68 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 136) 72 4 = true :=
  case4Coordinates_of_block 136 72 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 136) 76 4 = true :=
  case4Coordinates_of_block 136 76 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 136) 80 4 = true :=
  case4Coordinates_of_block 136 80 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 136) 84 4 = true :=
  case4Coordinates_of_block 136 84 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 136) 88 4 = true :=
  case4Coordinates_of_block 136 88 4 case4Block136FastCheck (by decide)

theorem case4Block136CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 4 4 case4Block136CoordChunk0 case4Block136CoordChunk1

theorem case4Block136CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 8 4 case4Block136CoordinatesPrefix8 case4Block136CoordChunk2

theorem case4Block136CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 12 4 case4Block136CoordinatesPrefix12 case4Block136CoordChunk3

theorem case4Block136CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 16 4 case4Block136CoordinatesPrefix16 case4Block136CoordChunk4

theorem case4Block136CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 20 4 case4Block136CoordinatesPrefix20 case4Block136CoordChunk5

theorem case4Block136CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 24 4 case4Block136CoordinatesPrefix24 case4Block136CoordChunk6

theorem case4Block136CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 28 4 case4Block136CoordinatesPrefix28 case4Block136CoordChunk7

theorem case4Block136CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 32 4 case4Block136CoordinatesPrefix32 case4Block136CoordChunk8

theorem case4Block136CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 36 4 case4Block136CoordinatesPrefix36 case4Block136CoordChunk9

theorem case4Block136CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 40 4 case4Block136CoordinatesPrefix40 case4Block136CoordChunk10

theorem case4Block136CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 44 4 case4Block136CoordinatesPrefix44 case4Block136CoordChunk11

theorem case4Block136CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 48 4 case4Block136CoordinatesPrefix48 case4Block136CoordChunk12

theorem case4Block136CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 52 4 case4Block136CoordinatesPrefix52 case4Block136CoordChunk13

theorem case4Block136CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 56 4 case4Block136CoordinatesPrefix56 case4Block136CoordChunk14

theorem case4Block136CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 60 4 case4Block136CoordinatesPrefix60 case4Block136CoordChunk15

theorem case4Block136CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 64 4 case4Block136CoordinatesPrefix64 case4Block136CoordChunk16

theorem case4Block136CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 68 4 case4Block136CoordinatesPrefix68 case4Block136CoordChunk17

theorem case4Block136CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 72 4 case4Block136CoordinatesPrefix72 case4Block136CoordChunk18

theorem case4Block136CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 76 4 case4Block136CoordinatesPrefix76 case4Block136CoordChunk19

theorem case4Block136CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 80 4 case4Block136CoordinatesPrefix80 case4Block136CoordChunk20

theorem case4Block136CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 84 4 case4Block136CoordinatesPrefix84 case4Block136CoordChunk21

theorem case4Block136Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 136) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 136) 0 88 4 case4Block136CoordinatesPrefix88 case4Block136CoordChunk22

theorem case4Block136CacheLength :
    (case4LookupBlock case4BlockCache 136).length = 92 := by decide

theorem case4BlockChunk136 : case4RangeCheck case4BlockOk 136 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 136 case4Block136CacheLength case4Block136Coordinates)

private theorem case4Block137FastCheck : case4BlockOk 137 = true :=
  case4FastBlock_sound 137 (by decide +kernel)

theorem case4Block137CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 4 = true :=
  case4Coordinates_of_block 137 0 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 137) 4 4 = true :=
  case4Coordinates_of_block 137 4 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 137) 8 4 = true :=
  case4Coordinates_of_block 137 8 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 137) 12 4 = true :=
  case4Coordinates_of_block 137 12 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 137) 16 4 = true :=
  case4Coordinates_of_block 137 16 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 137) 20 4 = true :=
  case4Coordinates_of_block 137 20 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 137) 24 4 = true :=
  case4Coordinates_of_block 137 24 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 137) 28 4 = true :=
  case4Coordinates_of_block 137 28 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 137) 32 4 = true :=
  case4Coordinates_of_block 137 32 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 137) 36 4 = true :=
  case4Coordinates_of_block 137 36 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 137) 40 4 = true :=
  case4Coordinates_of_block 137 40 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 137) 44 4 = true :=
  case4Coordinates_of_block 137 44 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 137) 48 4 = true :=
  case4Coordinates_of_block 137 48 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 137) 52 4 = true :=
  case4Coordinates_of_block 137 52 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 137) 56 4 = true :=
  case4Coordinates_of_block 137 56 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 137) 60 4 = true :=
  case4Coordinates_of_block 137 60 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 137) 64 4 = true :=
  case4Coordinates_of_block 137 64 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 137) 68 4 = true :=
  case4Coordinates_of_block 137 68 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 137) 72 4 = true :=
  case4Coordinates_of_block 137 72 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 137) 76 4 = true :=
  case4Coordinates_of_block 137 76 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 137) 80 4 = true :=
  case4Coordinates_of_block 137 80 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 137) 84 4 = true :=
  case4Coordinates_of_block 137 84 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 137) 88 4 = true :=
  case4Coordinates_of_block 137 88 4 case4Block137FastCheck (by decide)

theorem case4Block137CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 4 4 case4Block137CoordChunk0 case4Block137CoordChunk1

theorem case4Block137CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 8 4 case4Block137CoordinatesPrefix8 case4Block137CoordChunk2

theorem case4Block137CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 12 4 case4Block137CoordinatesPrefix12 case4Block137CoordChunk3

theorem case4Block137CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 16 4 case4Block137CoordinatesPrefix16 case4Block137CoordChunk4

theorem case4Block137CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 20 4 case4Block137CoordinatesPrefix20 case4Block137CoordChunk5

theorem case4Block137CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 24 4 case4Block137CoordinatesPrefix24 case4Block137CoordChunk6

theorem case4Block137CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 28 4 case4Block137CoordinatesPrefix28 case4Block137CoordChunk7

theorem case4Block137CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 32 4 case4Block137CoordinatesPrefix32 case4Block137CoordChunk8

theorem case4Block137CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 36 4 case4Block137CoordinatesPrefix36 case4Block137CoordChunk9

theorem case4Block137CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 40 4 case4Block137CoordinatesPrefix40 case4Block137CoordChunk10

theorem case4Block137CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 44 4 case4Block137CoordinatesPrefix44 case4Block137CoordChunk11

theorem case4Block137CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 48 4 case4Block137CoordinatesPrefix48 case4Block137CoordChunk12

theorem case4Block137CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 52 4 case4Block137CoordinatesPrefix52 case4Block137CoordChunk13

theorem case4Block137CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 56 4 case4Block137CoordinatesPrefix56 case4Block137CoordChunk14

theorem case4Block137CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 60 4 case4Block137CoordinatesPrefix60 case4Block137CoordChunk15

theorem case4Block137CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 64 4 case4Block137CoordinatesPrefix64 case4Block137CoordChunk16

theorem case4Block137CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 68 4 case4Block137CoordinatesPrefix68 case4Block137CoordChunk17

theorem case4Block137CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 72 4 case4Block137CoordinatesPrefix72 case4Block137CoordChunk18

theorem case4Block137CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 76 4 case4Block137CoordinatesPrefix76 case4Block137CoordChunk19

theorem case4Block137CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 80 4 case4Block137CoordinatesPrefix80 case4Block137CoordChunk20

theorem case4Block137CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 84 4 case4Block137CoordinatesPrefix84 case4Block137CoordChunk21

theorem case4Block137Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 137) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 137) 0 88 4 case4Block137CoordinatesPrefix88 case4Block137CoordChunk22

theorem case4Block137CacheLength :
    (case4LookupBlock case4BlockCache 137).length = 92 := by decide

theorem case4BlockChunk137 : case4RangeCheck case4BlockOk 137 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 137 case4Block137CacheLength case4Block137Coordinates)

private theorem case4Block138FastCheck : case4BlockOk 138 = true :=
  case4FastBlock_sound 138 (by decide +kernel)

theorem case4Block138CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 4 = true :=
  case4Coordinates_of_block 138 0 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 138) 4 4 = true :=
  case4Coordinates_of_block 138 4 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 138) 8 4 = true :=
  case4Coordinates_of_block 138 8 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 138) 12 4 = true :=
  case4Coordinates_of_block 138 12 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 138) 16 4 = true :=
  case4Coordinates_of_block 138 16 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 138) 20 4 = true :=
  case4Coordinates_of_block 138 20 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 138) 24 4 = true :=
  case4Coordinates_of_block 138 24 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 138) 28 4 = true :=
  case4Coordinates_of_block 138 28 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 138) 32 4 = true :=
  case4Coordinates_of_block 138 32 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 138) 36 4 = true :=
  case4Coordinates_of_block 138 36 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 138) 40 4 = true :=
  case4Coordinates_of_block 138 40 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 138) 44 4 = true :=
  case4Coordinates_of_block 138 44 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 138) 48 4 = true :=
  case4Coordinates_of_block 138 48 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 138) 52 4 = true :=
  case4Coordinates_of_block 138 52 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 138) 56 4 = true :=
  case4Coordinates_of_block 138 56 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 138) 60 4 = true :=
  case4Coordinates_of_block 138 60 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 138) 64 4 = true :=
  case4Coordinates_of_block 138 64 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 138) 68 4 = true :=
  case4Coordinates_of_block 138 68 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 138) 72 4 = true :=
  case4Coordinates_of_block 138 72 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 138) 76 4 = true :=
  case4Coordinates_of_block 138 76 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 138) 80 4 = true :=
  case4Coordinates_of_block 138 80 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 138) 84 4 = true :=
  case4Coordinates_of_block 138 84 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 138) 88 4 = true :=
  case4Coordinates_of_block 138 88 4 case4Block138FastCheck (by decide)

theorem case4Block138CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 4 4 case4Block138CoordChunk0 case4Block138CoordChunk1

theorem case4Block138CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 8 4 case4Block138CoordinatesPrefix8 case4Block138CoordChunk2

theorem case4Block138CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 12 4 case4Block138CoordinatesPrefix12 case4Block138CoordChunk3

theorem case4Block138CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 16 4 case4Block138CoordinatesPrefix16 case4Block138CoordChunk4

theorem case4Block138CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 20 4 case4Block138CoordinatesPrefix20 case4Block138CoordChunk5

theorem case4Block138CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 24 4 case4Block138CoordinatesPrefix24 case4Block138CoordChunk6

theorem case4Block138CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 28 4 case4Block138CoordinatesPrefix28 case4Block138CoordChunk7

theorem case4Block138CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 32 4 case4Block138CoordinatesPrefix32 case4Block138CoordChunk8

theorem case4Block138CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 36 4 case4Block138CoordinatesPrefix36 case4Block138CoordChunk9

theorem case4Block138CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 40 4 case4Block138CoordinatesPrefix40 case4Block138CoordChunk10

theorem case4Block138CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 44 4 case4Block138CoordinatesPrefix44 case4Block138CoordChunk11

theorem case4Block138CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 48 4 case4Block138CoordinatesPrefix48 case4Block138CoordChunk12

theorem case4Block138CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 52 4 case4Block138CoordinatesPrefix52 case4Block138CoordChunk13

theorem case4Block138CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 56 4 case4Block138CoordinatesPrefix56 case4Block138CoordChunk14

theorem case4Block138CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 60 4 case4Block138CoordinatesPrefix60 case4Block138CoordChunk15

theorem case4Block138CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 64 4 case4Block138CoordinatesPrefix64 case4Block138CoordChunk16

theorem case4Block138CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 68 4 case4Block138CoordinatesPrefix68 case4Block138CoordChunk17

theorem case4Block138CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 72 4 case4Block138CoordinatesPrefix72 case4Block138CoordChunk18

theorem case4Block138CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 76 4 case4Block138CoordinatesPrefix76 case4Block138CoordChunk19

theorem case4Block138CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 80 4 case4Block138CoordinatesPrefix80 case4Block138CoordChunk20

theorem case4Block138CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 84 4 case4Block138CoordinatesPrefix84 case4Block138CoordChunk21

theorem case4Block138Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 138) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 138) 0 88 4 case4Block138CoordinatesPrefix88 case4Block138CoordChunk22

theorem case4Block138CacheLength :
    (case4LookupBlock case4BlockCache 138).length = 92 := by decide

theorem case4BlockChunk138 : case4RangeCheck case4BlockOk 138 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 138 case4Block138CacheLength case4Block138Coordinates)

private theorem case4Block139FastCheck : case4BlockOk 139 = true :=
  case4FastBlock_sound 139 (by decide +kernel)

theorem case4Block139CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 4 = true :=
  case4Coordinates_of_block 139 0 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 139) 4 4 = true :=
  case4Coordinates_of_block 139 4 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 139) 8 4 = true :=
  case4Coordinates_of_block 139 8 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 139) 12 4 = true :=
  case4Coordinates_of_block 139 12 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 139) 16 4 = true :=
  case4Coordinates_of_block 139 16 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 139) 20 4 = true :=
  case4Coordinates_of_block 139 20 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 139) 24 4 = true :=
  case4Coordinates_of_block 139 24 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 139) 28 4 = true :=
  case4Coordinates_of_block 139 28 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 139) 32 4 = true :=
  case4Coordinates_of_block 139 32 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 139) 36 4 = true :=
  case4Coordinates_of_block 139 36 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 139) 40 4 = true :=
  case4Coordinates_of_block 139 40 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 139) 44 4 = true :=
  case4Coordinates_of_block 139 44 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 139) 48 4 = true :=
  case4Coordinates_of_block 139 48 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 139) 52 4 = true :=
  case4Coordinates_of_block 139 52 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 139) 56 4 = true :=
  case4Coordinates_of_block 139 56 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 139) 60 4 = true :=
  case4Coordinates_of_block 139 60 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 139) 64 4 = true :=
  case4Coordinates_of_block 139 64 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 139) 68 4 = true :=
  case4Coordinates_of_block 139 68 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 139) 72 4 = true :=
  case4Coordinates_of_block 139 72 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 139) 76 4 = true :=
  case4Coordinates_of_block 139 76 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 139) 80 4 = true :=
  case4Coordinates_of_block 139 80 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 139) 84 4 = true :=
  case4Coordinates_of_block 139 84 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 139) 88 4 = true :=
  case4Coordinates_of_block 139 88 4 case4Block139FastCheck (by decide)

theorem case4Block139CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 4 4 case4Block139CoordChunk0 case4Block139CoordChunk1

theorem case4Block139CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 8 4 case4Block139CoordinatesPrefix8 case4Block139CoordChunk2

theorem case4Block139CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 12 4 case4Block139CoordinatesPrefix12 case4Block139CoordChunk3

theorem case4Block139CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 16 4 case4Block139CoordinatesPrefix16 case4Block139CoordChunk4

theorem case4Block139CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 20 4 case4Block139CoordinatesPrefix20 case4Block139CoordChunk5

theorem case4Block139CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 24 4 case4Block139CoordinatesPrefix24 case4Block139CoordChunk6

theorem case4Block139CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 28 4 case4Block139CoordinatesPrefix28 case4Block139CoordChunk7

theorem case4Block139CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 32 4 case4Block139CoordinatesPrefix32 case4Block139CoordChunk8

theorem case4Block139CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 36 4 case4Block139CoordinatesPrefix36 case4Block139CoordChunk9

theorem case4Block139CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 40 4 case4Block139CoordinatesPrefix40 case4Block139CoordChunk10

theorem case4Block139CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 44 4 case4Block139CoordinatesPrefix44 case4Block139CoordChunk11

theorem case4Block139CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 48 4 case4Block139CoordinatesPrefix48 case4Block139CoordChunk12

theorem case4Block139CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 52 4 case4Block139CoordinatesPrefix52 case4Block139CoordChunk13

theorem case4Block139CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 56 4 case4Block139CoordinatesPrefix56 case4Block139CoordChunk14

theorem case4Block139CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 60 4 case4Block139CoordinatesPrefix60 case4Block139CoordChunk15

theorem case4Block139CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 64 4 case4Block139CoordinatesPrefix64 case4Block139CoordChunk16

theorem case4Block139CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 68 4 case4Block139CoordinatesPrefix68 case4Block139CoordChunk17

theorem case4Block139CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 72 4 case4Block139CoordinatesPrefix72 case4Block139CoordChunk18

theorem case4Block139CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 76 4 case4Block139CoordinatesPrefix76 case4Block139CoordChunk19

theorem case4Block139CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 80 4 case4Block139CoordinatesPrefix80 case4Block139CoordChunk20

theorem case4Block139CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 84 4 case4Block139CoordinatesPrefix84 case4Block139CoordChunk21

theorem case4Block139Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 139) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 139) 0 88 4 case4Block139CoordinatesPrefix88 case4Block139CoordChunk22

theorem case4Block139CacheLength :
    (case4LookupBlock case4BlockCache 139).length = 92 := by decide

theorem case4BlockChunk139 : case4RangeCheck case4BlockOk 139 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 139 case4Block139CacheLength case4Block139Coordinates)

end Conjectures.Erdos.P931.FourThree
