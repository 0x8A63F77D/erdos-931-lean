module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case4Block90FastCheck : case4BlockOk 90 = true :=
  case4FastBlock_sound 90 (by decide +kernel)

theorem case4Block90CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 4 = true :=
  case4Coordinates_of_block 90 0 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 90) 4 4 = true :=
  case4Coordinates_of_block 90 4 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 90) 8 4 = true :=
  case4Coordinates_of_block 90 8 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 90) 12 4 = true :=
  case4Coordinates_of_block 90 12 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 90) 16 4 = true :=
  case4Coordinates_of_block 90 16 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 90) 20 4 = true :=
  case4Coordinates_of_block 90 20 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 90) 24 4 = true :=
  case4Coordinates_of_block 90 24 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 90) 28 4 = true :=
  case4Coordinates_of_block 90 28 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 90) 32 4 = true :=
  case4Coordinates_of_block 90 32 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 90) 36 4 = true :=
  case4Coordinates_of_block 90 36 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 90) 40 4 = true :=
  case4Coordinates_of_block 90 40 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 90) 44 4 = true :=
  case4Coordinates_of_block 90 44 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 90) 48 4 = true :=
  case4Coordinates_of_block 90 48 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 90) 52 4 = true :=
  case4Coordinates_of_block 90 52 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 90) 56 4 = true :=
  case4Coordinates_of_block 90 56 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 90) 60 4 = true :=
  case4Coordinates_of_block 90 60 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 90) 64 4 = true :=
  case4Coordinates_of_block 90 64 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 90) 68 4 = true :=
  case4Coordinates_of_block 90 68 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 90) 72 4 = true :=
  case4Coordinates_of_block 90 72 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 90) 76 4 = true :=
  case4Coordinates_of_block 90 76 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 90) 80 4 = true :=
  case4Coordinates_of_block 90 80 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 90) 84 4 = true :=
  case4Coordinates_of_block 90 84 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 90) 88 4 = true :=
  case4Coordinates_of_block 90 88 4 case4Block90FastCheck (by decide)

theorem case4Block90CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 4 4 case4Block90CoordChunk0 case4Block90CoordChunk1

theorem case4Block90CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 8 4 case4Block90CoordinatesPrefix8 case4Block90CoordChunk2

theorem case4Block90CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 12 4 case4Block90CoordinatesPrefix12 case4Block90CoordChunk3

theorem case4Block90CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 16 4 case4Block90CoordinatesPrefix16 case4Block90CoordChunk4

theorem case4Block90CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 20 4 case4Block90CoordinatesPrefix20 case4Block90CoordChunk5

theorem case4Block90CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 24 4 case4Block90CoordinatesPrefix24 case4Block90CoordChunk6

theorem case4Block90CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 28 4 case4Block90CoordinatesPrefix28 case4Block90CoordChunk7

theorem case4Block90CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 32 4 case4Block90CoordinatesPrefix32 case4Block90CoordChunk8

theorem case4Block90CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 36 4 case4Block90CoordinatesPrefix36 case4Block90CoordChunk9

theorem case4Block90CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 40 4 case4Block90CoordinatesPrefix40 case4Block90CoordChunk10

theorem case4Block90CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 44 4 case4Block90CoordinatesPrefix44 case4Block90CoordChunk11

theorem case4Block90CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 48 4 case4Block90CoordinatesPrefix48 case4Block90CoordChunk12

theorem case4Block90CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 52 4 case4Block90CoordinatesPrefix52 case4Block90CoordChunk13

theorem case4Block90CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 56 4 case4Block90CoordinatesPrefix56 case4Block90CoordChunk14

theorem case4Block90CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 60 4 case4Block90CoordinatesPrefix60 case4Block90CoordChunk15

theorem case4Block90CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 64 4 case4Block90CoordinatesPrefix64 case4Block90CoordChunk16

theorem case4Block90CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 68 4 case4Block90CoordinatesPrefix68 case4Block90CoordChunk17

theorem case4Block90CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 72 4 case4Block90CoordinatesPrefix72 case4Block90CoordChunk18

theorem case4Block90CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 76 4 case4Block90CoordinatesPrefix76 case4Block90CoordChunk19

theorem case4Block90CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 80 4 case4Block90CoordinatesPrefix80 case4Block90CoordChunk20

theorem case4Block90CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 84 4 case4Block90CoordinatesPrefix84 case4Block90CoordChunk21

theorem case4Block90Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 90) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 90) 0 88 4 case4Block90CoordinatesPrefix88 case4Block90CoordChunk22

theorem case4Block90CacheLength :
    (case4LookupBlock case4BlockCache 90).length = 92 := by decide

theorem case4BlockChunk90 : case4RangeCheck case4BlockOk 90 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 90 case4Block90CacheLength case4Block90Coordinates)

private theorem case4Block91FastCheck : case4BlockOk 91 = true :=
  case4FastBlock_sound 91 (by decide +kernel)

theorem case4Block91CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 4 = true :=
  case4Coordinates_of_block 91 0 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 91) 4 4 = true :=
  case4Coordinates_of_block 91 4 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 91) 8 4 = true :=
  case4Coordinates_of_block 91 8 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 91) 12 4 = true :=
  case4Coordinates_of_block 91 12 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 91) 16 4 = true :=
  case4Coordinates_of_block 91 16 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 91) 20 4 = true :=
  case4Coordinates_of_block 91 20 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 91) 24 4 = true :=
  case4Coordinates_of_block 91 24 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 91) 28 4 = true :=
  case4Coordinates_of_block 91 28 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 91) 32 4 = true :=
  case4Coordinates_of_block 91 32 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 91) 36 4 = true :=
  case4Coordinates_of_block 91 36 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 91) 40 4 = true :=
  case4Coordinates_of_block 91 40 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 91) 44 4 = true :=
  case4Coordinates_of_block 91 44 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 91) 48 4 = true :=
  case4Coordinates_of_block 91 48 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 91) 52 4 = true :=
  case4Coordinates_of_block 91 52 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 91) 56 4 = true :=
  case4Coordinates_of_block 91 56 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 91) 60 4 = true :=
  case4Coordinates_of_block 91 60 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 91) 64 4 = true :=
  case4Coordinates_of_block 91 64 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 91) 68 4 = true :=
  case4Coordinates_of_block 91 68 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 91) 72 4 = true :=
  case4Coordinates_of_block 91 72 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 91) 76 4 = true :=
  case4Coordinates_of_block 91 76 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 91) 80 4 = true :=
  case4Coordinates_of_block 91 80 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 91) 84 4 = true :=
  case4Coordinates_of_block 91 84 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 91) 88 4 = true :=
  case4Coordinates_of_block 91 88 4 case4Block91FastCheck (by decide)

theorem case4Block91CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 4 4 case4Block91CoordChunk0 case4Block91CoordChunk1

theorem case4Block91CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 8 4 case4Block91CoordinatesPrefix8 case4Block91CoordChunk2

theorem case4Block91CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 12 4 case4Block91CoordinatesPrefix12 case4Block91CoordChunk3

theorem case4Block91CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 16 4 case4Block91CoordinatesPrefix16 case4Block91CoordChunk4

theorem case4Block91CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 20 4 case4Block91CoordinatesPrefix20 case4Block91CoordChunk5

theorem case4Block91CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 24 4 case4Block91CoordinatesPrefix24 case4Block91CoordChunk6

theorem case4Block91CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 28 4 case4Block91CoordinatesPrefix28 case4Block91CoordChunk7

theorem case4Block91CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 32 4 case4Block91CoordinatesPrefix32 case4Block91CoordChunk8

theorem case4Block91CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 36 4 case4Block91CoordinatesPrefix36 case4Block91CoordChunk9

theorem case4Block91CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 40 4 case4Block91CoordinatesPrefix40 case4Block91CoordChunk10

theorem case4Block91CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 44 4 case4Block91CoordinatesPrefix44 case4Block91CoordChunk11

theorem case4Block91CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 48 4 case4Block91CoordinatesPrefix48 case4Block91CoordChunk12

theorem case4Block91CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 52 4 case4Block91CoordinatesPrefix52 case4Block91CoordChunk13

theorem case4Block91CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 56 4 case4Block91CoordinatesPrefix56 case4Block91CoordChunk14

theorem case4Block91CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 60 4 case4Block91CoordinatesPrefix60 case4Block91CoordChunk15

theorem case4Block91CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 64 4 case4Block91CoordinatesPrefix64 case4Block91CoordChunk16

theorem case4Block91CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 68 4 case4Block91CoordinatesPrefix68 case4Block91CoordChunk17

theorem case4Block91CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 72 4 case4Block91CoordinatesPrefix72 case4Block91CoordChunk18

theorem case4Block91CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 76 4 case4Block91CoordinatesPrefix76 case4Block91CoordChunk19

theorem case4Block91CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 80 4 case4Block91CoordinatesPrefix80 case4Block91CoordChunk20

theorem case4Block91CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 84 4 case4Block91CoordinatesPrefix84 case4Block91CoordChunk21

theorem case4Block91Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 91) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 91) 0 88 4 case4Block91CoordinatesPrefix88 case4Block91CoordChunk22

theorem case4Block91CacheLength :
    (case4LookupBlock case4BlockCache 91).length = 92 := by decide

theorem case4BlockChunk91 : case4RangeCheck case4BlockOk 91 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 91 case4Block91CacheLength case4Block91Coordinates)

private theorem case4Block92FastCheck : case4BlockOk 92 = true :=
  case4FastBlock_sound 92 (by decide +kernel)

theorem case4Block92CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 4 = true :=
  case4Coordinates_of_block 92 0 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 92) 4 4 = true :=
  case4Coordinates_of_block 92 4 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 92) 8 4 = true :=
  case4Coordinates_of_block 92 8 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 92) 12 4 = true :=
  case4Coordinates_of_block 92 12 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 92) 16 4 = true :=
  case4Coordinates_of_block 92 16 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 92) 20 4 = true :=
  case4Coordinates_of_block 92 20 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 92) 24 4 = true :=
  case4Coordinates_of_block 92 24 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 92) 28 4 = true :=
  case4Coordinates_of_block 92 28 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 92) 32 4 = true :=
  case4Coordinates_of_block 92 32 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 92) 36 4 = true :=
  case4Coordinates_of_block 92 36 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 92) 40 4 = true :=
  case4Coordinates_of_block 92 40 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 92) 44 4 = true :=
  case4Coordinates_of_block 92 44 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 92) 48 4 = true :=
  case4Coordinates_of_block 92 48 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 92) 52 4 = true :=
  case4Coordinates_of_block 92 52 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 92) 56 4 = true :=
  case4Coordinates_of_block 92 56 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 92) 60 4 = true :=
  case4Coordinates_of_block 92 60 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 92) 64 4 = true :=
  case4Coordinates_of_block 92 64 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 92) 68 4 = true :=
  case4Coordinates_of_block 92 68 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 92) 72 4 = true :=
  case4Coordinates_of_block 92 72 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 92) 76 4 = true :=
  case4Coordinates_of_block 92 76 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 92) 80 4 = true :=
  case4Coordinates_of_block 92 80 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 92) 84 4 = true :=
  case4Coordinates_of_block 92 84 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 92) 88 4 = true :=
  case4Coordinates_of_block 92 88 4 case4Block92FastCheck (by decide)

theorem case4Block92CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 4 4 case4Block92CoordChunk0 case4Block92CoordChunk1

theorem case4Block92CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 8 4 case4Block92CoordinatesPrefix8 case4Block92CoordChunk2

theorem case4Block92CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 12 4 case4Block92CoordinatesPrefix12 case4Block92CoordChunk3

theorem case4Block92CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 16 4 case4Block92CoordinatesPrefix16 case4Block92CoordChunk4

theorem case4Block92CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 20 4 case4Block92CoordinatesPrefix20 case4Block92CoordChunk5

theorem case4Block92CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 24 4 case4Block92CoordinatesPrefix24 case4Block92CoordChunk6

theorem case4Block92CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 28 4 case4Block92CoordinatesPrefix28 case4Block92CoordChunk7

theorem case4Block92CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 32 4 case4Block92CoordinatesPrefix32 case4Block92CoordChunk8

theorem case4Block92CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 36 4 case4Block92CoordinatesPrefix36 case4Block92CoordChunk9

theorem case4Block92CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 40 4 case4Block92CoordinatesPrefix40 case4Block92CoordChunk10

theorem case4Block92CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 44 4 case4Block92CoordinatesPrefix44 case4Block92CoordChunk11

theorem case4Block92CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 48 4 case4Block92CoordinatesPrefix48 case4Block92CoordChunk12

theorem case4Block92CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 52 4 case4Block92CoordinatesPrefix52 case4Block92CoordChunk13

theorem case4Block92CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 56 4 case4Block92CoordinatesPrefix56 case4Block92CoordChunk14

theorem case4Block92CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 60 4 case4Block92CoordinatesPrefix60 case4Block92CoordChunk15

theorem case4Block92CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 64 4 case4Block92CoordinatesPrefix64 case4Block92CoordChunk16

theorem case4Block92CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 68 4 case4Block92CoordinatesPrefix68 case4Block92CoordChunk17

theorem case4Block92CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 72 4 case4Block92CoordinatesPrefix72 case4Block92CoordChunk18

theorem case4Block92CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 76 4 case4Block92CoordinatesPrefix76 case4Block92CoordChunk19

theorem case4Block92CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 80 4 case4Block92CoordinatesPrefix80 case4Block92CoordChunk20

theorem case4Block92CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 84 4 case4Block92CoordinatesPrefix84 case4Block92CoordChunk21

theorem case4Block92Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 92) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 92) 0 88 4 case4Block92CoordinatesPrefix88 case4Block92CoordChunk22

theorem case4Block92CacheLength :
    (case4LookupBlock case4BlockCache 92).length = 92 := by decide

theorem case4BlockChunk92 : case4RangeCheck case4BlockOk 92 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 92 case4Block92CacheLength case4Block92Coordinates)

private theorem case4Block93FastCheck : case4BlockOk 93 = true :=
  case4FastBlock_sound 93 (by decide +kernel)

theorem case4Block93CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 4 = true :=
  case4Coordinates_of_block 93 0 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 93) 4 4 = true :=
  case4Coordinates_of_block 93 4 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 93) 8 4 = true :=
  case4Coordinates_of_block 93 8 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 93) 12 4 = true :=
  case4Coordinates_of_block 93 12 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 93) 16 4 = true :=
  case4Coordinates_of_block 93 16 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 93) 20 4 = true :=
  case4Coordinates_of_block 93 20 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 93) 24 4 = true :=
  case4Coordinates_of_block 93 24 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 93) 28 4 = true :=
  case4Coordinates_of_block 93 28 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 93) 32 4 = true :=
  case4Coordinates_of_block 93 32 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 93) 36 4 = true :=
  case4Coordinates_of_block 93 36 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 93) 40 4 = true :=
  case4Coordinates_of_block 93 40 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 93) 44 4 = true :=
  case4Coordinates_of_block 93 44 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 93) 48 4 = true :=
  case4Coordinates_of_block 93 48 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 93) 52 4 = true :=
  case4Coordinates_of_block 93 52 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 93) 56 4 = true :=
  case4Coordinates_of_block 93 56 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 93) 60 4 = true :=
  case4Coordinates_of_block 93 60 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 93) 64 4 = true :=
  case4Coordinates_of_block 93 64 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 93) 68 4 = true :=
  case4Coordinates_of_block 93 68 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 93) 72 4 = true :=
  case4Coordinates_of_block 93 72 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 93) 76 4 = true :=
  case4Coordinates_of_block 93 76 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 93) 80 4 = true :=
  case4Coordinates_of_block 93 80 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 93) 84 4 = true :=
  case4Coordinates_of_block 93 84 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 93) 88 4 = true :=
  case4Coordinates_of_block 93 88 4 case4Block93FastCheck (by decide)

theorem case4Block93CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 4 4 case4Block93CoordChunk0 case4Block93CoordChunk1

theorem case4Block93CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 8 4 case4Block93CoordinatesPrefix8 case4Block93CoordChunk2

theorem case4Block93CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 12 4 case4Block93CoordinatesPrefix12 case4Block93CoordChunk3

theorem case4Block93CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 16 4 case4Block93CoordinatesPrefix16 case4Block93CoordChunk4

theorem case4Block93CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 20 4 case4Block93CoordinatesPrefix20 case4Block93CoordChunk5

theorem case4Block93CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 24 4 case4Block93CoordinatesPrefix24 case4Block93CoordChunk6

theorem case4Block93CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 28 4 case4Block93CoordinatesPrefix28 case4Block93CoordChunk7

theorem case4Block93CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 32 4 case4Block93CoordinatesPrefix32 case4Block93CoordChunk8

theorem case4Block93CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 36 4 case4Block93CoordinatesPrefix36 case4Block93CoordChunk9

theorem case4Block93CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 40 4 case4Block93CoordinatesPrefix40 case4Block93CoordChunk10

theorem case4Block93CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 44 4 case4Block93CoordinatesPrefix44 case4Block93CoordChunk11

theorem case4Block93CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 48 4 case4Block93CoordinatesPrefix48 case4Block93CoordChunk12

theorem case4Block93CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 52 4 case4Block93CoordinatesPrefix52 case4Block93CoordChunk13

theorem case4Block93CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 56 4 case4Block93CoordinatesPrefix56 case4Block93CoordChunk14

theorem case4Block93CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 60 4 case4Block93CoordinatesPrefix60 case4Block93CoordChunk15

theorem case4Block93CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 64 4 case4Block93CoordinatesPrefix64 case4Block93CoordChunk16

theorem case4Block93CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 68 4 case4Block93CoordinatesPrefix68 case4Block93CoordChunk17

theorem case4Block93CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 72 4 case4Block93CoordinatesPrefix72 case4Block93CoordChunk18

theorem case4Block93CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 76 4 case4Block93CoordinatesPrefix76 case4Block93CoordChunk19

theorem case4Block93CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 80 4 case4Block93CoordinatesPrefix80 case4Block93CoordChunk20

theorem case4Block93CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 84 4 case4Block93CoordinatesPrefix84 case4Block93CoordChunk21

theorem case4Block93Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 93) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 93) 0 88 4 case4Block93CoordinatesPrefix88 case4Block93CoordChunk22

theorem case4Block93CacheLength :
    (case4LookupBlock case4BlockCache 93).length = 92 := by decide

theorem case4BlockChunk93 : case4RangeCheck case4BlockOk 93 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 93 case4Block93CacheLength case4Block93Coordinates)

private theorem case4Block94FastCheck : case4BlockOk 94 = true :=
  case4FastBlock_sound 94 (by decide +kernel)

theorem case4Block94CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 4 = true :=
  case4Coordinates_of_block 94 0 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 94) 4 4 = true :=
  case4Coordinates_of_block 94 4 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 94) 8 4 = true :=
  case4Coordinates_of_block 94 8 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 94) 12 4 = true :=
  case4Coordinates_of_block 94 12 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 94) 16 4 = true :=
  case4Coordinates_of_block 94 16 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 94) 20 4 = true :=
  case4Coordinates_of_block 94 20 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 94) 24 4 = true :=
  case4Coordinates_of_block 94 24 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 94) 28 4 = true :=
  case4Coordinates_of_block 94 28 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 94) 32 4 = true :=
  case4Coordinates_of_block 94 32 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 94) 36 4 = true :=
  case4Coordinates_of_block 94 36 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 94) 40 4 = true :=
  case4Coordinates_of_block 94 40 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 94) 44 4 = true :=
  case4Coordinates_of_block 94 44 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 94) 48 4 = true :=
  case4Coordinates_of_block 94 48 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 94) 52 4 = true :=
  case4Coordinates_of_block 94 52 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 94) 56 4 = true :=
  case4Coordinates_of_block 94 56 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 94) 60 4 = true :=
  case4Coordinates_of_block 94 60 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 94) 64 4 = true :=
  case4Coordinates_of_block 94 64 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 94) 68 4 = true :=
  case4Coordinates_of_block 94 68 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 94) 72 4 = true :=
  case4Coordinates_of_block 94 72 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 94) 76 4 = true :=
  case4Coordinates_of_block 94 76 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 94) 80 4 = true :=
  case4Coordinates_of_block 94 80 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 94) 84 4 = true :=
  case4Coordinates_of_block 94 84 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 94) 88 4 = true :=
  case4Coordinates_of_block 94 88 4 case4Block94FastCheck (by decide)

theorem case4Block94CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 4 4 case4Block94CoordChunk0 case4Block94CoordChunk1

theorem case4Block94CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 8 4 case4Block94CoordinatesPrefix8 case4Block94CoordChunk2

theorem case4Block94CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 12 4 case4Block94CoordinatesPrefix12 case4Block94CoordChunk3

theorem case4Block94CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 16 4 case4Block94CoordinatesPrefix16 case4Block94CoordChunk4

theorem case4Block94CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 20 4 case4Block94CoordinatesPrefix20 case4Block94CoordChunk5

theorem case4Block94CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 24 4 case4Block94CoordinatesPrefix24 case4Block94CoordChunk6

theorem case4Block94CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 28 4 case4Block94CoordinatesPrefix28 case4Block94CoordChunk7

theorem case4Block94CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 32 4 case4Block94CoordinatesPrefix32 case4Block94CoordChunk8

theorem case4Block94CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 36 4 case4Block94CoordinatesPrefix36 case4Block94CoordChunk9

theorem case4Block94CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 40 4 case4Block94CoordinatesPrefix40 case4Block94CoordChunk10

theorem case4Block94CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 44 4 case4Block94CoordinatesPrefix44 case4Block94CoordChunk11

theorem case4Block94CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 48 4 case4Block94CoordinatesPrefix48 case4Block94CoordChunk12

theorem case4Block94CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 52 4 case4Block94CoordinatesPrefix52 case4Block94CoordChunk13

theorem case4Block94CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 56 4 case4Block94CoordinatesPrefix56 case4Block94CoordChunk14

theorem case4Block94CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 60 4 case4Block94CoordinatesPrefix60 case4Block94CoordChunk15

theorem case4Block94CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 64 4 case4Block94CoordinatesPrefix64 case4Block94CoordChunk16

theorem case4Block94CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 68 4 case4Block94CoordinatesPrefix68 case4Block94CoordChunk17

theorem case4Block94CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 72 4 case4Block94CoordinatesPrefix72 case4Block94CoordChunk18

theorem case4Block94CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 76 4 case4Block94CoordinatesPrefix76 case4Block94CoordChunk19

theorem case4Block94CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 80 4 case4Block94CoordinatesPrefix80 case4Block94CoordChunk20

theorem case4Block94CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 84 4 case4Block94CoordinatesPrefix84 case4Block94CoordChunk21

theorem case4Block94Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 94) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 94) 0 88 4 case4Block94CoordinatesPrefix88 case4Block94CoordChunk22

theorem case4Block94CacheLength :
    (case4LookupBlock case4BlockCache 94).length = 92 := by decide

theorem case4BlockChunk94 : case4RangeCheck case4BlockOk 94 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 94 case4Block94CacheLength case4Block94Coordinates)

private theorem case4Block95FastCheck : case4BlockOk 95 = true :=
  case4FastBlock_sound 95 (by decide +kernel)

theorem case4Block95CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 4 = true :=
  case4Coordinates_of_block 95 0 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 95) 4 4 = true :=
  case4Coordinates_of_block 95 4 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 95) 8 4 = true :=
  case4Coordinates_of_block 95 8 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 95) 12 4 = true :=
  case4Coordinates_of_block 95 12 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 95) 16 4 = true :=
  case4Coordinates_of_block 95 16 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 95) 20 4 = true :=
  case4Coordinates_of_block 95 20 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 95) 24 4 = true :=
  case4Coordinates_of_block 95 24 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 95) 28 4 = true :=
  case4Coordinates_of_block 95 28 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 95) 32 4 = true :=
  case4Coordinates_of_block 95 32 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 95) 36 4 = true :=
  case4Coordinates_of_block 95 36 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 95) 40 4 = true :=
  case4Coordinates_of_block 95 40 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 95) 44 4 = true :=
  case4Coordinates_of_block 95 44 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 95) 48 4 = true :=
  case4Coordinates_of_block 95 48 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 95) 52 4 = true :=
  case4Coordinates_of_block 95 52 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 95) 56 4 = true :=
  case4Coordinates_of_block 95 56 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 95) 60 4 = true :=
  case4Coordinates_of_block 95 60 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 95) 64 4 = true :=
  case4Coordinates_of_block 95 64 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 95) 68 4 = true :=
  case4Coordinates_of_block 95 68 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 95) 72 4 = true :=
  case4Coordinates_of_block 95 72 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 95) 76 4 = true :=
  case4Coordinates_of_block 95 76 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 95) 80 4 = true :=
  case4Coordinates_of_block 95 80 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 95) 84 4 = true :=
  case4Coordinates_of_block 95 84 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 95) 88 4 = true :=
  case4Coordinates_of_block 95 88 4 case4Block95FastCheck (by decide)

theorem case4Block95CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 4 4 case4Block95CoordChunk0 case4Block95CoordChunk1

theorem case4Block95CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 8 4 case4Block95CoordinatesPrefix8 case4Block95CoordChunk2

theorem case4Block95CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 12 4 case4Block95CoordinatesPrefix12 case4Block95CoordChunk3

theorem case4Block95CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 16 4 case4Block95CoordinatesPrefix16 case4Block95CoordChunk4

theorem case4Block95CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 20 4 case4Block95CoordinatesPrefix20 case4Block95CoordChunk5

theorem case4Block95CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 24 4 case4Block95CoordinatesPrefix24 case4Block95CoordChunk6

theorem case4Block95CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 28 4 case4Block95CoordinatesPrefix28 case4Block95CoordChunk7

theorem case4Block95CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 32 4 case4Block95CoordinatesPrefix32 case4Block95CoordChunk8

theorem case4Block95CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 36 4 case4Block95CoordinatesPrefix36 case4Block95CoordChunk9

theorem case4Block95CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 40 4 case4Block95CoordinatesPrefix40 case4Block95CoordChunk10

theorem case4Block95CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 44 4 case4Block95CoordinatesPrefix44 case4Block95CoordChunk11

theorem case4Block95CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 48 4 case4Block95CoordinatesPrefix48 case4Block95CoordChunk12

theorem case4Block95CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 52 4 case4Block95CoordinatesPrefix52 case4Block95CoordChunk13

theorem case4Block95CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 56 4 case4Block95CoordinatesPrefix56 case4Block95CoordChunk14

theorem case4Block95CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 60 4 case4Block95CoordinatesPrefix60 case4Block95CoordChunk15

theorem case4Block95CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 64 4 case4Block95CoordinatesPrefix64 case4Block95CoordChunk16

theorem case4Block95CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 68 4 case4Block95CoordinatesPrefix68 case4Block95CoordChunk17

theorem case4Block95CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 72 4 case4Block95CoordinatesPrefix72 case4Block95CoordChunk18

theorem case4Block95CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 76 4 case4Block95CoordinatesPrefix76 case4Block95CoordChunk19

theorem case4Block95CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 80 4 case4Block95CoordinatesPrefix80 case4Block95CoordChunk20

theorem case4Block95CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 84 4 case4Block95CoordinatesPrefix84 case4Block95CoordChunk21

theorem case4Block95Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 95) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 95) 0 88 4 case4Block95CoordinatesPrefix88 case4Block95CoordChunk22

theorem case4Block95CacheLength :
    (case4LookupBlock case4BlockCache 95).length = 92 := by decide

theorem case4BlockChunk95 : case4RangeCheck case4BlockOk 95 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 95 case4Block95CacheLength case4Block95Coordinates)

private theorem case4Block96FastCheck : case4BlockOk 96 = true :=
  case4FastBlock_sound 96 (by decide +kernel)

theorem case4Block96CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 4 = true :=
  case4Coordinates_of_block 96 0 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 96) 4 4 = true :=
  case4Coordinates_of_block 96 4 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 96) 8 4 = true :=
  case4Coordinates_of_block 96 8 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 96) 12 4 = true :=
  case4Coordinates_of_block 96 12 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 96) 16 4 = true :=
  case4Coordinates_of_block 96 16 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 96) 20 4 = true :=
  case4Coordinates_of_block 96 20 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 96) 24 4 = true :=
  case4Coordinates_of_block 96 24 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 96) 28 4 = true :=
  case4Coordinates_of_block 96 28 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 96) 32 4 = true :=
  case4Coordinates_of_block 96 32 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 96) 36 4 = true :=
  case4Coordinates_of_block 96 36 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 96) 40 4 = true :=
  case4Coordinates_of_block 96 40 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 96) 44 4 = true :=
  case4Coordinates_of_block 96 44 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 96) 48 4 = true :=
  case4Coordinates_of_block 96 48 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 96) 52 4 = true :=
  case4Coordinates_of_block 96 52 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 96) 56 4 = true :=
  case4Coordinates_of_block 96 56 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 96) 60 4 = true :=
  case4Coordinates_of_block 96 60 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 96) 64 4 = true :=
  case4Coordinates_of_block 96 64 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 96) 68 4 = true :=
  case4Coordinates_of_block 96 68 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 96) 72 4 = true :=
  case4Coordinates_of_block 96 72 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 96) 76 4 = true :=
  case4Coordinates_of_block 96 76 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 96) 80 4 = true :=
  case4Coordinates_of_block 96 80 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 96) 84 4 = true :=
  case4Coordinates_of_block 96 84 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 96) 88 4 = true :=
  case4Coordinates_of_block 96 88 4 case4Block96FastCheck (by decide)

theorem case4Block96CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 4 4 case4Block96CoordChunk0 case4Block96CoordChunk1

theorem case4Block96CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 8 4 case4Block96CoordinatesPrefix8 case4Block96CoordChunk2

theorem case4Block96CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 12 4 case4Block96CoordinatesPrefix12 case4Block96CoordChunk3

theorem case4Block96CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 16 4 case4Block96CoordinatesPrefix16 case4Block96CoordChunk4

theorem case4Block96CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 20 4 case4Block96CoordinatesPrefix20 case4Block96CoordChunk5

theorem case4Block96CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 24 4 case4Block96CoordinatesPrefix24 case4Block96CoordChunk6

theorem case4Block96CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 28 4 case4Block96CoordinatesPrefix28 case4Block96CoordChunk7

theorem case4Block96CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 32 4 case4Block96CoordinatesPrefix32 case4Block96CoordChunk8

theorem case4Block96CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 36 4 case4Block96CoordinatesPrefix36 case4Block96CoordChunk9

theorem case4Block96CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 40 4 case4Block96CoordinatesPrefix40 case4Block96CoordChunk10

theorem case4Block96CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 44 4 case4Block96CoordinatesPrefix44 case4Block96CoordChunk11

theorem case4Block96CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 48 4 case4Block96CoordinatesPrefix48 case4Block96CoordChunk12

theorem case4Block96CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 52 4 case4Block96CoordinatesPrefix52 case4Block96CoordChunk13

theorem case4Block96CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 56 4 case4Block96CoordinatesPrefix56 case4Block96CoordChunk14

theorem case4Block96CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 60 4 case4Block96CoordinatesPrefix60 case4Block96CoordChunk15

theorem case4Block96CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 64 4 case4Block96CoordinatesPrefix64 case4Block96CoordChunk16

theorem case4Block96CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 68 4 case4Block96CoordinatesPrefix68 case4Block96CoordChunk17

theorem case4Block96CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 72 4 case4Block96CoordinatesPrefix72 case4Block96CoordChunk18

theorem case4Block96CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 76 4 case4Block96CoordinatesPrefix76 case4Block96CoordChunk19

theorem case4Block96CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 80 4 case4Block96CoordinatesPrefix80 case4Block96CoordChunk20

theorem case4Block96CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 84 4 case4Block96CoordinatesPrefix84 case4Block96CoordChunk21

theorem case4Block96Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 96) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 96) 0 88 4 case4Block96CoordinatesPrefix88 case4Block96CoordChunk22

theorem case4Block96CacheLength :
    (case4LookupBlock case4BlockCache 96).length = 92 := by decide

theorem case4BlockChunk96 : case4RangeCheck case4BlockOk 96 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 96 case4Block96CacheLength case4Block96Coordinates)

private theorem case4Block97FastCheck : case4BlockOk 97 = true :=
  case4FastBlock_sound 97 (by decide +kernel)

theorem case4Block97CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 4 = true :=
  case4Coordinates_of_block 97 0 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 97) 4 4 = true :=
  case4Coordinates_of_block 97 4 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 97) 8 4 = true :=
  case4Coordinates_of_block 97 8 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 97) 12 4 = true :=
  case4Coordinates_of_block 97 12 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 97) 16 4 = true :=
  case4Coordinates_of_block 97 16 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 97) 20 4 = true :=
  case4Coordinates_of_block 97 20 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 97) 24 4 = true :=
  case4Coordinates_of_block 97 24 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 97) 28 4 = true :=
  case4Coordinates_of_block 97 28 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 97) 32 4 = true :=
  case4Coordinates_of_block 97 32 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 97) 36 4 = true :=
  case4Coordinates_of_block 97 36 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 97) 40 4 = true :=
  case4Coordinates_of_block 97 40 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 97) 44 4 = true :=
  case4Coordinates_of_block 97 44 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 97) 48 4 = true :=
  case4Coordinates_of_block 97 48 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 97) 52 4 = true :=
  case4Coordinates_of_block 97 52 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 97) 56 4 = true :=
  case4Coordinates_of_block 97 56 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 97) 60 4 = true :=
  case4Coordinates_of_block 97 60 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 97) 64 4 = true :=
  case4Coordinates_of_block 97 64 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 97) 68 4 = true :=
  case4Coordinates_of_block 97 68 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 97) 72 4 = true :=
  case4Coordinates_of_block 97 72 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 97) 76 4 = true :=
  case4Coordinates_of_block 97 76 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 97) 80 4 = true :=
  case4Coordinates_of_block 97 80 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 97) 84 4 = true :=
  case4Coordinates_of_block 97 84 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 97) 88 4 = true :=
  case4Coordinates_of_block 97 88 4 case4Block97FastCheck (by decide)

theorem case4Block97CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 4 4 case4Block97CoordChunk0 case4Block97CoordChunk1

theorem case4Block97CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 8 4 case4Block97CoordinatesPrefix8 case4Block97CoordChunk2

theorem case4Block97CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 12 4 case4Block97CoordinatesPrefix12 case4Block97CoordChunk3

theorem case4Block97CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 16 4 case4Block97CoordinatesPrefix16 case4Block97CoordChunk4

theorem case4Block97CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 20 4 case4Block97CoordinatesPrefix20 case4Block97CoordChunk5

theorem case4Block97CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 24 4 case4Block97CoordinatesPrefix24 case4Block97CoordChunk6

theorem case4Block97CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 28 4 case4Block97CoordinatesPrefix28 case4Block97CoordChunk7

theorem case4Block97CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 32 4 case4Block97CoordinatesPrefix32 case4Block97CoordChunk8

theorem case4Block97CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 36 4 case4Block97CoordinatesPrefix36 case4Block97CoordChunk9

theorem case4Block97CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 40 4 case4Block97CoordinatesPrefix40 case4Block97CoordChunk10

theorem case4Block97CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 44 4 case4Block97CoordinatesPrefix44 case4Block97CoordChunk11

theorem case4Block97CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 48 4 case4Block97CoordinatesPrefix48 case4Block97CoordChunk12

theorem case4Block97CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 52 4 case4Block97CoordinatesPrefix52 case4Block97CoordChunk13

theorem case4Block97CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 56 4 case4Block97CoordinatesPrefix56 case4Block97CoordChunk14

theorem case4Block97CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 60 4 case4Block97CoordinatesPrefix60 case4Block97CoordChunk15

theorem case4Block97CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 64 4 case4Block97CoordinatesPrefix64 case4Block97CoordChunk16

theorem case4Block97CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 68 4 case4Block97CoordinatesPrefix68 case4Block97CoordChunk17

theorem case4Block97CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 72 4 case4Block97CoordinatesPrefix72 case4Block97CoordChunk18

theorem case4Block97CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 76 4 case4Block97CoordinatesPrefix76 case4Block97CoordChunk19

theorem case4Block97CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 80 4 case4Block97CoordinatesPrefix80 case4Block97CoordChunk20

theorem case4Block97CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 84 4 case4Block97CoordinatesPrefix84 case4Block97CoordChunk21

theorem case4Block97Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 97) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 97) 0 88 4 case4Block97CoordinatesPrefix88 case4Block97CoordChunk22

theorem case4Block97CacheLength :
    (case4LookupBlock case4BlockCache 97).length = 92 := by decide

theorem case4BlockChunk97 : case4RangeCheck case4BlockOk 97 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 97 case4Block97CacheLength case4Block97Coordinates)

private theorem case4Block98FastCheck : case4BlockOk 98 = true :=
  case4FastBlock_sound 98 (by decide +kernel)

theorem case4Block98CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 4 = true :=
  case4Coordinates_of_block 98 0 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 98) 4 4 = true :=
  case4Coordinates_of_block 98 4 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 98) 8 4 = true :=
  case4Coordinates_of_block 98 8 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 98) 12 4 = true :=
  case4Coordinates_of_block 98 12 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 98) 16 4 = true :=
  case4Coordinates_of_block 98 16 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 98) 20 4 = true :=
  case4Coordinates_of_block 98 20 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 98) 24 4 = true :=
  case4Coordinates_of_block 98 24 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 98) 28 4 = true :=
  case4Coordinates_of_block 98 28 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 98) 32 4 = true :=
  case4Coordinates_of_block 98 32 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 98) 36 4 = true :=
  case4Coordinates_of_block 98 36 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 98) 40 4 = true :=
  case4Coordinates_of_block 98 40 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 98) 44 4 = true :=
  case4Coordinates_of_block 98 44 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 98) 48 4 = true :=
  case4Coordinates_of_block 98 48 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 98) 52 4 = true :=
  case4Coordinates_of_block 98 52 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 98) 56 4 = true :=
  case4Coordinates_of_block 98 56 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 98) 60 4 = true :=
  case4Coordinates_of_block 98 60 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 98) 64 4 = true :=
  case4Coordinates_of_block 98 64 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 98) 68 4 = true :=
  case4Coordinates_of_block 98 68 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 98) 72 4 = true :=
  case4Coordinates_of_block 98 72 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 98) 76 4 = true :=
  case4Coordinates_of_block 98 76 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 98) 80 4 = true :=
  case4Coordinates_of_block 98 80 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 98) 84 4 = true :=
  case4Coordinates_of_block 98 84 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 98) 88 4 = true :=
  case4Coordinates_of_block 98 88 4 case4Block98FastCheck (by decide)

theorem case4Block98CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 4 4 case4Block98CoordChunk0 case4Block98CoordChunk1

theorem case4Block98CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 8 4 case4Block98CoordinatesPrefix8 case4Block98CoordChunk2

theorem case4Block98CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 12 4 case4Block98CoordinatesPrefix12 case4Block98CoordChunk3

theorem case4Block98CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 16 4 case4Block98CoordinatesPrefix16 case4Block98CoordChunk4

theorem case4Block98CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 20 4 case4Block98CoordinatesPrefix20 case4Block98CoordChunk5

theorem case4Block98CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 24 4 case4Block98CoordinatesPrefix24 case4Block98CoordChunk6

theorem case4Block98CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 28 4 case4Block98CoordinatesPrefix28 case4Block98CoordChunk7

theorem case4Block98CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 32 4 case4Block98CoordinatesPrefix32 case4Block98CoordChunk8

theorem case4Block98CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 36 4 case4Block98CoordinatesPrefix36 case4Block98CoordChunk9

theorem case4Block98CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 40 4 case4Block98CoordinatesPrefix40 case4Block98CoordChunk10

theorem case4Block98CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 44 4 case4Block98CoordinatesPrefix44 case4Block98CoordChunk11

theorem case4Block98CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 48 4 case4Block98CoordinatesPrefix48 case4Block98CoordChunk12

theorem case4Block98CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 52 4 case4Block98CoordinatesPrefix52 case4Block98CoordChunk13

theorem case4Block98CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 56 4 case4Block98CoordinatesPrefix56 case4Block98CoordChunk14

theorem case4Block98CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 60 4 case4Block98CoordinatesPrefix60 case4Block98CoordChunk15

theorem case4Block98CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 64 4 case4Block98CoordinatesPrefix64 case4Block98CoordChunk16

theorem case4Block98CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 68 4 case4Block98CoordinatesPrefix68 case4Block98CoordChunk17

theorem case4Block98CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 72 4 case4Block98CoordinatesPrefix72 case4Block98CoordChunk18

theorem case4Block98CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 76 4 case4Block98CoordinatesPrefix76 case4Block98CoordChunk19

theorem case4Block98CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 80 4 case4Block98CoordinatesPrefix80 case4Block98CoordChunk20

theorem case4Block98CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 84 4 case4Block98CoordinatesPrefix84 case4Block98CoordChunk21

theorem case4Block98Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 98) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 98) 0 88 4 case4Block98CoordinatesPrefix88 case4Block98CoordChunk22

theorem case4Block98CacheLength :
    (case4LookupBlock case4BlockCache 98).length = 92 := by decide

theorem case4BlockChunk98 : case4RangeCheck case4BlockOk 98 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 98 case4Block98CacheLength case4Block98Coordinates)

private theorem case4Block99FastCheck : case4BlockOk 99 = true :=
  case4FastBlock_sound 99 (by decide +kernel)

theorem case4Block99CoordChunk0 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 4 = true :=
  case4Coordinates_of_block 99 0 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk1 :
    case4RangeCheck (case4BlockCoordinateOK 99) 4 4 = true :=
  case4Coordinates_of_block 99 4 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk2 :
    case4RangeCheck (case4BlockCoordinateOK 99) 8 4 = true :=
  case4Coordinates_of_block 99 8 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk3 :
    case4RangeCheck (case4BlockCoordinateOK 99) 12 4 = true :=
  case4Coordinates_of_block 99 12 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk4 :
    case4RangeCheck (case4BlockCoordinateOK 99) 16 4 = true :=
  case4Coordinates_of_block 99 16 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk5 :
    case4RangeCheck (case4BlockCoordinateOK 99) 20 4 = true :=
  case4Coordinates_of_block 99 20 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk6 :
    case4RangeCheck (case4BlockCoordinateOK 99) 24 4 = true :=
  case4Coordinates_of_block 99 24 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk7 :
    case4RangeCheck (case4BlockCoordinateOK 99) 28 4 = true :=
  case4Coordinates_of_block 99 28 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk8 :
    case4RangeCheck (case4BlockCoordinateOK 99) 32 4 = true :=
  case4Coordinates_of_block 99 32 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk9 :
    case4RangeCheck (case4BlockCoordinateOK 99) 36 4 = true :=
  case4Coordinates_of_block 99 36 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk10 :
    case4RangeCheck (case4BlockCoordinateOK 99) 40 4 = true :=
  case4Coordinates_of_block 99 40 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk11 :
    case4RangeCheck (case4BlockCoordinateOK 99) 44 4 = true :=
  case4Coordinates_of_block 99 44 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk12 :
    case4RangeCheck (case4BlockCoordinateOK 99) 48 4 = true :=
  case4Coordinates_of_block 99 48 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk13 :
    case4RangeCheck (case4BlockCoordinateOK 99) 52 4 = true :=
  case4Coordinates_of_block 99 52 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk14 :
    case4RangeCheck (case4BlockCoordinateOK 99) 56 4 = true :=
  case4Coordinates_of_block 99 56 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk15 :
    case4RangeCheck (case4BlockCoordinateOK 99) 60 4 = true :=
  case4Coordinates_of_block 99 60 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk16 :
    case4RangeCheck (case4BlockCoordinateOK 99) 64 4 = true :=
  case4Coordinates_of_block 99 64 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk17 :
    case4RangeCheck (case4BlockCoordinateOK 99) 68 4 = true :=
  case4Coordinates_of_block 99 68 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk18 :
    case4RangeCheck (case4BlockCoordinateOK 99) 72 4 = true :=
  case4Coordinates_of_block 99 72 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk19 :
    case4RangeCheck (case4BlockCoordinateOK 99) 76 4 = true :=
  case4Coordinates_of_block 99 76 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk20 :
    case4RangeCheck (case4BlockCoordinateOK 99) 80 4 = true :=
  case4Coordinates_of_block 99 80 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk21 :
    case4RangeCheck (case4BlockCoordinateOK 99) 84 4 = true :=
  case4Coordinates_of_block 99 84 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordChunk22 :
    case4RangeCheck (case4BlockCoordinateOK 99) 88 4 = true :=
  case4Coordinates_of_block 99 88 4 case4Block99FastCheck (by decide)

theorem case4Block99CoordinatesPrefix8 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 8 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 4 4 case4Block99CoordChunk0 case4Block99CoordChunk1

theorem case4Block99CoordinatesPrefix12 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 12 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 8 4 case4Block99CoordinatesPrefix8 case4Block99CoordChunk2

theorem case4Block99CoordinatesPrefix16 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 16 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 12 4 case4Block99CoordinatesPrefix12 case4Block99CoordChunk3

theorem case4Block99CoordinatesPrefix20 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 20 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 16 4 case4Block99CoordinatesPrefix16 case4Block99CoordChunk4

theorem case4Block99CoordinatesPrefix24 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 24 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 20 4 case4Block99CoordinatesPrefix20 case4Block99CoordChunk5

theorem case4Block99CoordinatesPrefix28 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 28 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 24 4 case4Block99CoordinatesPrefix24 case4Block99CoordChunk6

theorem case4Block99CoordinatesPrefix32 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 32 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 28 4 case4Block99CoordinatesPrefix28 case4Block99CoordChunk7

theorem case4Block99CoordinatesPrefix36 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 36 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 32 4 case4Block99CoordinatesPrefix32 case4Block99CoordChunk8

theorem case4Block99CoordinatesPrefix40 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 40 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 36 4 case4Block99CoordinatesPrefix36 case4Block99CoordChunk9

theorem case4Block99CoordinatesPrefix44 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 44 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 40 4 case4Block99CoordinatesPrefix40 case4Block99CoordChunk10

theorem case4Block99CoordinatesPrefix48 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 48 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 44 4 case4Block99CoordinatesPrefix44 case4Block99CoordChunk11

theorem case4Block99CoordinatesPrefix52 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 52 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 48 4 case4Block99CoordinatesPrefix48 case4Block99CoordChunk12

theorem case4Block99CoordinatesPrefix56 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 56 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 52 4 case4Block99CoordinatesPrefix52 case4Block99CoordChunk13

theorem case4Block99CoordinatesPrefix60 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 60 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 56 4 case4Block99CoordinatesPrefix56 case4Block99CoordChunk14

theorem case4Block99CoordinatesPrefix64 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 64 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 60 4 case4Block99CoordinatesPrefix60 case4Block99CoordChunk15

theorem case4Block99CoordinatesPrefix68 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 68 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 64 4 case4Block99CoordinatesPrefix64 case4Block99CoordChunk16

theorem case4Block99CoordinatesPrefix72 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 72 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 68 4 case4Block99CoordinatesPrefix68 case4Block99CoordChunk17

theorem case4Block99CoordinatesPrefix76 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 76 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 72 4 case4Block99CoordinatesPrefix72 case4Block99CoordChunk18

theorem case4Block99CoordinatesPrefix80 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 80 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 76 4 case4Block99CoordinatesPrefix76 case4Block99CoordChunk19

theorem case4Block99CoordinatesPrefix84 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 84 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 80 4 case4Block99CoordinatesPrefix80 case4Block99CoordChunk20

theorem case4Block99CoordinatesPrefix88 :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 88 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 84 4 case4Block99CoordinatesPrefix84 case4Block99CoordChunk21

theorem case4Block99Coordinates :
    case4RangeCheck (case4BlockCoordinateOK 99) 0 92 = true :=
  case4RangeCheck_join (case4BlockCoordinateOK 99) 0 88 4 case4Block99CoordinatesPrefix88 case4Block99CoordChunk22

theorem case4Block99CacheLength :
    (case4LookupBlock case4BlockCache 99).length = 92 := by decide

theorem case4BlockChunk99 : case4RangeCheck case4BlockOk 99 1 = true :=
  case4RangeCheck_one _ _ (case4BlockOK_of_coords 99 case4Block99CacheLength case4Block99Coordinates)

end Conjectures.Erdos.P931.FourThree
