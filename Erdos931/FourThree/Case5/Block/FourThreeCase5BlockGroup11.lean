module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case5Block132FastCheck : case5BlockOk 132 = true :=
  case5FastBlock_sound 132 (by decide +kernel)

theorem case5Block132CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 4 = true :=
  case5Coordinates_of_block 132 0 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 132) 4 4 = true :=
  case5Coordinates_of_block 132 4 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 132) 8 4 = true :=
  case5Coordinates_of_block 132 8 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 132) 12 4 = true :=
  case5Coordinates_of_block 132 12 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 132) 16 4 = true :=
  case5Coordinates_of_block 132 16 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 132) 20 4 = true :=
  case5Coordinates_of_block 132 20 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 132) 24 4 = true :=
  case5Coordinates_of_block 132 24 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 132) 28 4 = true :=
  case5Coordinates_of_block 132 28 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 132) 32 4 = true :=
  case5Coordinates_of_block 132 32 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 132) 36 4 = true :=
  case5Coordinates_of_block 132 36 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 132) 40 4 = true :=
  case5Coordinates_of_block 132 40 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 132) 44 4 = true :=
  case5Coordinates_of_block 132 44 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 132) 48 4 = true :=
  case5Coordinates_of_block 132 48 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 132) 52 4 = true :=
  case5Coordinates_of_block 132 52 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 132) 56 4 = true :=
  case5Coordinates_of_block 132 56 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 132) 60 4 = true :=
  case5Coordinates_of_block 132 60 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 132) 64 4 = true :=
  case5Coordinates_of_block 132 64 4 case5Block132FastCheck (by decide)

theorem case5Block132CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 132) 68 2 = true :=
  case5Coordinates_of_block 132 68 2 case5Block132FastCheck (by decide)

theorem case5Block132CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 4 4 case5Block132CoordChunk0 case5Block132CoordChunk1

theorem case5Block132CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 8 4 case5Block132CoordinatesPrefix8 case5Block132CoordChunk2

theorem case5Block132CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 12 4 case5Block132CoordinatesPrefix12 case5Block132CoordChunk3

theorem case5Block132CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 16 4 case5Block132CoordinatesPrefix16 case5Block132CoordChunk4

theorem case5Block132CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 20 4 case5Block132CoordinatesPrefix20 case5Block132CoordChunk5

theorem case5Block132CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 24 4 case5Block132CoordinatesPrefix24 case5Block132CoordChunk6

theorem case5Block132CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 28 4 case5Block132CoordinatesPrefix28 case5Block132CoordChunk7

theorem case5Block132CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 32 4 case5Block132CoordinatesPrefix32 case5Block132CoordChunk8

theorem case5Block132CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 36 4 case5Block132CoordinatesPrefix36 case5Block132CoordChunk9

theorem case5Block132CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 40 4 case5Block132CoordinatesPrefix40 case5Block132CoordChunk10

theorem case5Block132CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 44 4 case5Block132CoordinatesPrefix44 case5Block132CoordChunk11

theorem case5Block132CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 48 4 case5Block132CoordinatesPrefix48 case5Block132CoordChunk12

theorem case5Block132CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 52 4 case5Block132CoordinatesPrefix52 case5Block132CoordChunk13

theorem case5Block132CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 56 4 case5Block132CoordinatesPrefix56 case5Block132CoordChunk14

theorem case5Block132CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 60 4 case5Block132CoordinatesPrefix60 case5Block132CoordChunk15

theorem case5Block132CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 64 4 case5Block132CoordinatesPrefix64 case5Block132CoordChunk16

theorem case5Block132Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 132) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 132) 0 68 2 case5Block132CoordinatesPrefix68 case5Block132CoordChunk17

theorem case5Block132CacheLength :
    (case5LookupBlock case5BlockCache 132).length = 70 := by decide

theorem case5BlockChunk132 : case5RangeCheck case5BlockOk 132 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 132 case5Block132CacheLength case5Block132Coordinates)

private theorem case5Block133FastCheck : case5BlockOk 133 = true :=
  case5FastBlock_sound 133 (by decide +kernel)

theorem case5Block133CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 4 = true :=
  case5Coordinates_of_block 133 0 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 133) 4 4 = true :=
  case5Coordinates_of_block 133 4 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 133) 8 4 = true :=
  case5Coordinates_of_block 133 8 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 133) 12 4 = true :=
  case5Coordinates_of_block 133 12 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 133) 16 4 = true :=
  case5Coordinates_of_block 133 16 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 133) 20 4 = true :=
  case5Coordinates_of_block 133 20 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 133) 24 4 = true :=
  case5Coordinates_of_block 133 24 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 133) 28 4 = true :=
  case5Coordinates_of_block 133 28 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 133) 32 4 = true :=
  case5Coordinates_of_block 133 32 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 133) 36 4 = true :=
  case5Coordinates_of_block 133 36 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 133) 40 4 = true :=
  case5Coordinates_of_block 133 40 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 133) 44 4 = true :=
  case5Coordinates_of_block 133 44 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 133) 48 4 = true :=
  case5Coordinates_of_block 133 48 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 133) 52 4 = true :=
  case5Coordinates_of_block 133 52 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 133) 56 4 = true :=
  case5Coordinates_of_block 133 56 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 133) 60 4 = true :=
  case5Coordinates_of_block 133 60 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 133) 64 4 = true :=
  case5Coordinates_of_block 133 64 4 case5Block133FastCheck (by decide)

theorem case5Block133CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 133) 68 2 = true :=
  case5Coordinates_of_block 133 68 2 case5Block133FastCheck (by decide)

theorem case5Block133CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 4 4 case5Block133CoordChunk0 case5Block133CoordChunk1

theorem case5Block133CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 8 4 case5Block133CoordinatesPrefix8 case5Block133CoordChunk2

theorem case5Block133CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 12 4 case5Block133CoordinatesPrefix12 case5Block133CoordChunk3

theorem case5Block133CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 16 4 case5Block133CoordinatesPrefix16 case5Block133CoordChunk4

theorem case5Block133CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 20 4 case5Block133CoordinatesPrefix20 case5Block133CoordChunk5

theorem case5Block133CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 24 4 case5Block133CoordinatesPrefix24 case5Block133CoordChunk6

theorem case5Block133CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 28 4 case5Block133CoordinatesPrefix28 case5Block133CoordChunk7

theorem case5Block133CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 32 4 case5Block133CoordinatesPrefix32 case5Block133CoordChunk8

theorem case5Block133CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 36 4 case5Block133CoordinatesPrefix36 case5Block133CoordChunk9

theorem case5Block133CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 40 4 case5Block133CoordinatesPrefix40 case5Block133CoordChunk10

theorem case5Block133CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 44 4 case5Block133CoordinatesPrefix44 case5Block133CoordChunk11

theorem case5Block133CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 48 4 case5Block133CoordinatesPrefix48 case5Block133CoordChunk12

theorem case5Block133CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 52 4 case5Block133CoordinatesPrefix52 case5Block133CoordChunk13

theorem case5Block133CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 56 4 case5Block133CoordinatesPrefix56 case5Block133CoordChunk14

theorem case5Block133CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 60 4 case5Block133CoordinatesPrefix60 case5Block133CoordChunk15

theorem case5Block133CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 64 4 case5Block133CoordinatesPrefix64 case5Block133CoordChunk16

theorem case5Block133Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 133) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 133) 0 68 2 case5Block133CoordinatesPrefix68 case5Block133CoordChunk17

theorem case5Block133CacheLength :
    (case5LookupBlock case5BlockCache 133).length = 70 := by decide

theorem case5BlockChunk133 : case5RangeCheck case5BlockOk 133 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 133 case5Block133CacheLength case5Block133Coordinates)

private theorem case5Block134FastCheck : case5BlockOk 134 = true :=
  case5FastBlock_sound 134 (by decide +kernel)

theorem case5Block134CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 4 = true :=
  case5Coordinates_of_block 134 0 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 134) 4 4 = true :=
  case5Coordinates_of_block 134 4 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 134) 8 4 = true :=
  case5Coordinates_of_block 134 8 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 134) 12 4 = true :=
  case5Coordinates_of_block 134 12 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 134) 16 4 = true :=
  case5Coordinates_of_block 134 16 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 134) 20 4 = true :=
  case5Coordinates_of_block 134 20 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 134) 24 4 = true :=
  case5Coordinates_of_block 134 24 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 134) 28 4 = true :=
  case5Coordinates_of_block 134 28 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 134) 32 4 = true :=
  case5Coordinates_of_block 134 32 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 134) 36 4 = true :=
  case5Coordinates_of_block 134 36 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 134) 40 4 = true :=
  case5Coordinates_of_block 134 40 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 134) 44 4 = true :=
  case5Coordinates_of_block 134 44 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 134) 48 4 = true :=
  case5Coordinates_of_block 134 48 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 134) 52 4 = true :=
  case5Coordinates_of_block 134 52 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 134) 56 4 = true :=
  case5Coordinates_of_block 134 56 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 134) 60 4 = true :=
  case5Coordinates_of_block 134 60 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 134) 64 4 = true :=
  case5Coordinates_of_block 134 64 4 case5Block134FastCheck (by decide)

theorem case5Block134CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 134) 68 2 = true :=
  case5Coordinates_of_block 134 68 2 case5Block134FastCheck (by decide)

theorem case5Block134CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 4 4 case5Block134CoordChunk0 case5Block134CoordChunk1

theorem case5Block134CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 8 4 case5Block134CoordinatesPrefix8 case5Block134CoordChunk2

theorem case5Block134CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 12 4 case5Block134CoordinatesPrefix12 case5Block134CoordChunk3

theorem case5Block134CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 16 4 case5Block134CoordinatesPrefix16 case5Block134CoordChunk4

theorem case5Block134CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 20 4 case5Block134CoordinatesPrefix20 case5Block134CoordChunk5

theorem case5Block134CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 24 4 case5Block134CoordinatesPrefix24 case5Block134CoordChunk6

theorem case5Block134CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 28 4 case5Block134CoordinatesPrefix28 case5Block134CoordChunk7

theorem case5Block134CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 32 4 case5Block134CoordinatesPrefix32 case5Block134CoordChunk8

theorem case5Block134CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 36 4 case5Block134CoordinatesPrefix36 case5Block134CoordChunk9

theorem case5Block134CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 40 4 case5Block134CoordinatesPrefix40 case5Block134CoordChunk10

theorem case5Block134CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 44 4 case5Block134CoordinatesPrefix44 case5Block134CoordChunk11

theorem case5Block134CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 48 4 case5Block134CoordinatesPrefix48 case5Block134CoordChunk12

theorem case5Block134CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 52 4 case5Block134CoordinatesPrefix52 case5Block134CoordChunk13

theorem case5Block134CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 56 4 case5Block134CoordinatesPrefix56 case5Block134CoordChunk14

theorem case5Block134CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 60 4 case5Block134CoordinatesPrefix60 case5Block134CoordChunk15

theorem case5Block134CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 64 4 case5Block134CoordinatesPrefix64 case5Block134CoordChunk16

theorem case5Block134Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 134) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 134) 0 68 2 case5Block134CoordinatesPrefix68 case5Block134CoordChunk17

theorem case5Block134CacheLength :
    (case5LookupBlock case5BlockCache 134).length = 70 := by decide

theorem case5BlockChunk134 : case5RangeCheck case5BlockOk 134 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 134 case5Block134CacheLength case5Block134Coordinates)

private theorem case5Block135FastCheck : case5BlockOk 135 = true :=
  case5FastBlock_sound 135 (by decide +kernel)

theorem case5Block135CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 4 = true :=
  case5Coordinates_of_block 135 0 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 135) 4 4 = true :=
  case5Coordinates_of_block 135 4 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 135) 8 4 = true :=
  case5Coordinates_of_block 135 8 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 135) 12 4 = true :=
  case5Coordinates_of_block 135 12 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 135) 16 4 = true :=
  case5Coordinates_of_block 135 16 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 135) 20 4 = true :=
  case5Coordinates_of_block 135 20 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 135) 24 4 = true :=
  case5Coordinates_of_block 135 24 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 135) 28 4 = true :=
  case5Coordinates_of_block 135 28 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 135) 32 4 = true :=
  case5Coordinates_of_block 135 32 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 135) 36 4 = true :=
  case5Coordinates_of_block 135 36 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 135) 40 4 = true :=
  case5Coordinates_of_block 135 40 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 135) 44 4 = true :=
  case5Coordinates_of_block 135 44 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 135) 48 4 = true :=
  case5Coordinates_of_block 135 48 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 135) 52 4 = true :=
  case5Coordinates_of_block 135 52 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 135) 56 4 = true :=
  case5Coordinates_of_block 135 56 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 135) 60 4 = true :=
  case5Coordinates_of_block 135 60 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 135) 64 4 = true :=
  case5Coordinates_of_block 135 64 4 case5Block135FastCheck (by decide)

theorem case5Block135CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 135) 68 2 = true :=
  case5Coordinates_of_block 135 68 2 case5Block135FastCheck (by decide)

theorem case5Block135CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 4 4 case5Block135CoordChunk0 case5Block135CoordChunk1

theorem case5Block135CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 8 4 case5Block135CoordinatesPrefix8 case5Block135CoordChunk2

theorem case5Block135CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 12 4 case5Block135CoordinatesPrefix12 case5Block135CoordChunk3

theorem case5Block135CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 16 4 case5Block135CoordinatesPrefix16 case5Block135CoordChunk4

theorem case5Block135CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 20 4 case5Block135CoordinatesPrefix20 case5Block135CoordChunk5

theorem case5Block135CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 24 4 case5Block135CoordinatesPrefix24 case5Block135CoordChunk6

theorem case5Block135CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 28 4 case5Block135CoordinatesPrefix28 case5Block135CoordChunk7

theorem case5Block135CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 32 4 case5Block135CoordinatesPrefix32 case5Block135CoordChunk8

theorem case5Block135CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 36 4 case5Block135CoordinatesPrefix36 case5Block135CoordChunk9

theorem case5Block135CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 40 4 case5Block135CoordinatesPrefix40 case5Block135CoordChunk10

theorem case5Block135CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 44 4 case5Block135CoordinatesPrefix44 case5Block135CoordChunk11

theorem case5Block135CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 48 4 case5Block135CoordinatesPrefix48 case5Block135CoordChunk12

theorem case5Block135CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 52 4 case5Block135CoordinatesPrefix52 case5Block135CoordChunk13

theorem case5Block135CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 56 4 case5Block135CoordinatesPrefix56 case5Block135CoordChunk14

theorem case5Block135CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 60 4 case5Block135CoordinatesPrefix60 case5Block135CoordChunk15

theorem case5Block135CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 64 4 case5Block135CoordinatesPrefix64 case5Block135CoordChunk16

theorem case5Block135Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 135) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 135) 0 68 2 case5Block135CoordinatesPrefix68 case5Block135CoordChunk17

theorem case5Block135CacheLength :
    (case5LookupBlock case5BlockCache 135).length = 70 := by decide

theorem case5BlockChunk135 : case5RangeCheck case5BlockOk 135 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 135 case5Block135CacheLength case5Block135Coordinates)

private theorem case5Block136FastCheck : case5BlockOk 136 = true :=
  case5FastBlock_sound 136 (by decide +kernel)

theorem case5Block136CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 4 = true :=
  case5Coordinates_of_block 136 0 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 136) 4 4 = true :=
  case5Coordinates_of_block 136 4 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 136) 8 4 = true :=
  case5Coordinates_of_block 136 8 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 136) 12 4 = true :=
  case5Coordinates_of_block 136 12 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 136) 16 4 = true :=
  case5Coordinates_of_block 136 16 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 136) 20 4 = true :=
  case5Coordinates_of_block 136 20 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 136) 24 4 = true :=
  case5Coordinates_of_block 136 24 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 136) 28 4 = true :=
  case5Coordinates_of_block 136 28 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 136) 32 4 = true :=
  case5Coordinates_of_block 136 32 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 136) 36 4 = true :=
  case5Coordinates_of_block 136 36 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 136) 40 4 = true :=
  case5Coordinates_of_block 136 40 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 136) 44 4 = true :=
  case5Coordinates_of_block 136 44 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 136) 48 4 = true :=
  case5Coordinates_of_block 136 48 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 136) 52 4 = true :=
  case5Coordinates_of_block 136 52 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 136) 56 4 = true :=
  case5Coordinates_of_block 136 56 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 136) 60 4 = true :=
  case5Coordinates_of_block 136 60 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 136) 64 4 = true :=
  case5Coordinates_of_block 136 64 4 case5Block136FastCheck (by decide)

theorem case5Block136CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 136) 68 2 = true :=
  case5Coordinates_of_block 136 68 2 case5Block136FastCheck (by decide)

theorem case5Block136CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 4 4 case5Block136CoordChunk0 case5Block136CoordChunk1

theorem case5Block136CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 8 4 case5Block136CoordinatesPrefix8 case5Block136CoordChunk2

theorem case5Block136CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 12 4 case5Block136CoordinatesPrefix12 case5Block136CoordChunk3

theorem case5Block136CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 16 4 case5Block136CoordinatesPrefix16 case5Block136CoordChunk4

theorem case5Block136CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 20 4 case5Block136CoordinatesPrefix20 case5Block136CoordChunk5

theorem case5Block136CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 24 4 case5Block136CoordinatesPrefix24 case5Block136CoordChunk6

theorem case5Block136CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 28 4 case5Block136CoordinatesPrefix28 case5Block136CoordChunk7

theorem case5Block136CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 32 4 case5Block136CoordinatesPrefix32 case5Block136CoordChunk8

theorem case5Block136CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 36 4 case5Block136CoordinatesPrefix36 case5Block136CoordChunk9

theorem case5Block136CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 40 4 case5Block136CoordinatesPrefix40 case5Block136CoordChunk10

theorem case5Block136CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 44 4 case5Block136CoordinatesPrefix44 case5Block136CoordChunk11

theorem case5Block136CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 48 4 case5Block136CoordinatesPrefix48 case5Block136CoordChunk12

theorem case5Block136CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 52 4 case5Block136CoordinatesPrefix52 case5Block136CoordChunk13

theorem case5Block136CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 56 4 case5Block136CoordinatesPrefix56 case5Block136CoordChunk14

theorem case5Block136CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 60 4 case5Block136CoordinatesPrefix60 case5Block136CoordChunk15

theorem case5Block136CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 64 4 case5Block136CoordinatesPrefix64 case5Block136CoordChunk16

theorem case5Block136Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 136) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 136) 0 68 2 case5Block136CoordinatesPrefix68 case5Block136CoordChunk17

theorem case5Block136CacheLength :
    (case5LookupBlock case5BlockCache 136).length = 70 := by decide

theorem case5BlockChunk136 : case5RangeCheck case5BlockOk 136 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 136 case5Block136CacheLength case5Block136Coordinates)

private theorem case5Block137FastCheck : case5BlockOk 137 = true :=
  case5FastBlock_sound 137 (by decide +kernel)

theorem case5Block137CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 4 = true :=
  case5Coordinates_of_block 137 0 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 137) 4 4 = true :=
  case5Coordinates_of_block 137 4 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 137) 8 4 = true :=
  case5Coordinates_of_block 137 8 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 137) 12 4 = true :=
  case5Coordinates_of_block 137 12 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 137) 16 4 = true :=
  case5Coordinates_of_block 137 16 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 137) 20 4 = true :=
  case5Coordinates_of_block 137 20 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 137) 24 4 = true :=
  case5Coordinates_of_block 137 24 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 137) 28 4 = true :=
  case5Coordinates_of_block 137 28 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 137) 32 4 = true :=
  case5Coordinates_of_block 137 32 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 137) 36 4 = true :=
  case5Coordinates_of_block 137 36 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 137) 40 4 = true :=
  case5Coordinates_of_block 137 40 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 137) 44 4 = true :=
  case5Coordinates_of_block 137 44 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 137) 48 4 = true :=
  case5Coordinates_of_block 137 48 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 137) 52 4 = true :=
  case5Coordinates_of_block 137 52 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 137) 56 4 = true :=
  case5Coordinates_of_block 137 56 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 137) 60 4 = true :=
  case5Coordinates_of_block 137 60 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 137) 64 4 = true :=
  case5Coordinates_of_block 137 64 4 case5Block137FastCheck (by decide)

theorem case5Block137CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 137) 68 2 = true :=
  case5Coordinates_of_block 137 68 2 case5Block137FastCheck (by decide)

theorem case5Block137CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 4 4 case5Block137CoordChunk0 case5Block137CoordChunk1

theorem case5Block137CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 8 4 case5Block137CoordinatesPrefix8 case5Block137CoordChunk2

theorem case5Block137CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 12 4 case5Block137CoordinatesPrefix12 case5Block137CoordChunk3

theorem case5Block137CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 16 4 case5Block137CoordinatesPrefix16 case5Block137CoordChunk4

theorem case5Block137CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 20 4 case5Block137CoordinatesPrefix20 case5Block137CoordChunk5

theorem case5Block137CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 24 4 case5Block137CoordinatesPrefix24 case5Block137CoordChunk6

theorem case5Block137CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 28 4 case5Block137CoordinatesPrefix28 case5Block137CoordChunk7

theorem case5Block137CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 32 4 case5Block137CoordinatesPrefix32 case5Block137CoordChunk8

theorem case5Block137CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 36 4 case5Block137CoordinatesPrefix36 case5Block137CoordChunk9

theorem case5Block137CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 40 4 case5Block137CoordinatesPrefix40 case5Block137CoordChunk10

theorem case5Block137CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 44 4 case5Block137CoordinatesPrefix44 case5Block137CoordChunk11

theorem case5Block137CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 48 4 case5Block137CoordinatesPrefix48 case5Block137CoordChunk12

theorem case5Block137CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 52 4 case5Block137CoordinatesPrefix52 case5Block137CoordChunk13

theorem case5Block137CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 56 4 case5Block137CoordinatesPrefix56 case5Block137CoordChunk14

theorem case5Block137CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 60 4 case5Block137CoordinatesPrefix60 case5Block137CoordChunk15

theorem case5Block137CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 64 4 case5Block137CoordinatesPrefix64 case5Block137CoordChunk16

theorem case5Block137Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 137) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 137) 0 68 2 case5Block137CoordinatesPrefix68 case5Block137CoordChunk17

theorem case5Block137CacheLength :
    (case5LookupBlock case5BlockCache 137).length = 70 := by decide

theorem case5BlockChunk137 : case5RangeCheck case5BlockOk 137 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 137 case5Block137CacheLength case5Block137Coordinates)

private theorem case5Block138FastCheck : case5BlockOk 138 = true :=
  case5FastBlock_sound 138 (by decide +kernel)

theorem case5Block138CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 4 = true :=
  case5Coordinates_of_block 138 0 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 138) 4 4 = true :=
  case5Coordinates_of_block 138 4 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 138) 8 4 = true :=
  case5Coordinates_of_block 138 8 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 138) 12 4 = true :=
  case5Coordinates_of_block 138 12 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 138) 16 4 = true :=
  case5Coordinates_of_block 138 16 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 138) 20 4 = true :=
  case5Coordinates_of_block 138 20 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 138) 24 4 = true :=
  case5Coordinates_of_block 138 24 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 138) 28 4 = true :=
  case5Coordinates_of_block 138 28 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 138) 32 4 = true :=
  case5Coordinates_of_block 138 32 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 138) 36 4 = true :=
  case5Coordinates_of_block 138 36 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 138) 40 4 = true :=
  case5Coordinates_of_block 138 40 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 138) 44 4 = true :=
  case5Coordinates_of_block 138 44 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 138) 48 4 = true :=
  case5Coordinates_of_block 138 48 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 138) 52 4 = true :=
  case5Coordinates_of_block 138 52 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 138) 56 4 = true :=
  case5Coordinates_of_block 138 56 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 138) 60 4 = true :=
  case5Coordinates_of_block 138 60 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 138) 64 4 = true :=
  case5Coordinates_of_block 138 64 4 case5Block138FastCheck (by decide)

theorem case5Block138CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 138) 68 2 = true :=
  case5Coordinates_of_block 138 68 2 case5Block138FastCheck (by decide)

theorem case5Block138CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 4 4 case5Block138CoordChunk0 case5Block138CoordChunk1

theorem case5Block138CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 8 4 case5Block138CoordinatesPrefix8 case5Block138CoordChunk2

theorem case5Block138CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 12 4 case5Block138CoordinatesPrefix12 case5Block138CoordChunk3

theorem case5Block138CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 16 4 case5Block138CoordinatesPrefix16 case5Block138CoordChunk4

theorem case5Block138CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 20 4 case5Block138CoordinatesPrefix20 case5Block138CoordChunk5

theorem case5Block138CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 24 4 case5Block138CoordinatesPrefix24 case5Block138CoordChunk6

theorem case5Block138CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 28 4 case5Block138CoordinatesPrefix28 case5Block138CoordChunk7

theorem case5Block138CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 32 4 case5Block138CoordinatesPrefix32 case5Block138CoordChunk8

theorem case5Block138CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 36 4 case5Block138CoordinatesPrefix36 case5Block138CoordChunk9

theorem case5Block138CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 40 4 case5Block138CoordinatesPrefix40 case5Block138CoordChunk10

theorem case5Block138CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 44 4 case5Block138CoordinatesPrefix44 case5Block138CoordChunk11

theorem case5Block138CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 48 4 case5Block138CoordinatesPrefix48 case5Block138CoordChunk12

theorem case5Block138CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 52 4 case5Block138CoordinatesPrefix52 case5Block138CoordChunk13

theorem case5Block138CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 56 4 case5Block138CoordinatesPrefix56 case5Block138CoordChunk14

theorem case5Block138CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 60 4 case5Block138CoordinatesPrefix60 case5Block138CoordChunk15

theorem case5Block138CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 64 4 case5Block138CoordinatesPrefix64 case5Block138CoordChunk16

theorem case5Block138Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 138) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 138) 0 68 2 case5Block138CoordinatesPrefix68 case5Block138CoordChunk17

theorem case5Block138CacheLength :
    (case5LookupBlock case5BlockCache 138).length = 70 := by decide

theorem case5BlockChunk138 : case5RangeCheck case5BlockOk 138 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 138 case5Block138CacheLength case5Block138Coordinates)

private theorem case5Block139FastCheck : case5BlockOk 139 = true :=
  case5FastBlock_sound 139 (by decide +kernel)

theorem case5Block139CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 4 = true :=
  case5Coordinates_of_block 139 0 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 139) 4 4 = true :=
  case5Coordinates_of_block 139 4 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 139) 8 4 = true :=
  case5Coordinates_of_block 139 8 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 139) 12 4 = true :=
  case5Coordinates_of_block 139 12 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 139) 16 4 = true :=
  case5Coordinates_of_block 139 16 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 139) 20 4 = true :=
  case5Coordinates_of_block 139 20 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 139) 24 4 = true :=
  case5Coordinates_of_block 139 24 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 139) 28 4 = true :=
  case5Coordinates_of_block 139 28 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 139) 32 4 = true :=
  case5Coordinates_of_block 139 32 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 139) 36 4 = true :=
  case5Coordinates_of_block 139 36 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 139) 40 4 = true :=
  case5Coordinates_of_block 139 40 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 139) 44 4 = true :=
  case5Coordinates_of_block 139 44 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 139) 48 4 = true :=
  case5Coordinates_of_block 139 48 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 139) 52 4 = true :=
  case5Coordinates_of_block 139 52 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 139) 56 4 = true :=
  case5Coordinates_of_block 139 56 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 139) 60 4 = true :=
  case5Coordinates_of_block 139 60 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 139) 64 4 = true :=
  case5Coordinates_of_block 139 64 4 case5Block139FastCheck (by decide)

theorem case5Block139CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 139) 68 2 = true :=
  case5Coordinates_of_block 139 68 2 case5Block139FastCheck (by decide)

theorem case5Block139CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 4 4 case5Block139CoordChunk0 case5Block139CoordChunk1

theorem case5Block139CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 8 4 case5Block139CoordinatesPrefix8 case5Block139CoordChunk2

theorem case5Block139CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 12 4 case5Block139CoordinatesPrefix12 case5Block139CoordChunk3

theorem case5Block139CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 16 4 case5Block139CoordinatesPrefix16 case5Block139CoordChunk4

theorem case5Block139CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 20 4 case5Block139CoordinatesPrefix20 case5Block139CoordChunk5

theorem case5Block139CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 24 4 case5Block139CoordinatesPrefix24 case5Block139CoordChunk6

theorem case5Block139CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 28 4 case5Block139CoordinatesPrefix28 case5Block139CoordChunk7

theorem case5Block139CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 32 4 case5Block139CoordinatesPrefix32 case5Block139CoordChunk8

theorem case5Block139CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 36 4 case5Block139CoordinatesPrefix36 case5Block139CoordChunk9

theorem case5Block139CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 40 4 case5Block139CoordinatesPrefix40 case5Block139CoordChunk10

theorem case5Block139CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 44 4 case5Block139CoordinatesPrefix44 case5Block139CoordChunk11

theorem case5Block139CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 48 4 case5Block139CoordinatesPrefix48 case5Block139CoordChunk12

theorem case5Block139CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 52 4 case5Block139CoordinatesPrefix52 case5Block139CoordChunk13

theorem case5Block139CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 56 4 case5Block139CoordinatesPrefix56 case5Block139CoordChunk14

theorem case5Block139CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 60 4 case5Block139CoordinatesPrefix60 case5Block139CoordChunk15

theorem case5Block139CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 64 4 case5Block139CoordinatesPrefix64 case5Block139CoordChunk16

theorem case5Block139Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 139) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 139) 0 68 2 case5Block139CoordinatesPrefix68 case5Block139CoordChunk17

theorem case5Block139CacheLength :
    (case5LookupBlock case5BlockCache 139).length = 70 := by decide

theorem case5BlockChunk139 : case5RangeCheck case5BlockOk 139 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 139 case5Block139CacheLength case5Block139Coordinates)

private theorem case5Block140FastCheck : case5BlockOk 140 = true :=
  case5FastBlock_sound 140 (by decide +kernel)

theorem case5Block140CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 4 = true :=
  case5Coordinates_of_block 140 0 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 140) 4 4 = true :=
  case5Coordinates_of_block 140 4 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 140) 8 4 = true :=
  case5Coordinates_of_block 140 8 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 140) 12 4 = true :=
  case5Coordinates_of_block 140 12 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 140) 16 4 = true :=
  case5Coordinates_of_block 140 16 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 140) 20 4 = true :=
  case5Coordinates_of_block 140 20 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 140) 24 4 = true :=
  case5Coordinates_of_block 140 24 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 140) 28 4 = true :=
  case5Coordinates_of_block 140 28 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 140) 32 4 = true :=
  case5Coordinates_of_block 140 32 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 140) 36 4 = true :=
  case5Coordinates_of_block 140 36 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 140) 40 4 = true :=
  case5Coordinates_of_block 140 40 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 140) 44 4 = true :=
  case5Coordinates_of_block 140 44 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 140) 48 4 = true :=
  case5Coordinates_of_block 140 48 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 140) 52 4 = true :=
  case5Coordinates_of_block 140 52 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 140) 56 4 = true :=
  case5Coordinates_of_block 140 56 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 140) 60 4 = true :=
  case5Coordinates_of_block 140 60 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 140) 64 4 = true :=
  case5Coordinates_of_block 140 64 4 case5Block140FastCheck (by decide)

theorem case5Block140CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 140) 68 2 = true :=
  case5Coordinates_of_block 140 68 2 case5Block140FastCheck (by decide)

theorem case5Block140CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 4 4 case5Block140CoordChunk0 case5Block140CoordChunk1

theorem case5Block140CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 8 4 case5Block140CoordinatesPrefix8 case5Block140CoordChunk2

theorem case5Block140CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 12 4 case5Block140CoordinatesPrefix12 case5Block140CoordChunk3

theorem case5Block140CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 16 4 case5Block140CoordinatesPrefix16 case5Block140CoordChunk4

theorem case5Block140CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 20 4 case5Block140CoordinatesPrefix20 case5Block140CoordChunk5

theorem case5Block140CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 24 4 case5Block140CoordinatesPrefix24 case5Block140CoordChunk6

theorem case5Block140CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 28 4 case5Block140CoordinatesPrefix28 case5Block140CoordChunk7

theorem case5Block140CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 32 4 case5Block140CoordinatesPrefix32 case5Block140CoordChunk8

theorem case5Block140CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 36 4 case5Block140CoordinatesPrefix36 case5Block140CoordChunk9

theorem case5Block140CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 40 4 case5Block140CoordinatesPrefix40 case5Block140CoordChunk10

theorem case5Block140CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 44 4 case5Block140CoordinatesPrefix44 case5Block140CoordChunk11

theorem case5Block140CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 48 4 case5Block140CoordinatesPrefix48 case5Block140CoordChunk12

theorem case5Block140CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 52 4 case5Block140CoordinatesPrefix52 case5Block140CoordChunk13

theorem case5Block140CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 56 4 case5Block140CoordinatesPrefix56 case5Block140CoordChunk14

theorem case5Block140CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 60 4 case5Block140CoordinatesPrefix60 case5Block140CoordChunk15

theorem case5Block140CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 64 4 case5Block140CoordinatesPrefix64 case5Block140CoordChunk16

theorem case5Block140Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 140) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 140) 0 68 2 case5Block140CoordinatesPrefix68 case5Block140CoordChunk17

theorem case5Block140CacheLength :
    (case5LookupBlock case5BlockCache 140).length = 70 := by decide

theorem case5BlockChunk140 : case5RangeCheck case5BlockOk 140 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 140 case5Block140CacheLength case5Block140Coordinates)

private theorem case5Block141FastCheck : case5BlockOk 141 = true :=
  case5FastBlock_sound 141 (by decide +kernel)

theorem case5Block141CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 4 = true :=
  case5Coordinates_of_block 141 0 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 141) 4 4 = true :=
  case5Coordinates_of_block 141 4 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 141) 8 4 = true :=
  case5Coordinates_of_block 141 8 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 141) 12 4 = true :=
  case5Coordinates_of_block 141 12 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 141) 16 4 = true :=
  case5Coordinates_of_block 141 16 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 141) 20 4 = true :=
  case5Coordinates_of_block 141 20 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 141) 24 4 = true :=
  case5Coordinates_of_block 141 24 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 141) 28 4 = true :=
  case5Coordinates_of_block 141 28 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 141) 32 4 = true :=
  case5Coordinates_of_block 141 32 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 141) 36 4 = true :=
  case5Coordinates_of_block 141 36 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 141) 40 4 = true :=
  case5Coordinates_of_block 141 40 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 141) 44 4 = true :=
  case5Coordinates_of_block 141 44 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 141) 48 4 = true :=
  case5Coordinates_of_block 141 48 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 141) 52 4 = true :=
  case5Coordinates_of_block 141 52 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 141) 56 4 = true :=
  case5Coordinates_of_block 141 56 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 141) 60 4 = true :=
  case5Coordinates_of_block 141 60 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 141) 64 4 = true :=
  case5Coordinates_of_block 141 64 4 case5Block141FastCheck (by decide)

theorem case5Block141CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 141) 68 2 = true :=
  case5Coordinates_of_block 141 68 2 case5Block141FastCheck (by decide)

theorem case5Block141CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 4 4 case5Block141CoordChunk0 case5Block141CoordChunk1

theorem case5Block141CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 8 4 case5Block141CoordinatesPrefix8 case5Block141CoordChunk2

theorem case5Block141CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 12 4 case5Block141CoordinatesPrefix12 case5Block141CoordChunk3

theorem case5Block141CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 16 4 case5Block141CoordinatesPrefix16 case5Block141CoordChunk4

theorem case5Block141CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 20 4 case5Block141CoordinatesPrefix20 case5Block141CoordChunk5

theorem case5Block141CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 24 4 case5Block141CoordinatesPrefix24 case5Block141CoordChunk6

theorem case5Block141CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 28 4 case5Block141CoordinatesPrefix28 case5Block141CoordChunk7

theorem case5Block141CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 32 4 case5Block141CoordinatesPrefix32 case5Block141CoordChunk8

theorem case5Block141CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 36 4 case5Block141CoordinatesPrefix36 case5Block141CoordChunk9

theorem case5Block141CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 40 4 case5Block141CoordinatesPrefix40 case5Block141CoordChunk10

theorem case5Block141CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 44 4 case5Block141CoordinatesPrefix44 case5Block141CoordChunk11

theorem case5Block141CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 48 4 case5Block141CoordinatesPrefix48 case5Block141CoordChunk12

theorem case5Block141CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 52 4 case5Block141CoordinatesPrefix52 case5Block141CoordChunk13

theorem case5Block141CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 56 4 case5Block141CoordinatesPrefix56 case5Block141CoordChunk14

theorem case5Block141CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 60 4 case5Block141CoordinatesPrefix60 case5Block141CoordChunk15

theorem case5Block141CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 64 4 case5Block141CoordinatesPrefix64 case5Block141CoordChunk16

theorem case5Block141Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 141) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 141) 0 68 2 case5Block141CoordinatesPrefix68 case5Block141CoordChunk17

theorem case5Block141CacheLength :
    (case5LookupBlock case5BlockCache 141).length = 70 := by decide

theorem case5BlockChunk141 : case5RangeCheck case5BlockOk 141 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 141 case5Block141CacheLength case5Block141Coordinates)

private theorem case5Block142FastCheck : case5BlockOk 142 = true :=
  case5FastBlock_sound 142 (by decide +kernel)

theorem case5Block142CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 4 = true :=
  case5Coordinates_of_block 142 0 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 142) 4 4 = true :=
  case5Coordinates_of_block 142 4 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 142) 8 4 = true :=
  case5Coordinates_of_block 142 8 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 142) 12 4 = true :=
  case5Coordinates_of_block 142 12 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 142) 16 4 = true :=
  case5Coordinates_of_block 142 16 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 142) 20 4 = true :=
  case5Coordinates_of_block 142 20 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 142) 24 4 = true :=
  case5Coordinates_of_block 142 24 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 142) 28 4 = true :=
  case5Coordinates_of_block 142 28 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 142) 32 4 = true :=
  case5Coordinates_of_block 142 32 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 142) 36 4 = true :=
  case5Coordinates_of_block 142 36 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 142) 40 4 = true :=
  case5Coordinates_of_block 142 40 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 142) 44 4 = true :=
  case5Coordinates_of_block 142 44 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 142) 48 4 = true :=
  case5Coordinates_of_block 142 48 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 142) 52 4 = true :=
  case5Coordinates_of_block 142 52 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 142) 56 4 = true :=
  case5Coordinates_of_block 142 56 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 142) 60 4 = true :=
  case5Coordinates_of_block 142 60 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 142) 64 4 = true :=
  case5Coordinates_of_block 142 64 4 case5Block142FastCheck (by decide)

theorem case5Block142CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 142) 68 2 = true :=
  case5Coordinates_of_block 142 68 2 case5Block142FastCheck (by decide)

theorem case5Block142CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 4 4 case5Block142CoordChunk0 case5Block142CoordChunk1

theorem case5Block142CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 8 4 case5Block142CoordinatesPrefix8 case5Block142CoordChunk2

theorem case5Block142CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 12 4 case5Block142CoordinatesPrefix12 case5Block142CoordChunk3

theorem case5Block142CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 16 4 case5Block142CoordinatesPrefix16 case5Block142CoordChunk4

theorem case5Block142CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 20 4 case5Block142CoordinatesPrefix20 case5Block142CoordChunk5

theorem case5Block142CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 24 4 case5Block142CoordinatesPrefix24 case5Block142CoordChunk6

theorem case5Block142CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 28 4 case5Block142CoordinatesPrefix28 case5Block142CoordChunk7

theorem case5Block142CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 32 4 case5Block142CoordinatesPrefix32 case5Block142CoordChunk8

theorem case5Block142CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 36 4 case5Block142CoordinatesPrefix36 case5Block142CoordChunk9

theorem case5Block142CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 40 4 case5Block142CoordinatesPrefix40 case5Block142CoordChunk10

theorem case5Block142CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 44 4 case5Block142CoordinatesPrefix44 case5Block142CoordChunk11

theorem case5Block142CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 48 4 case5Block142CoordinatesPrefix48 case5Block142CoordChunk12

theorem case5Block142CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 52 4 case5Block142CoordinatesPrefix52 case5Block142CoordChunk13

theorem case5Block142CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 56 4 case5Block142CoordinatesPrefix56 case5Block142CoordChunk14

theorem case5Block142CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 60 4 case5Block142CoordinatesPrefix60 case5Block142CoordChunk15

theorem case5Block142CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 64 4 case5Block142CoordinatesPrefix64 case5Block142CoordChunk16

theorem case5Block142Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 142) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 142) 0 68 2 case5Block142CoordinatesPrefix68 case5Block142CoordChunk17

theorem case5Block142CacheLength :
    (case5LookupBlock case5BlockCache 142).length = 70 := by decide

theorem case5BlockChunk142 : case5RangeCheck case5BlockOk 142 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 142 case5Block142CacheLength case5Block142Coordinates)

private theorem case5Block143FastCheck : case5BlockOk 143 = true :=
  case5FastBlock_sound 143 (by decide +kernel)

theorem case5Block143CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 4 = true :=
  case5Coordinates_of_block 143 0 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 143) 4 4 = true :=
  case5Coordinates_of_block 143 4 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 143) 8 4 = true :=
  case5Coordinates_of_block 143 8 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 143) 12 4 = true :=
  case5Coordinates_of_block 143 12 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 143) 16 4 = true :=
  case5Coordinates_of_block 143 16 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 143) 20 4 = true :=
  case5Coordinates_of_block 143 20 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 143) 24 4 = true :=
  case5Coordinates_of_block 143 24 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 143) 28 4 = true :=
  case5Coordinates_of_block 143 28 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 143) 32 4 = true :=
  case5Coordinates_of_block 143 32 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 143) 36 4 = true :=
  case5Coordinates_of_block 143 36 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 143) 40 4 = true :=
  case5Coordinates_of_block 143 40 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 143) 44 4 = true :=
  case5Coordinates_of_block 143 44 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 143) 48 4 = true :=
  case5Coordinates_of_block 143 48 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 143) 52 4 = true :=
  case5Coordinates_of_block 143 52 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 143) 56 4 = true :=
  case5Coordinates_of_block 143 56 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 143) 60 4 = true :=
  case5Coordinates_of_block 143 60 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 143) 64 4 = true :=
  case5Coordinates_of_block 143 64 4 case5Block143FastCheck (by decide)

theorem case5Block143CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 143) 68 2 = true :=
  case5Coordinates_of_block 143 68 2 case5Block143FastCheck (by decide)

theorem case5Block143CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 4 4 case5Block143CoordChunk0 case5Block143CoordChunk1

theorem case5Block143CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 8 4 case5Block143CoordinatesPrefix8 case5Block143CoordChunk2

theorem case5Block143CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 12 4 case5Block143CoordinatesPrefix12 case5Block143CoordChunk3

theorem case5Block143CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 16 4 case5Block143CoordinatesPrefix16 case5Block143CoordChunk4

theorem case5Block143CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 20 4 case5Block143CoordinatesPrefix20 case5Block143CoordChunk5

theorem case5Block143CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 24 4 case5Block143CoordinatesPrefix24 case5Block143CoordChunk6

theorem case5Block143CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 28 4 case5Block143CoordinatesPrefix28 case5Block143CoordChunk7

theorem case5Block143CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 32 4 case5Block143CoordinatesPrefix32 case5Block143CoordChunk8

theorem case5Block143CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 36 4 case5Block143CoordinatesPrefix36 case5Block143CoordChunk9

theorem case5Block143CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 40 4 case5Block143CoordinatesPrefix40 case5Block143CoordChunk10

theorem case5Block143CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 44 4 case5Block143CoordinatesPrefix44 case5Block143CoordChunk11

theorem case5Block143CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 48 4 case5Block143CoordinatesPrefix48 case5Block143CoordChunk12

theorem case5Block143CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 52 4 case5Block143CoordinatesPrefix52 case5Block143CoordChunk13

theorem case5Block143CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 56 4 case5Block143CoordinatesPrefix56 case5Block143CoordChunk14

theorem case5Block143CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 60 4 case5Block143CoordinatesPrefix60 case5Block143CoordChunk15

theorem case5Block143CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 64 4 case5Block143CoordinatesPrefix64 case5Block143CoordChunk16

theorem case5Block143Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 143) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 143) 0 68 2 case5Block143CoordinatesPrefix68 case5Block143CoordChunk17

theorem case5Block143CacheLength :
    (case5LookupBlock case5BlockCache 143).length = 70 := by decide

theorem case5BlockChunk143 : case5RangeCheck case5BlockOk 143 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 143 case5Block143CacheLength case5Block143Coordinates)

end Conjectures.Erdos.P931.FourThree
