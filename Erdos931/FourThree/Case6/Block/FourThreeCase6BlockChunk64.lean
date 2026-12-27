module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block64FastCheck : case6BlockOk 64 = true :=
  case6FastBlock_sound 64 (by decide +kernel)

theorem case6Block64CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 4 = true :=
  case6Coordinates_of_block 64 0 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 64) 4 4 = true :=
  case6Coordinates_of_block 64 4 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 64) 8 4 = true :=
  case6Coordinates_of_block 64 8 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 64) 12 4 = true :=
  case6Coordinates_of_block 64 12 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 64) 16 4 = true :=
  case6Coordinates_of_block 64 16 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 64) 20 4 = true :=
  case6Coordinates_of_block 64 20 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 64) 24 4 = true :=
  case6Coordinates_of_block 64 24 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 64) 28 4 = true :=
  case6Coordinates_of_block 64 28 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 64) 32 4 = true :=
  case6Coordinates_of_block 64 32 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 64) 36 4 = true :=
  case6Coordinates_of_block 64 36 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 64) 40 4 = true :=
  case6Coordinates_of_block 64 40 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 64) 44 4 = true :=
  case6Coordinates_of_block 64 44 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 64) 48 4 = true :=
  case6Coordinates_of_block 64 48 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 64) 52 4 = true :=
  case6Coordinates_of_block 64 52 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 64) 56 4 = true :=
  case6Coordinates_of_block 64 56 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 64) 60 4 = true :=
  case6Coordinates_of_block 64 60 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 64) 64 4 = true :=
  case6Coordinates_of_block 64 64 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 64) 68 4 = true :=
  case6Coordinates_of_block 64 68 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 64) 72 4 = true :=
  case6Coordinates_of_block 64 72 4 case6Block64FastCheck (by decide)

theorem case6Block64CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 64) 76 1 = true :=
  case6Coordinates_of_block 64 76 1 case6Block64FastCheck (by decide)

theorem case6Block64CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 4 4 case6Block64CoordChunk0 case6Block64CoordChunk1

theorem case6Block64CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 8 4 case6Block64CoordinatesPrefix8 case6Block64CoordChunk2

theorem case6Block64CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 12 4 case6Block64CoordinatesPrefix12 case6Block64CoordChunk3

theorem case6Block64CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 16 4 case6Block64CoordinatesPrefix16 case6Block64CoordChunk4

theorem case6Block64CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 20 4 case6Block64CoordinatesPrefix20 case6Block64CoordChunk5

theorem case6Block64CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 24 4 case6Block64CoordinatesPrefix24 case6Block64CoordChunk6

theorem case6Block64CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 28 4 case6Block64CoordinatesPrefix28 case6Block64CoordChunk7

theorem case6Block64CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 32 4 case6Block64CoordinatesPrefix32 case6Block64CoordChunk8

theorem case6Block64CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 36 4 case6Block64CoordinatesPrefix36 case6Block64CoordChunk9

theorem case6Block64CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 40 4 case6Block64CoordinatesPrefix40 case6Block64CoordChunk10

theorem case6Block64CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 44 4 case6Block64CoordinatesPrefix44 case6Block64CoordChunk11

theorem case6Block64CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 48 4 case6Block64CoordinatesPrefix48 case6Block64CoordChunk12

theorem case6Block64CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 52 4 case6Block64CoordinatesPrefix52 case6Block64CoordChunk13

theorem case6Block64CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 56 4 case6Block64CoordinatesPrefix56 case6Block64CoordChunk14

theorem case6Block64CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 60 4 case6Block64CoordinatesPrefix60 case6Block64CoordChunk15

theorem case6Block64CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 64 4 case6Block64CoordinatesPrefix64 case6Block64CoordChunk16

theorem case6Block64CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 68 4 case6Block64CoordinatesPrefix68 case6Block64CoordChunk17

theorem case6Block64CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 72 4 case6Block64CoordinatesPrefix72 case6Block64CoordChunk18

theorem case6Block64Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 64) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 64) 0 76 1 case6Block64CoordinatesPrefix76 case6Block64CoordChunk19

theorem case6Block64CacheLength :
    (case6LookupBlock case6BlockCache 64).length = 77 := by decide

theorem case6BlockChunk64 : case6RangeCheck case6BlockOk 64 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 64 case6Block64CacheLength case6Block64Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block65FastCheck : case6BlockOk 65 = true :=
  case6FastBlock_sound 65 (by decide +kernel)

theorem case6Block65CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 4 = true :=
  case6Coordinates_of_block 65 0 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 65) 4 4 = true :=
  case6Coordinates_of_block 65 4 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 65) 8 4 = true :=
  case6Coordinates_of_block 65 8 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 65) 12 4 = true :=
  case6Coordinates_of_block 65 12 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 65) 16 4 = true :=
  case6Coordinates_of_block 65 16 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 65) 20 4 = true :=
  case6Coordinates_of_block 65 20 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 65) 24 4 = true :=
  case6Coordinates_of_block 65 24 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 65) 28 4 = true :=
  case6Coordinates_of_block 65 28 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 65) 32 4 = true :=
  case6Coordinates_of_block 65 32 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 65) 36 4 = true :=
  case6Coordinates_of_block 65 36 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 65) 40 4 = true :=
  case6Coordinates_of_block 65 40 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 65) 44 4 = true :=
  case6Coordinates_of_block 65 44 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 65) 48 4 = true :=
  case6Coordinates_of_block 65 48 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 65) 52 4 = true :=
  case6Coordinates_of_block 65 52 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 65) 56 4 = true :=
  case6Coordinates_of_block 65 56 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 65) 60 4 = true :=
  case6Coordinates_of_block 65 60 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 65) 64 4 = true :=
  case6Coordinates_of_block 65 64 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 65) 68 4 = true :=
  case6Coordinates_of_block 65 68 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 65) 72 4 = true :=
  case6Coordinates_of_block 65 72 4 case6Block65FastCheck (by decide)

theorem case6Block65CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 65) 76 1 = true :=
  case6Coordinates_of_block 65 76 1 case6Block65FastCheck (by decide)

theorem case6Block65CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 4 4 case6Block65CoordChunk0 case6Block65CoordChunk1

theorem case6Block65CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 8 4 case6Block65CoordinatesPrefix8 case6Block65CoordChunk2

theorem case6Block65CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 12 4 case6Block65CoordinatesPrefix12 case6Block65CoordChunk3

theorem case6Block65CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 16 4 case6Block65CoordinatesPrefix16 case6Block65CoordChunk4

theorem case6Block65CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 20 4 case6Block65CoordinatesPrefix20 case6Block65CoordChunk5

theorem case6Block65CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 24 4 case6Block65CoordinatesPrefix24 case6Block65CoordChunk6

theorem case6Block65CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 28 4 case6Block65CoordinatesPrefix28 case6Block65CoordChunk7

theorem case6Block65CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 32 4 case6Block65CoordinatesPrefix32 case6Block65CoordChunk8

theorem case6Block65CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 36 4 case6Block65CoordinatesPrefix36 case6Block65CoordChunk9

theorem case6Block65CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 40 4 case6Block65CoordinatesPrefix40 case6Block65CoordChunk10

theorem case6Block65CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 44 4 case6Block65CoordinatesPrefix44 case6Block65CoordChunk11

theorem case6Block65CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 48 4 case6Block65CoordinatesPrefix48 case6Block65CoordChunk12

theorem case6Block65CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 52 4 case6Block65CoordinatesPrefix52 case6Block65CoordChunk13

theorem case6Block65CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 56 4 case6Block65CoordinatesPrefix56 case6Block65CoordChunk14

theorem case6Block65CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 60 4 case6Block65CoordinatesPrefix60 case6Block65CoordChunk15

theorem case6Block65CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 64 4 case6Block65CoordinatesPrefix64 case6Block65CoordChunk16

theorem case6Block65CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 68 4 case6Block65CoordinatesPrefix68 case6Block65CoordChunk17

theorem case6Block65CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 72 4 case6Block65CoordinatesPrefix72 case6Block65CoordChunk18

theorem case6Block65Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 65) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 65) 0 76 1 case6Block65CoordinatesPrefix76 case6Block65CoordChunk19

theorem case6Block65CacheLength :
    (case6LookupBlock case6BlockCache 65).length = 77 := by decide

theorem case6BlockChunk65 : case6RangeCheck case6BlockOk 65 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 65 case6Block65CacheLength case6Block65Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block66FastCheck : case6BlockOk 66 = true :=
  case6FastBlock_sound 66 (by decide +kernel)

theorem case6Block66CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 4 = true :=
  case6Coordinates_of_block 66 0 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 66) 4 4 = true :=
  case6Coordinates_of_block 66 4 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 66) 8 4 = true :=
  case6Coordinates_of_block 66 8 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 66) 12 4 = true :=
  case6Coordinates_of_block 66 12 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 66) 16 4 = true :=
  case6Coordinates_of_block 66 16 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 66) 20 4 = true :=
  case6Coordinates_of_block 66 20 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 66) 24 4 = true :=
  case6Coordinates_of_block 66 24 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 66) 28 4 = true :=
  case6Coordinates_of_block 66 28 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 66) 32 4 = true :=
  case6Coordinates_of_block 66 32 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 66) 36 4 = true :=
  case6Coordinates_of_block 66 36 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 66) 40 4 = true :=
  case6Coordinates_of_block 66 40 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 66) 44 4 = true :=
  case6Coordinates_of_block 66 44 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 66) 48 4 = true :=
  case6Coordinates_of_block 66 48 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 66) 52 4 = true :=
  case6Coordinates_of_block 66 52 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 66) 56 4 = true :=
  case6Coordinates_of_block 66 56 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 66) 60 4 = true :=
  case6Coordinates_of_block 66 60 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 66) 64 4 = true :=
  case6Coordinates_of_block 66 64 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 66) 68 4 = true :=
  case6Coordinates_of_block 66 68 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 66) 72 4 = true :=
  case6Coordinates_of_block 66 72 4 case6Block66FastCheck (by decide)

theorem case6Block66CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 66) 76 1 = true :=
  case6Coordinates_of_block 66 76 1 case6Block66FastCheck (by decide)

theorem case6Block66CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 4 4 case6Block66CoordChunk0 case6Block66CoordChunk1

theorem case6Block66CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 8 4 case6Block66CoordinatesPrefix8 case6Block66CoordChunk2

theorem case6Block66CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 12 4 case6Block66CoordinatesPrefix12 case6Block66CoordChunk3

theorem case6Block66CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 16 4 case6Block66CoordinatesPrefix16 case6Block66CoordChunk4

theorem case6Block66CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 20 4 case6Block66CoordinatesPrefix20 case6Block66CoordChunk5

theorem case6Block66CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 24 4 case6Block66CoordinatesPrefix24 case6Block66CoordChunk6

theorem case6Block66CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 28 4 case6Block66CoordinatesPrefix28 case6Block66CoordChunk7

theorem case6Block66CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 32 4 case6Block66CoordinatesPrefix32 case6Block66CoordChunk8

theorem case6Block66CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 36 4 case6Block66CoordinatesPrefix36 case6Block66CoordChunk9

theorem case6Block66CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 40 4 case6Block66CoordinatesPrefix40 case6Block66CoordChunk10

theorem case6Block66CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 44 4 case6Block66CoordinatesPrefix44 case6Block66CoordChunk11

theorem case6Block66CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 48 4 case6Block66CoordinatesPrefix48 case6Block66CoordChunk12

theorem case6Block66CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 52 4 case6Block66CoordinatesPrefix52 case6Block66CoordChunk13

theorem case6Block66CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 56 4 case6Block66CoordinatesPrefix56 case6Block66CoordChunk14

theorem case6Block66CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 60 4 case6Block66CoordinatesPrefix60 case6Block66CoordChunk15

theorem case6Block66CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 64 4 case6Block66CoordinatesPrefix64 case6Block66CoordChunk16

theorem case6Block66CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 68 4 case6Block66CoordinatesPrefix68 case6Block66CoordChunk17

theorem case6Block66CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 72 4 case6Block66CoordinatesPrefix72 case6Block66CoordChunk18

theorem case6Block66Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 66) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 66) 0 76 1 case6Block66CoordinatesPrefix76 case6Block66CoordChunk19

theorem case6Block66CacheLength :
    (case6LookupBlock case6BlockCache 66).length = 77 := by decide

theorem case6BlockChunk66 : case6RangeCheck case6BlockOk 66 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 66 case6Block66CacheLength case6Block66Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block67FastCheck : case6BlockOk 67 = true :=
  case6FastBlock_sound 67 (by decide +kernel)

theorem case6Block67CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 4 = true :=
  case6Coordinates_of_block 67 0 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 67) 4 4 = true :=
  case6Coordinates_of_block 67 4 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 67) 8 4 = true :=
  case6Coordinates_of_block 67 8 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 67) 12 4 = true :=
  case6Coordinates_of_block 67 12 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 67) 16 4 = true :=
  case6Coordinates_of_block 67 16 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 67) 20 4 = true :=
  case6Coordinates_of_block 67 20 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 67) 24 4 = true :=
  case6Coordinates_of_block 67 24 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 67) 28 4 = true :=
  case6Coordinates_of_block 67 28 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 67) 32 4 = true :=
  case6Coordinates_of_block 67 32 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 67) 36 4 = true :=
  case6Coordinates_of_block 67 36 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 67) 40 4 = true :=
  case6Coordinates_of_block 67 40 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 67) 44 4 = true :=
  case6Coordinates_of_block 67 44 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 67) 48 4 = true :=
  case6Coordinates_of_block 67 48 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 67) 52 4 = true :=
  case6Coordinates_of_block 67 52 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 67) 56 4 = true :=
  case6Coordinates_of_block 67 56 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 67) 60 4 = true :=
  case6Coordinates_of_block 67 60 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 67) 64 4 = true :=
  case6Coordinates_of_block 67 64 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 67) 68 4 = true :=
  case6Coordinates_of_block 67 68 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 67) 72 4 = true :=
  case6Coordinates_of_block 67 72 4 case6Block67FastCheck (by decide)

theorem case6Block67CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 67) 76 1 = true :=
  case6Coordinates_of_block 67 76 1 case6Block67FastCheck (by decide)

theorem case6Block67CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 4 4 case6Block67CoordChunk0 case6Block67CoordChunk1

theorem case6Block67CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 8 4 case6Block67CoordinatesPrefix8 case6Block67CoordChunk2

theorem case6Block67CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 12 4 case6Block67CoordinatesPrefix12 case6Block67CoordChunk3

theorem case6Block67CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 16 4 case6Block67CoordinatesPrefix16 case6Block67CoordChunk4

theorem case6Block67CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 20 4 case6Block67CoordinatesPrefix20 case6Block67CoordChunk5

theorem case6Block67CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 24 4 case6Block67CoordinatesPrefix24 case6Block67CoordChunk6

theorem case6Block67CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 28 4 case6Block67CoordinatesPrefix28 case6Block67CoordChunk7

theorem case6Block67CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 32 4 case6Block67CoordinatesPrefix32 case6Block67CoordChunk8

theorem case6Block67CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 36 4 case6Block67CoordinatesPrefix36 case6Block67CoordChunk9

theorem case6Block67CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 40 4 case6Block67CoordinatesPrefix40 case6Block67CoordChunk10

theorem case6Block67CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 44 4 case6Block67CoordinatesPrefix44 case6Block67CoordChunk11

theorem case6Block67CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 48 4 case6Block67CoordinatesPrefix48 case6Block67CoordChunk12

theorem case6Block67CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 52 4 case6Block67CoordinatesPrefix52 case6Block67CoordChunk13

theorem case6Block67CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 56 4 case6Block67CoordinatesPrefix56 case6Block67CoordChunk14

theorem case6Block67CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 60 4 case6Block67CoordinatesPrefix60 case6Block67CoordChunk15

theorem case6Block67CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 64 4 case6Block67CoordinatesPrefix64 case6Block67CoordChunk16

theorem case6Block67CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 68 4 case6Block67CoordinatesPrefix68 case6Block67CoordChunk17

theorem case6Block67CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 72 4 case6Block67CoordinatesPrefix72 case6Block67CoordChunk18

theorem case6Block67Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 67) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 67) 0 76 1 case6Block67CoordinatesPrefix76 case6Block67CoordChunk19

theorem case6Block67CacheLength :
    (case6LookupBlock case6BlockCache 67).length = 77 := by decide

theorem case6BlockChunk67 : case6RangeCheck case6BlockOk 67 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 67 case6Block67CacheLength case6Block67Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block68FastCheck : case6BlockOk 68 = true :=
  case6FastBlock_sound 68 (by decide +kernel)

theorem case6Block68CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 4 = true :=
  case6Coordinates_of_block 68 0 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 68) 4 4 = true :=
  case6Coordinates_of_block 68 4 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 68) 8 4 = true :=
  case6Coordinates_of_block 68 8 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 68) 12 4 = true :=
  case6Coordinates_of_block 68 12 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 68) 16 4 = true :=
  case6Coordinates_of_block 68 16 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 68) 20 4 = true :=
  case6Coordinates_of_block 68 20 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 68) 24 4 = true :=
  case6Coordinates_of_block 68 24 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 68) 28 4 = true :=
  case6Coordinates_of_block 68 28 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 68) 32 4 = true :=
  case6Coordinates_of_block 68 32 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 68) 36 4 = true :=
  case6Coordinates_of_block 68 36 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 68) 40 4 = true :=
  case6Coordinates_of_block 68 40 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 68) 44 4 = true :=
  case6Coordinates_of_block 68 44 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 68) 48 4 = true :=
  case6Coordinates_of_block 68 48 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 68) 52 4 = true :=
  case6Coordinates_of_block 68 52 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 68) 56 4 = true :=
  case6Coordinates_of_block 68 56 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 68) 60 4 = true :=
  case6Coordinates_of_block 68 60 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 68) 64 4 = true :=
  case6Coordinates_of_block 68 64 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 68) 68 4 = true :=
  case6Coordinates_of_block 68 68 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 68) 72 4 = true :=
  case6Coordinates_of_block 68 72 4 case6Block68FastCheck (by decide)

theorem case6Block68CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 68) 76 1 = true :=
  case6Coordinates_of_block 68 76 1 case6Block68FastCheck (by decide)

theorem case6Block68CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 4 4 case6Block68CoordChunk0 case6Block68CoordChunk1

theorem case6Block68CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 8 4 case6Block68CoordinatesPrefix8 case6Block68CoordChunk2

theorem case6Block68CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 12 4 case6Block68CoordinatesPrefix12 case6Block68CoordChunk3

theorem case6Block68CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 16 4 case6Block68CoordinatesPrefix16 case6Block68CoordChunk4

theorem case6Block68CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 20 4 case6Block68CoordinatesPrefix20 case6Block68CoordChunk5

theorem case6Block68CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 24 4 case6Block68CoordinatesPrefix24 case6Block68CoordChunk6

theorem case6Block68CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 28 4 case6Block68CoordinatesPrefix28 case6Block68CoordChunk7

theorem case6Block68CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 32 4 case6Block68CoordinatesPrefix32 case6Block68CoordChunk8

theorem case6Block68CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 36 4 case6Block68CoordinatesPrefix36 case6Block68CoordChunk9

theorem case6Block68CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 40 4 case6Block68CoordinatesPrefix40 case6Block68CoordChunk10

theorem case6Block68CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 44 4 case6Block68CoordinatesPrefix44 case6Block68CoordChunk11

theorem case6Block68CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 48 4 case6Block68CoordinatesPrefix48 case6Block68CoordChunk12

theorem case6Block68CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 52 4 case6Block68CoordinatesPrefix52 case6Block68CoordChunk13

theorem case6Block68CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 56 4 case6Block68CoordinatesPrefix56 case6Block68CoordChunk14

theorem case6Block68CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 60 4 case6Block68CoordinatesPrefix60 case6Block68CoordChunk15

theorem case6Block68CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 64 4 case6Block68CoordinatesPrefix64 case6Block68CoordChunk16

theorem case6Block68CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 68 4 case6Block68CoordinatesPrefix68 case6Block68CoordChunk17

theorem case6Block68CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 72 4 case6Block68CoordinatesPrefix72 case6Block68CoordChunk18

theorem case6Block68Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 68) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 68) 0 76 1 case6Block68CoordinatesPrefix76 case6Block68CoordChunk19

theorem case6Block68CacheLength :
    (case6LookupBlock case6BlockCache 68).length = 77 := by decide

theorem case6BlockChunk68 : case6RangeCheck case6BlockOk 68 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 68 case6Block68CacheLength case6Block68Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block69FastCheck : case6BlockOk 69 = true :=
  case6FastBlock_sound 69 (by decide +kernel)

theorem case6Block69CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 4 = true :=
  case6Coordinates_of_block 69 0 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 69) 4 4 = true :=
  case6Coordinates_of_block 69 4 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 69) 8 4 = true :=
  case6Coordinates_of_block 69 8 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 69) 12 4 = true :=
  case6Coordinates_of_block 69 12 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 69) 16 4 = true :=
  case6Coordinates_of_block 69 16 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 69) 20 4 = true :=
  case6Coordinates_of_block 69 20 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 69) 24 4 = true :=
  case6Coordinates_of_block 69 24 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 69) 28 4 = true :=
  case6Coordinates_of_block 69 28 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 69) 32 4 = true :=
  case6Coordinates_of_block 69 32 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 69) 36 4 = true :=
  case6Coordinates_of_block 69 36 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 69) 40 4 = true :=
  case6Coordinates_of_block 69 40 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 69) 44 4 = true :=
  case6Coordinates_of_block 69 44 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 69) 48 4 = true :=
  case6Coordinates_of_block 69 48 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 69) 52 4 = true :=
  case6Coordinates_of_block 69 52 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 69) 56 4 = true :=
  case6Coordinates_of_block 69 56 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 69) 60 4 = true :=
  case6Coordinates_of_block 69 60 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 69) 64 4 = true :=
  case6Coordinates_of_block 69 64 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 69) 68 4 = true :=
  case6Coordinates_of_block 69 68 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 69) 72 4 = true :=
  case6Coordinates_of_block 69 72 4 case6Block69FastCheck (by decide)

theorem case6Block69CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 69) 76 1 = true :=
  case6Coordinates_of_block 69 76 1 case6Block69FastCheck (by decide)

theorem case6Block69CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 4 4 case6Block69CoordChunk0 case6Block69CoordChunk1

theorem case6Block69CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 8 4 case6Block69CoordinatesPrefix8 case6Block69CoordChunk2

theorem case6Block69CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 12 4 case6Block69CoordinatesPrefix12 case6Block69CoordChunk3

theorem case6Block69CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 16 4 case6Block69CoordinatesPrefix16 case6Block69CoordChunk4

theorem case6Block69CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 20 4 case6Block69CoordinatesPrefix20 case6Block69CoordChunk5

theorem case6Block69CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 24 4 case6Block69CoordinatesPrefix24 case6Block69CoordChunk6

theorem case6Block69CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 28 4 case6Block69CoordinatesPrefix28 case6Block69CoordChunk7

theorem case6Block69CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 32 4 case6Block69CoordinatesPrefix32 case6Block69CoordChunk8

theorem case6Block69CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 36 4 case6Block69CoordinatesPrefix36 case6Block69CoordChunk9

theorem case6Block69CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 40 4 case6Block69CoordinatesPrefix40 case6Block69CoordChunk10

theorem case6Block69CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 44 4 case6Block69CoordinatesPrefix44 case6Block69CoordChunk11

theorem case6Block69CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 48 4 case6Block69CoordinatesPrefix48 case6Block69CoordChunk12

theorem case6Block69CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 52 4 case6Block69CoordinatesPrefix52 case6Block69CoordChunk13

theorem case6Block69CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 56 4 case6Block69CoordinatesPrefix56 case6Block69CoordChunk14

theorem case6Block69CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 60 4 case6Block69CoordinatesPrefix60 case6Block69CoordChunk15

theorem case6Block69CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 64 4 case6Block69CoordinatesPrefix64 case6Block69CoordChunk16

theorem case6Block69CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 68 4 case6Block69CoordinatesPrefix68 case6Block69CoordChunk17

theorem case6Block69CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 72 4 case6Block69CoordinatesPrefix72 case6Block69CoordChunk18

theorem case6Block69Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 69) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 69) 0 76 1 case6Block69CoordinatesPrefix76 case6Block69CoordChunk19

theorem case6Block69CacheLength :
    (case6LookupBlock case6BlockCache 69).length = 77 := by decide

theorem case6BlockChunk69 : case6RangeCheck case6BlockOk 69 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 69 case6Block69CacheLength case6Block69Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block70FastCheck : case6BlockOk 70 = true :=
  case6FastBlock_sound 70 (by decide +kernel)

theorem case6Block70CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 4 = true :=
  case6Coordinates_of_block 70 0 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 70) 4 4 = true :=
  case6Coordinates_of_block 70 4 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 70) 8 4 = true :=
  case6Coordinates_of_block 70 8 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 70) 12 4 = true :=
  case6Coordinates_of_block 70 12 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 70) 16 4 = true :=
  case6Coordinates_of_block 70 16 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 70) 20 4 = true :=
  case6Coordinates_of_block 70 20 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 70) 24 4 = true :=
  case6Coordinates_of_block 70 24 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 70) 28 4 = true :=
  case6Coordinates_of_block 70 28 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 70) 32 4 = true :=
  case6Coordinates_of_block 70 32 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 70) 36 4 = true :=
  case6Coordinates_of_block 70 36 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 70) 40 4 = true :=
  case6Coordinates_of_block 70 40 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 70) 44 4 = true :=
  case6Coordinates_of_block 70 44 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 70) 48 4 = true :=
  case6Coordinates_of_block 70 48 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 70) 52 4 = true :=
  case6Coordinates_of_block 70 52 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 70) 56 4 = true :=
  case6Coordinates_of_block 70 56 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 70) 60 4 = true :=
  case6Coordinates_of_block 70 60 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 70) 64 4 = true :=
  case6Coordinates_of_block 70 64 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 70) 68 4 = true :=
  case6Coordinates_of_block 70 68 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 70) 72 4 = true :=
  case6Coordinates_of_block 70 72 4 case6Block70FastCheck (by decide)

theorem case6Block70CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 70) 76 1 = true :=
  case6Coordinates_of_block 70 76 1 case6Block70FastCheck (by decide)

theorem case6Block70CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 4 4 case6Block70CoordChunk0 case6Block70CoordChunk1

theorem case6Block70CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 8 4 case6Block70CoordinatesPrefix8 case6Block70CoordChunk2

theorem case6Block70CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 12 4 case6Block70CoordinatesPrefix12 case6Block70CoordChunk3

theorem case6Block70CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 16 4 case6Block70CoordinatesPrefix16 case6Block70CoordChunk4

theorem case6Block70CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 20 4 case6Block70CoordinatesPrefix20 case6Block70CoordChunk5

theorem case6Block70CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 24 4 case6Block70CoordinatesPrefix24 case6Block70CoordChunk6

theorem case6Block70CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 28 4 case6Block70CoordinatesPrefix28 case6Block70CoordChunk7

theorem case6Block70CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 32 4 case6Block70CoordinatesPrefix32 case6Block70CoordChunk8

theorem case6Block70CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 36 4 case6Block70CoordinatesPrefix36 case6Block70CoordChunk9

theorem case6Block70CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 40 4 case6Block70CoordinatesPrefix40 case6Block70CoordChunk10

theorem case6Block70CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 44 4 case6Block70CoordinatesPrefix44 case6Block70CoordChunk11

theorem case6Block70CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 48 4 case6Block70CoordinatesPrefix48 case6Block70CoordChunk12

theorem case6Block70CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 52 4 case6Block70CoordinatesPrefix52 case6Block70CoordChunk13

theorem case6Block70CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 56 4 case6Block70CoordinatesPrefix56 case6Block70CoordChunk14

theorem case6Block70CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 60 4 case6Block70CoordinatesPrefix60 case6Block70CoordChunk15

theorem case6Block70CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 64 4 case6Block70CoordinatesPrefix64 case6Block70CoordChunk16

theorem case6Block70CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 68 4 case6Block70CoordinatesPrefix68 case6Block70CoordChunk17

theorem case6Block70CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 72 4 case6Block70CoordinatesPrefix72 case6Block70CoordChunk18

theorem case6Block70Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 70) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 70) 0 76 1 case6Block70CoordinatesPrefix76 case6Block70CoordChunk19

theorem case6Block70CacheLength :
    (case6LookupBlock case6BlockCache 70).length = 77 := by decide

theorem case6BlockChunk70 : case6RangeCheck case6BlockOk 70 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 70 case6Block70CacheLength case6Block70Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block71FastCheck : case6BlockOk 71 = true :=
  case6FastBlock_sound 71 (by decide +kernel)

theorem case6Block71CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 4 = true :=
  case6Coordinates_of_block 71 0 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 71) 4 4 = true :=
  case6Coordinates_of_block 71 4 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 71) 8 4 = true :=
  case6Coordinates_of_block 71 8 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 71) 12 4 = true :=
  case6Coordinates_of_block 71 12 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 71) 16 4 = true :=
  case6Coordinates_of_block 71 16 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 71) 20 4 = true :=
  case6Coordinates_of_block 71 20 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 71) 24 4 = true :=
  case6Coordinates_of_block 71 24 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 71) 28 4 = true :=
  case6Coordinates_of_block 71 28 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 71) 32 4 = true :=
  case6Coordinates_of_block 71 32 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 71) 36 4 = true :=
  case6Coordinates_of_block 71 36 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 71) 40 4 = true :=
  case6Coordinates_of_block 71 40 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 71) 44 4 = true :=
  case6Coordinates_of_block 71 44 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 71) 48 4 = true :=
  case6Coordinates_of_block 71 48 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 71) 52 4 = true :=
  case6Coordinates_of_block 71 52 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 71) 56 4 = true :=
  case6Coordinates_of_block 71 56 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 71) 60 4 = true :=
  case6Coordinates_of_block 71 60 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 71) 64 4 = true :=
  case6Coordinates_of_block 71 64 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 71) 68 4 = true :=
  case6Coordinates_of_block 71 68 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 71) 72 4 = true :=
  case6Coordinates_of_block 71 72 4 case6Block71FastCheck (by decide)

theorem case6Block71CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 71) 76 1 = true :=
  case6Coordinates_of_block 71 76 1 case6Block71FastCheck (by decide)

theorem case6Block71CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 4 4 case6Block71CoordChunk0 case6Block71CoordChunk1

theorem case6Block71CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 8 4 case6Block71CoordinatesPrefix8 case6Block71CoordChunk2

theorem case6Block71CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 12 4 case6Block71CoordinatesPrefix12 case6Block71CoordChunk3

theorem case6Block71CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 16 4 case6Block71CoordinatesPrefix16 case6Block71CoordChunk4

theorem case6Block71CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 20 4 case6Block71CoordinatesPrefix20 case6Block71CoordChunk5

theorem case6Block71CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 24 4 case6Block71CoordinatesPrefix24 case6Block71CoordChunk6

theorem case6Block71CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 28 4 case6Block71CoordinatesPrefix28 case6Block71CoordChunk7

theorem case6Block71CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 32 4 case6Block71CoordinatesPrefix32 case6Block71CoordChunk8

theorem case6Block71CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 36 4 case6Block71CoordinatesPrefix36 case6Block71CoordChunk9

theorem case6Block71CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 40 4 case6Block71CoordinatesPrefix40 case6Block71CoordChunk10

theorem case6Block71CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 44 4 case6Block71CoordinatesPrefix44 case6Block71CoordChunk11

theorem case6Block71CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 48 4 case6Block71CoordinatesPrefix48 case6Block71CoordChunk12

theorem case6Block71CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 52 4 case6Block71CoordinatesPrefix52 case6Block71CoordChunk13

theorem case6Block71CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 56 4 case6Block71CoordinatesPrefix56 case6Block71CoordChunk14

theorem case6Block71CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 60 4 case6Block71CoordinatesPrefix60 case6Block71CoordChunk15

theorem case6Block71CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 64 4 case6Block71CoordinatesPrefix64 case6Block71CoordChunk16

theorem case6Block71CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 68 4 case6Block71CoordinatesPrefix68 case6Block71CoordChunk17

theorem case6Block71CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 72 4 case6Block71CoordinatesPrefix72 case6Block71CoordChunk18

theorem case6Block71Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 71) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 71) 0 76 1 case6Block71CoordinatesPrefix76 case6Block71CoordChunk19

theorem case6Block71CacheLength :
    (case6LookupBlock case6BlockCache 71).length = 77 := by decide

theorem case6BlockChunk71 : case6RangeCheck case6BlockOk 71 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 71 case6Block71CacheLength case6Block71Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block72FastCheck : case6BlockOk 72 = true :=
  case6FastBlock_sound 72 (by decide +kernel)

theorem case6Block72CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 4 = true :=
  case6Coordinates_of_block 72 0 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 72) 4 4 = true :=
  case6Coordinates_of_block 72 4 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 72) 8 4 = true :=
  case6Coordinates_of_block 72 8 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 72) 12 4 = true :=
  case6Coordinates_of_block 72 12 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 72) 16 4 = true :=
  case6Coordinates_of_block 72 16 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 72) 20 4 = true :=
  case6Coordinates_of_block 72 20 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 72) 24 4 = true :=
  case6Coordinates_of_block 72 24 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 72) 28 4 = true :=
  case6Coordinates_of_block 72 28 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 72) 32 4 = true :=
  case6Coordinates_of_block 72 32 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 72) 36 4 = true :=
  case6Coordinates_of_block 72 36 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 72) 40 4 = true :=
  case6Coordinates_of_block 72 40 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 72) 44 4 = true :=
  case6Coordinates_of_block 72 44 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 72) 48 4 = true :=
  case6Coordinates_of_block 72 48 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 72) 52 4 = true :=
  case6Coordinates_of_block 72 52 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 72) 56 4 = true :=
  case6Coordinates_of_block 72 56 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 72) 60 4 = true :=
  case6Coordinates_of_block 72 60 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 72) 64 4 = true :=
  case6Coordinates_of_block 72 64 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 72) 68 4 = true :=
  case6Coordinates_of_block 72 68 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 72) 72 4 = true :=
  case6Coordinates_of_block 72 72 4 case6Block72FastCheck (by decide)

theorem case6Block72CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 72) 76 1 = true :=
  case6Coordinates_of_block 72 76 1 case6Block72FastCheck (by decide)

theorem case6Block72CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 4 4 case6Block72CoordChunk0 case6Block72CoordChunk1

theorem case6Block72CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 8 4 case6Block72CoordinatesPrefix8 case6Block72CoordChunk2

theorem case6Block72CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 12 4 case6Block72CoordinatesPrefix12 case6Block72CoordChunk3

theorem case6Block72CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 16 4 case6Block72CoordinatesPrefix16 case6Block72CoordChunk4

theorem case6Block72CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 20 4 case6Block72CoordinatesPrefix20 case6Block72CoordChunk5

theorem case6Block72CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 24 4 case6Block72CoordinatesPrefix24 case6Block72CoordChunk6

theorem case6Block72CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 28 4 case6Block72CoordinatesPrefix28 case6Block72CoordChunk7

theorem case6Block72CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 32 4 case6Block72CoordinatesPrefix32 case6Block72CoordChunk8

theorem case6Block72CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 36 4 case6Block72CoordinatesPrefix36 case6Block72CoordChunk9

theorem case6Block72CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 40 4 case6Block72CoordinatesPrefix40 case6Block72CoordChunk10

theorem case6Block72CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 44 4 case6Block72CoordinatesPrefix44 case6Block72CoordChunk11

theorem case6Block72CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 48 4 case6Block72CoordinatesPrefix48 case6Block72CoordChunk12

theorem case6Block72CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 52 4 case6Block72CoordinatesPrefix52 case6Block72CoordChunk13

theorem case6Block72CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 56 4 case6Block72CoordinatesPrefix56 case6Block72CoordChunk14

theorem case6Block72CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 60 4 case6Block72CoordinatesPrefix60 case6Block72CoordChunk15

theorem case6Block72CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 64 4 case6Block72CoordinatesPrefix64 case6Block72CoordChunk16

theorem case6Block72CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 68 4 case6Block72CoordinatesPrefix68 case6Block72CoordChunk17

theorem case6Block72CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 72 4 case6Block72CoordinatesPrefix72 case6Block72CoordChunk18

theorem case6Block72Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 72) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 72) 0 76 1 case6Block72CoordinatesPrefix76 case6Block72CoordChunk19

theorem case6Block72CacheLength :
    (case6LookupBlock case6BlockCache 72).length = 77 := by decide

theorem case6BlockChunk72 : case6RangeCheck case6BlockOk 72 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 72 case6Block72CacheLength case6Block72Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block73FastCheck : case6BlockOk 73 = true :=
  case6FastBlock_sound 73 (by decide +kernel)

theorem case6Block73CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 4 = true :=
  case6Coordinates_of_block 73 0 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 73) 4 4 = true :=
  case6Coordinates_of_block 73 4 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 73) 8 4 = true :=
  case6Coordinates_of_block 73 8 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 73) 12 4 = true :=
  case6Coordinates_of_block 73 12 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 73) 16 4 = true :=
  case6Coordinates_of_block 73 16 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 73) 20 4 = true :=
  case6Coordinates_of_block 73 20 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 73) 24 4 = true :=
  case6Coordinates_of_block 73 24 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 73) 28 4 = true :=
  case6Coordinates_of_block 73 28 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 73) 32 4 = true :=
  case6Coordinates_of_block 73 32 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 73) 36 4 = true :=
  case6Coordinates_of_block 73 36 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 73) 40 4 = true :=
  case6Coordinates_of_block 73 40 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 73) 44 4 = true :=
  case6Coordinates_of_block 73 44 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 73) 48 4 = true :=
  case6Coordinates_of_block 73 48 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 73) 52 4 = true :=
  case6Coordinates_of_block 73 52 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 73) 56 4 = true :=
  case6Coordinates_of_block 73 56 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 73) 60 4 = true :=
  case6Coordinates_of_block 73 60 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 73) 64 4 = true :=
  case6Coordinates_of_block 73 64 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 73) 68 4 = true :=
  case6Coordinates_of_block 73 68 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 73) 72 4 = true :=
  case6Coordinates_of_block 73 72 4 case6Block73FastCheck (by decide)

theorem case6Block73CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 73) 76 1 = true :=
  case6Coordinates_of_block 73 76 1 case6Block73FastCheck (by decide)

theorem case6Block73CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 4 4 case6Block73CoordChunk0 case6Block73CoordChunk1

theorem case6Block73CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 8 4 case6Block73CoordinatesPrefix8 case6Block73CoordChunk2

theorem case6Block73CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 12 4 case6Block73CoordinatesPrefix12 case6Block73CoordChunk3

theorem case6Block73CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 16 4 case6Block73CoordinatesPrefix16 case6Block73CoordChunk4

theorem case6Block73CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 20 4 case6Block73CoordinatesPrefix20 case6Block73CoordChunk5

theorem case6Block73CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 24 4 case6Block73CoordinatesPrefix24 case6Block73CoordChunk6

theorem case6Block73CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 28 4 case6Block73CoordinatesPrefix28 case6Block73CoordChunk7

theorem case6Block73CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 32 4 case6Block73CoordinatesPrefix32 case6Block73CoordChunk8

theorem case6Block73CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 36 4 case6Block73CoordinatesPrefix36 case6Block73CoordChunk9

theorem case6Block73CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 40 4 case6Block73CoordinatesPrefix40 case6Block73CoordChunk10

theorem case6Block73CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 44 4 case6Block73CoordinatesPrefix44 case6Block73CoordChunk11

theorem case6Block73CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 48 4 case6Block73CoordinatesPrefix48 case6Block73CoordChunk12

theorem case6Block73CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 52 4 case6Block73CoordinatesPrefix52 case6Block73CoordChunk13

theorem case6Block73CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 56 4 case6Block73CoordinatesPrefix56 case6Block73CoordChunk14

theorem case6Block73CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 60 4 case6Block73CoordinatesPrefix60 case6Block73CoordChunk15

theorem case6Block73CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 64 4 case6Block73CoordinatesPrefix64 case6Block73CoordChunk16

theorem case6Block73CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 68 4 case6Block73CoordinatesPrefix68 case6Block73CoordChunk17

theorem case6Block73CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 72 4 case6Block73CoordinatesPrefix72 case6Block73CoordChunk18

theorem case6Block73Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 73) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 73) 0 76 1 case6Block73CoordinatesPrefix76 case6Block73CoordChunk19

theorem case6Block73CacheLength :
    (case6LookupBlock case6BlockCache 73).length = 77 := by decide

theorem case6BlockChunk73 : case6RangeCheck case6BlockOk 73 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 73 case6Block73CacheLength case6Block73Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block74FastCheck : case6BlockOk 74 = true :=
  case6FastBlock_sound 74 (by decide +kernel)

theorem case6Block74CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 4 = true :=
  case6Coordinates_of_block 74 0 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 74) 4 4 = true :=
  case6Coordinates_of_block 74 4 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 74) 8 4 = true :=
  case6Coordinates_of_block 74 8 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 74) 12 4 = true :=
  case6Coordinates_of_block 74 12 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 74) 16 4 = true :=
  case6Coordinates_of_block 74 16 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 74) 20 4 = true :=
  case6Coordinates_of_block 74 20 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 74) 24 4 = true :=
  case6Coordinates_of_block 74 24 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 74) 28 4 = true :=
  case6Coordinates_of_block 74 28 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 74) 32 4 = true :=
  case6Coordinates_of_block 74 32 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 74) 36 4 = true :=
  case6Coordinates_of_block 74 36 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 74) 40 4 = true :=
  case6Coordinates_of_block 74 40 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 74) 44 4 = true :=
  case6Coordinates_of_block 74 44 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 74) 48 4 = true :=
  case6Coordinates_of_block 74 48 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 74) 52 4 = true :=
  case6Coordinates_of_block 74 52 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 74) 56 4 = true :=
  case6Coordinates_of_block 74 56 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 74) 60 4 = true :=
  case6Coordinates_of_block 74 60 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 74) 64 4 = true :=
  case6Coordinates_of_block 74 64 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 74) 68 4 = true :=
  case6Coordinates_of_block 74 68 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 74) 72 4 = true :=
  case6Coordinates_of_block 74 72 4 case6Block74FastCheck (by decide)

theorem case6Block74CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 74) 76 1 = true :=
  case6Coordinates_of_block 74 76 1 case6Block74FastCheck (by decide)

theorem case6Block74CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 4 4 case6Block74CoordChunk0 case6Block74CoordChunk1

theorem case6Block74CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 8 4 case6Block74CoordinatesPrefix8 case6Block74CoordChunk2

theorem case6Block74CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 12 4 case6Block74CoordinatesPrefix12 case6Block74CoordChunk3

theorem case6Block74CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 16 4 case6Block74CoordinatesPrefix16 case6Block74CoordChunk4

theorem case6Block74CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 20 4 case6Block74CoordinatesPrefix20 case6Block74CoordChunk5

theorem case6Block74CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 24 4 case6Block74CoordinatesPrefix24 case6Block74CoordChunk6

theorem case6Block74CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 28 4 case6Block74CoordinatesPrefix28 case6Block74CoordChunk7

theorem case6Block74CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 32 4 case6Block74CoordinatesPrefix32 case6Block74CoordChunk8

theorem case6Block74CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 36 4 case6Block74CoordinatesPrefix36 case6Block74CoordChunk9

theorem case6Block74CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 40 4 case6Block74CoordinatesPrefix40 case6Block74CoordChunk10

theorem case6Block74CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 44 4 case6Block74CoordinatesPrefix44 case6Block74CoordChunk11

theorem case6Block74CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 48 4 case6Block74CoordinatesPrefix48 case6Block74CoordChunk12

theorem case6Block74CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 52 4 case6Block74CoordinatesPrefix52 case6Block74CoordChunk13

theorem case6Block74CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 56 4 case6Block74CoordinatesPrefix56 case6Block74CoordChunk14

theorem case6Block74CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 60 4 case6Block74CoordinatesPrefix60 case6Block74CoordChunk15

theorem case6Block74CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 64 4 case6Block74CoordinatesPrefix64 case6Block74CoordChunk16

theorem case6Block74CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 68 4 case6Block74CoordinatesPrefix68 case6Block74CoordChunk17

theorem case6Block74CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 72 4 case6Block74CoordinatesPrefix72 case6Block74CoordChunk18

theorem case6Block74Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 74) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 74) 0 76 1 case6Block74CoordinatesPrefix76 case6Block74CoordChunk19

theorem case6Block74CacheLength :
    (case6LookupBlock case6BlockCache 74).length = 77 := by decide

theorem case6BlockChunk74 : case6RangeCheck case6BlockOk 74 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 74 case6Block74CacheLength case6Block74Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block75FastCheck : case6BlockOk 75 = true :=
  case6FastBlock_sound 75 (by decide +kernel)

theorem case6Block75CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 4 = true :=
  case6Coordinates_of_block 75 0 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 75) 4 4 = true :=
  case6Coordinates_of_block 75 4 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 75) 8 4 = true :=
  case6Coordinates_of_block 75 8 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 75) 12 4 = true :=
  case6Coordinates_of_block 75 12 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 75) 16 4 = true :=
  case6Coordinates_of_block 75 16 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 75) 20 4 = true :=
  case6Coordinates_of_block 75 20 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 75) 24 4 = true :=
  case6Coordinates_of_block 75 24 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 75) 28 4 = true :=
  case6Coordinates_of_block 75 28 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 75) 32 4 = true :=
  case6Coordinates_of_block 75 32 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 75) 36 4 = true :=
  case6Coordinates_of_block 75 36 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 75) 40 4 = true :=
  case6Coordinates_of_block 75 40 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 75) 44 4 = true :=
  case6Coordinates_of_block 75 44 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 75) 48 4 = true :=
  case6Coordinates_of_block 75 48 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 75) 52 4 = true :=
  case6Coordinates_of_block 75 52 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 75) 56 4 = true :=
  case6Coordinates_of_block 75 56 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 75) 60 4 = true :=
  case6Coordinates_of_block 75 60 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 75) 64 4 = true :=
  case6Coordinates_of_block 75 64 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 75) 68 4 = true :=
  case6Coordinates_of_block 75 68 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 75) 72 4 = true :=
  case6Coordinates_of_block 75 72 4 case6Block75FastCheck (by decide)

theorem case6Block75CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 75) 76 1 = true :=
  case6Coordinates_of_block 75 76 1 case6Block75FastCheck (by decide)

theorem case6Block75CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 4 4 case6Block75CoordChunk0 case6Block75CoordChunk1

theorem case6Block75CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 8 4 case6Block75CoordinatesPrefix8 case6Block75CoordChunk2

theorem case6Block75CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 12 4 case6Block75CoordinatesPrefix12 case6Block75CoordChunk3

theorem case6Block75CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 16 4 case6Block75CoordinatesPrefix16 case6Block75CoordChunk4

theorem case6Block75CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 20 4 case6Block75CoordinatesPrefix20 case6Block75CoordChunk5

theorem case6Block75CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 24 4 case6Block75CoordinatesPrefix24 case6Block75CoordChunk6

theorem case6Block75CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 28 4 case6Block75CoordinatesPrefix28 case6Block75CoordChunk7

theorem case6Block75CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 32 4 case6Block75CoordinatesPrefix32 case6Block75CoordChunk8

theorem case6Block75CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 36 4 case6Block75CoordinatesPrefix36 case6Block75CoordChunk9

theorem case6Block75CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 40 4 case6Block75CoordinatesPrefix40 case6Block75CoordChunk10

theorem case6Block75CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 44 4 case6Block75CoordinatesPrefix44 case6Block75CoordChunk11

theorem case6Block75CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 48 4 case6Block75CoordinatesPrefix48 case6Block75CoordChunk12

theorem case6Block75CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 52 4 case6Block75CoordinatesPrefix52 case6Block75CoordChunk13

theorem case6Block75CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 56 4 case6Block75CoordinatesPrefix56 case6Block75CoordChunk14

theorem case6Block75CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 60 4 case6Block75CoordinatesPrefix60 case6Block75CoordChunk15

theorem case6Block75CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 64 4 case6Block75CoordinatesPrefix64 case6Block75CoordChunk16

theorem case6Block75CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 68 4 case6Block75CoordinatesPrefix68 case6Block75CoordChunk17

theorem case6Block75CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 72 4 case6Block75CoordinatesPrefix72 case6Block75CoordChunk18

theorem case6Block75Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 75) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 75) 0 76 1 case6Block75CoordinatesPrefix76 case6Block75CoordChunk19

theorem case6Block75CacheLength :
    (case6LookupBlock case6BlockCache 75).length = 77 := by decide

theorem case6BlockChunk75 : case6RangeCheck case6BlockOk 75 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 75 case6Block75CacheLength case6Block75Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block76FastCheck : case6BlockOk 76 = true :=
  case6FastBlock_sound 76 (by decide +kernel)

theorem case6Block76CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 4 = true :=
  case6Coordinates_of_block 76 0 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 76) 4 4 = true :=
  case6Coordinates_of_block 76 4 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 76) 8 4 = true :=
  case6Coordinates_of_block 76 8 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 76) 12 4 = true :=
  case6Coordinates_of_block 76 12 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 76) 16 4 = true :=
  case6Coordinates_of_block 76 16 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 76) 20 4 = true :=
  case6Coordinates_of_block 76 20 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 76) 24 4 = true :=
  case6Coordinates_of_block 76 24 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 76) 28 4 = true :=
  case6Coordinates_of_block 76 28 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 76) 32 4 = true :=
  case6Coordinates_of_block 76 32 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 76) 36 4 = true :=
  case6Coordinates_of_block 76 36 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 76) 40 4 = true :=
  case6Coordinates_of_block 76 40 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 76) 44 4 = true :=
  case6Coordinates_of_block 76 44 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 76) 48 4 = true :=
  case6Coordinates_of_block 76 48 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 76) 52 4 = true :=
  case6Coordinates_of_block 76 52 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 76) 56 4 = true :=
  case6Coordinates_of_block 76 56 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 76) 60 4 = true :=
  case6Coordinates_of_block 76 60 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 76) 64 4 = true :=
  case6Coordinates_of_block 76 64 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 76) 68 4 = true :=
  case6Coordinates_of_block 76 68 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 76) 72 4 = true :=
  case6Coordinates_of_block 76 72 4 case6Block76FastCheck (by decide)

theorem case6Block76CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 76) 76 1 = true :=
  case6Coordinates_of_block 76 76 1 case6Block76FastCheck (by decide)

theorem case6Block76CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 4 4 case6Block76CoordChunk0 case6Block76CoordChunk1

theorem case6Block76CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 8 4 case6Block76CoordinatesPrefix8 case6Block76CoordChunk2

theorem case6Block76CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 12 4 case6Block76CoordinatesPrefix12 case6Block76CoordChunk3

theorem case6Block76CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 16 4 case6Block76CoordinatesPrefix16 case6Block76CoordChunk4

theorem case6Block76CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 20 4 case6Block76CoordinatesPrefix20 case6Block76CoordChunk5

theorem case6Block76CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 24 4 case6Block76CoordinatesPrefix24 case6Block76CoordChunk6

theorem case6Block76CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 28 4 case6Block76CoordinatesPrefix28 case6Block76CoordChunk7

theorem case6Block76CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 32 4 case6Block76CoordinatesPrefix32 case6Block76CoordChunk8

theorem case6Block76CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 36 4 case6Block76CoordinatesPrefix36 case6Block76CoordChunk9

theorem case6Block76CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 40 4 case6Block76CoordinatesPrefix40 case6Block76CoordChunk10

theorem case6Block76CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 44 4 case6Block76CoordinatesPrefix44 case6Block76CoordChunk11

theorem case6Block76CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 48 4 case6Block76CoordinatesPrefix48 case6Block76CoordChunk12

theorem case6Block76CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 52 4 case6Block76CoordinatesPrefix52 case6Block76CoordChunk13

theorem case6Block76CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 56 4 case6Block76CoordinatesPrefix56 case6Block76CoordChunk14

theorem case6Block76CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 60 4 case6Block76CoordinatesPrefix60 case6Block76CoordChunk15

theorem case6Block76CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 64 4 case6Block76CoordinatesPrefix64 case6Block76CoordChunk16

theorem case6Block76CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 68 4 case6Block76CoordinatesPrefix68 case6Block76CoordChunk17

theorem case6Block76CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 72 4 case6Block76CoordinatesPrefix72 case6Block76CoordChunk18

theorem case6Block76Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 76) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 76) 0 76 1 case6Block76CoordinatesPrefix76 case6Block76CoordChunk19

theorem case6Block76CacheLength :
    (case6LookupBlock case6BlockCache 76).length = 77 := by decide

theorem case6BlockChunk76 : case6RangeCheck case6BlockOk 76 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 76 case6Block76CacheLength case6Block76Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block77FastCheck : case6BlockOk 77 = true :=
  case6FastBlock_sound 77 (by decide +kernel)

theorem case6Block77CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 4 = true :=
  case6Coordinates_of_block 77 0 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 77) 4 4 = true :=
  case6Coordinates_of_block 77 4 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 77) 8 4 = true :=
  case6Coordinates_of_block 77 8 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 77) 12 4 = true :=
  case6Coordinates_of_block 77 12 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 77) 16 4 = true :=
  case6Coordinates_of_block 77 16 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 77) 20 4 = true :=
  case6Coordinates_of_block 77 20 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 77) 24 4 = true :=
  case6Coordinates_of_block 77 24 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 77) 28 4 = true :=
  case6Coordinates_of_block 77 28 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 77) 32 4 = true :=
  case6Coordinates_of_block 77 32 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 77) 36 4 = true :=
  case6Coordinates_of_block 77 36 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 77) 40 4 = true :=
  case6Coordinates_of_block 77 40 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 77) 44 4 = true :=
  case6Coordinates_of_block 77 44 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 77) 48 4 = true :=
  case6Coordinates_of_block 77 48 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 77) 52 4 = true :=
  case6Coordinates_of_block 77 52 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 77) 56 4 = true :=
  case6Coordinates_of_block 77 56 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 77) 60 4 = true :=
  case6Coordinates_of_block 77 60 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 77) 64 4 = true :=
  case6Coordinates_of_block 77 64 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 77) 68 4 = true :=
  case6Coordinates_of_block 77 68 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 77) 72 4 = true :=
  case6Coordinates_of_block 77 72 4 case6Block77FastCheck (by decide)

theorem case6Block77CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 77) 76 1 = true :=
  case6Coordinates_of_block 77 76 1 case6Block77FastCheck (by decide)

theorem case6Block77CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 4 4 case6Block77CoordChunk0 case6Block77CoordChunk1

theorem case6Block77CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 8 4 case6Block77CoordinatesPrefix8 case6Block77CoordChunk2

theorem case6Block77CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 12 4 case6Block77CoordinatesPrefix12 case6Block77CoordChunk3

theorem case6Block77CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 16 4 case6Block77CoordinatesPrefix16 case6Block77CoordChunk4

theorem case6Block77CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 20 4 case6Block77CoordinatesPrefix20 case6Block77CoordChunk5

theorem case6Block77CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 24 4 case6Block77CoordinatesPrefix24 case6Block77CoordChunk6

theorem case6Block77CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 28 4 case6Block77CoordinatesPrefix28 case6Block77CoordChunk7

theorem case6Block77CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 32 4 case6Block77CoordinatesPrefix32 case6Block77CoordChunk8

theorem case6Block77CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 36 4 case6Block77CoordinatesPrefix36 case6Block77CoordChunk9

theorem case6Block77CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 40 4 case6Block77CoordinatesPrefix40 case6Block77CoordChunk10

theorem case6Block77CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 44 4 case6Block77CoordinatesPrefix44 case6Block77CoordChunk11

theorem case6Block77CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 48 4 case6Block77CoordinatesPrefix48 case6Block77CoordChunk12

theorem case6Block77CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 52 4 case6Block77CoordinatesPrefix52 case6Block77CoordChunk13

theorem case6Block77CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 56 4 case6Block77CoordinatesPrefix56 case6Block77CoordChunk14

theorem case6Block77CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 60 4 case6Block77CoordinatesPrefix60 case6Block77CoordChunk15

theorem case6Block77CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 64 4 case6Block77CoordinatesPrefix64 case6Block77CoordChunk16

theorem case6Block77CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 68 4 case6Block77CoordinatesPrefix68 case6Block77CoordChunk17

theorem case6Block77CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 72 4 case6Block77CoordinatesPrefix72 case6Block77CoordChunk18

theorem case6Block77Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 77) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 77) 0 76 1 case6Block77CoordinatesPrefix76 case6Block77CoordChunk19

theorem case6Block77CacheLength :
    (case6LookupBlock case6BlockCache 77).length = 77 := by decide

theorem case6BlockChunk77 : case6RangeCheck case6BlockOk 77 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 77 case6Block77CacheLength case6Block77Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block78FastCheck : case6BlockOk 78 = true :=
  case6FastBlock_sound 78 (by decide +kernel)

theorem case6Block78CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 4 = true :=
  case6Coordinates_of_block 78 0 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 78) 4 4 = true :=
  case6Coordinates_of_block 78 4 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 78) 8 4 = true :=
  case6Coordinates_of_block 78 8 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 78) 12 4 = true :=
  case6Coordinates_of_block 78 12 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 78) 16 4 = true :=
  case6Coordinates_of_block 78 16 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 78) 20 4 = true :=
  case6Coordinates_of_block 78 20 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 78) 24 4 = true :=
  case6Coordinates_of_block 78 24 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 78) 28 4 = true :=
  case6Coordinates_of_block 78 28 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 78) 32 4 = true :=
  case6Coordinates_of_block 78 32 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 78) 36 4 = true :=
  case6Coordinates_of_block 78 36 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 78) 40 4 = true :=
  case6Coordinates_of_block 78 40 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 78) 44 4 = true :=
  case6Coordinates_of_block 78 44 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 78) 48 4 = true :=
  case6Coordinates_of_block 78 48 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 78) 52 4 = true :=
  case6Coordinates_of_block 78 52 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 78) 56 4 = true :=
  case6Coordinates_of_block 78 56 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 78) 60 4 = true :=
  case6Coordinates_of_block 78 60 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 78) 64 4 = true :=
  case6Coordinates_of_block 78 64 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 78) 68 4 = true :=
  case6Coordinates_of_block 78 68 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 78) 72 4 = true :=
  case6Coordinates_of_block 78 72 4 case6Block78FastCheck (by decide)

theorem case6Block78CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 78) 76 1 = true :=
  case6Coordinates_of_block 78 76 1 case6Block78FastCheck (by decide)

theorem case6Block78CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 4 4 case6Block78CoordChunk0 case6Block78CoordChunk1

theorem case6Block78CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 8 4 case6Block78CoordinatesPrefix8 case6Block78CoordChunk2

theorem case6Block78CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 12 4 case6Block78CoordinatesPrefix12 case6Block78CoordChunk3

theorem case6Block78CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 16 4 case6Block78CoordinatesPrefix16 case6Block78CoordChunk4

theorem case6Block78CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 20 4 case6Block78CoordinatesPrefix20 case6Block78CoordChunk5

theorem case6Block78CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 24 4 case6Block78CoordinatesPrefix24 case6Block78CoordChunk6

theorem case6Block78CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 28 4 case6Block78CoordinatesPrefix28 case6Block78CoordChunk7

theorem case6Block78CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 32 4 case6Block78CoordinatesPrefix32 case6Block78CoordChunk8

theorem case6Block78CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 36 4 case6Block78CoordinatesPrefix36 case6Block78CoordChunk9

theorem case6Block78CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 40 4 case6Block78CoordinatesPrefix40 case6Block78CoordChunk10

theorem case6Block78CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 44 4 case6Block78CoordinatesPrefix44 case6Block78CoordChunk11

theorem case6Block78CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 48 4 case6Block78CoordinatesPrefix48 case6Block78CoordChunk12

theorem case6Block78CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 52 4 case6Block78CoordinatesPrefix52 case6Block78CoordChunk13

theorem case6Block78CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 56 4 case6Block78CoordinatesPrefix56 case6Block78CoordChunk14

theorem case6Block78CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 60 4 case6Block78CoordinatesPrefix60 case6Block78CoordChunk15

theorem case6Block78CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 64 4 case6Block78CoordinatesPrefix64 case6Block78CoordChunk16

theorem case6Block78CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 68 4 case6Block78CoordinatesPrefix68 case6Block78CoordChunk17

theorem case6Block78CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 72 4 case6Block78CoordinatesPrefix72 case6Block78CoordChunk18

theorem case6Block78Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 78) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 78) 0 76 1 case6Block78CoordinatesPrefix76 case6Block78CoordChunk19

theorem case6Block78CacheLength :
    (case6LookupBlock case6BlockCache 78).length = 77 := by decide

theorem case6BlockChunk78 : case6RangeCheck case6BlockOk 78 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 78 case6Block78CacheLength case6Block78Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block79FastCheck : case6BlockOk 79 = true :=
  case6FastBlock_sound 79 (by decide +kernel)

theorem case6Block79CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 4 = true :=
  case6Coordinates_of_block 79 0 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 79) 4 4 = true :=
  case6Coordinates_of_block 79 4 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 79) 8 4 = true :=
  case6Coordinates_of_block 79 8 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 79) 12 4 = true :=
  case6Coordinates_of_block 79 12 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 79) 16 4 = true :=
  case6Coordinates_of_block 79 16 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 79) 20 4 = true :=
  case6Coordinates_of_block 79 20 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 79) 24 4 = true :=
  case6Coordinates_of_block 79 24 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 79) 28 4 = true :=
  case6Coordinates_of_block 79 28 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 79) 32 4 = true :=
  case6Coordinates_of_block 79 32 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 79) 36 4 = true :=
  case6Coordinates_of_block 79 36 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 79) 40 4 = true :=
  case6Coordinates_of_block 79 40 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 79) 44 4 = true :=
  case6Coordinates_of_block 79 44 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 79) 48 4 = true :=
  case6Coordinates_of_block 79 48 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 79) 52 4 = true :=
  case6Coordinates_of_block 79 52 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 79) 56 4 = true :=
  case6Coordinates_of_block 79 56 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 79) 60 4 = true :=
  case6Coordinates_of_block 79 60 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 79) 64 4 = true :=
  case6Coordinates_of_block 79 64 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 79) 68 4 = true :=
  case6Coordinates_of_block 79 68 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 79) 72 4 = true :=
  case6Coordinates_of_block 79 72 4 case6Block79FastCheck (by decide)

theorem case6Block79CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 79) 76 1 = true :=
  case6Coordinates_of_block 79 76 1 case6Block79FastCheck (by decide)

theorem case6Block79CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 4 4 case6Block79CoordChunk0 case6Block79CoordChunk1

theorem case6Block79CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 8 4 case6Block79CoordinatesPrefix8 case6Block79CoordChunk2

theorem case6Block79CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 12 4 case6Block79CoordinatesPrefix12 case6Block79CoordChunk3

theorem case6Block79CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 16 4 case6Block79CoordinatesPrefix16 case6Block79CoordChunk4

theorem case6Block79CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 20 4 case6Block79CoordinatesPrefix20 case6Block79CoordChunk5

theorem case6Block79CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 24 4 case6Block79CoordinatesPrefix24 case6Block79CoordChunk6

theorem case6Block79CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 28 4 case6Block79CoordinatesPrefix28 case6Block79CoordChunk7

theorem case6Block79CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 32 4 case6Block79CoordinatesPrefix32 case6Block79CoordChunk8

theorem case6Block79CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 36 4 case6Block79CoordinatesPrefix36 case6Block79CoordChunk9

theorem case6Block79CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 40 4 case6Block79CoordinatesPrefix40 case6Block79CoordChunk10

theorem case6Block79CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 44 4 case6Block79CoordinatesPrefix44 case6Block79CoordChunk11

theorem case6Block79CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 48 4 case6Block79CoordinatesPrefix48 case6Block79CoordChunk12

theorem case6Block79CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 52 4 case6Block79CoordinatesPrefix52 case6Block79CoordChunk13

theorem case6Block79CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 56 4 case6Block79CoordinatesPrefix56 case6Block79CoordChunk14

theorem case6Block79CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 60 4 case6Block79CoordinatesPrefix60 case6Block79CoordChunk15

theorem case6Block79CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 64 4 case6Block79CoordinatesPrefix64 case6Block79CoordChunk16

theorem case6Block79CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 68 4 case6Block79CoordinatesPrefix68 case6Block79CoordChunk17

theorem case6Block79CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 72 4 case6Block79CoordinatesPrefix72 case6Block79CoordChunk18

theorem case6Block79Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 79) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 79) 0 76 1 case6Block79CoordinatesPrefix76 case6Block79CoordChunk19

theorem case6Block79CacheLength :
    (case6LookupBlock case6BlockCache 79).length = 77 := by decide

theorem case6BlockChunk79 : case6RangeCheck case6BlockOk 79 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 79 case6Block79CacheLength case6Block79Coordinates)

end Conjectures.Erdos.P931.FourThree
