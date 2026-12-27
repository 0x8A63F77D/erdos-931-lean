module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block32FastCheck : case6BlockOk 32 = true :=
  case6FastBlock_sound 32 (by decide +kernel)

theorem case6Block32CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 4 = true :=
  case6Coordinates_of_block 32 0 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 32) 4 4 = true :=
  case6Coordinates_of_block 32 4 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 32) 8 4 = true :=
  case6Coordinates_of_block 32 8 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 32) 12 4 = true :=
  case6Coordinates_of_block 32 12 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 32) 16 4 = true :=
  case6Coordinates_of_block 32 16 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 32) 20 4 = true :=
  case6Coordinates_of_block 32 20 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 32) 24 4 = true :=
  case6Coordinates_of_block 32 24 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 32) 28 4 = true :=
  case6Coordinates_of_block 32 28 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 32) 32 4 = true :=
  case6Coordinates_of_block 32 32 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 32) 36 4 = true :=
  case6Coordinates_of_block 32 36 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 32) 40 4 = true :=
  case6Coordinates_of_block 32 40 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 32) 44 4 = true :=
  case6Coordinates_of_block 32 44 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 32) 48 4 = true :=
  case6Coordinates_of_block 32 48 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 32) 52 4 = true :=
  case6Coordinates_of_block 32 52 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 32) 56 4 = true :=
  case6Coordinates_of_block 32 56 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 32) 60 4 = true :=
  case6Coordinates_of_block 32 60 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 32) 64 4 = true :=
  case6Coordinates_of_block 32 64 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 32) 68 4 = true :=
  case6Coordinates_of_block 32 68 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 32) 72 4 = true :=
  case6Coordinates_of_block 32 72 4 case6Block32FastCheck (by decide)

theorem case6Block32CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 32) 76 1 = true :=
  case6Coordinates_of_block 32 76 1 case6Block32FastCheck (by decide)

theorem case6Block32CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 4 4 case6Block32CoordChunk0 case6Block32CoordChunk1

theorem case6Block32CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 8 4 case6Block32CoordinatesPrefix8 case6Block32CoordChunk2

theorem case6Block32CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 12 4 case6Block32CoordinatesPrefix12 case6Block32CoordChunk3

theorem case6Block32CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 16 4 case6Block32CoordinatesPrefix16 case6Block32CoordChunk4

theorem case6Block32CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 20 4 case6Block32CoordinatesPrefix20 case6Block32CoordChunk5

theorem case6Block32CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 24 4 case6Block32CoordinatesPrefix24 case6Block32CoordChunk6

theorem case6Block32CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 28 4 case6Block32CoordinatesPrefix28 case6Block32CoordChunk7

theorem case6Block32CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 32 4 case6Block32CoordinatesPrefix32 case6Block32CoordChunk8

theorem case6Block32CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 36 4 case6Block32CoordinatesPrefix36 case6Block32CoordChunk9

theorem case6Block32CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 40 4 case6Block32CoordinatesPrefix40 case6Block32CoordChunk10

theorem case6Block32CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 44 4 case6Block32CoordinatesPrefix44 case6Block32CoordChunk11

theorem case6Block32CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 48 4 case6Block32CoordinatesPrefix48 case6Block32CoordChunk12

theorem case6Block32CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 52 4 case6Block32CoordinatesPrefix52 case6Block32CoordChunk13

theorem case6Block32CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 56 4 case6Block32CoordinatesPrefix56 case6Block32CoordChunk14

theorem case6Block32CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 60 4 case6Block32CoordinatesPrefix60 case6Block32CoordChunk15

theorem case6Block32CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 64 4 case6Block32CoordinatesPrefix64 case6Block32CoordChunk16

theorem case6Block32CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 68 4 case6Block32CoordinatesPrefix68 case6Block32CoordChunk17

theorem case6Block32CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 72 4 case6Block32CoordinatesPrefix72 case6Block32CoordChunk18

theorem case6Block32Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 32) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 32) 0 76 1 case6Block32CoordinatesPrefix76 case6Block32CoordChunk19

theorem case6Block32CacheLength :
    (case6LookupBlock case6BlockCache 32).length = 77 := by decide

theorem case6BlockChunk32 : case6RangeCheck case6BlockOk 32 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 32 case6Block32CacheLength case6Block32Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block33FastCheck : case6BlockOk 33 = true :=
  case6FastBlock_sound 33 (by decide +kernel)

theorem case6Block33CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 4 = true :=
  case6Coordinates_of_block 33 0 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 33) 4 4 = true :=
  case6Coordinates_of_block 33 4 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 33) 8 4 = true :=
  case6Coordinates_of_block 33 8 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 33) 12 4 = true :=
  case6Coordinates_of_block 33 12 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 33) 16 4 = true :=
  case6Coordinates_of_block 33 16 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 33) 20 4 = true :=
  case6Coordinates_of_block 33 20 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 33) 24 4 = true :=
  case6Coordinates_of_block 33 24 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 33) 28 4 = true :=
  case6Coordinates_of_block 33 28 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 33) 32 4 = true :=
  case6Coordinates_of_block 33 32 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 33) 36 4 = true :=
  case6Coordinates_of_block 33 36 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 33) 40 4 = true :=
  case6Coordinates_of_block 33 40 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 33) 44 4 = true :=
  case6Coordinates_of_block 33 44 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 33) 48 4 = true :=
  case6Coordinates_of_block 33 48 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 33) 52 4 = true :=
  case6Coordinates_of_block 33 52 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 33) 56 4 = true :=
  case6Coordinates_of_block 33 56 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 33) 60 4 = true :=
  case6Coordinates_of_block 33 60 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 33) 64 4 = true :=
  case6Coordinates_of_block 33 64 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 33) 68 4 = true :=
  case6Coordinates_of_block 33 68 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 33) 72 4 = true :=
  case6Coordinates_of_block 33 72 4 case6Block33FastCheck (by decide)

theorem case6Block33CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 33) 76 1 = true :=
  case6Coordinates_of_block 33 76 1 case6Block33FastCheck (by decide)

theorem case6Block33CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 4 4 case6Block33CoordChunk0 case6Block33CoordChunk1

theorem case6Block33CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 8 4 case6Block33CoordinatesPrefix8 case6Block33CoordChunk2

theorem case6Block33CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 12 4 case6Block33CoordinatesPrefix12 case6Block33CoordChunk3

theorem case6Block33CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 16 4 case6Block33CoordinatesPrefix16 case6Block33CoordChunk4

theorem case6Block33CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 20 4 case6Block33CoordinatesPrefix20 case6Block33CoordChunk5

theorem case6Block33CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 24 4 case6Block33CoordinatesPrefix24 case6Block33CoordChunk6

theorem case6Block33CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 28 4 case6Block33CoordinatesPrefix28 case6Block33CoordChunk7

theorem case6Block33CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 32 4 case6Block33CoordinatesPrefix32 case6Block33CoordChunk8

theorem case6Block33CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 36 4 case6Block33CoordinatesPrefix36 case6Block33CoordChunk9

theorem case6Block33CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 40 4 case6Block33CoordinatesPrefix40 case6Block33CoordChunk10

theorem case6Block33CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 44 4 case6Block33CoordinatesPrefix44 case6Block33CoordChunk11

theorem case6Block33CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 48 4 case6Block33CoordinatesPrefix48 case6Block33CoordChunk12

theorem case6Block33CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 52 4 case6Block33CoordinatesPrefix52 case6Block33CoordChunk13

theorem case6Block33CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 56 4 case6Block33CoordinatesPrefix56 case6Block33CoordChunk14

theorem case6Block33CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 60 4 case6Block33CoordinatesPrefix60 case6Block33CoordChunk15

theorem case6Block33CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 64 4 case6Block33CoordinatesPrefix64 case6Block33CoordChunk16

theorem case6Block33CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 68 4 case6Block33CoordinatesPrefix68 case6Block33CoordChunk17

theorem case6Block33CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 72 4 case6Block33CoordinatesPrefix72 case6Block33CoordChunk18

theorem case6Block33Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 33) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 33) 0 76 1 case6Block33CoordinatesPrefix76 case6Block33CoordChunk19

theorem case6Block33CacheLength :
    (case6LookupBlock case6BlockCache 33).length = 77 := by decide

theorem case6BlockChunk33 : case6RangeCheck case6BlockOk 33 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 33 case6Block33CacheLength case6Block33Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block34FastCheck : case6BlockOk 34 = true :=
  case6FastBlock_sound 34 (by decide +kernel)

theorem case6Block34CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 4 = true :=
  case6Coordinates_of_block 34 0 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 34) 4 4 = true :=
  case6Coordinates_of_block 34 4 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 34) 8 4 = true :=
  case6Coordinates_of_block 34 8 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 34) 12 4 = true :=
  case6Coordinates_of_block 34 12 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 34) 16 4 = true :=
  case6Coordinates_of_block 34 16 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 34) 20 4 = true :=
  case6Coordinates_of_block 34 20 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 34) 24 4 = true :=
  case6Coordinates_of_block 34 24 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 34) 28 4 = true :=
  case6Coordinates_of_block 34 28 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 34) 32 4 = true :=
  case6Coordinates_of_block 34 32 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 34) 36 4 = true :=
  case6Coordinates_of_block 34 36 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 34) 40 4 = true :=
  case6Coordinates_of_block 34 40 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 34) 44 4 = true :=
  case6Coordinates_of_block 34 44 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 34) 48 4 = true :=
  case6Coordinates_of_block 34 48 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 34) 52 4 = true :=
  case6Coordinates_of_block 34 52 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 34) 56 4 = true :=
  case6Coordinates_of_block 34 56 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 34) 60 4 = true :=
  case6Coordinates_of_block 34 60 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 34) 64 4 = true :=
  case6Coordinates_of_block 34 64 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 34) 68 4 = true :=
  case6Coordinates_of_block 34 68 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 34) 72 4 = true :=
  case6Coordinates_of_block 34 72 4 case6Block34FastCheck (by decide)

theorem case6Block34CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 34) 76 1 = true :=
  case6Coordinates_of_block 34 76 1 case6Block34FastCheck (by decide)

theorem case6Block34CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 4 4 case6Block34CoordChunk0 case6Block34CoordChunk1

theorem case6Block34CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 8 4 case6Block34CoordinatesPrefix8 case6Block34CoordChunk2

theorem case6Block34CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 12 4 case6Block34CoordinatesPrefix12 case6Block34CoordChunk3

theorem case6Block34CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 16 4 case6Block34CoordinatesPrefix16 case6Block34CoordChunk4

theorem case6Block34CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 20 4 case6Block34CoordinatesPrefix20 case6Block34CoordChunk5

theorem case6Block34CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 24 4 case6Block34CoordinatesPrefix24 case6Block34CoordChunk6

theorem case6Block34CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 28 4 case6Block34CoordinatesPrefix28 case6Block34CoordChunk7

theorem case6Block34CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 32 4 case6Block34CoordinatesPrefix32 case6Block34CoordChunk8

theorem case6Block34CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 36 4 case6Block34CoordinatesPrefix36 case6Block34CoordChunk9

theorem case6Block34CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 40 4 case6Block34CoordinatesPrefix40 case6Block34CoordChunk10

theorem case6Block34CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 44 4 case6Block34CoordinatesPrefix44 case6Block34CoordChunk11

theorem case6Block34CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 48 4 case6Block34CoordinatesPrefix48 case6Block34CoordChunk12

theorem case6Block34CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 52 4 case6Block34CoordinatesPrefix52 case6Block34CoordChunk13

theorem case6Block34CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 56 4 case6Block34CoordinatesPrefix56 case6Block34CoordChunk14

theorem case6Block34CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 60 4 case6Block34CoordinatesPrefix60 case6Block34CoordChunk15

theorem case6Block34CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 64 4 case6Block34CoordinatesPrefix64 case6Block34CoordChunk16

theorem case6Block34CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 68 4 case6Block34CoordinatesPrefix68 case6Block34CoordChunk17

theorem case6Block34CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 72 4 case6Block34CoordinatesPrefix72 case6Block34CoordChunk18

theorem case6Block34Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 34) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 34) 0 76 1 case6Block34CoordinatesPrefix76 case6Block34CoordChunk19

theorem case6Block34CacheLength :
    (case6LookupBlock case6BlockCache 34).length = 77 := by decide

theorem case6BlockChunk34 : case6RangeCheck case6BlockOk 34 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 34 case6Block34CacheLength case6Block34Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block35FastCheck : case6BlockOk 35 = true :=
  case6FastBlock_sound 35 (by decide +kernel)

theorem case6Block35CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 4 = true :=
  case6Coordinates_of_block 35 0 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 35) 4 4 = true :=
  case6Coordinates_of_block 35 4 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 35) 8 4 = true :=
  case6Coordinates_of_block 35 8 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 35) 12 4 = true :=
  case6Coordinates_of_block 35 12 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 35) 16 4 = true :=
  case6Coordinates_of_block 35 16 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 35) 20 4 = true :=
  case6Coordinates_of_block 35 20 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 35) 24 4 = true :=
  case6Coordinates_of_block 35 24 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 35) 28 4 = true :=
  case6Coordinates_of_block 35 28 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 35) 32 4 = true :=
  case6Coordinates_of_block 35 32 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 35) 36 4 = true :=
  case6Coordinates_of_block 35 36 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 35) 40 4 = true :=
  case6Coordinates_of_block 35 40 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 35) 44 4 = true :=
  case6Coordinates_of_block 35 44 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 35) 48 4 = true :=
  case6Coordinates_of_block 35 48 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 35) 52 4 = true :=
  case6Coordinates_of_block 35 52 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 35) 56 4 = true :=
  case6Coordinates_of_block 35 56 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 35) 60 4 = true :=
  case6Coordinates_of_block 35 60 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 35) 64 4 = true :=
  case6Coordinates_of_block 35 64 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 35) 68 4 = true :=
  case6Coordinates_of_block 35 68 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 35) 72 4 = true :=
  case6Coordinates_of_block 35 72 4 case6Block35FastCheck (by decide)

theorem case6Block35CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 35) 76 1 = true :=
  case6Coordinates_of_block 35 76 1 case6Block35FastCheck (by decide)

theorem case6Block35CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 4 4 case6Block35CoordChunk0 case6Block35CoordChunk1

theorem case6Block35CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 8 4 case6Block35CoordinatesPrefix8 case6Block35CoordChunk2

theorem case6Block35CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 12 4 case6Block35CoordinatesPrefix12 case6Block35CoordChunk3

theorem case6Block35CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 16 4 case6Block35CoordinatesPrefix16 case6Block35CoordChunk4

theorem case6Block35CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 20 4 case6Block35CoordinatesPrefix20 case6Block35CoordChunk5

theorem case6Block35CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 24 4 case6Block35CoordinatesPrefix24 case6Block35CoordChunk6

theorem case6Block35CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 28 4 case6Block35CoordinatesPrefix28 case6Block35CoordChunk7

theorem case6Block35CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 32 4 case6Block35CoordinatesPrefix32 case6Block35CoordChunk8

theorem case6Block35CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 36 4 case6Block35CoordinatesPrefix36 case6Block35CoordChunk9

theorem case6Block35CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 40 4 case6Block35CoordinatesPrefix40 case6Block35CoordChunk10

theorem case6Block35CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 44 4 case6Block35CoordinatesPrefix44 case6Block35CoordChunk11

theorem case6Block35CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 48 4 case6Block35CoordinatesPrefix48 case6Block35CoordChunk12

theorem case6Block35CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 52 4 case6Block35CoordinatesPrefix52 case6Block35CoordChunk13

theorem case6Block35CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 56 4 case6Block35CoordinatesPrefix56 case6Block35CoordChunk14

theorem case6Block35CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 60 4 case6Block35CoordinatesPrefix60 case6Block35CoordChunk15

theorem case6Block35CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 64 4 case6Block35CoordinatesPrefix64 case6Block35CoordChunk16

theorem case6Block35CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 68 4 case6Block35CoordinatesPrefix68 case6Block35CoordChunk17

theorem case6Block35CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 72 4 case6Block35CoordinatesPrefix72 case6Block35CoordChunk18

theorem case6Block35Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 35) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 35) 0 76 1 case6Block35CoordinatesPrefix76 case6Block35CoordChunk19

theorem case6Block35CacheLength :
    (case6LookupBlock case6BlockCache 35).length = 77 := by decide

theorem case6BlockChunk35 : case6RangeCheck case6BlockOk 35 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 35 case6Block35CacheLength case6Block35Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block36FastCheck : case6BlockOk 36 = true :=
  case6FastBlock_sound 36 (by decide +kernel)

theorem case6Block36CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 4 = true :=
  case6Coordinates_of_block 36 0 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 36) 4 4 = true :=
  case6Coordinates_of_block 36 4 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 36) 8 4 = true :=
  case6Coordinates_of_block 36 8 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 36) 12 4 = true :=
  case6Coordinates_of_block 36 12 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 36) 16 4 = true :=
  case6Coordinates_of_block 36 16 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 36) 20 4 = true :=
  case6Coordinates_of_block 36 20 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 36) 24 4 = true :=
  case6Coordinates_of_block 36 24 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 36) 28 4 = true :=
  case6Coordinates_of_block 36 28 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 36) 32 4 = true :=
  case6Coordinates_of_block 36 32 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 36) 36 4 = true :=
  case6Coordinates_of_block 36 36 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 36) 40 4 = true :=
  case6Coordinates_of_block 36 40 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 36) 44 4 = true :=
  case6Coordinates_of_block 36 44 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 36) 48 4 = true :=
  case6Coordinates_of_block 36 48 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 36) 52 4 = true :=
  case6Coordinates_of_block 36 52 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 36) 56 4 = true :=
  case6Coordinates_of_block 36 56 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 36) 60 4 = true :=
  case6Coordinates_of_block 36 60 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 36) 64 4 = true :=
  case6Coordinates_of_block 36 64 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 36) 68 4 = true :=
  case6Coordinates_of_block 36 68 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 36) 72 4 = true :=
  case6Coordinates_of_block 36 72 4 case6Block36FastCheck (by decide)

theorem case6Block36CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 36) 76 1 = true :=
  case6Coordinates_of_block 36 76 1 case6Block36FastCheck (by decide)

theorem case6Block36CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 4 4 case6Block36CoordChunk0 case6Block36CoordChunk1

theorem case6Block36CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 8 4 case6Block36CoordinatesPrefix8 case6Block36CoordChunk2

theorem case6Block36CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 12 4 case6Block36CoordinatesPrefix12 case6Block36CoordChunk3

theorem case6Block36CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 16 4 case6Block36CoordinatesPrefix16 case6Block36CoordChunk4

theorem case6Block36CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 20 4 case6Block36CoordinatesPrefix20 case6Block36CoordChunk5

theorem case6Block36CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 24 4 case6Block36CoordinatesPrefix24 case6Block36CoordChunk6

theorem case6Block36CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 28 4 case6Block36CoordinatesPrefix28 case6Block36CoordChunk7

theorem case6Block36CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 32 4 case6Block36CoordinatesPrefix32 case6Block36CoordChunk8

theorem case6Block36CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 36 4 case6Block36CoordinatesPrefix36 case6Block36CoordChunk9

theorem case6Block36CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 40 4 case6Block36CoordinatesPrefix40 case6Block36CoordChunk10

theorem case6Block36CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 44 4 case6Block36CoordinatesPrefix44 case6Block36CoordChunk11

theorem case6Block36CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 48 4 case6Block36CoordinatesPrefix48 case6Block36CoordChunk12

theorem case6Block36CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 52 4 case6Block36CoordinatesPrefix52 case6Block36CoordChunk13

theorem case6Block36CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 56 4 case6Block36CoordinatesPrefix56 case6Block36CoordChunk14

theorem case6Block36CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 60 4 case6Block36CoordinatesPrefix60 case6Block36CoordChunk15

theorem case6Block36CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 64 4 case6Block36CoordinatesPrefix64 case6Block36CoordChunk16

theorem case6Block36CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 68 4 case6Block36CoordinatesPrefix68 case6Block36CoordChunk17

theorem case6Block36CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 72 4 case6Block36CoordinatesPrefix72 case6Block36CoordChunk18

theorem case6Block36Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 36) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 36) 0 76 1 case6Block36CoordinatesPrefix76 case6Block36CoordChunk19

theorem case6Block36CacheLength :
    (case6LookupBlock case6BlockCache 36).length = 77 := by decide

theorem case6BlockChunk36 : case6RangeCheck case6BlockOk 36 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 36 case6Block36CacheLength case6Block36Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block37FastCheck : case6BlockOk 37 = true :=
  case6FastBlock_sound 37 (by decide +kernel)

theorem case6Block37CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 4 = true :=
  case6Coordinates_of_block 37 0 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 37) 4 4 = true :=
  case6Coordinates_of_block 37 4 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 37) 8 4 = true :=
  case6Coordinates_of_block 37 8 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 37) 12 4 = true :=
  case6Coordinates_of_block 37 12 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 37) 16 4 = true :=
  case6Coordinates_of_block 37 16 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 37) 20 4 = true :=
  case6Coordinates_of_block 37 20 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 37) 24 4 = true :=
  case6Coordinates_of_block 37 24 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 37) 28 4 = true :=
  case6Coordinates_of_block 37 28 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 37) 32 4 = true :=
  case6Coordinates_of_block 37 32 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 37) 36 4 = true :=
  case6Coordinates_of_block 37 36 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 37) 40 4 = true :=
  case6Coordinates_of_block 37 40 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 37) 44 4 = true :=
  case6Coordinates_of_block 37 44 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 37) 48 4 = true :=
  case6Coordinates_of_block 37 48 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 37) 52 4 = true :=
  case6Coordinates_of_block 37 52 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 37) 56 4 = true :=
  case6Coordinates_of_block 37 56 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 37) 60 4 = true :=
  case6Coordinates_of_block 37 60 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 37) 64 4 = true :=
  case6Coordinates_of_block 37 64 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 37) 68 4 = true :=
  case6Coordinates_of_block 37 68 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 37) 72 4 = true :=
  case6Coordinates_of_block 37 72 4 case6Block37FastCheck (by decide)

theorem case6Block37CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 37) 76 1 = true :=
  case6Coordinates_of_block 37 76 1 case6Block37FastCheck (by decide)

theorem case6Block37CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 4 4 case6Block37CoordChunk0 case6Block37CoordChunk1

theorem case6Block37CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 8 4 case6Block37CoordinatesPrefix8 case6Block37CoordChunk2

theorem case6Block37CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 12 4 case6Block37CoordinatesPrefix12 case6Block37CoordChunk3

theorem case6Block37CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 16 4 case6Block37CoordinatesPrefix16 case6Block37CoordChunk4

theorem case6Block37CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 20 4 case6Block37CoordinatesPrefix20 case6Block37CoordChunk5

theorem case6Block37CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 24 4 case6Block37CoordinatesPrefix24 case6Block37CoordChunk6

theorem case6Block37CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 28 4 case6Block37CoordinatesPrefix28 case6Block37CoordChunk7

theorem case6Block37CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 32 4 case6Block37CoordinatesPrefix32 case6Block37CoordChunk8

theorem case6Block37CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 36 4 case6Block37CoordinatesPrefix36 case6Block37CoordChunk9

theorem case6Block37CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 40 4 case6Block37CoordinatesPrefix40 case6Block37CoordChunk10

theorem case6Block37CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 44 4 case6Block37CoordinatesPrefix44 case6Block37CoordChunk11

theorem case6Block37CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 48 4 case6Block37CoordinatesPrefix48 case6Block37CoordChunk12

theorem case6Block37CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 52 4 case6Block37CoordinatesPrefix52 case6Block37CoordChunk13

theorem case6Block37CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 56 4 case6Block37CoordinatesPrefix56 case6Block37CoordChunk14

theorem case6Block37CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 60 4 case6Block37CoordinatesPrefix60 case6Block37CoordChunk15

theorem case6Block37CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 64 4 case6Block37CoordinatesPrefix64 case6Block37CoordChunk16

theorem case6Block37CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 68 4 case6Block37CoordinatesPrefix68 case6Block37CoordChunk17

theorem case6Block37CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 72 4 case6Block37CoordinatesPrefix72 case6Block37CoordChunk18

theorem case6Block37Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 37) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 37) 0 76 1 case6Block37CoordinatesPrefix76 case6Block37CoordChunk19

theorem case6Block37CacheLength :
    (case6LookupBlock case6BlockCache 37).length = 77 := by decide

theorem case6BlockChunk37 : case6RangeCheck case6BlockOk 37 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 37 case6Block37CacheLength case6Block37Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block38FastCheck : case6BlockOk 38 = true :=
  case6FastBlock_sound 38 (by decide +kernel)

theorem case6Block38CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 4 = true :=
  case6Coordinates_of_block 38 0 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 38) 4 4 = true :=
  case6Coordinates_of_block 38 4 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 38) 8 4 = true :=
  case6Coordinates_of_block 38 8 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 38) 12 4 = true :=
  case6Coordinates_of_block 38 12 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 38) 16 4 = true :=
  case6Coordinates_of_block 38 16 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 38) 20 4 = true :=
  case6Coordinates_of_block 38 20 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 38) 24 4 = true :=
  case6Coordinates_of_block 38 24 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 38) 28 4 = true :=
  case6Coordinates_of_block 38 28 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 38) 32 4 = true :=
  case6Coordinates_of_block 38 32 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 38) 36 4 = true :=
  case6Coordinates_of_block 38 36 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 38) 40 4 = true :=
  case6Coordinates_of_block 38 40 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 38) 44 4 = true :=
  case6Coordinates_of_block 38 44 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 38) 48 4 = true :=
  case6Coordinates_of_block 38 48 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 38) 52 4 = true :=
  case6Coordinates_of_block 38 52 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 38) 56 4 = true :=
  case6Coordinates_of_block 38 56 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 38) 60 4 = true :=
  case6Coordinates_of_block 38 60 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 38) 64 4 = true :=
  case6Coordinates_of_block 38 64 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 38) 68 4 = true :=
  case6Coordinates_of_block 38 68 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 38) 72 4 = true :=
  case6Coordinates_of_block 38 72 4 case6Block38FastCheck (by decide)

theorem case6Block38CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 38) 76 1 = true :=
  case6Coordinates_of_block 38 76 1 case6Block38FastCheck (by decide)

theorem case6Block38CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 4 4 case6Block38CoordChunk0 case6Block38CoordChunk1

theorem case6Block38CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 8 4 case6Block38CoordinatesPrefix8 case6Block38CoordChunk2

theorem case6Block38CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 12 4 case6Block38CoordinatesPrefix12 case6Block38CoordChunk3

theorem case6Block38CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 16 4 case6Block38CoordinatesPrefix16 case6Block38CoordChunk4

theorem case6Block38CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 20 4 case6Block38CoordinatesPrefix20 case6Block38CoordChunk5

theorem case6Block38CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 24 4 case6Block38CoordinatesPrefix24 case6Block38CoordChunk6

theorem case6Block38CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 28 4 case6Block38CoordinatesPrefix28 case6Block38CoordChunk7

theorem case6Block38CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 32 4 case6Block38CoordinatesPrefix32 case6Block38CoordChunk8

theorem case6Block38CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 36 4 case6Block38CoordinatesPrefix36 case6Block38CoordChunk9

theorem case6Block38CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 40 4 case6Block38CoordinatesPrefix40 case6Block38CoordChunk10

theorem case6Block38CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 44 4 case6Block38CoordinatesPrefix44 case6Block38CoordChunk11

theorem case6Block38CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 48 4 case6Block38CoordinatesPrefix48 case6Block38CoordChunk12

theorem case6Block38CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 52 4 case6Block38CoordinatesPrefix52 case6Block38CoordChunk13

theorem case6Block38CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 56 4 case6Block38CoordinatesPrefix56 case6Block38CoordChunk14

theorem case6Block38CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 60 4 case6Block38CoordinatesPrefix60 case6Block38CoordChunk15

theorem case6Block38CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 64 4 case6Block38CoordinatesPrefix64 case6Block38CoordChunk16

theorem case6Block38CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 68 4 case6Block38CoordinatesPrefix68 case6Block38CoordChunk17

theorem case6Block38CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 72 4 case6Block38CoordinatesPrefix72 case6Block38CoordChunk18

theorem case6Block38Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 38) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 38) 0 76 1 case6Block38CoordinatesPrefix76 case6Block38CoordChunk19

theorem case6Block38CacheLength :
    (case6LookupBlock case6BlockCache 38).length = 77 := by decide

theorem case6BlockChunk38 : case6RangeCheck case6BlockOk 38 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 38 case6Block38CacheLength case6Block38Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block39FastCheck : case6BlockOk 39 = true :=
  case6FastBlock_sound 39 (by decide +kernel)

theorem case6Block39CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 4 = true :=
  case6Coordinates_of_block 39 0 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 39) 4 4 = true :=
  case6Coordinates_of_block 39 4 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 39) 8 4 = true :=
  case6Coordinates_of_block 39 8 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 39) 12 4 = true :=
  case6Coordinates_of_block 39 12 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 39) 16 4 = true :=
  case6Coordinates_of_block 39 16 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 39) 20 4 = true :=
  case6Coordinates_of_block 39 20 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 39) 24 4 = true :=
  case6Coordinates_of_block 39 24 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 39) 28 4 = true :=
  case6Coordinates_of_block 39 28 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 39) 32 4 = true :=
  case6Coordinates_of_block 39 32 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 39) 36 4 = true :=
  case6Coordinates_of_block 39 36 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 39) 40 4 = true :=
  case6Coordinates_of_block 39 40 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 39) 44 4 = true :=
  case6Coordinates_of_block 39 44 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 39) 48 4 = true :=
  case6Coordinates_of_block 39 48 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 39) 52 4 = true :=
  case6Coordinates_of_block 39 52 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 39) 56 4 = true :=
  case6Coordinates_of_block 39 56 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 39) 60 4 = true :=
  case6Coordinates_of_block 39 60 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 39) 64 4 = true :=
  case6Coordinates_of_block 39 64 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 39) 68 4 = true :=
  case6Coordinates_of_block 39 68 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 39) 72 4 = true :=
  case6Coordinates_of_block 39 72 4 case6Block39FastCheck (by decide)

theorem case6Block39CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 39) 76 1 = true :=
  case6Coordinates_of_block 39 76 1 case6Block39FastCheck (by decide)

theorem case6Block39CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 4 4 case6Block39CoordChunk0 case6Block39CoordChunk1

theorem case6Block39CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 8 4 case6Block39CoordinatesPrefix8 case6Block39CoordChunk2

theorem case6Block39CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 12 4 case6Block39CoordinatesPrefix12 case6Block39CoordChunk3

theorem case6Block39CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 16 4 case6Block39CoordinatesPrefix16 case6Block39CoordChunk4

theorem case6Block39CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 20 4 case6Block39CoordinatesPrefix20 case6Block39CoordChunk5

theorem case6Block39CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 24 4 case6Block39CoordinatesPrefix24 case6Block39CoordChunk6

theorem case6Block39CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 28 4 case6Block39CoordinatesPrefix28 case6Block39CoordChunk7

theorem case6Block39CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 32 4 case6Block39CoordinatesPrefix32 case6Block39CoordChunk8

theorem case6Block39CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 36 4 case6Block39CoordinatesPrefix36 case6Block39CoordChunk9

theorem case6Block39CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 40 4 case6Block39CoordinatesPrefix40 case6Block39CoordChunk10

theorem case6Block39CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 44 4 case6Block39CoordinatesPrefix44 case6Block39CoordChunk11

theorem case6Block39CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 48 4 case6Block39CoordinatesPrefix48 case6Block39CoordChunk12

theorem case6Block39CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 52 4 case6Block39CoordinatesPrefix52 case6Block39CoordChunk13

theorem case6Block39CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 56 4 case6Block39CoordinatesPrefix56 case6Block39CoordChunk14

theorem case6Block39CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 60 4 case6Block39CoordinatesPrefix60 case6Block39CoordChunk15

theorem case6Block39CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 64 4 case6Block39CoordinatesPrefix64 case6Block39CoordChunk16

theorem case6Block39CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 68 4 case6Block39CoordinatesPrefix68 case6Block39CoordChunk17

theorem case6Block39CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 72 4 case6Block39CoordinatesPrefix72 case6Block39CoordChunk18

theorem case6Block39Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 39) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 39) 0 76 1 case6Block39CoordinatesPrefix76 case6Block39CoordChunk19

theorem case6Block39CacheLength :
    (case6LookupBlock case6BlockCache 39).length = 77 := by decide

theorem case6BlockChunk39 : case6RangeCheck case6BlockOk 39 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 39 case6Block39CacheLength case6Block39Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block40FastCheck : case6BlockOk 40 = true :=
  case6FastBlock_sound 40 (by decide +kernel)

theorem case6Block40CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 4 = true :=
  case6Coordinates_of_block 40 0 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 40) 4 4 = true :=
  case6Coordinates_of_block 40 4 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 40) 8 4 = true :=
  case6Coordinates_of_block 40 8 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 40) 12 4 = true :=
  case6Coordinates_of_block 40 12 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 40) 16 4 = true :=
  case6Coordinates_of_block 40 16 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 40) 20 4 = true :=
  case6Coordinates_of_block 40 20 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 40) 24 4 = true :=
  case6Coordinates_of_block 40 24 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 40) 28 4 = true :=
  case6Coordinates_of_block 40 28 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 40) 32 4 = true :=
  case6Coordinates_of_block 40 32 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 40) 36 4 = true :=
  case6Coordinates_of_block 40 36 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 40) 40 4 = true :=
  case6Coordinates_of_block 40 40 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 40) 44 4 = true :=
  case6Coordinates_of_block 40 44 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 40) 48 4 = true :=
  case6Coordinates_of_block 40 48 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 40) 52 4 = true :=
  case6Coordinates_of_block 40 52 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 40) 56 4 = true :=
  case6Coordinates_of_block 40 56 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 40) 60 4 = true :=
  case6Coordinates_of_block 40 60 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 40) 64 4 = true :=
  case6Coordinates_of_block 40 64 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 40) 68 4 = true :=
  case6Coordinates_of_block 40 68 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 40) 72 4 = true :=
  case6Coordinates_of_block 40 72 4 case6Block40FastCheck (by decide)

theorem case6Block40CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 40) 76 1 = true :=
  case6Coordinates_of_block 40 76 1 case6Block40FastCheck (by decide)

theorem case6Block40CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 4 4 case6Block40CoordChunk0 case6Block40CoordChunk1

theorem case6Block40CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 8 4 case6Block40CoordinatesPrefix8 case6Block40CoordChunk2

theorem case6Block40CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 12 4 case6Block40CoordinatesPrefix12 case6Block40CoordChunk3

theorem case6Block40CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 16 4 case6Block40CoordinatesPrefix16 case6Block40CoordChunk4

theorem case6Block40CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 20 4 case6Block40CoordinatesPrefix20 case6Block40CoordChunk5

theorem case6Block40CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 24 4 case6Block40CoordinatesPrefix24 case6Block40CoordChunk6

theorem case6Block40CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 28 4 case6Block40CoordinatesPrefix28 case6Block40CoordChunk7

theorem case6Block40CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 32 4 case6Block40CoordinatesPrefix32 case6Block40CoordChunk8

theorem case6Block40CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 36 4 case6Block40CoordinatesPrefix36 case6Block40CoordChunk9

theorem case6Block40CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 40 4 case6Block40CoordinatesPrefix40 case6Block40CoordChunk10

theorem case6Block40CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 44 4 case6Block40CoordinatesPrefix44 case6Block40CoordChunk11

theorem case6Block40CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 48 4 case6Block40CoordinatesPrefix48 case6Block40CoordChunk12

theorem case6Block40CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 52 4 case6Block40CoordinatesPrefix52 case6Block40CoordChunk13

theorem case6Block40CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 56 4 case6Block40CoordinatesPrefix56 case6Block40CoordChunk14

theorem case6Block40CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 60 4 case6Block40CoordinatesPrefix60 case6Block40CoordChunk15

theorem case6Block40CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 64 4 case6Block40CoordinatesPrefix64 case6Block40CoordChunk16

theorem case6Block40CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 68 4 case6Block40CoordinatesPrefix68 case6Block40CoordChunk17

theorem case6Block40CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 72 4 case6Block40CoordinatesPrefix72 case6Block40CoordChunk18

theorem case6Block40Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 40) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 40) 0 76 1 case6Block40CoordinatesPrefix76 case6Block40CoordChunk19

theorem case6Block40CacheLength :
    (case6LookupBlock case6BlockCache 40).length = 77 := by decide

theorem case6BlockChunk40 : case6RangeCheck case6BlockOk 40 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 40 case6Block40CacheLength case6Block40Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block41FastCheck : case6BlockOk 41 = true :=
  case6FastBlock_sound 41 (by decide +kernel)

theorem case6Block41CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 4 = true :=
  case6Coordinates_of_block 41 0 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 41) 4 4 = true :=
  case6Coordinates_of_block 41 4 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 41) 8 4 = true :=
  case6Coordinates_of_block 41 8 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 41) 12 4 = true :=
  case6Coordinates_of_block 41 12 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 41) 16 4 = true :=
  case6Coordinates_of_block 41 16 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 41) 20 4 = true :=
  case6Coordinates_of_block 41 20 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 41) 24 4 = true :=
  case6Coordinates_of_block 41 24 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 41) 28 4 = true :=
  case6Coordinates_of_block 41 28 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 41) 32 4 = true :=
  case6Coordinates_of_block 41 32 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 41) 36 4 = true :=
  case6Coordinates_of_block 41 36 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 41) 40 4 = true :=
  case6Coordinates_of_block 41 40 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 41) 44 4 = true :=
  case6Coordinates_of_block 41 44 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 41) 48 4 = true :=
  case6Coordinates_of_block 41 48 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 41) 52 4 = true :=
  case6Coordinates_of_block 41 52 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 41) 56 4 = true :=
  case6Coordinates_of_block 41 56 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 41) 60 4 = true :=
  case6Coordinates_of_block 41 60 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 41) 64 4 = true :=
  case6Coordinates_of_block 41 64 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 41) 68 4 = true :=
  case6Coordinates_of_block 41 68 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 41) 72 4 = true :=
  case6Coordinates_of_block 41 72 4 case6Block41FastCheck (by decide)

theorem case6Block41CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 41) 76 1 = true :=
  case6Coordinates_of_block 41 76 1 case6Block41FastCheck (by decide)

theorem case6Block41CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 4 4 case6Block41CoordChunk0 case6Block41CoordChunk1

theorem case6Block41CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 8 4 case6Block41CoordinatesPrefix8 case6Block41CoordChunk2

theorem case6Block41CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 12 4 case6Block41CoordinatesPrefix12 case6Block41CoordChunk3

theorem case6Block41CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 16 4 case6Block41CoordinatesPrefix16 case6Block41CoordChunk4

theorem case6Block41CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 20 4 case6Block41CoordinatesPrefix20 case6Block41CoordChunk5

theorem case6Block41CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 24 4 case6Block41CoordinatesPrefix24 case6Block41CoordChunk6

theorem case6Block41CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 28 4 case6Block41CoordinatesPrefix28 case6Block41CoordChunk7

theorem case6Block41CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 32 4 case6Block41CoordinatesPrefix32 case6Block41CoordChunk8

theorem case6Block41CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 36 4 case6Block41CoordinatesPrefix36 case6Block41CoordChunk9

theorem case6Block41CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 40 4 case6Block41CoordinatesPrefix40 case6Block41CoordChunk10

theorem case6Block41CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 44 4 case6Block41CoordinatesPrefix44 case6Block41CoordChunk11

theorem case6Block41CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 48 4 case6Block41CoordinatesPrefix48 case6Block41CoordChunk12

theorem case6Block41CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 52 4 case6Block41CoordinatesPrefix52 case6Block41CoordChunk13

theorem case6Block41CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 56 4 case6Block41CoordinatesPrefix56 case6Block41CoordChunk14

theorem case6Block41CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 60 4 case6Block41CoordinatesPrefix60 case6Block41CoordChunk15

theorem case6Block41CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 64 4 case6Block41CoordinatesPrefix64 case6Block41CoordChunk16

theorem case6Block41CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 68 4 case6Block41CoordinatesPrefix68 case6Block41CoordChunk17

theorem case6Block41CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 72 4 case6Block41CoordinatesPrefix72 case6Block41CoordChunk18

theorem case6Block41Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 41) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 41) 0 76 1 case6Block41CoordinatesPrefix76 case6Block41CoordChunk19

theorem case6Block41CacheLength :
    (case6LookupBlock case6BlockCache 41).length = 77 := by decide

theorem case6BlockChunk41 : case6RangeCheck case6BlockOk 41 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 41 case6Block41CacheLength case6Block41Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block42FastCheck : case6BlockOk 42 = true :=
  case6FastBlock_sound 42 (by decide +kernel)

theorem case6Block42CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 4 = true :=
  case6Coordinates_of_block 42 0 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 42) 4 4 = true :=
  case6Coordinates_of_block 42 4 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 42) 8 4 = true :=
  case6Coordinates_of_block 42 8 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 42) 12 4 = true :=
  case6Coordinates_of_block 42 12 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 42) 16 4 = true :=
  case6Coordinates_of_block 42 16 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 42) 20 4 = true :=
  case6Coordinates_of_block 42 20 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 42) 24 4 = true :=
  case6Coordinates_of_block 42 24 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 42) 28 4 = true :=
  case6Coordinates_of_block 42 28 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 42) 32 4 = true :=
  case6Coordinates_of_block 42 32 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 42) 36 4 = true :=
  case6Coordinates_of_block 42 36 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 42) 40 4 = true :=
  case6Coordinates_of_block 42 40 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 42) 44 4 = true :=
  case6Coordinates_of_block 42 44 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 42) 48 4 = true :=
  case6Coordinates_of_block 42 48 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 42) 52 4 = true :=
  case6Coordinates_of_block 42 52 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 42) 56 4 = true :=
  case6Coordinates_of_block 42 56 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 42) 60 4 = true :=
  case6Coordinates_of_block 42 60 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 42) 64 4 = true :=
  case6Coordinates_of_block 42 64 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 42) 68 4 = true :=
  case6Coordinates_of_block 42 68 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 42) 72 4 = true :=
  case6Coordinates_of_block 42 72 4 case6Block42FastCheck (by decide)

theorem case6Block42CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 42) 76 1 = true :=
  case6Coordinates_of_block 42 76 1 case6Block42FastCheck (by decide)

theorem case6Block42CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 4 4 case6Block42CoordChunk0 case6Block42CoordChunk1

theorem case6Block42CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 8 4 case6Block42CoordinatesPrefix8 case6Block42CoordChunk2

theorem case6Block42CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 12 4 case6Block42CoordinatesPrefix12 case6Block42CoordChunk3

theorem case6Block42CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 16 4 case6Block42CoordinatesPrefix16 case6Block42CoordChunk4

theorem case6Block42CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 20 4 case6Block42CoordinatesPrefix20 case6Block42CoordChunk5

theorem case6Block42CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 24 4 case6Block42CoordinatesPrefix24 case6Block42CoordChunk6

theorem case6Block42CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 28 4 case6Block42CoordinatesPrefix28 case6Block42CoordChunk7

theorem case6Block42CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 32 4 case6Block42CoordinatesPrefix32 case6Block42CoordChunk8

theorem case6Block42CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 36 4 case6Block42CoordinatesPrefix36 case6Block42CoordChunk9

theorem case6Block42CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 40 4 case6Block42CoordinatesPrefix40 case6Block42CoordChunk10

theorem case6Block42CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 44 4 case6Block42CoordinatesPrefix44 case6Block42CoordChunk11

theorem case6Block42CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 48 4 case6Block42CoordinatesPrefix48 case6Block42CoordChunk12

theorem case6Block42CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 52 4 case6Block42CoordinatesPrefix52 case6Block42CoordChunk13

theorem case6Block42CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 56 4 case6Block42CoordinatesPrefix56 case6Block42CoordChunk14

theorem case6Block42CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 60 4 case6Block42CoordinatesPrefix60 case6Block42CoordChunk15

theorem case6Block42CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 64 4 case6Block42CoordinatesPrefix64 case6Block42CoordChunk16

theorem case6Block42CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 68 4 case6Block42CoordinatesPrefix68 case6Block42CoordChunk17

theorem case6Block42CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 72 4 case6Block42CoordinatesPrefix72 case6Block42CoordChunk18

theorem case6Block42Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 42) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 42) 0 76 1 case6Block42CoordinatesPrefix76 case6Block42CoordChunk19

theorem case6Block42CacheLength :
    (case6LookupBlock case6BlockCache 42).length = 77 := by decide

theorem case6BlockChunk42 : case6RangeCheck case6BlockOk 42 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 42 case6Block42CacheLength case6Block42Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block43FastCheck : case6BlockOk 43 = true :=
  case6FastBlock_sound 43 (by decide +kernel)

theorem case6Block43CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 4 = true :=
  case6Coordinates_of_block 43 0 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 43) 4 4 = true :=
  case6Coordinates_of_block 43 4 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 43) 8 4 = true :=
  case6Coordinates_of_block 43 8 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 43) 12 4 = true :=
  case6Coordinates_of_block 43 12 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 43) 16 4 = true :=
  case6Coordinates_of_block 43 16 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 43) 20 4 = true :=
  case6Coordinates_of_block 43 20 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 43) 24 4 = true :=
  case6Coordinates_of_block 43 24 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 43) 28 4 = true :=
  case6Coordinates_of_block 43 28 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 43) 32 4 = true :=
  case6Coordinates_of_block 43 32 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 43) 36 4 = true :=
  case6Coordinates_of_block 43 36 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 43) 40 4 = true :=
  case6Coordinates_of_block 43 40 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 43) 44 4 = true :=
  case6Coordinates_of_block 43 44 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 43) 48 4 = true :=
  case6Coordinates_of_block 43 48 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 43) 52 4 = true :=
  case6Coordinates_of_block 43 52 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 43) 56 4 = true :=
  case6Coordinates_of_block 43 56 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 43) 60 4 = true :=
  case6Coordinates_of_block 43 60 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 43) 64 4 = true :=
  case6Coordinates_of_block 43 64 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 43) 68 4 = true :=
  case6Coordinates_of_block 43 68 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 43) 72 4 = true :=
  case6Coordinates_of_block 43 72 4 case6Block43FastCheck (by decide)

theorem case6Block43CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 43) 76 1 = true :=
  case6Coordinates_of_block 43 76 1 case6Block43FastCheck (by decide)

theorem case6Block43CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 4 4 case6Block43CoordChunk0 case6Block43CoordChunk1

theorem case6Block43CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 8 4 case6Block43CoordinatesPrefix8 case6Block43CoordChunk2

theorem case6Block43CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 12 4 case6Block43CoordinatesPrefix12 case6Block43CoordChunk3

theorem case6Block43CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 16 4 case6Block43CoordinatesPrefix16 case6Block43CoordChunk4

theorem case6Block43CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 20 4 case6Block43CoordinatesPrefix20 case6Block43CoordChunk5

theorem case6Block43CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 24 4 case6Block43CoordinatesPrefix24 case6Block43CoordChunk6

theorem case6Block43CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 28 4 case6Block43CoordinatesPrefix28 case6Block43CoordChunk7

theorem case6Block43CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 32 4 case6Block43CoordinatesPrefix32 case6Block43CoordChunk8

theorem case6Block43CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 36 4 case6Block43CoordinatesPrefix36 case6Block43CoordChunk9

theorem case6Block43CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 40 4 case6Block43CoordinatesPrefix40 case6Block43CoordChunk10

theorem case6Block43CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 44 4 case6Block43CoordinatesPrefix44 case6Block43CoordChunk11

theorem case6Block43CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 48 4 case6Block43CoordinatesPrefix48 case6Block43CoordChunk12

theorem case6Block43CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 52 4 case6Block43CoordinatesPrefix52 case6Block43CoordChunk13

theorem case6Block43CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 56 4 case6Block43CoordinatesPrefix56 case6Block43CoordChunk14

theorem case6Block43CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 60 4 case6Block43CoordinatesPrefix60 case6Block43CoordChunk15

theorem case6Block43CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 64 4 case6Block43CoordinatesPrefix64 case6Block43CoordChunk16

theorem case6Block43CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 68 4 case6Block43CoordinatesPrefix68 case6Block43CoordChunk17

theorem case6Block43CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 72 4 case6Block43CoordinatesPrefix72 case6Block43CoordChunk18

theorem case6Block43Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 43) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 43) 0 76 1 case6Block43CoordinatesPrefix76 case6Block43CoordChunk19

theorem case6Block43CacheLength :
    (case6LookupBlock case6BlockCache 43).length = 77 := by decide

theorem case6BlockChunk43 : case6RangeCheck case6BlockOk 43 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 43 case6Block43CacheLength case6Block43Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block44FastCheck : case6BlockOk 44 = true :=
  case6FastBlock_sound 44 (by decide +kernel)

theorem case6Block44CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 4 = true :=
  case6Coordinates_of_block 44 0 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 44) 4 4 = true :=
  case6Coordinates_of_block 44 4 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 44) 8 4 = true :=
  case6Coordinates_of_block 44 8 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 44) 12 4 = true :=
  case6Coordinates_of_block 44 12 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 44) 16 4 = true :=
  case6Coordinates_of_block 44 16 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 44) 20 4 = true :=
  case6Coordinates_of_block 44 20 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 44) 24 4 = true :=
  case6Coordinates_of_block 44 24 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 44) 28 4 = true :=
  case6Coordinates_of_block 44 28 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 44) 32 4 = true :=
  case6Coordinates_of_block 44 32 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 44) 36 4 = true :=
  case6Coordinates_of_block 44 36 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 44) 40 4 = true :=
  case6Coordinates_of_block 44 40 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 44) 44 4 = true :=
  case6Coordinates_of_block 44 44 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 44) 48 4 = true :=
  case6Coordinates_of_block 44 48 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 44) 52 4 = true :=
  case6Coordinates_of_block 44 52 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 44) 56 4 = true :=
  case6Coordinates_of_block 44 56 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 44) 60 4 = true :=
  case6Coordinates_of_block 44 60 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 44) 64 4 = true :=
  case6Coordinates_of_block 44 64 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 44) 68 4 = true :=
  case6Coordinates_of_block 44 68 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 44) 72 4 = true :=
  case6Coordinates_of_block 44 72 4 case6Block44FastCheck (by decide)

theorem case6Block44CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 44) 76 1 = true :=
  case6Coordinates_of_block 44 76 1 case6Block44FastCheck (by decide)

theorem case6Block44CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 4 4 case6Block44CoordChunk0 case6Block44CoordChunk1

theorem case6Block44CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 8 4 case6Block44CoordinatesPrefix8 case6Block44CoordChunk2

theorem case6Block44CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 12 4 case6Block44CoordinatesPrefix12 case6Block44CoordChunk3

theorem case6Block44CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 16 4 case6Block44CoordinatesPrefix16 case6Block44CoordChunk4

theorem case6Block44CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 20 4 case6Block44CoordinatesPrefix20 case6Block44CoordChunk5

theorem case6Block44CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 24 4 case6Block44CoordinatesPrefix24 case6Block44CoordChunk6

theorem case6Block44CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 28 4 case6Block44CoordinatesPrefix28 case6Block44CoordChunk7

theorem case6Block44CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 32 4 case6Block44CoordinatesPrefix32 case6Block44CoordChunk8

theorem case6Block44CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 36 4 case6Block44CoordinatesPrefix36 case6Block44CoordChunk9

theorem case6Block44CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 40 4 case6Block44CoordinatesPrefix40 case6Block44CoordChunk10

theorem case6Block44CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 44 4 case6Block44CoordinatesPrefix44 case6Block44CoordChunk11

theorem case6Block44CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 48 4 case6Block44CoordinatesPrefix48 case6Block44CoordChunk12

theorem case6Block44CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 52 4 case6Block44CoordinatesPrefix52 case6Block44CoordChunk13

theorem case6Block44CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 56 4 case6Block44CoordinatesPrefix56 case6Block44CoordChunk14

theorem case6Block44CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 60 4 case6Block44CoordinatesPrefix60 case6Block44CoordChunk15

theorem case6Block44CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 64 4 case6Block44CoordinatesPrefix64 case6Block44CoordChunk16

theorem case6Block44CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 68 4 case6Block44CoordinatesPrefix68 case6Block44CoordChunk17

theorem case6Block44CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 72 4 case6Block44CoordinatesPrefix72 case6Block44CoordChunk18

theorem case6Block44Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 44) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 44) 0 76 1 case6Block44CoordinatesPrefix76 case6Block44CoordChunk19

theorem case6Block44CacheLength :
    (case6LookupBlock case6BlockCache 44).length = 77 := by decide

theorem case6BlockChunk44 : case6RangeCheck case6BlockOk 44 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 44 case6Block44CacheLength case6Block44Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block45FastCheck : case6BlockOk 45 = true :=
  case6FastBlock_sound 45 (by decide +kernel)

theorem case6Block45CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 4 = true :=
  case6Coordinates_of_block 45 0 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 45) 4 4 = true :=
  case6Coordinates_of_block 45 4 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 45) 8 4 = true :=
  case6Coordinates_of_block 45 8 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 45) 12 4 = true :=
  case6Coordinates_of_block 45 12 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 45) 16 4 = true :=
  case6Coordinates_of_block 45 16 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 45) 20 4 = true :=
  case6Coordinates_of_block 45 20 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 45) 24 4 = true :=
  case6Coordinates_of_block 45 24 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 45) 28 4 = true :=
  case6Coordinates_of_block 45 28 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 45) 32 4 = true :=
  case6Coordinates_of_block 45 32 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 45) 36 4 = true :=
  case6Coordinates_of_block 45 36 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 45) 40 4 = true :=
  case6Coordinates_of_block 45 40 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 45) 44 4 = true :=
  case6Coordinates_of_block 45 44 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 45) 48 4 = true :=
  case6Coordinates_of_block 45 48 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 45) 52 4 = true :=
  case6Coordinates_of_block 45 52 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 45) 56 4 = true :=
  case6Coordinates_of_block 45 56 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 45) 60 4 = true :=
  case6Coordinates_of_block 45 60 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 45) 64 4 = true :=
  case6Coordinates_of_block 45 64 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 45) 68 4 = true :=
  case6Coordinates_of_block 45 68 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 45) 72 4 = true :=
  case6Coordinates_of_block 45 72 4 case6Block45FastCheck (by decide)

theorem case6Block45CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 45) 76 1 = true :=
  case6Coordinates_of_block 45 76 1 case6Block45FastCheck (by decide)

theorem case6Block45CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 4 4 case6Block45CoordChunk0 case6Block45CoordChunk1

theorem case6Block45CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 8 4 case6Block45CoordinatesPrefix8 case6Block45CoordChunk2

theorem case6Block45CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 12 4 case6Block45CoordinatesPrefix12 case6Block45CoordChunk3

theorem case6Block45CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 16 4 case6Block45CoordinatesPrefix16 case6Block45CoordChunk4

theorem case6Block45CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 20 4 case6Block45CoordinatesPrefix20 case6Block45CoordChunk5

theorem case6Block45CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 24 4 case6Block45CoordinatesPrefix24 case6Block45CoordChunk6

theorem case6Block45CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 28 4 case6Block45CoordinatesPrefix28 case6Block45CoordChunk7

theorem case6Block45CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 32 4 case6Block45CoordinatesPrefix32 case6Block45CoordChunk8

theorem case6Block45CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 36 4 case6Block45CoordinatesPrefix36 case6Block45CoordChunk9

theorem case6Block45CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 40 4 case6Block45CoordinatesPrefix40 case6Block45CoordChunk10

theorem case6Block45CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 44 4 case6Block45CoordinatesPrefix44 case6Block45CoordChunk11

theorem case6Block45CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 48 4 case6Block45CoordinatesPrefix48 case6Block45CoordChunk12

theorem case6Block45CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 52 4 case6Block45CoordinatesPrefix52 case6Block45CoordChunk13

theorem case6Block45CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 56 4 case6Block45CoordinatesPrefix56 case6Block45CoordChunk14

theorem case6Block45CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 60 4 case6Block45CoordinatesPrefix60 case6Block45CoordChunk15

theorem case6Block45CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 64 4 case6Block45CoordinatesPrefix64 case6Block45CoordChunk16

theorem case6Block45CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 68 4 case6Block45CoordinatesPrefix68 case6Block45CoordChunk17

theorem case6Block45CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 72 4 case6Block45CoordinatesPrefix72 case6Block45CoordChunk18

theorem case6Block45Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 45) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 45) 0 76 1 case6Block45CoordinatesPrefix76 case6Block45CoordChunk19

theorem case6Block45CacheLength :
    (case6LookupBlock case6BlockCache 45).length = 77 := by decide

theorem case6BlockChunk45 : case6RangeCheck case6BlockOk 45 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 45 case6Block45CacheLength case6Block45Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block46FastCheck : case6BlockOk 46 = true :=
  case6FastBlock_sound 46 (by decide +kernel)

theorem case6Block46CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 4 = true :=
  case6Coordinates_of_block 46 0 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 46) 4 4 = true :=
  case6Coordinates_of_block 46 4 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 46) 8 4 = true :=
  case6Coordinates_of_block 46 8 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 46) 12 4 = true :=
  case6Coordinates_of_block 46 12 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 46) 16 4 = true :=
  case6Coordinates_of_block 46 16 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 46) 20 4 = true :=
  case6Coordinates_of_block 46 20 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 46) 24 4 = true :=
  case6Coordinates_of_block 46 24 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 46) 28 4 = true :=
  case6Coordinates_of_block 46 28 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 46) 32 4 = true :=
  case6Coordinates_of_block 46 32 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 46) 36 4 = true :=
  case6Coordinates_of_block 46 36 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 46) 40 4 = true :=
  case6Coordinates_of_block 46 40 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 46) 44 4 = true :=
  case6Coordinates_of_block 46 44 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 46) 48 4 = true :=
  case6Coordinates_of_block 46 48 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 46) 52 4 = true :=
  case6Coordinates_of_block 46 52 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 46) 56 4 = true :=
  case6Coordinates_of_block 46 56 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 46) 60 4 = true :=
  case6Coordinates_of_block 46 60 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 46) 64 4 = true :=
  case6Coordinates_of_block 46 64 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 46) 68 4 = true :=
  case6Coordinates_of_block 46 68 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 46) 72 4 = true :=
  case6Coordinates_of_block 46 72 4 case6Block46FastCheck (by decide)

theorem case6Block46CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 46) 76 1 = true :=
  case6Coordinates_of_block 46 76 1 case6Block46FastCheck (by decide)

theorem case6Block46CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 4 4 case6Block46CoordChunk0 case6Block46CoordChunk1

theorem case6Block46CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 8 4 case6Block46CoordinatesPrefix8 case6Block46CoordChunk2

theorem case6Block46CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 12 4 case6Block46CoordinatesPrefix12 case6Block46CoordChunk3

theorem case6Block46CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 16 4 case6Block46CoordinatesPrefix16 case6Block46CoordChunk4

theorem case6Block46CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 20 4 case6Block46CoordinatesPrefix20 case6Block46CoordChunk5

theorem case6Block46CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 24 4 case6Block46CoordinatesPrefix24 case6Block46CoordChunk6

theorem case6Block46CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 28 4 case6Block46CoordinatesPrefix28 case6Block46CoordChunk7

theorem case6Block46CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 32 4 case6Block46CoordinatesPrefix32 case6Block46CoordChunk8

theorem case6Block46CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 36 4 case6Block46CoordinatesPrefix36 case6Block46CoordChunk9

theorem case6Block46CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 40 4 case6Block46CoordinatesPrefix40 case6Block46CoordChunk10

theorem case6Block46CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 44 4 case6Block46CoordinatesPrefix44 case6Block46CoordChunk11

theorem case6Block46CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 48 4 case6Block46CoordinatesPrefix48 case6Block46CoordChunk12

theorem case6Block46CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 52 4 case6Block46CoordinatesPrefix52 case6Block46CoordChunk13

theorem case6Block46CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 56 4 case6Block46CoordinatesPrefix56 case6Block46CoordChunk14

theorem case6Block46CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 60 4 case6Block46CoordinatesPrefix60 case6Block46CoordChunk15

theorem case6Block46CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 64 4 case6Block46CoordinatesPrefix64 case6Block46CoordChunk16

theorem case6Block46CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 68 4 case6Block46CoordinatesPrefix68 case6Block46CoordChunk17

theorem case6Block46CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 72 4 case6Block46CoordinatesPrefix72 case6Block46CoordChunk18

theorem case6Block46Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 46) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 46) 0 76 1 case6Block46CoordinatesPrefix76 case6Block46CoordChunk19

theorem case6Block46CacheLength :
    (case6LookupBlock case6BlockCache 46).length = 77 := by decide

theorem case6BlockChunk46 : case6RangeCheck case6BlockOk 46 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 46 case6Block46CacheLength case6Block46Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block47FastCheck : case6BlockOk 47 = true :=
  case6FastBlock_sound 47 (by decide +kernel)

theorem case6Block47CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 4 = true :=
  case6Coordinates_of_block 47 0 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 47) 4 4 = true :=
  case6Coordinates_of_block 47 4 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 47) 8 4 = true :=
  case6Coordinates_of_block 47 8 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 47) 12 4 = true :=
  case6Coordinates_of_block 47 12 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 47) 16 4 = true :=
  case6Coordinates_of_block 47 16 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 47) 20 4 = true :=
  case6Coordinates_of_block 47 20 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 47) 24 4 = true :=
  case6Coordinates_of_block 47 24 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 47) 28 4 = true :=
  case6Coordinates_of_block 47 28 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 47) 32 4 = true :=
  case6Coordinates_of_block 47 32 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 47) 36 4 = true :=
  case6Coordinates_of_block 47 36 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 47) 40 4 = true :=
  case6Coordinates_of_block 47 40 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 47) 44 4 = true :=
  case6Coordinates_of_block 47 44 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 47) 48 4 = true :=
  case6Coordinates_of_block 47 48 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 47) 52 4 = true :=
  case6Coordinates_of_block 47 52 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 47) 56 4 = true :=
  case6Coordinates_of_block 47 56 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 47) 60 4 = true :=
  case6Coordinates_of_block 47 60 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 47) 64 4 = true :=
  case6Coordinates_of_block 47 64 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 47) 68 4 = true :=
  case6Coordinates_of_block 47 68 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 47) 72 4 = true :=
  case6Coordinates_of_block 47 72 4 case6Block47FastCheck (by decide)

theorem case6Block47CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 47) 76 1 = true :=
  case6Coordinates_of_block 47 76 1 case6Block47FastCheck (by decide)

theorem case6Block47CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 4 4 case6Block47CoordChunk0 case6Block47CoordChunk1

theorem case6Block47CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 8 4 case6Block47CoordinatesPrefix8 case6Block47CoordChunk2

theorem case6Block47CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 12 4 case6Block47CoordinatesPrefix12 case6Block47CoordChunk3

theorem case6Block47CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 16 4 case6Block47CoordinatesPrefix16 case6Block47CoordChunk4

theorem case6Block47CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 20 4 case6Block47CoordinatesPrefix20 case6Block47CoordChunk5

theorem case6Block47CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 24 4 case6Block47CoordinatesPrefix24 case6Block47CoordChunk6

theorem case6Block47CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 28 4 case6Block47CoordinatesPrefix28 case6Block47CoordChunk7

theorem case6Block47CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 32 4 case6Block47CoordinatesPrefix32 case6Block47CoordChunk8

theorem case6Block47CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 36 4 case6Block47CoordinatesPrefix36 case6Block47CoordChunk9

theorem case6Block47CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 40 4 case6Block47CoordinatesPrefix40 case6Block47CoordChunk10

theorem case6Block47CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 44 4 case6Block47CoordinatesPrefix44 case6Block47CoordChunk11

theorem case6Block47CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 48 4 case6Block47CoordinatesPrefix48 case6Block47CoordChunk12

theorem case6Block47CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 52 4 case6Block47CoordinatesPrefix52 case6Block47CoordChunk13

theorem case6Block47CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 56 4 case6Block47CoordinatesPrefix56 case6Block47CoordChunk14

theorem case6Block47CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 60 4 case6Block47CoordinatesPrefix60 case6Block47CoordChunk15

theorem case6Block47CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 64 4 case6Block47CoordinatesPrefix64 case6Block47CoordChunk16

theorem case6Block47CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 68 4 case6Block47CoordinatesPrefix68 case6Block47CoordChunk17

theorem case6Block47CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 72 4 case6Block47CoordinatesPrefix72 case6Block47CoordChunk18

theorem case6Block47Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 47) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 47) 0 76 1 case6Block47CoordinatesPrefix76 case6Block47CoordChunk19

theorem case6Block47CacheLength :
    (case6LookupBlock case6BlockCache 47).length = 77 := by decide

theorem case6BlockChunk47 : case6RangeCheck case6BlockOk 47 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 47 case6Block47CacheLength case6Block47Coordinates)

end Conjectures.Erdos.P931.FourThree
