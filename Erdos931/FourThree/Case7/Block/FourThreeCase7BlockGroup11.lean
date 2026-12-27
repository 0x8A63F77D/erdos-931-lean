module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case7Block110FastCheck : case7BlockOk 110 = true :=
  case7FastBlock_sound 110 (by decide +kernel)

theorem case7Block110CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 4 = true :=
  case7Coordinates_of_block 110 0 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 110) 4 4 = true :=
  case7Coordinates_of_block 110 4 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 110) 8 4 = true :=
  case7Coordinates_of_block 110 8 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 110) 12 4 = true :=
  case7Coordinates_of_block 110 12 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 110) 16 4 = true :=
  case7Coordinates_of_block 110 16 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 110) 20 4 = true :=
  case7Coordinates_of_block 110 20 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 110) 24 4 = true :=
  case7Coordinates_of_block 110 24 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 110) 28 4 = true :=
  case7Coordinates_of_block 110 28 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 110) 32 4 = true :=
  case7Coordinates_of_block 110 32 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 110) 36 4 = true :=
  case7Coordinates_of_block 110 36 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 110) 40 4 = true :=
  case7Coordinates_of_block 110 40 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 110) 44 4 = true :=
  case7Coordinates_of_block 110 44 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 110) 48 4 = true :=
  case7Coordinates_of_block 110 48 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 110) 52 4 = true :=
  case7Coordinates_of_block 110 52 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 110) 56 4 = true :=
  case7Coordinates_of_block 110 56 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 110) 60 4 = true :=
  case7Coordinates_of_block 110 60 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 110) 64 4 = true :=
  case7Coordinates_of_block 110 64 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 110) 68 4 = true :=
  case7Coordinates_of_block 110 68 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 110) 72 4 = true :=
  case7Coordinates_of_block 110 72 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 110) 76 4 = true :=
  case7Coordinates_of_block 110 76 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 110) 80 4 = true :=
  case7Coordinates_of_block 110 80 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 110) 84 4 = true :=
  case7Coordinates_of_block 110 84 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 110) 88 4 = true :=
  case7Coordinates_of_block 110 88 4 case7Block110FastCheck (by decide)

theorem case7Block110CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 4 4 case7Block110CoordChunk0 case7Block110CoordChunk1

theorem case7Block110CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 8 4 case7Block110CoordinatesPrefix8 case7Block110CoordChunk2

theorem case7Block110CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 12 4 case7Block110CoordinatesPrefix12 case7Block110CoordChunk3

theorem case7Block110CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 16 4 case7Block110CoordinatesPrefix16 case7Block110CoordChunk4

theorem case7Block110CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 20 4 case7Block110CoordinatesPrefix20 case7Block110CoordChunk5

theorem case7Block110CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 24 4 case7Block110CoordinatesPrefix24 case7Block110CoordChunk6

theorem case7Block110CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 28 4 case7Block110CoordinatesPrefix28 case7Block110CoordChunk7

theorem case7Block110CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 32 4 case7Block110CoordinatesPrefix32 case7Block110CoordChunk8

theorem case7Block110CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 36 4 case7Block110CoordinatesPrefix36 case7Block110CoordChunk9

theorem case7Block110CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 40 4 case7Block110CoordinatesPrefix40 case7Block110CoordChunk10

theorem case7Block110CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 44 4 case7Block110CoordinatesPrefix44 case7Block110CoordChunk11

theorem case7Block110CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 48 4 case7Block110CoordinatesPrefix48 case7Block110CoordChunk12

theorem case7Block110CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 52 4 case7Block110CoordinatesPrefix52 case7Block110CoordChunk13

theorem case7Block110CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 56 4 case7Block110CoordinatesPrefix56 case7Block110CoordChunk14

theorem case7Block110CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 60 4 case7Block110CoordinatesPrefix60 case7Block110CoordChunk15

theorem case7Block110CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 64 4 case7Block110CoordinatesPrefix64 case7Block110CoordChunk16

theorem case7Block110CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 68 4 case7Block110CoordinatesPrefix68 case7Block110CoordChunk17

theorem case7Block110CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 72 4 case7Block110CoordinatesPrefix72 case7Block110CoordChunk18

theorem case7Block110CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 76 4 case7Block110CoordinatesPrefix76 case7Block110CoordChunk19

theorem case7Block110CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 80 4 case7Block110CoordinatesPrefix80 case7Block110CoordChunk20

theorem case7Block110CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 84 4 case7Block110CoordinatesPrefix84 case7Block110CoordChunk21

theorem case7Block110Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 110) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 110) 0 88 4 case7Block110CoordinatesPrefix88 case7Block110CoordChunk22

theorem case7Block110CacheLength :
    (case7LookupBlock case7BlockCache 110).length = 92 := by decide

theorem case7BlockChunk110 : case7RangeCheck case7BlockOk 110 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 110 case7Block110CacheLength case7Block110Coordinates)

private theorem case7Block111FastCheck : case7BlockOk 111 = true :=
  case7FastBlock_sound 111 (by decide +kernel)

theorem case7Block111CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 4 = true :=
  case7Coordinates_of_block 111 0 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 111) 4 4 = true :=
  case7Coordinates_of_block 111 4 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 111) 8 4 = true :=
  case7Coordinates_of_block 111 8 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 111) 12 4 = true :=
  case7Coordinates_of_block 111 12 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 111) 16 4 = true :=
  case7Coordinates_of_block 111 16 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 111) 20 4 = true :=
  case7Coordinates_of_block 111 20 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 111) 24 4 = true :=
  case7Coordinates_of_block 111 24 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 111) 28 4 = true :=
  case7Coordinates_of_block 111 28 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 111) 32 4 = true :=
  case7Coordinates_of_block 111 32 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 111) 36 4 = true :=
  case7Coordinates_of_block 111 36 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 111) 40 4 = true :=
  case7Coordinates_of_block 111 40 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 111) 44 4 = true :=
  case7Coordinates_of_block 111 44 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 111) 48 4 = true :=
  case7Coordinates_of_block 111 48 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 111) 52 4 = true :=
  case7Coordinates_of_block 111 52 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 111) 56 4 = true :=
  case7Coordinates_of_block 111 56 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 111) 60 4 = true :=
  case7Coordinates_of_block 111 60 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 111) 64 4 = true :=
  case7Coordinates_of_block 111 64 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 111) 68 4 = true :=
  case7Coordinates_of_block 111 68 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 111) 72 4 = true :=
  case7Coordinates_of_block 111 72 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 111) 76 4 = true :=
  case7Coordinates_of_block 111 76 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 111) 80 4 = true :=
  case7Coordinates_of_block 111 80 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 111) 84 4 = true :=
  case7Coordinates_of_block 111 84 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 111) 88 4 = true :=
  case7Coordinates_of_block 111 88 4 case7Block111FastCheck (by decide)

theorem case7Block111CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 4 4 case7Block111CoordChunk0 case7Block111CoordChunk1

theorem case7Block111CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 8 4 case7Block111CoordinatesPrefix8 case7Block111CoordChunk2

theorem case7Block111CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 12 4 case7Block111CoordinatesPrefix12 case7Block111CoordChunk3

theorem case7Block111CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 16 4 case7Block111CoordinatesPrefix16 case7Block111CoordChunk4

theorem case7Block111CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 20 4 case7Block111CoordinatesPrefix20 case7Block111CoordChunk5

theorem case7Block111CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 24 4 case7Block111CoordinatesPrefix24 case7Block111CoordChunk6

theorem case7Block111CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 28 4 case7Block111CoordinatesPrefix28 case7Block111CoordChunk7

theorem case7Block111CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 32 4 case7Block111CoordinatesPrefix32 case7Block111CoordChunk8

theorem case7Block111CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 36 4 case7Block111CoordinatesPrefix36 case7Block111CoordChunk9

theorem case7Block111CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 40 4 case7Block111CoordinatesPrefix40 case7Block111CoordChunk10

theorem case7Block111CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 44 4 case7Block111CoordinatesPrefix44 case7Block111CoordChunk11

theorem case7Block111CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 48 4 case7Block111CoordinatesPrefix48 case7Block111CoordChunk12

theorem case7Block111CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 52 4 case7Block111CoordinatesPrefix52 case7Block111CoordChunk13

theorem case7Block111CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 56 4 case7Block111CoordinatesPrefix56 case7Block111CoordChunk14

theorem case7Block111CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 60 4 case7Block111CoordinatesPrefix60 case7Block111CoordChunk15

theorem case7Block111CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 64 4 case7Block111CoordinatesPrefix64 case7Block111CoordChunk16

theorem case7Block111CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 68 4 case7Block111CoordinatesPrefix68 case7Block111CoordChunk17

theorem case7Block111CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 72 4 case7Block111CoordinatesPrefix72 case7Block111CoordChunk18

theorem case7Block111CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 76 4 case7Block111CoordinatesPrefix76 case7Block111CoordChunk19

theorem case7Block111CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 80 4 case7Block111CoordinatesPrefix80 case7Block111CoordChunk20

theorem case7Block111CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 84 4 case7Block111CoordinatesPrefix84 case7Block111CoordChunk21

theorem case7Block111Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 111) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 111) 0 88 4 case7Block111CoordinatesPrefix88 case7Block111CoordChunk22

theorem case7Block111CacheLength :
    (case7LookupBlock case7BlockCache 111).length = 92 := by decide

theorem case7BlockChunk111 : case7RangeCheck case7BlockOk 111 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 111 case7Block111CacheLength case7Block111Coordinates)

private theorem case7Block112FastCheck : case7BlockOk 112 = true :=
  case7FastBlock_sound 112 (by decide +kernel)

theorem case7Block112CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 4 = true :=
  case7Coordinates_of_block 112 0 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 112) 4 4 = true :=
  case7Coordinates_of_block 112 4 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 112) 8 4 = true :=
  case7Coordinates_of_block 112 8 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 112) 12 4 = true :=
  case7Coordinates_of_block 112 12 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 112) 16 4 = true :=
  case7Coordinates_of_block 112 16 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 112) 20 4 = true :=
  case7Coordinates_of_block 112 20 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 112) 24 4 = true :=
  case7Coordinates_of_block 112 24 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 112) 28 4 = true :=
  case7Coordinates_of_block 112 28 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 112) 32 4 = true :=
  case7Coordinates_of_block 112 32 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 112) 36 4 = true :=
  case7Coordinates_of_block 112 36 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 112) 40 4 = true :=
  case7Coordinates_of_block 112 40 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 112) 44 4 = true :=
  case7Coordinates_of_block 112 44 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 112) 48 4 = true :=
  case7Coordinates_of_block 112 48 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 112) 52 4 = true :=
  case7Coordinates_of_block 112 52 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 112) 56 4 = true :=
  case7Coordinates_of_block 112 56 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 112) 60 4 = true :=
  case7Coordinates_of_block 112 60 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 112) 64 4 = true :=
  case7Coordinates_of_block 112 64 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 112) 68 4 = true :=
  case7Coordinates_of_block 112 68 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 112) 72 4 = true :=
  case7Coordinates_of_block 112 72 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 112) 76 4 = true :=
  case7Coordinates_of_block 112 76 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 112) 80 4 = true :=
  case7Coordinates_of_block 112 80 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 112) 84 4 = true :=
  case7Coordinates_of_block 112 84 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 112) 88 4 = true :=
  case7Coordinates_of_block 112 88 4 case7Block112FastCheck (by decide)

theorem case7Block112CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 4 4 case7Block112CoordChunk0 case7Block112CoordChunk1

theorem case7Block112CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 8 4 case7Block112CoordinatesPrefix8 case7Block112CoordChunk2

theorem case7Block112CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 12 4 case7Block112CoordinatesPrefix12 case7Block112CoordChunk3

theorem case7Block112CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 16 4 case7Block112CoordinatesPrefix16 case7Block112CoordChunk4

theorem case7Block112CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 20 4 case7Block112CoordinatesPrefix20 case7Block112CoordChunk5

theorem case7Block112CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 24 4 case7Block112CoordinatesPrefix24 case7Block112CoordChunk6

theorem case7Block112CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 28 4 case7Block112CoordinatesPrefix28 case7Block112CoordChunk7

theorem case7Block112CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 32 4 case7Block112CoordinatesPrefix32 case7Block112CoordChunk8

theorem case7Block112CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 36 4 case7Block112CoordinatesPrefix36 case7Block112CoordChunk9

theorem case7Block112CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 40 4 case7Block112CoordinatesPrefix40 case7Block112CoordChunk10

theorem case7Block112CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 44 4 case7Block112CoordinatesPrefix44 case7Block112CoordChunk11

theorem case7Block112CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 48 4 case7Block112CoordinatesPrefix48 case7Block112CoordChunk12

theorem case7Block112CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 52 4 case7Block112CoordinatesPrefix52 case7Block112CoordChunk13

theorem case7Block112CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 56 4 case7Block112CoordinatesPrefix56 case7Block112CoordChunk14

theorem case7Block112CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 60 4 case7Block112CoordinatesPrefix60 case7Block112CoordChunk15

theorem case7Block112CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 64 4 case7Block112CoordinatesPrefix64 case7Block112CoordChunk16

theorem case7Block112CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 68 4 case7Block112CoordinatesPrefix68 case7Block112CoordChunk17

theorem case7Block112CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 72 4 case7Block112CoordinatesPrefix72 case7Block112CoordChunk18

theorem case7Block112CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 76 4 case7Block112CoordinatesPrefix76 case7Block112CoordChunk19

theorem case7Block112CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 80 4 case7Block112CoordinatesPrefix80 case7Block112CoordChunk20

theorem case7Block112CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 84 4 case7Block112CoordinatesPrefix84 case7Block112CoordChunk21

theorem case7Block112Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 112) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 112) 0 88 4 case7Block112CoordinatesPrefix88 case7Block112CoordChunk22

theorem case7Block112CacheLength :
    (case7LookupBlock case7BlockCache 112).length = 92 := by decide

theorem case7BlockChunk112 : case7RangeCheck case7BlockOk 112 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 112 case7Block112CacheLength case7Block112Coordinates)

private theorem case7Block113FastCheck : case7BlockOk 113 = true :=
  case7FastBlock_sound 113 (by decide +kernel)

theorem case7Block113CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 4 = true :=
  case7Coordinates_of_block 113 0 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 113) 4 4 = true :=
  case7Coordinates_of_block 113 4 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 113) 8 4 = true :=
  case7Coordinates_of_block 113 8 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 113) 12 4 = true :=
  case7Coordinates_of_block 113 12 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 113) 16 4 = true :=
  case7Coordinates_of_block 113 16 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 113) 20 4 = true :=
  case7Coordinates_of_block 113 20 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 113) 24 4 = true :=
  case7Coordinates_of_block 113 24 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 113) 28 4 = true :=
  case7Coordinates_of_block 113 28 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 113) 32 4 = true :=
  case7Coordinates_of_block 113 32 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 113) 36 4 = true :=
  case7Coordinates_of_block 113 36 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 113) 40 4 = true :=
  case7Coordinates_of_block 113 40 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 113) 44 4 = true :=
  case7Coordinates_of_block 113 44 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 113) 48 4 = true :=
  case7Coordinates_of_block 113 48 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 113) 52 4 = true :=
  case7Coordinates_of_block 113 52 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 113) 56 4 = true :=
  case7Coordinates_of_block 113 56 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 113) 60 4 = true :=
  case7Coordinates_of_block 113 60 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 113) 64 4 = true :=
  case7Coordinates_of_block 113 64 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 113) 68 4 = true :=
  case7Coordinates_of_block 113 68 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 113) 72 4 = true :=
  case7Coordinates_of_block 113 72 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 113) 76 4 = true :=
  case7Coordinates_of_block 113 76 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 113) 80 4 = true :=
  case7Coordinates_of_block 113 80 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 113) 84 4 = true :=
  case7Coordinates_of_block 113 84 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 113) 88 4 = true :=
  case7Coordinates_of_block 113 88 4 case7Block113FastCheck (by decide)

theorem case7Block113CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 4 4 case7Block113CoordChunk0 case7Block113CoordChunk1

theorem case7Block113CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 8 4 case7Block113CoordinatesPrefix8 case7Block113CoordChunk2

theorem case7Block113CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 12 4 case7Block113CoordinatesPrefix12 case7Block113CoordChunk3

theorem case7Block113CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 16 4 case7Block113CoordinatesPrefix16 case7Block113CoordChunk4

theorem case7Block113CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 20 4 case7Block113CoordinatesPrefix20 case7Block113CoordChunk5

theorem case7Block113CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 24 4 case7Block113CoordinatesPrefix24 case7Block113CoordChunk6

theorem case7Block113CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 28 4 case7Block113CoordinatesPrefix28 case7Block113CoordChunk7

theorem case7Block113CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 32 4 case7Block113CoordinatesPrefix32 case7Block113CoordChunk8

theorem case7Block113CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 36 4 case7Block113CoordinatesPrefix36 case7Block113CoordChunk9

theorem case7Block113CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 40 4 case7Block113CoordinatesPrefix40 case7Block113CoordChunk10

theorem case7Block113CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 44 4 case7Block113CoordinatesPrefix44 case7Block113CoordChunk11

theorem case7Block113CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 48 4 case7Block113CoordinatesPrefix48 case7Block113CoordChunk12

theorem case7Block113CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 52 4 case7Block113CoordinatesPrefix52 case7Block113CoordChunk13

theorem case7Block113CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 56 4 case7Block113CoordinatesPrefix56 case7Block113CoordChunk14

theorem case7Block113CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 60 4 case7Block113CoordinatesPrefix60 case7Block113CoordChunk15

theorem case7Block113CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 64 4 case7Block113CoordinatesPrefix64 case7Block113CoordChunk16

theorem case7Block113CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 68 4 case7Block113CoordinatesPrefix68 case7Block113CoordChunk17

theorem case7Block113CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 72 4 case7Block113CoordinatesPrefix72 case7Block113CoordChunk18

theorem case7Block113CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 76 4 case7Block113CoordinatesPrefix76 case7Block113CoordChunk19

theorem case7Block113CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 80 4 case7Block113CoordinatesPrefix80 case7Block113CoordChunk20

theorem case7Block113CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 84 4 case7Block113CoordinatesPrefix84 case7Block113CoordChunk21

theorem case7Block113Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 113) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 113) 0 88 4 case7Block113CoordinatesPrefix88 case7Block113CoordChunk22

theorem case7Block113CacheLength :
    (case7LookupBlock case7BlockCache 113).length = 92 := by decide

theorem case7BlockChunk113 : case7RangeCheck case7BlockOk 113 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 113 case7Block113CacheLength case7Block113Coordinates)

private theorem case7Block114FastCheck : case7BlockOk 114 = true :=
  case7FastBlock_sound 114 (by decide +kernel)

theorem case7Block114CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 4 = true :=
  case7Coordinates_of_block 114 0 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 114) 4 4 = true :=
  case7Coordinates_of_block 114 4 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 114) 8 4 = true :=
  case7Coordinates_of_block 114 8 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 114) 12 4 = true :=
  case7Coordinates_of_block 114 12 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 114) 16 4 = true :=
  case7Coordinates_of_block 114 16 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 114) 20 4 = true :=
  case7Coordinates_of_block 114 20 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 114) 24 4 = true :=
  case7Coordinates_of_block 114 24 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 114) 28 4 = true :=
  case7Coordinates_of_block 114 28 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 114) 32 4 = true :=
  case7Coordinates_of_block 114 32 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 114) 36 4 = true :=
  case7Coordinates_of_block 114 36 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 114) 40 4 = true :=
  case7Coordinates_of_block 114 40 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 114) 44 4 = true :=
  case7Coordinates_of_block 114 44 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 114) 48 4 = true :=
  case7Coordinates_of_block 114 48 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 114) 52 4 = true :=
  case7Coordinates_of_block 114 52 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 114) 56 4 = true :=
  case7Coordinates_of_block 114 56 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 114) 60 4 = true :=
  case7Coordinates_of_block 114 60 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 114) 64 4 = true :=
  case7Coordinates_of_block 114 64 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 114) 68 4 = true :=
  case7Coordinates_of_block 114 68 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 114) 72 4 = true :=
  case7Coordinates_of_block 114 72 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 114) 76 4 = true :=
  case7Coordinates_of_block 114 76 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 114) 80 4 = true :=
  case7Coordinates_of_block 114 80 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 114) 84 4 = true :=
  case7Coordinates_of_block 114 84 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 114) 88 4 = true :=
  case7Coordinates_of_block 114 88 4 case7Block114FastCheck (by decide)

theorem case7Block114CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 4 4 case7Block114CoordChunk0 case7Block114CoordChunk1

theorem case7Block114CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 8 4 case7Block114CoordinatesPrefix8 case7Block114CoordChunk2

theorem case7Block114CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 12 4 case7Block114CoordinatesPrefix12 case7Block114CoordChunk3

theorem case7Block114CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 16 4 case7Block114CoordinatesPrefix16 case7Block114CoordChunk4

theorem case7Block114CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 20 4 case7Block114CoordinatesPrefix20 case7Block114CoordChunk5

theorem case7Block114CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 24 4 case7Block114CoordinatesPrefix24 case7Block114CoordChunk6

theorem case7Block114CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 28 4 case7Block114CoordinatesPrefix28 case7Block114CoordChunk7

theorem case7Block114CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 32 4 case7Block114CoordinatesPrefix32 case7Block114CoordChunk8

theorem case7Block114CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 36 4 case7Block114CoordinatesPrefix36 case7Block114CoordChunk9

theorem case7Block114CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 40 4 case7Block114CoordinatesPrefix40 case7Block114CoordChunk10

theorem case7Block114CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 44 4 case7Block114CoordinatesPrefix44 case7Block114CoordChunk11

theorem case7Block114CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 48 4 case7Block114CoordinatesPrefix48 case7Block114CoordChunk12

theorem case7Block114CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 52 4 case7Block114CoordinatesPrefix52 case7Block114CoordChunk13

theorem case7Block114CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 56 4 case7Block114CoordinatesPrefix56 case7Block114CoordChunk14

theorem case7Block114CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 60 4 case7Block114CoordinatesPrefix60 case7Block114CoordChunk15

theorem case7Block114CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 64 4 case7Block114CoordinatesPrefix64 case7Block114CoordChunk16

theorem case7Block114CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 68 4 case7Block114CoordinatesPrefix68 case7Block114CoordChunk17

theorem case7Block114CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 72 4 case7Block114CoordinatesPrefix72 case7Block114CoordChunk18

theorem case7Block114CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 76 4 case7Block114CoordinatesPrefix76 case7Block114CoordChunk19

theorem case7Block114CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 80 4 case7Block114CoordinatesPrefix80 case7Block114CoordChunk20

theorem case7Block114CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 84 4 case7Block114CoordinatesPrefix84 case7Block114CoordChunk21

theorem case7Block114Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 114) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 114) 0 88 4 case7Block114CoordinatesPrefix88 case7Block114CoordChunk22

theorem case7Block114CacheLength :
    (case7LookupBlock case7BlockCache 114).length = 92 := by decide

theorem case7BlockChunk114 : case7RangeCheck case7BlockOk 114 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 114 case7Block114CacheLength case7Block114Coordinates)

private theorem case7Block115FastCheck : case7BlockOk 115 = true :=
  case7FastBlock_sound 115 (by decide +kernel)

theorem case7Block115CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 4 = true :=
  case7Coordinates_of_block 115 0 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 115) 4 4 = true :=
  case7Coordinates_of_block 115 4 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 115) 8 4 = true :=
  case7Coordinates_of_block 115 8 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 115) 12 4 = true :=
  case7Coordinates_of_block 115 12 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 115) 16 4 = true :=
  case7Coordinates_of_block 115 16 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 115) 20 4 = true :=
  case7Coordinates_of_block 115 20 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 115) 24 4 = true :=
  case7Coordinates_of_block 115 24 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 115) 28 4 = true :=
  case7Coordinates_of_block 115 28 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 115) 32 4 = true :=
  case7Coordinates_of_block 115 32 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 115) 36 4 = true :=
  case7Coordinates_of_block 115 36 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 115) 40 4 = true :=
  case7Coordinates_of_block 115 40 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 115) 44 4 = true :=
  case7Coordinates_of_block 115 44 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 115) 48 4 = true :=
  case7Coordinates_of_block 115 48 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 115) 52 4 = true :=
  case7Coordinates_of_block 115 52 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 115) 56 4 = true :=
  case7Coordinates_of_block 115 56 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 115) 60 4 = true :=
  case7Coordinates_of_block 115 60 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 115) 64 4 = true :=
  case7Coordinates_of_block 115 64 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 115) 68 4 = true :=
  case7Coordinates_of_block 115 68 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 115) 72 4 = true :=
  case7Coordinates_of_block 115 72 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 115) 76 4 = true :=
  case7Coordinates_of_block 115 76 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 115) 80 4 = true :=
  case7Coordinates_of_block 115 80 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 115) 84 4 = true :=
  case7Coordinates_of_block 115 84 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 115) 88 4 = true :=
  case7Coordinates_of_block 115 88 4 case7Block115FastCheck (by decide)

theorem case7Block115CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 4 4 case7Block115CoordChunk0 case7Block115CoordChunk1

theorem case7Block115CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 8 4 case7Block115CoordinatesPrefix8 case7Block115CoordChunk2

theorem case7Block115CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 12 4 case7Block115CoordinatesPrefix12 case7Block115CoordChunk3

theorem case7Block115CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 16 4 case7Block115CoordinatesPrefix16 case7Block115CoordChunk4

theorem case7Block115CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 20 4 case7Block115CoordinatesPrefix20 case7Block115CoordChunk5

theorem case7Block115CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 24 4 case7Block115CoordinatesPrefix24 case7Block115CoordChunk6

theorem case7Block115CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 28 4 case7Block115CoordinatesPrefix28 case7Block115CoordChunk7

theorem case7Block115CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 32 4 case7Block115CoordinatesPrefix32 case7Block115CoordChunk8

theorem case7Block115CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 36 4 case7Block115CoordinatesPrefix36 case7Block115CoordChunk9

theorem case7Block115CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 40 4 case7Block115CoordinatesPrefix40 case7Block115CoordChunk10

theorem case7Block115CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 44 4 case7Block115CoordinatesPrefix44 case7Block115CoordChunk11

theorem case7Block115CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 48 4 case7Block115CoordinatesPrefix48 case7Block115CoordChunk12

theorem case7Block115CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 52 4 case7Block115CoordinatesPrefix52 case7Block115CoordChunk13

theorem case7Block115CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 56 4 case7Block115CoordinatesPrefix56 case7Block115CoordChunk14

theorem case7Block115CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 60 4 case7Block115CoordinatesPrefix60 case7Block115CoordChunk15

theorem case7Block115CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 64 4 case7Block115CoordinatesPrefix64 case7Block115CoordChunk16

theorem case7Block115CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 68 4 case7Block115CoordinatesPrefix68 case7Block115CoordChunk17

theorem case7Block115CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 72 4 case7Block115CoordinatesPrefix72 case7Block115CoordChunk18

theorem case7Block115CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 76 4 case7Block115CoordinatesPrefix76 case7Block115CoordChunk19

theorem case7Block115CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 80 4 case7Block115CoordinatesPrefix80 case7Block115CoordChunk20

theorem case7Block115CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 84 4 case7Block115CoordinatesPrefix84 case7Block115CoordChunk21

theorem case7Block115Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 115) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 115) 0 88 4 case7Block115CoordinatesPrefix88 case7Block115CoordChunk22

theorem case7Block115CacheLength :
    (case7LookupBlock case7BlockCache 115).length = 92 := by decide

theorem case7BlockChunk115 : case7RangeCheck case7BlockOk 115 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 115 case7Block115CacheLength case7Block115Coordinates)

private theorem case7Block116FastCheck : case7BlockOk 116 = true :=
  case7FastBlock_sound 116 (by decide +kernel)

theorem case7Block116CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 4 = true :=
  case7Coordinates_of_block 116 0 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 116) 4 4 = true :=
  case7Coordinates_of_block 116 4 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 116) 8 4 = true :=
  case7Coordinates_of_block 116 8 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 116) 12 4 = true :=
  case7Coordinates_of_block 116 12 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 116) 16 4 = true :=
  case7Coordinates_of_block 116 16 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 116) 20 4 = true :=
  case7Coordinates_of_block 116 20 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 116) 24 4 = true :=
  case7Coordinates_of_block 116 24 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 116) 28 4 = true :=
  case7Coordinates_of_block 116 28 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 116) 32 4 = true :=
  case7Coordinates_of_block 116 32 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 116) 36 4 = true :=
  case7Coordinates_of_block 116 36 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 116) 40 4 = true :=
  case7Coordinates_of_block 116 40 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 116) 44 4 = true :=
  case7Coordinates_of_block 116 44 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 116) 48 4 = true :=
  case7Coordinates_of_block 116 48 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 116) 52 4 = true :=
  case7Coordinates_of_block 116 52 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 116) 56 4 = true :=
  case7Coordinates_of_block 116 56 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 116) 60 4 = true :=
  case7Coordinates_of_block 116 60 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 116) 64 4 = true :=
  case7Coordinates_of_block 116 64 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 116) 68 4 = true :=
  case7Coordinates_of_block 116 68 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 116) 72 4 = true :=
  case7Coordinates_of_block 116 72 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 116) 76 4 = true :=
  case7Coordinates_of_block 116 76 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 116) 80 4 = true :=
  case7Coordinates_of_block 116 80 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 116) 84 4 = true :=
  case7Coordinates_of_block 116 84 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 116) 88 4 = true :=
  case7Coordinates_of_block 116 88 4 case7Block116FastCheck (by decide)

theorem case7Block116CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 4 4 case7Block116CoordChunk0 case7Block116CoordChunk1

theorem case7Block116CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 8 4 case7Block116CoordinatesPrefix8 case7Block116CoordChunk2

theorem case7Block116CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 12 4 case7Block116CoordinatesPrefix12 case7Block116CoordChunk3

theorem case7Block116CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 16 4 case7Block116CoordinatesPrefix16 case7Block116CoordChunk4

theorem case7Block116CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 20 4 case7Block116CoordinatesPrefix20 case7Block116CoordChunk5

theorem case7Block116CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 24 4 case7Block116CoordinatesPrefix24 case7Block116CoordChunk6

theorem case7Block116CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 28 4 case7Block116CoordinatesPrefix28 case7Block116CoordChunk7

theorem case7Block116CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 32 4 case7Block116CoordinatesPrefix32 case7Block116CoordChunk8

theorem case7Block116CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 36 4 case7Block116CoordinatesPrefix36 case7Block116CoordChunk9

theorem case7Block116CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 40 4 case7Block116CoordinatesPrefix40 case7Block116CoordChunk10

theorem case7Block116CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 44 4 case7Block116CoordinatesPrefix44 case7Block116CoordChunk11

theorem case7Block116CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 48 4 case7Block116CoordinatesPrefix48 case7Block116CoordChunk12

theorem case7Block116CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 52 4 case7Block116CoordinatesPrefix52 case7Block116CoordChunk13

theorem case7Block116CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 56 4 case7Block116CoordinatesPrefix56 case7Block116CoordChunk14

theorem case7Block116CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 60 4 case7Block116CoordinatesPrefix60 case7Block116CoordChunk15

theorem case7Block116CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 64 4 case7Block116CoordinatesPrefix64 case7Block116CoordChunk16

theorem case7Block116CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 68 4 case7Block116CoordinatesPrefix68 case7Block116CoordChunk17

theorem case7Block116CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 72 4 case7Block116CoordinatesPrefix72 case7Block116CoordChunk18

theorem case7Block116CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 76 4 case7Block116CoordinatesPrefix76 case7Block116CoordChunk19

theorem case7Block116CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 80 4 case7Block116CoordinatesPrefix80 case7Block116CoordChunk20

theorem case7Block116CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 84 4 case7Block116CoordinatesPrefix84 case7Block116CoordChunk21

theorem case7Block116Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 116) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 116) 0 88 4 case7Block116CoordinatesPrefix88 case7Block116CoordChunk22

theorem case7Block116CacheLength :
    (case7LookupBlock case7BlockCache 116).length = 92 := by decide

theorem case7BlockChunk116 : case7RangeCheck case7BlockOk 116 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 116 case7Block116CacheLength case7Block116Coordinates)

private theorem case7Block117FastCheck : case7BlockOk 117 = true :=
  case7FastBlock_sound 117 (by decide +kernel)

theorem case7Block117CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 4 = true :=
  case7Coordinates_of_block 117 0 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 117) 4 4 = true :=
  case7Coordinates_of_block 117 4 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 117) 8 4 = true :=
  case7Coordinates_of_block 117 8 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 117) 12 4 = true :=
  case7Coordinates_of_block 117 12 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 117) 16 4 = true :=
  case7Coordinates_of_block 117 16 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 117) 20 4 = true :=
  case7Coordinates_of_block 117 20 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 117) 24 4 = true :=
  case7Coordinates_of_block 117 24 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 117) 28 4 = true :=
  case7Coordinates_of_block 117 28 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 117) 32 4 = true :=
  case7Coordinates_of_block 117 32 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 117) 36 4 = true :=
  case7Coordinates_of_block 117 36 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 117) 40 4 = true :=
  case7Coordinates_of_block 117 40 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 117) 44 4 = true :=
  case7Coordinates_of_block 117 44 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 117) 48 4 = true :=
  case7Coordinates_of_block 117 48 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 117) 52 4 = true :=
  case7Coordinates_of_block 117 52 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 117) 56 4 = true :=
  case7Coordinates_of_block 117 56 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 117) 60 4 = true :=
  case7Coordinates_of_block 117 60 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 117) 64 4 = true :=
  case7Coordinates_of_block 117 64 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 117) 68 4 = true :=
  case7Coordinates_of_block 117 68 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 117) 72 4 = true :=
  case7Coordinates_of_block 117 72 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 117) 76 4 = true :=
  case7Coordinates_of_block 117 76 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 117) 80 4 = true :=
  case7Coordinates_of_block 117 80 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 117) 84 4 = true :=
  case7Coordinates_of_block 117 84 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 117) 88 4 = true :=
  case7Coordinates_of_block 117 88 4 case7Block117FastCheck (by decide)

theorem case7Block117CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 4 4 case7Block117CoordChunk0 case7Block117CoordChunk1

theorem case7Block117CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 8 4 case7Block117CoordinatesPrefix8 case7Block117CoordChunk2

theorem case7Block117CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 12 4 case7Block117CoordinatesPrefix12 case7Block117CoordChunk3

theorem case7Block117CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 16 4 case7Block117CoordinatesPrefix16 case7Block117CoordChunk4

theorem case7Block117CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 20 4 case7Block117CoordinatesPrefix20 case7Block117CoordChunk5

theorem case7Block117CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 24 4 case7Block117CoordinatesPrefix24 case7Block117CoordChunk6

theorem case7Block117CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 28 4 case7Block117CoordinatesPrefix28 case7Block117CoordChunk7

theorem case7Block117CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 32 4 case7Block117CoordinatesPrefix32 case7Block117CoordChunk8

theorem case7Block117CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 36 4 case7Block117CoordinatesPrefix36 case7Block117CoordChunk9

theorem case7Block117CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 40 4 case7Block117CoordinatesPrefix40 case7Block117CoordChunk10

theorem case7Block117CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 44 4 case7Block117CoordinatesPrefix44 case7Block117CoordChunk11

theorem case7Block117CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 48 4 case7Block117CoordinatesPrefix48 case7Block117CoordChunk12

theorem case7Block117CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 52 4 case7Block117CoordinatesPrefix52 case7Block117CoordChunk13

theorem case7Block117CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 56 4 case7Block117CoordinatesPrefix56 case7Block117CoordChunk14

theorem case7Block117CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 60 4 case7Block117CoordinatesPrefix60 case7Block117CoordChunk15

theorem case7Block117CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 64 4 case7Block117CoordinatesPrefix64 case7Block117CoordChunk16

theorem case7Block117CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 68 4 case7Block117CoordinatesPrefix68 case7Block117CoordChunk17

theorem case7Block117CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 72 4 case7Block117CoordinatesPrefix72 case7Block117CoordChunk18

theorem case7Block117CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 76 4 case7Block117CoordinatesPrefix76 case7Block117CoordChunk19

theorem case7Block117CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 80 4 case7Block117CoordinatesPrefix80 case7Block117CoordChunk20

theorem case7Block117CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 84 4 case7Block117CoordinatesPrefix84 case7Block117CoordChunk21

theorem case7Block117Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 117) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 117) 0 88 4 case7Block117CoordinatesPrefix88 case7Block117CoordChunk22

theorem case7Block117CacheLength :
    (case7LookupBlock case7BlockCache 117).length = 92 := by decide

theorem case7BlockChunk117 : case7RangeCheck case7BlockOk 117 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 117 case7Block117CacheLength case7Block117Coordinates)

private theorem case7Block118FastCheck : case7BlockOk 118 = true :=
  case7FastBlock_sound 118 (by decide +kernel)

theorem case7Block118CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 4 = true :=
  case7Coordinates_of_block 118 0 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 118) 4 4 = true :=
  case7Coordinates_of_block 118 4 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 118) 8 4 = true :=
  case7Coordinates_of_block 118 8 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 118) 12 4 = true :=
  case7Coordinates_of_block 118 12 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 118) 16 4 = true :=
  case7Coordinates_of_block 118 16 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 118) 20 4 = true :=
  case7Coordinates_of_block 118 20 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 118) 24 4 = true :=
  case7Coordinates_of_block 118 24 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 118) 28 4 = true :=
  case7Coordinates_of_block 118 28 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 118) 32 4 = true :=
  case7Coordinates_of_block 118 32 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 118) 36 4 = true :=
  case7Coordinates_of_block 118 36 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 118) 40 4 = true :=
  case7Coordinates_of_block 118 40 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 118) 44 4 = true :=
  case7Coordinates_of_block 118 44 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 118) 48 4 = true :=
  case7Coordinates_of_block 118 48 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 118) 52 4 = true :=
  case7Coordinates_of_block 118 52 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 118) 56 4 = true :=
  case7Coordinates_of_block 118 56 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 118) 60 4 = true :=
  case7Coordinates_of_block 118 60 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 118) 64 4 = true :=
  case7Coordinates_of_block 118 64 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 118) 68 4 = true :=
  case7Coordinates_of_block 118 68 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 118) 72 4 = true :=
  case7Coordinates_of_block 118 72 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 118) 76 4 = true :=
  case7Coordinates_of_block 118 76 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 118) 80 4 = true :=
  case7Coordinates_of_block 118 80 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 118) 84 4 = true :=
  case7Coordinates_of_block 118 84 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 118) 88 4 = true :=
  case7Coordinates_of_block 118 88 4 case7Block118FastCheck (by decide)

theorem case7Block118CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 4 4 case7Block118CoordChunk0 case7Block118CoordChunk1

theorem case7Block118CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 8 4 case7Block118CoordinatesPrefix8 case7Block118CoordChunk2

theorem case7Block118CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 12 4 case7Block118CoordinatesPrefix12 case7Block118CoordChunk3

theorem case7Block118CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 16 4 case7Block118CoordinatesPrefix16 case7Block118CoordChunk4

theorem case7Block118CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 20 4 case7Block118CoordinatesPrefix20 case7Block118CoordChunk5

theorem case7Block118CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 24 4 case7Block118CoordinatesPrefix24 case7Block118CoordChunk6

theorem case7Block118CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 28 4 case7Block118CoordinatesPrefix28 case7Block118CoordChunk7

theorem case7Block118CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 32 4 case7Block118CoordinatesPrefix32 case7Block118CoordChunk8

theorem case7Block118CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 36 4 case7Block118CoordinatesPrefix36 case7Block118CoordChunk9

theorem case7Block118CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 40 4 case7Block118CoordinatesPrefix40 case7Block118CoordChunk10

theorem case7Block118CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 44 4 case7Block118CoordinatesPrefix44 case7Block118CoordChunk11

theorem case7Block118CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 48 4 case7Block118CoordinatesPrefix48 case7Block118CoordChunk12

theorem case7Block118CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 52 4 case7Block118CoordinatesPrefix52 case7Block118CoordChunk13

theorem case7Block118CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 56 4 case7Block118CoordinatesPrefix56 case7Block118CoordChunk14

theorem case7Block118CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 60 4 case7Block118CoordinatesPrefix60 case7Block118CoordChunk15

theorem case7Block118CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 64 4 case7Block118CoordinatesPrefix64 case7Block118CoordChunk16

theorem case7Block118CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 68 4 case7Block118CoordinatesPrefix68 case7Block118CoordChunk17

theorem case7Block118CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 72 4 case7Block118CoordinatesPrefix72 case7Block118CoordChunk18

theorem case7Block118CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 76 4 case7Block118CoordinatesPrefix76 case7Block118CoordChunk19

theorem case7Block118CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 80 4 case7Block118CoordinatesPrefix80 case7Block118CoordChunk20

theorem case7Block118CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 84 4 case7Block118CoordinatesPrefix84 case7Block118CoordChunk21

theorem case7Block118Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 118) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 118) 0 88 4 case7Block118CoordinatesPrefix88 case7Block118CoordChunk22

theorem case7Block118CacheLength :
    (case7LookupBlock case7BlockCache 118).length = 92 := by decide

theorem case7BlockChunk118 : case7RangeCheck case7BlockOk 118 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 118 case7Block118CacheLength case7Block118Coordinates)

private theorem case7Block119FastCheck : case7BlockOk 119 = true :=
  case7FastBlock_sound 119 (by decide +kernel)

theorem case7Block119CoordChunk0 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 4 = true :=
  case7Coordinates_of_block 119 0 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk1 :
    case7RangeCheck (case7BlockCoordinateOK 119) 4 4 = true :=
  case7Coordinates_of_block 119 4 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk2 :
    case7RangeCheck (case7BlockCoordinateOK 119) 8 4 = true :=
  case7Coordinates_of_block 119 8 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk3 :
    case7RangeCheck (case7BlockCoordinateOK 119) 12 4 = true :=
  case7Coordinates_of_block 119 12 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk4 :
    case7RangeCheck (case7BlockCoordinateOK 119) 16 4 = true :=
  case7Coordinates_of_block 119 16 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk5 :
    case7RangeCheck (case7BlockCoordinateOK 119) 20 4 = true :=
  case7Coordinates_of_block 119 20 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk6 :
    case7RangeCheck (case7BlockCoordinateOK 119) 24 4 = true :=
  case7Coordinates_of_block 119 24 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk7 :
    case7RangeCheck (case7BlockCoordinateOK 119) 28 4 = true :=
  case7Coordinates_of_block 119 28 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk8 :
    case7RangeCheck (case7BlockCoordinateOK 119) 32 4 = true :=
  case7Coordinates_of_block 119 32 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk9 :
    case7RangeCheck (case7BlockCoordinateOK 119) 36 4 = true :=
  case7Coordinates_of_block 119 36 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk10 :
    case7RangeCheck (case7BlockCoordinateOK 119) 40 4 = true :=
  case7Coordinates_of_block 119 40 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk11 :
    case7RangeCheck (case7BlockCoordinateOK 119) 44 4 = true :=
  case7Coordinates_of_block 119 44 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk12 :
    case7RangeCheck (case7BlockCoordinateOK 119) 48 4 = true :=
  case7Coordinates_of_block 119 48 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk13 :
    case7RangeCheck (case7BlockCoordinateOK 119) 52 4 = true :=
  case7Coordinates_of_block 119 52 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk14 :
    case7RangeCheck (case7BlockCoordinateOK 119) 56 4 = true :=
  case7Coordinates_of_block 119 56 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk15 :
    case7RangeCheck (case7BlockCoordinateOK 119) 60 4 = true :=
  case7Coordinates_of_block 119 60 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk16 :
    case7RangeCheck (case7BlockCoordinateOK 119) 64 4 = true :=
  case7Coordinates_of_block 119 64 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk17 :
    case7RangeCheck (case7BlockCoordinateOK 119) 68 4 = true :=
  case7Coordinates_of_block 119 68 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk18 :
    case7RangeCheck (case7BlockCoordinateOK 119) 72 4 = true :=
  case7Coordinates_of_block 119 72 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk19 :
    case7RangeCheck (case7BlockCoordinateOK 119) 76 4 = true :=
  case7Coordinates_of_block 119 76 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk20 :
    case7RangeCheck (case7BlockCoordinateOK 119) 80 4 = true :=
  case7Coordinates_of_block 119 80 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk21 :
    case7RangeCheck (case7BlockCoordinateOK 119) 84 4 = true :=
  case7Coordinates_of_block 119 84 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordChunk22 :
    case7RangeCheck (case7BlockCoordinateOK 119) 88 4 = true :=
  case7Coordinates_of_block 119 88 4 case7Block119FastCheck (by decide)

theorem case7Block119CoordinatesPrefix8 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 8 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 4 4 case7Block119CoordChunk0 case7Block119CoordChunk1

theorem case7Block119CoordinatesPrefix12 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 12 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 8 4 case7Block119CoordinatesPrefix8 case7Block119CoordChunk2

theorem case7Block119CoordinatesPrefix16 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 16 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 12 4 case7Block119CoordinatesPrefix12 case7Block119CoordChunk3

theorem case7Block119CoordinatesPrefix20 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 20 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 16 4 case7Block119CoordinatesPrefix16 case7Block119CoordChunk4

theorem case7Block119CoordinatesPrefix24 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 24 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 20 4 case7Block119CoordinatesPrefix20 case7Block119CoordChunk5

theorem case7Block119CoordinatesPrefix28 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 28 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 24 4 case7Block119CoordinatesPrefix24 case7Block119CoordChunk6

theorem case7Block119CoordinatesPrefix32 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 32 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 28 4 case7Block119CoordinatesPrefix28 case7Block119CoordChunk7

theorem case7Block119CoordinatesPrefix36 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 36 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 32 4 case7Block119CoordinatesPrefix32 case7Block119CoordChunk8

theorem case7Block119CoordinatesPrefix40 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 40 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 36 4 case7Block119CoordinatesPrefix36 case7Block119CoordChunk9

theorem case7Block119CoordinatesPrefix44 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 44 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 40 4 case7Block119CoordinatesPrefix40 case7Block119CoordChunk10

theorem case7Block119CoordinatesPrefix48 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 48 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 44 4 case7Block119CoordinatesPrefix44 case7Block119CoordChunk11

theorem case7Block119CoordinatesPrefix52 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 52 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 48 4 case7Block119CoordinatesPrefix48 case7Block119CoordChunk12

theorem case7Block119CoordinatesPrefix56 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 56 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 52 4 case7Block119CoordinatesPrefix52 case7Block119CoordChunk13

theorem case7Block119CoordinatesPrefix60 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 60 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 56 4 case7Block119CoordinatesPrefix56 case7Block119CoordChunk14

theorem case7Block119CoordinatesPrefix64 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 64 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 60 4 case7Block119CoordinatesPrefix60 case7Block119CoordChunk15

theorem case7Block119CoordinatesPrefix68 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 68 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 64 4 case7Block119CoordinatesPrefix64 case7Block119CoordChunk16

theorem case7Block119CoordinatesPrefix72 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 72 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 68 4 case7Block119CoordinatesPrefix68 case7Block119CoordChunk17

theorem case7Block119CoordinatesPrefix76 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 76 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 72 4 case7Block119CoordinatesPrefix72 case7Block119CoordChunk18

theorem case7Block119CoordinatesPrefix80 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 80 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 76 4 case7Block119CoordinatesPrefix76 case7Block119CoordChunk19

theorem case7Block119CoordinatesPrefix84 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 84 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 80 4 case7Block119CoordinatesPrefix80 case7Block119CoordChunk20

theorem case7Block119CoordinatesPrefix88 :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 88 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 84 4 case7Block119CoordinatesPrefix84 case7Block119CoordChunk21

theorem case7Block119Coordinates :
    case7RangeCheck (case7BlockCoordinateOK 119) 0 92 = true :=
  case7RangeCheck_join (case7BlockCoordinateOK 119) 0 88 4 case7Block119CoordinatesPrefix88 case7Block119CoordChunk22

theorem case7Block119CacheLength :
    (case7LookupBlock case7BlockCache 119).length = 92 := by decide

theorem case7BlockChunk119 : case7RangeCheck case7BlockOk 119 1 = true :=
  case7RangeCheck_one _ _ (case7BlockOK_of_coords 119 case7Block119CacheLength case7Block119Coordinates)

end Conjectures.Erdos.P931.FourThree
