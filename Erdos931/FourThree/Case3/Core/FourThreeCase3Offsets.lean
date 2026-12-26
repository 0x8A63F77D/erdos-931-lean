module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RDrop0 : case3RowAt.drop 0 = case3RTail0 := rfl
#print axioms case3RDrop0

theorem case3RLen0 : case3R0.length = 83 := by decide
#print axioms case3RLen0

theorem case3RDrop1 : case3RowAt.drop 83 = case3RTail1 := case3DropStep case3RowAt case3R0 case3RTail1 0 83 case3RDrop0 case3RLen0
#print axioms case3RDrop1

theorem case3RLen1 : case3R1.length = 57 := by decide
#print axioms case3RLen1

theorem case3RDrop2 : case3RowAt.drop 140 = case3RTail2 := case3DropStep case3RowAt case3R1 case3RTail2 83 57 case3RDrop1 case3RLen1
#print axioms case3RDrop2

theorem case3RLen2 : case3R2.length = 46 := by decide
#print axioms case3RLen2

theorem case3RDrop3 : case3RowAt.drop 186 = case3RTail3 := case3DropStep case3RowAt case3R2 case3RTail3 140 46 case3RDrop2 case3RLen2
#print axioms case3RDrop3

theorem case3RLen3 : case3R3.length = 47 := by decide
#print axioms case3RLen3

theorem case3RDrop4 : case3RowAt.drop 233 = case3RTail4 := case3DropStep case3RowAt case3R3 case3RTail4 186 47 case3RDrop3 case3RLen3
#print axioms case3RDrop4

theorem case3RLen4 : case3R4.length = 54 := by decide
#print axioms case3RLen4

theorem case3RDrop5 : case3RowAt.drop 287 = case3RTail5 := case3DropStep case3RowAt case3R4 case3RTail5 233 54 case3RDrop4 case3RLen4
#print axioms case3RDrop5

theorem case3RLen5 : case3R5.length = 70 := by decide
#print axioms case3RLen5

theorem case3RDrop6 : case3RowAt.drop 357 = case3RTail6 := case3DropStep case3RowAt case3R5 case3RTail6 287 70 case3RDrop5 case3RLen5
#print axioms case3RDrop6

theorem case3RLen6 : case3R6.length = 57 := by decide
#print axioms case3RLen6

theorem case3RDrop7 : case3RowAt.drop 414 = case3RTail7 := case3DropStep case3RowAt case3R6 case3RTail7 357 57 case3RDrop6 case3RLen6
#print axioms case3RDrop7

theorem case3RLen7 : case3R7.length = 38 := by decide
#print axioms case3RLen7

theorem case3RDrop8 : case3RowAt.drop 452 = case3RTail8 := case3DropStep case3RowAt case3R7 case3RTail8 414 38 case3RDrop7 case3RLen7
#print axioms case3RDrop8

theorem case3RLen8 : case3R8.length = 31 := by decide
#print axioms case3RLen8

theorem case3RDrop9 : case3RowAt.drop 483 = case3RTail9 := case3DropStep case3RowAt case3R8 case3RTail9 452 31 case3RDrop8 case3RLen8
#print axioms case3RDrop9

theorem case3RLen9 : case3R9.length = 31 := by decide
#print axioms case3RLen9

theorem case3RDrop10 : case3RowAt.drop 514 = case3RTail10 := case3DropStep case3RowAt case3R9 case3RTail10 483 31 case3RDrop9 case3RLen9
#print axioms case3RDrop10

theorem case3RLen10 : case3R10.length = 37 := by decide
#print axioms case3RLen10

theorem case3RDrop11 : case3RowAt.drop 551 = case3RTail11 := case3DropStep case3RowAt case3R10 case3RTail11 514 37 case3RDrop10 case3RLen10
#print axioms case3RDrop11

theorem case3RLen11 : case3R11.length = 48 := by decide
#print axioms case3RLen11

theorem case3RDrop12 : case3RowAt.drop 599 = case3RTail12 := case3DropStep case3RowAt case3R11 case3RTail12 551 48 case3RDrop11 case3RLen11
#print axioms case3RDrop12

theorem case3RLen12 : case3R12.length = 41 := by decide
#print axioms case3RLen12

theorem case3RDrop13 : case3RowAt.drop 640 = case3RTail13 := case3DropStep case3RowAt case3R12 case3RTail13 599 41 case3RDrop12 case3RLen12
#print axioms case3RDrop13

theorem case3RLen13 : case3R13.length = 26 := by decide
#print axioms case3RLen13

theorem case3RDrop14 : case3RowAt.drop 666 = case3RTail14 := case3DropStep case3RowAt case3R13 case3RTail14 640 26 case3RDrop13 case3RLen13
#print axioms case3RDrop14

theorem case3RLen14 : case3R14.length = 21 := by decide
#print axioms case3RLen14

theorem case3RDrop15 : case3RowAt.drop 687 = case3RTail15 := case3DropStep case3RowAt case3R14 case3RTail15 666 21 case3RDrop14 case3RLen14
#print axioms case3RDrop15

theorem case3RLen15 : case3R15.length = 21 := by decide
#print axioms case3RLen15

theorem case3RDrop16 : case3RowAt.drop 708 = case3RTail16 := case3DropStep case3RowAt case3R15 case3RTail16 687 21 case3RDrop15 case3RLen15
#print axioms case3RDrop16

theorem case3RLen16 : case3R16.length = 25 := by decide
#print axioms case3RLen16

theorem case3RDrop17 : case3RowAt.drop 733 = case3RTail17 := case3DropStep case3RowAt case3R16 case3RTail17 708 25 case3RDrop16 case3RLen16
#print axioms case3RDrop17

theorem case3RLen17 : case3R17.length = 35 := by decide
#print axioms case3RLen17

theorem case3RDrop18 : case3RowAt.drop 768 = case3RTail18 := case3DropStep case3RowAt case3R17 case3RTail18 733 35 case3RDrop17 case3RLen17
#print axioms case3RDrop18

theorem case3RLen18 : case3R18.length = 29 := by decide
#print axioms case3RLen18

theorem case3RDrop19 : case3RowAt.drop 797 = case3RTail19 := case3DropStep case3RowAt case3R18 case3RTail19 768 29 case3RDrop18 case3RLen18
#print axioms case3RDrop19

theorem case3RLen19 : case3R19.length = 18 := by decide
#print axioms case3RLen19

theorem case3RDrop20 : case3RowAt.drop 815 = case3RTail20 := case3DropStep case3RowAt case3R19 case3RTail20 797 18 case3RDrop19 case3RLen19
#print axioms case3RDrop20

theorem case3RLen20 : case3R20.length = 15 := by decide
#print axioms case3RLen20

theorem case3RDrop21 : case3RowAt.drop 830 = case3RTail21 := case3DropStep case3RowAt case3R20 case3RTail21 815 15 case3RDrop20 case3RLen20
#print axioms case3RDrop21

theorem case3RLen21 : case3R21.length = 14 := by decide
#print axioms case3RLen21

theorem case3RDrop22 : case3RowAt.drop 844 = case3RTail22 := case3DropStep case3RowAt case3R21 case3RTail22 830 14 case3RDrop21 case3RLen21
#print axioms case3RDrop22

theorem case3RLen22 : case3R22.length = 17 := by decide
#print axioms case3RLen22

theorem case3RDrop23 : case3RowAt.drop 861 = case3RTail23 := case3DropStep case3RowAt case3R22 case3RTail23 844 17 case3RDrop22 case3RLen22
#print axioms case3RDrop23

theorem case3RLen23 : case3R23.length = 25 := by decide
#print axioms case3RLen23

theorem case3RDrop24 : case3RowAt.drop 886 = case3RTail24 := case3DropStep case3RowAt case3R23 case3RTail24 861 25 case3RDrop23 case3RLen23
#print axioms case3RDrop24

theorem case3RLen24 : case3R24.length = 20 := by decide
#print axioms case3RLen24

theorem case3RDrop25 : case3RowAt.drop 906 = case3RTail25 := case3DropStep case3RowAt case3R24 case3RTail25 886 20 case3RDrop24 case3RLen24
#print axioms case3RDrop25

theorem case3RLen25 : case3R25.length = 13 := by decide
#print axioms case3RLen25

theorem case3RDrop26 : case3RowAt.drop 919 = case3RTail26 := case3DropStep case3RowAt case3R25 case3RTail26 906 13 case3RDrop25 case3RLen25
#print axioms case3RDrop26

theorem case3RLen26 : case3R26.length = 10 := by decide
#print axioms case3RLen26

theorem case3RDrop27 : case3RowAt.drop 929 = case3RTail27 := case3DropStep case3RowAt case3R26 case3RTail27 919 10 case3RDrop26 case3RLen26
#print axioms case3RDrop27

theorem case3RLen27 : case3R27.length = 10 := by decide
#print axioms case3RLen27

theorem case3RDrop28 : case3RowAt.drop 939 = case3RTail28 := case3DropStep case3RowAt case3R27 case3RTail28 929 10 case3RDrop27 case3RLen27
#print axioms case3RDrop28

theorem case3RLen28 : case3R28.length = 12 := by decide
#print axioms case3RLen28

theorem case3RDrop29 : case3RowAt.drop 951 = case3RTail29 := case3DropStep case3RowAt case3R28 case3RTail29 939 12 case3RDrop28 case3RLen28
#print axioms case3RDrop29

theorem case3RLen29 : case3R29.length = 18 := by decide
#print axioms case3RLen29

theorem case3RDrop30 : case3RowAt.drop 969 = case3RTail30 := case3DropStep case3RowAt case3R29 case3RTail30 951 18 case3RDrop29 case3RLen29
#print axioms case3RDrop30

theorem case3RLen30 : case3R30.length = 14 := by decide
#print axioms case3RLen30

theorem case3RDrop31 : case3RowAt.drop 983 = case3RTail31 := case3DropStep case3RowAt case3R30 case3RTail31 969 14 case3RDrop30 case3RLen30
#print axioms case3RDrop31

theorem case3RLen31 : case3R31.length = 8 := by decide
#print axioms case3RLen31

theorem case3RDrop32 : case3RowAt.drop 991 = case3RTail32 := case3DropStep case3RowAt case3R31 case3RTail32 983 8 case3RDrop31 case3RLen31
#print axioms case3RDrop32

theorem case3RLen32 : case3R32.length = 6 := by decide
#print axioms case3RLen32

theorem case3RDrop33 : case3RowAt.drop 997 = case3RTail33 := case3DropStep case3RowAt case3R32 case3RTail33 991 6 case3RDrop32 case3RLen32
#print axioms case3RDrop33

theorem case3RLen33 : case3R33.length = 6 := by decide
#print axioms case3RLen33

theorem case3RDrop34 : case3RowAt.drop 1003 = case3RTail34 := case3DropStep case3RowAt case3R33 case3RTail34 997 6 case3RDrop33 case3RLen33
#print axioms case3RDrop34

theorem case3RLen34 : case3R34.length = 9 := by decide
#print axioms case3RLen34

theorem case3RDrop35 : case3RowAt.drop 1012 = case3RTail35 := case3DropStep case3RowAt case3R34 case3RTail35 1003 9 case3RDrop34 case3RLen34
#print axioms case3RDrop35

theorem case3RLen35 : case3R35.length = 13 := by decide
#print axioms case3RLen35

theorem case3RDrop36 : case3RowAt.drop 1025 = case3RTail36 := case3DropStep case3RowAt case3R35 case3RTail36 1012 13 case3RDrop35 case3RLen35
#print axioms case3RDrop36

theorem case3RLen36 : case3R36.length = 9 := by decide
#print axioms case3RLen36

theorem case3RDrop37 : case3RowAt.drop 1034 = case3RTail37 := case3DropStep case3RowAt case3R36 case3RTail37 1025 9 case3RDrop36 case3RLen36
#print axioms case3RDrop37

theorem case3RLen37 : case3R37.length = 5 := by decide
#print axioms case3RLen37

theorem case3RDrop38 : case3RowAt.drop 1039 = case3RTail38 := case3DropStep case3RowAt case3R37 case3RTail38 1034 5 case3RDrop37 case3RLen37
#print axioms case3RDrop38

theorem case3RLen38 : case3R38.length = 3 := by decide
#print axioms case3RLen38

theorem case3RDrop39 : case3RowAt.drop 1042 = case3RTail39 := case3DropStep case3RowAt case3R38 case3RTail39 1039 3 case3RDrop38 case3RLen38
#print axioms case3RDrop39

theorem case3RLen39 : case3R39.length = 4 := by decide
#print axioms case3RLen39

theorem case3RDrop40 : case3RowAt.drop 1046 = case3RTail40 := case3DropStep case3RowAt case3R39 case3RTail40 1042 4 case3RDrop39 case3RLen39
#print axioms case3RDrop40

theorem case3RLen40 : case3R40.length = 6 := by decide
#print axioms case3RLen40

theorem case3RDrop41 : case3RowAt.drop 1052 = case3RTail41 := case3DropStep case3RowAt case3R40 case3RTail41 1046 6 case3RDrop40 case3RLen40
#print axioms case3RDrop41

theorem case3RLen41 : case3R41.length = 9 := by decide
#print axioms case3RLen41

theorem case3RDrop42 : case3RowAt.drop 1061 = case3RTail42 := case3DropStep case3RowAt case3R41 case3RTail42 1052 9 case3RDrop41 case3RLen41
#print axioms case3RDrop42

theorem case3RLen42 : case3R42.length = 6 := by decide
#print axioms case3RLen42

theorem case3RDrop43 : case3RowAt.drop 1067 = case3RTail43 := case3DropStep case3RowAt case3R42 case3RTail43 1061 6 case3RDrop42 case3RLen42
#print axioms case3RDrop43

theorem case3RLen43 : case3R43.length = 2 := by decide
#print axioms case3RLen43

theorem case3RDrop44 : case3RowAt.drop 1069 = case3RTail44 := case3DropStep case3RowAt case3R43 case3RTail44 1067 2 case3RDrop43 case3RLen43
#print axioms case3RDrop44

theorem case3RLen44 : case3R44.length = 1 := by decide
#print axioms case3RLen44

theorem case3RDrop45 : case3RowAt.drop 1070 = case3RTail45 := case3DropStep case3RowAt case3R44 case3RTail45 1069 1 case3RDrop44 case3RLen44
#print axioms case3RDrop45

theorem case3RLen45 : case3R45.length = 2 := by decide
#print axioms case3RLen45

theorem case3RDrop46 : case3RowAt.drop 1072 = case3RTail46 := case3DropStep case3RowAt case3R45 case3RTail46 1070 2 case3RDrop45 case3RLen45
#print axioms case3RDrop46

theorem case3RLen46 : case3R46.length = 4 := by decide
#print axioms case3RLen46

theorem case3RDrop47 : case3RowAt.drop 1076 = case3RTail47 := case3DropStep case3RowAt case3R46 case3RTail47 1072 4 case3RDrop46 case3RLen46
#print axioms case3RDrop47

theorem case3RLen47 : case3R47.length = 6 := by decide
#print axioms case3RLen47

theorem case3RDrop48 : case3RowAt.drop 1082 = case3RTail48 := case3DropStep case3RowAt case3R47 case3RTail48 1076 6 case3RDrop47 case3RLen47
#print axioms case3RDrop48

theorem case3RLen48 : case3R48.length = 4 := by decide
#print axioms case3RLen48

theorem case3RDrop49 : case3RowAt.drop 1086 = case3RTail49 := case3DropStep case3RowAt case3R48 case3RTail49 1082 4 case3RDrop48 case3RLen48
#print axioms case3RDrop49

theorem case3RLen49 : case3R49.length = 1 := by decide
#print axioms case3RLen49

theorem case3RDrop50 : case3RowAt.drop 1087 = case3RTail50 := case3DropStep case3RowAt case3R49 case3RTail50 1086 1 case3RDrop49 case3RLen49
#print axioms case3RDrop50

theorem case3RLen50 : case3R50.length = 0 := by decide
#print axioms case3RLen50

theorem case3RDrop51 : case3RowAt.drop 1087 = case3RTail51 := case3DropStep case3RowAt case3R50 case3RTail51 1087 0 case3RDrop50 case3RLen50
#print axioms case3RDrop51

theorem case3RLen51 : case3R51.length = 1 := by decide
#print axioms case3RLen51

theorem case3RDrop52 : case3RowAt.drop 1088 = case3RTail52 := case3DropStep case3RowAt case3R51 case3RTail52 1087 1 case3RDrop51 case3RLen51
#print axioms case3RDrop52

theorem case3RLen52 : case3R52.length = 2 := by decide
#print axioms case3RLen52

theorem case3RDrop53 : case3RowAt.drop 1090 = case3RTail53 := case3DropStep case3RowAt case3R52 case3RTail53 1088 2 case3RDrop52 case3RLen52
#print axioms case3RDrop53

theorem case3RLen53 : case3R53.length = 4 := by decide
#print axioms case3RLen53

theorem case3RDrop54 : case3RowAt.drop 1094 = case3RTail54 := case3DropStep case3RowAt case3R53 case3RTail54 1090 4 case3RDrop53 case3RLen53
#print axioms case3RDrop54

theorem case3RLen54 : case3R54.length = 2 := by decide
#print axioms case3RLen54

theorem case3RDrop55 : case3RowAt.drop 1096 = case3RTail55 := case3DropStep case3RowAt case3R54 case3RTail55 1094 2 case3RDrop54 case3RLen54
#print axioms case3RDrop55

theorem case3RLen55 : case3R55.length = 0 := by decide
#print axioms case3RLen55

theorem case3RDrop56 : case3RowAt.drop 1096 = case3RTail56 := case3DropStep case3RowAt case3R55 case3RTail56 1096 0 case3RDrop55 case3RLen55
#print axioms case3RDrop56

theorem case3RLen56 : case3R56.length = 0 := by decide
#print axioms case3RLen56

theorem case3RDrop57 : case3RowAt.drop 1096 = case3RTail57 := case3DropStep case3RowAt case3R56 case3RTail57 1096 0 case3RDrop56 case3RLen56
#print axioms case3RDrop57

theorem case3RLen57 : case3R57.length = 0 := by decide
#print axioms case3RLen57

theorem case3RDrop58 : case3RowAt.drop 1096 = case3RTail58 := case3DropStep case3RowAt case3R57 case3RTail58 1096 0 case3RDrop57 case3RLen57
#print axioms case3RDrop58

theorem case3RLen58 : case3R58.length = 1 := by decide
#print axioms case3RLen58

theorem case3RDrop59 : case3RowAt.drop 1097 = case3RTail59 := case3DropStep case3RowAt case3R58 case3RTail59 1096 1 case3RDrop58 case3RLen58
#print axioms case3RDrop59

theorem case3RLen59 : case3R59.length = 2 := by decide
#print axioms case3RLen59

theorem case3RDrop60 : case3RowAt.drop 1099 = case3RTail60 := case3DropStep case3RowAt case3R59 case3RTail60 1097 2 case3RDrop59 case3RLen59
#print axioms case3RDrop60

theorem case3RLen60 : case3R60.length = 1 := by decide
#print axioms case3RLen60

theorem case3RDrop61 : case3RowAt.drop 1100 = case3RTail61 := case3DropStep case3RowAt case3R60 case3RTail61 1099 1 case3RDrop60 case3RLen60
#print axioms case3RDrop61

theorem case3RLen61 : case3R61.length = 0 := by decide
#print axioms case3RLen61

theorem case3RDrop62 : case3RowAt.drop 1100 = case3RTail62 := case3DropStep case3RowAt case3R61 case3RTail62 1100 0 case3RDrop61 case3RLen61
#print axioms case3RDrop62

theorem case3RLen62 : case3R62.length = 0 := by decide
#print axioms case3RLen62

theorem case3RDrop63 : case3RowAt.drop 1100 = case3RTail63 := case3DropStep case3RowAt case3R62 case3RTail63 1100 0 case3RDrop62 case3RLen62
#print axioms case3RDrop63

theorem case3RLen63 : case3R63.length = 0 := by decide
#print axioms case3RLen63

theorem case3RDrop64 : case3RowAt.drop 1100 = case3RTail64 := case3DropStep case3RowAt case3R63 case3RTail64 1100 0 case3RDrop63 case3RLen63
#print axioms case3RDrop64

theorem case3RLen64 : case3R64.length = 0 := by decide
#print axioms case3RLen64

theorem case3RDrop65 : case3RowAt.drop 1100 = case3RTail65 := case3DropStep case3RowAt case3R64 case3RTail65 1100 0 case3RDrop64 case3RLen64
#print axioms case3RDrop65

theorem case3RLen65 : case3R65.length = 1 := by decide
#print axioms case3RLen65

theorem case3RDrop66 : case3RowAt.drop 1101 = case3RTail66 := case3DropStep case3RowAt case3R65 case3RTail66 1100 1 case3RDrop65 case3RLen65
#print axioms case3RDrop66

theorem case3RLen66 : case3R66.length = 83 := by decide
#print axioms case3RLen66

theorem case3RDrop67 : case3RowAt.drop 1184 = case3RTail67 := case3DropStep case3RowAt case3R66 case3RTail67 1101 83 case3RDrop66 case3RLen66
#print axioms case3RDrop67

theorem case3RLen67 : case3R67.length = 57 := by decide
#print axioms case3RLen67

theorem case3RDrop68 : case3RowAt.drop 1241 = case3RTail68 := case3DropStep case3RowAt case3R67 case3RTail68 1184 57 case3RDrop67 case3RLen67
#print axioms case3RDrop68

theorem case3RLen68 : case3R68.length = 46 := by decide
#print axioms case3RLen68

theorem case3RDrop69 : case3RowAt.drop 1287 = case3RTail69 := case3DropStep case3RowAt case3R68 case3RTail69 1241 46 case3RDrop68 case3RLen68
#print axioms case3RDrop69

theorem case3RLen69 : case3R69.length = 47 := by decide
#print axioms case3RLen69

theorem case3RDrop70 : case3RowAt.drop 1334 = case3RTail70 := case3DropStep case3RowAt case3R69 case3RTail70 1287 47 case3RDrop69 case3RLen69
#print axioms case3RDrop70

theorem case3RLen70 : case3R70.length = 54 := by decide
#print axioms case3RLen70

theorem case3RDrop71 : case3RowAt.drop 1388 = case3RTail71 := case3DropStep case3RowAt case3R70 case3RTail71 1334 54 case3RDrop70 case3RLen70
#print axioms case3RDrop71

theorem case3RLen71 : case3R71.length = 70 := by decide
#print axioms case3RLen71

theorem case3RDrop72 : case3RowAt.drop 1458 = case3RTail72 := case3DropStep case3RowAt case3R71 case3RTail72 1388 70 case3RDrop71 case3RLen71
#print axioms case3RDrop72

theorem case3RLen72 : case3R72.length = 57 := by decide
#print axioms case3RLen72

theorem case3RDrop73 : case3RowAt.drop 1515 = case3RTail73 := case3DropStep case3RowAt case3R72 case3RTail73 1458 57 case3RDrop72 case3RLen72
#print axioms case3RDrop73

theorem case3RLen73 : case3R73.length = 38 := by decide
#print axioms case3RLen73

theorem case3RDrop74 : case3RowAt.drop 1553 = case3RTail74 := case3DropStep case3RowAt case3R73 case3RTail74 1515 38 case3RDrop73 case3RLen73
#print axioms case3RDrop74

theorem case3RLen74 : case3R74.length = 31 := by decide
#print axioms case3RLen74

theorem case3RDrop75 : case3RowAt.drop 1584 = case3RTail75 := case3DropStep case3RowAt case3R74 case3RTail75 1553 31 case3RDrop74 case3RLen74
#print axioms case3RDrop75

theorem case3RLen75 : case3R75.length = 31 := by decide
#print axioms case3RLen75

theorem case3RDrop76 : case3RowAt.drop 1615 = case3RTail76 := case3DropStep case3RowAt case3R75 case3RTail76 1584 31 case3RDrop75 case3RLen75
#print axioms case3RDrop76

theorem case3RLen76 : case3R76.length = 37 := by decide
#print axioms case3RLen76

theorem case3RDrop77 : case3RowAt.drop 1652 = case3RTail77 := case3DropStep case3RowAt case3R76 case3RTail77 1615 37 case3RDrop76 case3RLen76
#print axioms case3RDrop77

theorem case3RLen77 : case3R77.length = 48 := by decide
#print axioms case3RLen77

theorem case3RDrop78 : case3RowAt.drop 1700 = case3RTail78 := case3DropStep case3RowAt case3R77 case3RTail78 1652 48 case3RDrop77 case3RLen77
#print axioms case3RDrop78

theorem case3RLen78 : case3R78.length = 41 := by decide
#print axioms case3RLen78

theorem case3RDrop79 : case3RowAt.drop 1741 = case3RTail79 := case3DropStep case3RowAt case3R78 case3RTail79 1700 41 case3RDrop78 case3RLen78
#print axioms case3RDrop79

theorem case3RLen79 : case3R79.length = 26 := by decide
#print axioms case3RLen79

theorem case3RDrop80 : case3RowAt.drop 1767 = case3RTail80 := case3DropStep case3RowAt case3R79 case3RTail80 1741 26 case3RDrop79 case3RLen79
#print axioms case3RDrop80

theorem case3RLen80 : case3R80.length = 21 := by decide
#print axioms case3RLen80

theorem case3RDrop81 : case3RowAt.drop 1788 = case3RTail81 := case3DropStep case3RowAt case3R80 case3RTail81 1767 21 case3RDrop80 case3RLen80
#print axioms case3RDrop81

theorem case3RLen81 : case3R81.length = 21 := by decide
#print axioms case3RLen81

theorem case3RDrop82 : case3RowAt.drop 1809 = case3RTail82 := case3DropStep case3RowAt case3R81 case3RTail82 1788 21 case3RDrop81 case3RLen81
#print axioms case3RDrop82

theorem case3RLen82 : case3R82.length = 25 := by decide
#print axioms case3RLen82

theorem case3RDrop83 : case3RowAt.drop 1834 = case3RTail83 := case3DropStep case3RowAt case3R82 case3RTail83 1809 25 case3RDrop82 case3RLen82
#print axioms case3RDrop83

theorem case3RLen83 : case3R83.length = 35 := by decide
#print axioms case3RLen83

theorem case3RDrop84 : case3RowAt.drop 1869 = case3RTail84 := case3DropStep case3RowAt case3R83 case3RTail84 1834 35 case3RDrop83 case3RLen83
#print axioms case3RDrop84

theorem case3RLen84 : case3R84.length = 29 := by decide
#print axioms case3RLen84

theorem case3RDrop85 : case3RowAt.drop 1898 = case3RTail85 := case3DropStep case3RowAt case3R84 case3RTail85 1869 29 case3RDrop84 case3RLen84
#print axioms case3RDrop85

theorem case3RLen85 : case3R85.length = 18 := by decide
#print axioms case3RLen85

theorem case3RDrop86 : case3RowAt.drop 1916 = case3RTail86 := case3DropStep case3RowAt case3R85 case3RTail86 1898 18 case3RDrop85 case3RLen85
#print axioms case3RDrop86

theorem case3RLen86 : case3R86.length = 15 := by decide
#print axioms case3RLen86

theorem case3RDrop87 : case3RowAt.drop 1931 = case3RTail87 := case3DropStep case3RowAt case3R86 case3RTail87 1916 15 case3RDrop86 case3RLen86
#print axioms case3RDrop87

theorem case3RLen87 : case3R87.length = 14 := by decide
#print axioms case3RLen87

theorem case3RDrop88 : case3RowAt.drop 1945 = case3RTail88 := case3DropStep case3RowAt case3R87 case3RTail88 1931 14 case3RDrop87 case3RLen87
#print axioms case3RDrop88

theorem case3RLen88 : case3R88.length = 17 := by decide
#print axioms case3RLen88

theorem case3RDrop89 : case3RowAt.drop 1962 = case3RTail89 := case3DropStep case3RowAt case3R88 case3RTail89 1945 17 case3RDrop88 case3RLen88
#print axioms case3RDrop89

theorem case3RLen89 : case3R89.length = 25 := by decide
#print axioms case3RLen89

theorem case3RDrop90 : case3RowAt.drop 1987 = case3RTail90 := case3DropStep case3RowAt case3R89 case3RTail90 1962 25 case3RDrop89 case3RLen89
#print axioms case3RDrop90

theorem case3RLen90 : case3R90.length = 20 := by decide
#print axioms case3RLen90

theorem case3RDrop91 : case3RowAt.drop 2007 = case3RTail91 := case3DropStep case3RowAt case3R90 case3RTail91 1987 20 case3RDrop90 case3RLen90
#print axioms case3RDrop91

theorem case3RLen91 : case3R91.length = 13 := by decide
#print axioms case3RLen91

theorem case3RDrop92 : case3RowAt.drop 2020 = case3RTail92 := case3DropStep case3RowAt case3R91 case3RTail92 2007 13 case3RDrop91 case3RLen91
#print axioms case3RDrop92

theorem case3RLen92 : case3R92.length = 10 := by decide
#print axioms case3RLen92

theorem case3RDrop93 : case3RowAt.drop 2030 = case3RTail93 := case3DropStep case3RowAt case3R92 case3RTail93 2020 10 case3RDrop92 case3RLen92
#print axioms case3RDrop93

theorem case3RLen93 : case3R93.length = 10 := by decide
#print axioms case3RLen93

theorem case3RDrop94 : case3RowAt.drop 2040 = case3RTail94 := case3DropStep case3RowAt case3R93 case3RTail94 2030 10 case3RDrop93 case3RLen93
#print axioms case3RDrop94

theorem case3RLen94 : case3R94.length = 12 := by decide
#print axioms case3RLen94

theorem case3RDrop95 : case3RowAt.drop 2052 = case3RTail95 := case3DropStep case3RowAt case3R94 case3RTail95 2040 12 case3RDrop94 case3RLen94
#print axioms case3RDrop95

theorem case3RLen95 : case3R95.length = 18 := by decide
#print axioms case3RLen95

theorem case3RDrop96 : case3RowAt.drop 2070 = case3RTail96 := case3DropStep case3RowAt case3R95 case3RTail96 2052 18 case3RDrop95 case3RLen95
#print axioms case3RDrop96

theorem case3RLen96 : case3R96.length = 14 := by decide
#print axioms case3RLen96

theorem case3RDrop97 : case3RowAt.drop 2084 = case3RTail97 := case3DropStep case3RowAt case3R96 case3RTail97 2070 14 case3RDrop96 case3RLen96
#print axioms case3RDrop97

theorem case3RLen97 : case3R97.length = 8 := by decide
#print axioms case3RLen97

theorem case3RDrop98 : case3RowAt.drop 2092 = case3RTail98 := case3DropStep case3RowAt case3R97 case3RTail98 2084 8 case3RDrop97 case3RLen97
#print axioms case3RDrop98

theorem case3RLen98 : case3R98.length = 6 := by decide
#print axioms case3RLen98

theorem case3RDrop99 : case3RowAt.drop 2098 = case3RTail99 := case3DropStep case3RowAt case3R98 case3RTail99 2092 6 case3RDrop98 case3RLen98
#print axioms case3RDrop99

theorem case3RLen99 : case3R99.length = 6 := by decide
#print axioms case3RLen99

theorem case3RDrop100 : case3RowAt.drop 2104 = case3RTail100 := case3DropStep case3RowAt case3R99 case3RTail100 2098 6 case3RDrop99 case3RLen99
#print axioms case3RDrop100

theorem case3RLen100 : case3R100.length = 9 := by decide
#print axioms case3RLen100

theorem case3RDrop101 : case3RowAt.drop 2113 = case3RTail101 := case3DropStep case3RowAt case3R100 case3RTail101 2104 9 case3RDrop100 case3RLen100
#print axioms case3RDrop101

theorem case3RLen101 : case3R101.length = 13 := by decide
#print axioms case3RLen101

theorem case3RDrop102 : case3RowAt.drop 2126 = case3RTail102 := case3DropStep case3RowAt case3R101 case3RTail102 2113 13 case3RDrop101 case3RLen101
#print axioms case3RDrop102

theorem case3RLen102 : case3R102.length = 9 := by decide
#print axioms case3RLen102

theorem case3RDrop103 : case3RowAt.drop 2135 = case3RTail103 := case3DropStep case3RowAt case3R102 case3RTail103 2126 9 case3RDrop102 case3RLen102
#print axioms case3RDrop103

theorem case3RLen103 : case3R103.length = 5 := by decide
#print axioms case3RLen103

theorem case3RDrop104 : case3RowAt.drop 2140 = case3RTail104 := case3DropStep case3RowAt case3R103 case3RTail104 2135 5 case3RDrop103 case3RLen103
#print axioms case3RDrop104

theorem case3RLen104 : case3R104.length = 3 := by decide
#print axioms case3RLen104

theorem case3RDrop105 : case3RowAt.drop 2143 = case3RTail105 := case3DropStep case3RowAt case3R104 case3RTail105 2140 3 case3RDrop104 case3RLen104
#print axioms case3RDrop105

theorem case3RLen105 : case3R105.length = 4 := by decide
#print axioms case3RLen105

theorem case3RDrop106 : case3RowAt.drop 2147 = case3RTail106 := case3DropStep case3RowAt case3R105 case3RTail106 2143 4 case3RDrop105 case3RLen105
#print axioms case3RDrop106

theorem case3RLen106 : case3R106.length = 6 := by decide
#print axioms case3RLen106

theorem case3RDrop107 : case3RowAt.drop 2153 = case3RTail107 := case3DropStep case3RowAt case3R106 case3RTail107 2147 6 case3RDrop106 case3RLen106
#print axioms case3RDrop107

theorem case3RLen107 : case3R107.length = 9 := by decide
#print axioms case3RLen107

theorem case3RDrop108 : case3RowAt.drop 2162 = case3RTail108 := case3DropStep case3RowAt case3R107 case3RTail108 2153 9 case3RDrop107 case3RLen107
#print axioms case3RDrop108

theorem case3RLen108 : case3R108.length = 6 := by decide
#print axioms case3RLen108

theorem case3RDrop109 : case3RowAt.drop 2168 = case3RTail109 := case3DropStep case3RowAt case3R108 case3RTail109 2162 6 case3RDrop108 case3RLen108
#print axioms case3RDrop109

theorem case3RLen109 : case3R109.length = 2 := by decide
#print axioms case3RLen109

theorem case3RDrop110 : case3RowAt.drop 2170 = case3RTail110 := case3DropStep case3RowAt case3R109 case3RTail110 2168 2 case3RDrop109 case3RLen109
#print axioms case3RDrop110

theorem case3RLen110 : case3R110.length = 1 := by decide
#print axioms case3RLen110

theorem case3RDrop111 : case3RowAt.drop 2171 = case3RTail111 := case3DropStep case3RowAt case3R110 case3RTail111 2170 1 case3RDrop110 case3RLen110
#print axioms case3RDrop111

theorem case3RLen111 : case3R111.length = 2 := by decide
#print axioms case3RLen111

theorem case3RDrop112 : case3RowAt.drop 2173 = case3RTail112 := case3DropStep case3RowAt case3R111 case3RTail112 2171 2 case3RDrop111 case3RLen111
#print axioms case3RDrop112

theorem case3RLen112 : case3R112.length = 4 := by decide
#print axioms case3RLen112

theorem case3RDrop113 : case3RowAt.drop 2177 = case3RTail113 := case3DropStep case3RowAt case3R112 case3RTail113 2173 4 case3RDrop112 case3RLen112
#print axioms case3RDrop113

theorem case3RLen113 : case3R113.length = 6 := by decide
#print axioms case3RLen113

theorem case3RDrop114 : case3RowAt.drop 2183 = case3RTail114 := case3DropStep case3RowAt case3R113 case3RTail114 2177 6 case3RDrop113 case3RLen113
#print axioms case3RDrop114

theorem case3RLen114 : case3R114.length = 4 := by decide
#print axioms case3RLen114

theorem case3RDrop115 : case3RowAt.drop 2187 = case3RTail115 := case3DropStep case3RowAt case3R114 case3RTail115 2183 4 case3RDrop114 case3RLen114
#print axioms case3RDrop115

theorem case3RLen115 : case3R115.length = 1 := by decide
#print axioms case3RLen115

theorem case3RDrop116 : case3RowAt.drop 2188 = case3RTail116 := case3DropStep case3RowAt case3R115 case3RTail116 2187 1 case3RDrop115 case3RLen115
#print axioms case3RDrop116

theorem case3RLen116 : case3R116.length = 0 := by decide
#print axioms case3RLen116

theorem case3RDrop117 : case3RowAt.drop 2188 = case3RTail117 := case3DropStep case3RowAt case3R116 case3RTail117 2188 0 case3RDrop116 case3RLen116
#print axioms case3RDrop117

theorem case3RLen117 : case3R117.length = 1 := by decide
#print axioms case3RLen117

theorem case3RDrop118 : case3RowAt.drop 2189 = case3RTail118 := case3DropStep case3RowAt case3R117 case3RTail118 2188 1 case3RDrop117 case3RLen117
#print axioms case3RDrop118

theorem case3RLen118 : case3R118.length = 2 := by decide
#print axioms case3RLen118

theorem case3RDrop119 : case3RowAt.drop 2191 = case3RTail119 := case3DropStep case3RowAt case3R118 case3RTail119 2189 2 case3RDrop118 case3RLen118
#print axioms case3RDrop119

theorem case3RLen119 : case3R119.length = 4 := by decide
#print axioms case3RLen119

theorem case3RDrop120 : case3RowAt.drop 2195 = case3RTail120 := case3DropStep case3RowAt case3R119 case3RTail120 2191 4 case3RDrop119 case3RLen119
#print axioms case3RDrop120

theorem case3RLen120 : case3R120.length = 2 := by decide
#print axioms case3RLen120

theorem case3RDrop121 : case3RowAt.drop 2197 = case3RTail121 := case3DropStep case3RowAt case3R120 case3RTail121 2195 2 case3RDrop120 case3RLen120
#print axioms case3RDrop121

theorem case3RLen121 : case3R121.length = 0 := by decide
#print axioms case3RLen121

theorem case3RDrop122 : case3RowAt.drop 2197 = case3RTail122 := case3DropStep case3RowAt case3R121 case3RTail122 2197 0 case3RDrop121 case3RLen121
#print axioms case3RDrop122

theorem case3RLen122 : case3R122.length = 0 := by decide
#print axioms case3RLen122

theorem case3RDrop123 : case3RowAt.drop 2197 = case3RTail123 := case3DropStep case3RowAt case3R122 case3RTail123 2197 0 case3RDrop122 case3RLen122
#print axioms case3RDrop123

theorem case3RLen123 : case3R123.length = 0 := by decide
#print axioms case3RLen123

theorem case3RDrop124 : case3RowAt.drop 2197 = case3RTail124 := case3DropStep case3RowAt case3R123 case3RTail124 2197 0 case3RDrop123 case3RLen123
#print axioms case3RDrop124

theorem case3RLen124 : case3R124.length = 1 := by decide
#print axioms case3RLen124

theorem case3RDrop125 : case3RowAt.drop 2198 = case3RTail125 := case3DropStep case3RowAt case3R124 case3RTail125 2197 1 case3RDrop124 case3RLen124
#print axioms case3RDrop125

theorem case3RLen125 : case3R125.length = 2 := by decide
#print axioms case3RLen125

theorem case3RDrop126 : case3RowAt.drop 2200 = case3RTail126 := case3DropStep case3RowAt case3R125 case3RTail126 2198 2 case3RDrop125 case3RLen125
#print axioms case3RDrop126

theorem case3RLen126 : case3R126.length = 1 := by decide
#print axioms case3RLen126

theorem case3RDrop127 : case3RowAt.drop 2201 = case3RTail127 := case3DropStep case3RowAt case3R126 case3RTail127 2200 1 case3RDrop126 case3RLen126
#print axioms case3RDrop127

theorem case3RLen127 : case3R127.length = 0 := by decide
#print axioms case3RLen127

theorem case3RDrop128 : case3RowAt.drop 2201 = case3RTail128 := case3DropStep case3RowAt case3R127 case3RTail128 2201 0 case3RDrop127 case3RLen127
#print axioms case3RDrop128

theorem case3RLen128 : case3R128.length = 0 := by decide
#print axioms case3RLen128

theorem case3RDrop129 : case3RowAt.drop 2201 = case3RTail129 := case3DropStep case3RowAt case3R128 case3RTail129 2201 0 case3RDrop128 case3RLen128
#print axioms case3RDrop129

theorem case3RLen129 : case3R129.length = 0 := by decide
#print axioms case3RLen129

theorem case3RDrop130 : case3RowAt.drop 2201 = case3RTail130 := case3DropStep case3RowAt case3R129 case3RTail130 2201 0 case3RDrop129 case3RLen129
#print axioms case3RDrop130

theorem case3RLen130 : case3R130.length = 0 := by decide
#print axioms case3RLen130

theorem case3RDrop131 : case3RowAt.drop 2201 = case3RTail131 := case3DropStep case3RowAt case3R130 case3RTail131 2201 0 case3RDrop130 case3RLen130
#print axioms case3RDrop131

theorem case3RLen131 : case3R131.length = 1 := by decide
#print axioms case3RLen131

theorem case3RDrop132 : case3RowAt.drop 2202 = case3RTail132 := case3DropStep case3RowAt case3R131 case3RTail132 2201 1 case3RDrop131 case3RLen131
#print axioms case3RDrop132

theorem case3BPartDrop0 : case3BTable.drop 0 = case3BPartTail0 := rfl
#print axioms case3BPartDrop0

theorem case3BPartLen0 : case3BPart0.length = 28 := by decide
#print axioms case3BPartLen0

theorem case3BPartDrop1 : case3BTable.drop 28 = case3BPartTail1 := case3DropStep case3BTable case3BPart0 case3BPartTail1 0 28 case3BPartDrop0 case3BPartLen0
#print axioms case3BPartDrop1

theorem case3BPartLen1 : case3BPart1.length = 28 := by decide
#print axioms case3BPartLen1

theorem case3BPartDrop2 : case3BTable.drop 56 = case3BPartTail2 := case3DropStep case3BTable case3BPart1 case3BPartTail2 28 28 case3BPartDrop1 case3BPartLen1
#print axioms case3BPartDrop2

theorem case3BPartLen2 : case3BPart2.length = 28 := by decide
#print axioms case3BPartLen2

theorem case3BPartDrop3 : case3BTable.drop 84 = case3BPartTail3 := case3DropStep case3BTable case3BPart2 case3BPartTail3 56 28 case3BPartDrop2 case3BPartLen2
#print axioms case3BPartDrop3

theorem case3BPartLen3 : case3BPart3.length = 28 := by decide
#print axioms case3BPartLen3

theorem case3BPartDrop4 : case3BTable.drop 112 = case3BPartTail4 := case3DropStep case3BTable case3BPart3 case3BPartTail4 84 28 case3BPartDrop3 case3BPartLen3
#print axioms case3BPartDrop4

theorem case3BPartLen4 : case3BPart4.length = 28 := by decide
#print axioms case3BPartLen4

theorem case3BPartDrop5 : case3BTable.drop 140 = case3BPartTail5 := case3DropStep case3BTable case3BPart4 case3BPartTail5 112 28 case3BPartDrop4 case3BPartLen4
#print axioms case3BPartDrop5

theorem case3BPartLen5 : case3BPart5.length = 28 := by decide
#print axioms case3BPartLen5

theorem case3BPartDrop6 : case3BTable.drop 168 = case3BPartTail6 := case3DropStep case3BTable case3BPart5 case3BPartTail6 140 28 case3BPartDrop5 case3BPartLen5
#print axioms case3BPartDrop6

theorem case3BPartLen6 : case3BPart6.length = 28 := by decide
#print axioms case3BPartLen6

theorem case3BPartDrop7 : case3BTable.drop 196 = case3BPartTail7 := case3DropStep case3BTable case3BPart6 case3BPartTail7 168 28 case3BPartDrop6 case3BPartLen6
#print axioms case3BPartDrop7

theorem case3BPartLen7 : case3BPart7.length = 28 := by decide
#print axioms case3BPartLen7

theorem case3BPartDrop8 : case3BTable.drop 224 = case3BPartTail8 := case3DropStep case3BTable case3BPart7 case3BPartTail8 196 28 case3BPartDrop7 case3BPartLen7
#print axioms case3BPartDrop8

theorem case3BPartLen8 : case3BPart8.length = 28 := by decide
#print axioms case3BPartLen8

theorem case3BPartDrop9 : case3BTable.drop 252 = case3BPartTail9 := case3DropStep case3BTable case3BPart8 case3BPartTail9 224 28 case3BPartDrop8 case3BPartLen8
#print axioms case3BPartDrop9

theorem case3BPartLen9 : case3BPart9.length = 24 := by decide
#print axioms case3BPartLen9

theorem case3BPartDrop10 : case3BTable.drop 276 = case3BPartTail10 := case3DropStep case3BTable case3BPart9 case3BPartTail10 252 24 case3BPartDrop9 case3BPartLen9
#print axioms case3BPartDrop10

end Conjectures.Erdos.P931.FourThree
