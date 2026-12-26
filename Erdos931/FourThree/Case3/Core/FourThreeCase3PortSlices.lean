module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3SliceAt0 : case3RowBlockSlice 0 = case3R0 := by
  change (case3RowAt.drop 0).take 83 = case3R0
  rw [case3RDrop0]
  exact List.take_left' (l₂ := case3RTail1) case3RLen0
#print axioms case3SliceAt0

theorem case3SliceAt1 : case3RowBlockSlice 1 = case3R1 := by
  change (case3RowAt.drop 83).take 57 = case3R1
  rw [case3RDrop1]
  exact List.take_left' (l₂ := case3RTail2) case3RLen1
#print axioms case3SliceAt1

theorem case3SliceAt2 : case3RowBlockSlice 2 = case3R2 := by
  change (case3RowAt.drop 140).take 46 = case3R2
  rw [case3RDrop2]
  exact List.take_left' (l₂ := case3RTail3) case3RLen2
#print axioms case3SliceAt2

theorem case3SliceAt3 : case3RowBlockSlice 3 = case3R3 := by
  change (case3RowAt.drop 186).take 47 = case3R3
  rw [case3RDrop3]
  exact List.take_left' (l₂ := case3RTail4) case3RLen3
#print axioms case3SliceAt3

theorem case3SliceAt4 : case3RowBlockSlice 4 = case3R4 := by
  change (case3RowAt.drop 233).take 54 = case3R4
  rw [case3RDrop4]
  exact List.take_left' (l₂ := case3RTail5) case3RLen4
#print axioms case3SliceAt4

theorem case3SliceAt5 : case3RowBlockSlice 5 = case3R5 := by
  change (case3RowAt.drop 287).take 70 = case3R5
  rw [case3RDrop5]
  exact List.take_left' (l₂ := case3RTail6) case3RLen5
#print axioms case3SliceAt5

theorem case3SliceAt6 : case3RowBlockSlice 6 = case3R6 := by
  change (case3RowAt.drop 357).take 57 = case3R6
  rw [case3RDrop6]
  exact List.take_left' (l₂ := case3RTail7) case3RLen6
#print axioms case3SliceAt6

theorem case3SliceAt7 : case3RowBlockSlice 7 = case3R7 := by
  change (case3RowAt.drop 414).take 38 = case3R7
  rw [case3RDrop7]
  exact List.take_left' (l₂ := case3RTail8) case3RLen7
#print axioms case3SliceAt7

theorem case3SliceAt8 : case3RowBlockSlice 8 = case3R8 := by
  change (case3RowAt.drop 452).take 31 = case3R8
  rw [case3RDrop8]
  exact List.take_left' (l₂ := case3RTail9) case3RLen8
#print axioms case3SliceAt8

theorem case3SliceAt9 : case3RowBlockSlice 9 = case3R9 := by
  change (case3RowAt.drop 483).take 31 = case3R9
  rw [case3RDrop9]
  exact List.take_left' (l₂ := case3RTail10) case3RLen9
#print axioms case3SliceAt9

theorem case3SliceAt10 : case3RowBlockSlice 10 = case3R10 := by
  change (case3RowAt.drop 514).take 37 = case3R10
  rw [case3RDrop10]
  exact List.take_left' (l₂ := case3RTail11) case3RLen10
#print axioms case3SliceAt10

theorem case3SliceAt11 : case3RowBlockSlice 11 = case3R11 := by
  change (case3RowAt.drop 551).take 48 = case3R11
  rw [case3RDrop11]
  exact List.take_left' (l₂ := case3RTail12) case3RLen11
#print axioms case3SliceAt11

theorem case3SliceAt12 : case3RowBlockSlice 12 = case3R12 := by
  change (case3RowAt.drop 599).take 41 = case3R12
  rw [case3RDrop12]
  exact List.take_left' (l₂ := case3RTail13) case3RLen12
#print axioms case3SliceAt12

theorem case3SliceAt13 : case3RowBlockSlice 13 = case3R13 := by
  change (case3RowAt.drop 640).take 26 = case3R13
  rw [case3RDrop13]
  exact List.take_left' (l₂ := case3RTail14) case3RLen13
#print axioms case3SliceAt13

theorem case3SliceAt14 : case3RowBlockSlice 14 = case3R14 := by
  change (case3RowAt.drop 666).take 21 = case3R14
  rw [case3RDrop14]
  exact List.take_left' (l₂ := case3RTail15) case3RLen14
#print axioms case3SliceAt14

theorem case3SliceAt15 : case3RowBlockSlice 15 = case3R15 := by
  change (case3RowAt.drop 687).take 21 = case3R15
  rw [case3RDrop15]
  exact List.take_left' (l₂ := case3RTail16) case3RLen15
#print axioms case3SliceAt15

theorem case3SliceAt16 : case3RowBlockSlice 16 = case3R16 := by
  change (case3RowAt.drop 708).take 25 = case3R16
  rw [case3RDrop16]
  exact List.take_left' (l₂ := case3RTail17) case3RLen16
#print axioms case3SliceAt16

theorem case3SliceAt17 : case3RowBlockSlice 17 = case3R17 := by
  change (case3RowAt.drop 733).take 35 = case3R17
  rw [case3RDrop17]
  exact List.take_left' (l₂ := case3RTail18) case3RLen17
#print axioms case3SliceAt17

theorem case3SliceAt18 : case3RowBlockSlice 18 = case3R18 := by
  change (case3RowAt.drop 768).take 29 = case3R18
  rw [case3RDrop18]
  exact List.take_left' (l₂ := case3RTail19) case3RLen18
#print axioms case3SliceAt18

theorem case3SliceAt19 : case3RowBlockSlice 19 = case3R19 := by
  change (case3RowAt.drop 797).take 18 = case3R19
  rw [case3RDrop19]
  exact List.take_left' (l₂ := case3RTail20) case3RLen19
#print axioms case3SliceAt19

theorem case3SliceAt20 : case3RowBlockSlice 20 = case3R20 := by
  change (case3RowAt.drop 815).take 15 = case3R20
  rw [case3RDrop20]
  exact List.take_left' (l₂ := case3RTail21) case3RLen20
#print axioms case3SliceAt20

theorem case3SliceAt21 : case3RowBlockSlice 21 = case3R21 := by
  change (case3RowAt.drop 830).take 14 = case3R21
  rw [case3RDrop21]
  exact List.take_left' (l₂ := case3RTail22) case3RLen21
#print axioms case3SliceAt21

theorem case3SliceAt22 : case3RowBlockSlice 22 = case3R22 := by
  change (case3RowAt.drop 844).take 17 = case3R22
  rw [case3RDrop22]
  exact List.take_left' (l₂ := case3RTail23) case3RLen22
#print axioms case3SliceAt22

theorem case3SliceAt23 : case3RowBlockSlice 23 = case3R23 := by
  change (case3RowAt.drop 861).take 25 = case3R23
  rw [case3RDrop23]
  exact List.take_left' (l₂ := case3RTail24) case3RLen23
#print axioms case3SliceAt23

theorem case3SliceAt24 : case3RowBlockSlice 24 = case3R24 := by
  change (case3RowAt.drop 886).take 20 = case3R24
  rw [case3RDrop24]
  exact List.take_left' (l₂ := case3RTail25) case3RLen24
#print axioms case3SliceAt24

theorem case3SliceAt25 : case3RowBlockSlice 25 = case3R25 := by
  change (case3RowAt.drop 906).take 13 = case3R25
  rw [case3RDrop25]
  exact List.take_left' (l₂ := case3RTail26) case3RLen25
#print axioms case3SliceAt25

theorem case3SliceAt26 : case3RowBlockSlice 26 = case3R26 := by
  change (case3RowAt.drop 919).take 10 = case3R26
  rw [case3RDrop26]
  exact List.take_left' (l₂ := case3RTail27) case3RLen26
#print axioms case3SliceAt26

theorem case3SliceAt27 : case3RowBlockSlice 27 = case3R27 := by
  change (case3RowAt.drop 929).take 10 = case3R27
  rw [case3RDrop27]
  exact List.take_left' (l₂ := case3RTail28) case3RLen27
#print axioms case3SliceAt27

theorem case3SliceAt28 : case3RowBlockSlice 28 = case3R28 := by
  change (case3RowAt.drop 939).take 12 = case3R28
  rw [case3RDrop28]
  exact List.take_left' (l₂ := case3RTail29) case3RLen28
#print axioms case3SliceAt28

theorem case3SliceAt29 : case3RowBlockSlice 29 = case3R29 := by
  change (case3RowAt.drop 951).take 18 = case3R29
  rw [case3RDrop29]
  exact List.take_left' (l₂ := case3RTail30) case3RLen29
#print axioms case3SliceAt29

theorem case3SliceAt30 : case3RowBlockSlice 30 = case3R30 := by
  change (case3RowAt.drop 969).take 14 = case3R30
  rw [case3RDrop30]
  exact List.take_left' (l₂ := case3RTail31) case3RLen30
#print axioms case3SliceAt30

theorem case3SliceAt31 : case3RowBlockSlice 31 = case3R31 := by
  change (case3RowAt.drop 983).take 8 = case3R31
  rw [case3RDrop31]
  exact List.take_left' (l₂ := case3RTail32) case3RLen31
#print axioms case3SliceAt31

theorem case3SliceAt32 : case3RowBlockSlice 32 = case3R32 := by
  change (case3RowAt.drop 991).take 6 = case3R32
  rw [case3RDrop32]
  exact List.take_left' (l₂ := case3RTail33) case3RLen32
#print axioms case3SliceAt32

theorem case3SliceAt33 : case3RowBlockSlice 33 = case3R33 := by
  change (case3RowAt.drop 997).take 6 = case3R33
  rw [case3RDrop33]
  exact List.take_left' (l₂ := case3RTail34) case3RLen33
#print axioms case3SliceAt33

theorem case3SliceAt34 : case3RowBlockSlice 34 = case3R34 := by
  change (case3RowAt.drop 1003).take 9 = case3R34
  rw [case3RDrop34]
  exact List.take_left' (l₂ := case3RTail35) case3RLen34
#print axioms case3SliceAt34

theorem case3SliceAt35 : case3RowBlockSlice 35 = case3R35 := by
  change (case3RowAt.drop 1012).take 13 = case3R35
  rw [case3RDrop35]
  exact List.take_left' (l₂ := case3RTail36) case3RLen35
#print axioms case3SliceAt35

theorem case3SliceAt36 : case3RowBlockSlice 36 = case3R36 := by
  change (case3RowAt.drop 1025).take 9 = case3R36
  rw [case3RDrop36]
  exact List.take_left' (l₂ := case3RTail37) case3RLen36
#print axioms case3SliceAt36

theorem case3SliceAt37 : case3RowBlockSlice 37 = case3R37 := by
  change (case3RowAt.drop 1034).take 5 = case3R37
  rw [case3RDrop37]
  exact List.take_left' (l₂ := case3RTail38) case3RLen37
#print axioms case3SliceAt37

theorem case3SliceAt38 : case3RowBlockSlice 38 = case3R38 := by
  change (case3RowAt.drop 1039).take 3 = case3R38
  rw [case3RDrop38]
  exact List.take_left' (l₂ := case3RTail39) case3RLen38
#print axioms case3SliceAt38

theorem case3SliceAt39 : case3RowBlockSlice 39 = case3R39 := by
  change (case3RowAt.drop 1042).take 4 = case3R39
  rw [case3RDrop39]
  exact List.take_left' (l₂ := case3RTail40) case3RLen39
#print axioms case3SliceAt39

theorem case3SliceAt40 : case3RowBlockSlice 40 = case3R40 := by
  change (case3RowAt.drop 1046).take 6 = case3R40
  rw [case3RDrop40]
  exact List.take_left' (l₂ := case3RTail41) case3RLen40
#print axioms case3SliceAt40

theorem case3SliceAt41 : case3RowBlockSlice 41 = case3R41 := by
  change (case3RowAt.drop 1052).take 9 = case3R41
  rw [case3RDrop41]
  exact List.take_left' (l₂ := case3RTail42) case3RLen41
#print axioms case3SliceAt41

theorem case3SliceAt42 : case3RowBlockSlice 42 = case3R42 := by
  change (case3RowAt.drop 1061).take 6 = case3R42
  rw [case3RDrop42]
  exact List.take_left' (l₂ := case3RTail43) case3RLen42
#print axioms case3SliceAt42

theorem case3SliceAt43 : case3RowBlockSlice 43 = case3R43 := by
  change (case3RowAt.drop 1067).take 2 = case3R43
  rw [case3RDrop43]
  exact List.take_left' (l₂ := case3RTail44) case3RLen43
#print axioms case3SliceAt43

theorem case3SliceAt44 : case3RowBlockSlice 44 = case3R44 := by
  change (case3RowAt.drop 1069).take 1 = case3R44
  rw [case3RDrop44]
  exact List.take_left' (l₂ := case3RTail45) case3RLen44
#print axioms case3SliceAt44

theorem case3SliceAt45 : case3RowBlockSlice 45 = case3R45 := by
  change (case3RowAt.drop 1070).take 2 = case3R45
  rw [case3RDrop45]
  exact List.take_left' (l₂ := case3RTail46) case3RLen45
#print axioms case3SliceAt45

theorem case3SliceAt46 : case3RowBlockSlice 46 = case3R46 := by
  change (case3RowAt.drop 1072).take 4 = case3R46
  rw [case3RDrop46]
  exact List.take_left' (l₂ := case3RTail47) case3RLen46
#print axioms case3SliceAt46

theorem case3SliceAt47 : case3RowBlockSlice 47 = case3R47 := by
  change (case3RowAt.drop 1076).take 6 = case3R47
  rw [case3RDrop47]
  exact List.take_left' (l₂ := case3RTail48) case3RLen47
#print axioms case3SliceAt47

theorem case3SliceAt48 : case3RowBlockSlice 48 = case3R48 := by
  change (case3RowAt.drop 1082).take 4 = case3R48
  rw [case3RDrop48]
  exact List.take_left' (l₂ := case3RTail49) case3RLen48
#print axioms case3SliceAt48

theorem case3SliceAt49 : case3RowBlockSlice 49 = case3R49 := by
  change (case3RowAt.drop 1086).take 1 = case3R49
  rw [case3RDrop49]
  exact List.take_left' (l₂ := case3RTail50) case3RLen49
#print axioms case3SliceAt49

theorem case3SliceAt50 : case3RowBlockSlice 50 = case3R50 := by
  change (case3RowAt.drop 1087).take 0 = case3R50
  rw [case3RDrop50]
  exact List.take_left' (l₂ := case3RTail51) case3RLen50
#print axioms case3SliceAt50

theorem case3SliceAt51 : case3RowBlockSlice 51 = case3R51 := by
  change (case3RowAt.drop 1087).take 1 = case3R51
  rw [case3RDrop51]
  exact List.take_left' (l₂ := case3RTail52) case3RLen51
#print axioms case3SliceAt51

theorem case3SliceAt52 : case3RowBlockSlice 52 = case3R52 := by
  change (case3RowAt.drop 1088).take 2 = case3R52
  rw [case3RDrop52]
  exact List.take_left' (l₂ := case3RTail53) case3RLen52
#print axioms case3SliceAt52

theorem case3SliceAt53 : case3RowBlockSlice 53 = case3R53 := by
  change (case3RowAt.drop 1090).take 4 = case3R53
  rw [case3RDrop53]
  exact List.take_left' (l₂ := case3RTail54) case3RLen53
#print axioms case3SliceAt53

theorem case3SliceAt54 : case3RowBlockSlice 54 = case3R54 := by
  change (case3RowAt.drop 1094).take 2 = case3R54
  rw [case3RDrop54]
  exact List.take_left' (l₂ := case3RTail55) case3RLen54
#print axioms case3SliceAt54

theorem case3SliceAt55 : case3RowBlockSlice 55 = case3R55 := by
  change (case3RowAt.drop 1096).take 0 = case3R55
  rw [case3RDrop55]
  exact List.take_left' (l₂ := case3RTail56) case3RLen55
#print axioms case3SliceAt55

theorem case3SliceAt56 : case3RowBlockSlice 56 = case3R56 := by
  change (case3RowAt.drop 1096).take 0 = case3R56
  rw [case3RDrop56]
  exact List.take_left' (l₂ := case3RTail57) case3RLen56
#print axioms case3SliceAt56

theorem case3SliceAt57 : case3RowBlockSlice 57 = case3R57 := by
  change (case3RowAt.drop 1096).take 0 = case3R57
  rw [case3RDrop57]
  exact List.take_left' (l₂ := case3RTail58) case3RLen57
#print axioms case3SliceAt57

theorem case3SliceAt58 : case3RowBlockSlice 58 = case3R58 := by
  change (case3RowAt.drop 1096).take 1 = case3R58
  rw [case3RDrop58]
  exact List.take_left' (l₂ := case3RTail59) case3RLen58
#print axioms case3SliceAt58

theorem case3SliceAt59 : case3RowBlockSlice 59 = case3R59 := by
  change (case3RowAt.drop 1097).take 2 = case3R59
  rw [case3RDrop59]
  exact List.take_left' (l₂ := case3RTail60) case3RLen59
#print axioms case3SliceAt59

theorem case3SliceAt60 : case3RowBlockSlice 60 = case3R60 := by
  change (case3RowAt.drop 1099).take 1 = case3R60
  rw [case3RDrop60]
  exact List.take_left' (l₂ := case3RTail61) case3RLen60
#print axioms case3SliceAt60

theorem case3SliceAt61 : case3RowBlockSlice 61 = case3R61 := by
  change (case3RowAt.drop 1100).take 0 = case3R61
  rw [case3RDrop61]
  exact List.take_left' (l₂ := case3RTail62) case3RLen61
#print axioms case3SliceAt61

theorem case3SliceAt62 : case3RowBlockSlice 62 = case3R62 := by
  change (case3RowAt.drop 1100).take 0 = case3R62
  rw [case3RDrop62]
  exact List.take_left' (l₂ := case3RTail63) case3RLen62
#print axioms case3SliceAt62

theorem case3SliceAt63 : case3RowBlockSlice 63 = case3R63 := by
  change (case3RowAt.drop 1100).take 0 = case3R63
  rw [case3RDrop63]
  exact List.take_left' (l₂ := case3RTail64) case3RLen63
#print axioms case3SliceAt63

theorem case3SliceAt64 : case3RowBlockSlice 64 = case3R64 := by
  change (case3RowAt.drop 1100).take 0 = case3R64
  rw [case3RDrop64]
  exact List.take_left' (l₂ := case3RTail65) case3RLen64
#print axioms case3SliceAt64

theorem case3SliceAt65 : case3RowBlockSlice 65 = case3R65 := by
  change (case3RowAt.drop 1100).take 1 = case3R65
  rw [case3RDrop65]
  exact List.take_left' (l₂ := case3RTail66) case3RLen65
#print axioms case3SliceAt65

theorem case3SliceAt66 : case3RowBlockSlice 66 = case3R66 := by
  change (case3RowAt.drop 1101).take 83 = case3R66
  rw [case3RDrop66]
  exact List.take_left' (l₂ := case3RTail67) case3RLen66
#print axioms case3SliceAt66

theorem case3SliceAt67 : case3RowBlockSlice 67 = case3R67 := by
  change (case3RowAt.drop 1184).take 57 = case3R67
  rw [case3RDrop67]
  exact List.take_left' (l₂ := case3RTail68) case3RLen67
#print axioms case3SliceAt67

theorem case3SliceAt68 : case3RowBlockSlice 68 = case3R68 := by
  change (case3RowAt.drop 1241).take 46 = case3R68
  rw [case3RDrop68]
  exact List.take_left' (l₂ := case3RTail69) case3RLen68
#print axioms case3SliceAt68

theorem case3SliceAt69 : case3RowBlockSlice 69 = case3R69 := by
  change (case3RowAt.drop 1287).take 47 = case3R69
  rw [case3RDrop69]
  exact List.take_left' (l₂ := case3RTail70) case3RLen69
#print axioms case3SliceAt69

theorem case3SliceAt70 : case3RowBlockSlice 70 = case3R70 := by
  change (case3RowAt.drop 1334).take 54 = case3R70
  rw [case3RDrop70]
  exact List.take_left' (l₂ := case3RTail71) case3RLen70
#print axioms case3SliceAt70

theorem case3SliceAt71 : case3RowBlockSlice 71 = case3R71 := by
  change (case3RowAt.drop 1388).take 70 = case3R71
  rw [case3RDrop71]
  exact List.take_left' (l₂ := case3RTail72) case3RLen71
#print axioms case3SliceAt71

theorem case3SliceAt72 : case3RowBlockSlice 72 = case3R72 := by
  change (case3RowAt.drop 1458).take 57 = case3R72
  rw [case3RDrop72]
  exact List.take_left' (l₂ := case3RTail73) case3RLen72
#print axioms case3SliceAt72

theorem case3SliceAt73 : case3RowBlockSlice 73 = case3R73 := by
  change (case3RowAt.drop 1515).take 38 = case3R73
  rw [case3RDrop73]
  exact List.take_left' (l₂ := case3RTail74) case3RLen73
#print axioms case3SliceAt73

theorem case3SliceAt74 : case3RowBlockSlice 74 = case3R74 := by
  change (case3RowAt.drop 1553).take 31 = case3R74
  rw [case3RDrop74]
  exact List.take_left' (l₂ := case3RTail75) case3RLen74
#print axioms case3SliceAt74

theorem case3SliceAt75 : case3RowBlockSlice 75 = case3R75 := by
  change (case3RowAt.drop 1584).take 31 = case3R75
  rw [case3RDrop75]
  exact List.take_left' (l₂ := case3RTail76) case3RLen75
#print axioms case3SliceAt75

theorem case3SliceAt76 : case3RowBlockSlice 76 = case3R76 := by
  change (case3RowAt.drop 1615).take 37 = case3R76
  rw [case3RDrop76]
  exact List.take_left' (l₂ := case3RTail77) case3RLen76
#print axioms case3SliceAt76

theorem case3SliceAt77 : case3RowBlockSlice 77 = case3R77 := by
  change (case3RowAt.drop 1652).take 48 = case3R77
  rw [case3RDrop77]
  exact List.take_left' (l₂ := case3RTail78) case3RLen77
#print axioms case3SliceAt77

theorem case3SliceAt78 : case3RowBlockSlice 78 = case3R78 := by
  change (case3RowAt.drop 1700).take 41 = case3R78
  rw [case3RDrop78]
  exact List.take_left' (l₂ := case3RTail79) case3RLen78
#print axioms case3SliceAt78

theorem case3SliceAt79 : case3RowBlockSlice 79 = case3R79 := by
  change (case3RowAt.drop 1741).take 26 = case3R79
  rw [case3RDrop79]
  exact List.take_left' (l₂ := case3RTail80) case3RLen79
#print axioms case3SliceAt79

theorem case3SliceAt80 : case3RowBlockSlice 80 = case3R80 := by
  change (case3RowAt.drop 1767).take 21 = case3R80
  rw [case3RDrop80]
  exact List.take_left' (l₂ := case3RTail81) case3RLen80
#print axioms case3SliceAt80

theorem case3SliceAt81 : case3RowBlockSlice 81 = case3R81 := by
  change (case3RowAt.drop 1788).take 21 = case3R81
  rw [case3RDrop81]
  exact List.take_left' (l₂ := case3RTail82) case3RLen81
#print axioms case3SliceAt81

theorem case3SliceAt82 : case3RowBlockSlice 82 = case3R82 := by
  change (case3RowAt.drop 1809).take 25 = case3R82
  rw [case3RDrop82]
  exact List.take_left' (l₂ := case3RTail83) case3RLen82
#print axioms case3SliceAt82

theorem case3SliceAt83 : case3RowBlockSlice 83 = case3R83 := by
  change (case3RowAt.drop 1834).take 35 = case3R83
  rw [case3RDrop83]
  exact List.take_left' (l₂ := case3RTail84) case3RLen83
#print axioms case3SliceAt83

theorem case3SliceAt84 : case3RowBlockSlice 84 = case3R84 := by
  change (case3RowAt.drop 1869).take 29 = case3R84
  rw [case3RDrop84]
  exact List.take_left' (l₂ := case3RTail85) case3RLen84
#print axioms case3SliceAt84

theorem case3SliceAt85 : case3RowBlockSlice 85 = case3R85 := by
  change (case3RowAt.drop 1898).take 18 = case3R85
  rw [case3RDrop85]
  exact List.take_left' (l₂ := case3RTail86) case3RLen85
#print axioms case3SliceAt85

theorem case3SliceAt86 : case3RowBlockSlice 86 = case3R86 := by
  change (case3RowAt.drop 1916).take 15 = case3R86
  rw [case3RDrop86]
  exact List.take_left' (l₂ := case3RTail87) case3RLen86
#print axioms case3SliceAt86

theorem case3SliceAt87 : case3RowBlockSlice 87 = case3R87 := by
  change (case3RowAt.drop 1931).take 14 = case3R87
  rw [case3RDrop87]
  exact List.take_left' (l₂ := case3RTail88) case3RLen87
#print axioms case3SliceAt87

theorem case3SliceAt88 : case3RowBlockSlice 88 = case3R88 := by
  change (case3RowAt.drop 1945).take 17 = case3R88
  rw [case3RDrop88]
  exact List.take_left' (l₂ := case3RTail89) case3RLen88
#print axioms case3SliceAt88

theorem case3SliceAt89 : case3RowBlockSlice 89 = case3R89 := by
  change (case3RowAt.drop 1962).take 25 = case3R89
  rw [case3RDrop89]
  exact List.take_left' (l₂ := case3RTail90) case3RLen89
#print axioms case3SliceAt89

theorem case3SliceAt90 : case3RowBlockSlice 90 = case3R90 := by
  change (case3RowAt.drop 1987).take 20 = case3R90
  rw [case3RDrop90]
  exact List.take_left' (l₂ := case3RTail91) case3RLen90
#print axioms case3SliceAt90

theorem case3SliceAt91 : case3RowBlockSlice 91 = case3R91 := by
  change (case3RowAt.drop 2007).take 13 = case3R91
  rw [case3RDrop91]
  exact List.take_left' (l₂ := case3RTail92) case3RLen91
#print axioms case3SliceAt91

theorem case3SliceAt92 : case3RowBlockSlice 92 = case3R92 := by
  change (case3RowAt.drop 2020).take 10 = case3R92
  rw [case3RDrop92]
  exact List.take_left' (l₂ := case3RTail93) case3RLen92
#print axioms case3SliceAt92

theorem case3SliceAt93 : case3RowBlockSlice 93 = case3R93 := by
  change (case3RowAt.drop 2030).take 10 = case3R93
  rw [case3RDrop93]
  exact List.take_left' (l₂ := case3RTail94) case3RLen93
#print axioms case3SliceAt93

theorem case3SliceAt94 : case3RowBlockSlice 94 = case3R94 := by
  change (case3RowAt.drop 2040).take 12 = case3R94
  rw [case3RDrop94]
  exact List.take_left' (l₂ := case3RTail95) case3RLen94
#print axioms case3SliceAt94

theorem case3SliceAt95 : case3RowBlockSlice 95 = case3R95 := by
  change (case3RowAt.drop 2052).take 18 = case3R95
  rw [case3RDrop95]
  exact List.take_left' (l₂ := case3RTail96) case3RLen95
#print axioms case3SliceAt95

theorem case3SliceAt96 : case3RowBlockSlice 96 = case3R96 := by
  change (case3RowAt.drop 2070).take 14 = case3R96
  rw [case3RDrop96]
  exact List.take_left' (l₂ := case3RTail97) case3RLen96
#print axioms case3SliceAt96

theorem case3SliceAt97 : case3RowBlockSlice 97 = case3R97 := by
  change (case3RowAt.drop 2084).take 8 = case3R97
  rw [case3RDrop97]
  exact List.take_left' (l₂ := case3RTail98) case3RLen97
#print axioms case3SliceAt97

theorem case3SliceAt98 : case3RowBlockSlice 98 = case3R98 := by
  change (case3RowAt.drop 2092).take 6 = case3R98
  rw [case3RDrop98]
  exact List.take_left' (l₂ := case3RTail99) case3RLen98
#print axioms case3SliceAt98

theorem case3SliceAt99 : case3RowBlockSlice 99 = case3R99 := by
  change (case3RowAt.drop 2098).take 6 = case3R99
  rw [case3RDrop99]
  exact List.take_left' (l₂ := case3RTail100) case3RLen99
#print axioms case3SliceAt99

theorem case3SliceAt100 : case3RowBlockSlice 100 = case3R100 := by
  change (case3RowAt.drop 2104).take 9 = case3R100
  rw [case3RDrop100]
  exact List.take_left' (l₂ := case3RTail101) case3RLen100
#print axioms case3SliceAt100

theorem case3SliceAt101 : case3RowBlockSlice 101 = case3R101 := by
  change (case3RowAt.drop 2113).take 13 = case3R101
  rw [case3RDrop101]
  exact List.take_left' (l₂ := case3RTail102) case3RLen101
#print axioms case3SliceAt101

theorem case3SliceAt102 : case3RowBlockSlice 102 = case3R102 := by
  change (case3RowAt.drop 2126).take 9 = case3R102
  rw [case3RDrop102]
  exact List.take_left' (l₂ := case3RTail103) case3RLen102
#print axioms case3SliceAt102

theorem case3SliceAt103 : case3RowBlockSlice 103 = case3R103 := by
  change (case3RowAt.drop 2135).take 5 = case3R103
  rw [case3RDrop103]
  exact List.take_left' (l₂ := case3RTail104) case3RLen103
#print axioms case3SliceAt103

theorem case3SliceAt104 : case3RowBlockSlice 104 = case3R104 := by
  change (case3RowAt.drop 2140).take 3 = case3R104
  rw [case3RDrop104]
  exact List.take_left' (l₂ := case3RTail105) case3RLen104
#print axioms case3SliceAt104

theorem case3SliceAt105 : case3RowBlockSlice 105 = case3R105 := by
  change (case3RowAt.drop 2143).take 4 = case3R105
  rw [case3RDrop105]
  exact List.take_left' (l₂ := case3RTail106) case3RLen105
#print axioms case3SliceAt105

theorem case3SliceAt106 : case3RowBlockSlice 106 = case3R106 := by
  change (case3RowAt.drop 2147).take 6 = case3R106
  rw [case3RDrop106]
  exact List.take_left' (l₂ := case3RTail107) case3RLen106
#print axioms case3SliceAt106

theorem case3SliceAt107 : case3RowBlockSlice 107 = case3R107 := by
  change (case3RowAt.drop 2153).take 9 = case3R107
  rw [case3RDrop107]
  exact List.take_left' (l₂ := case3RTail108) case3RLen107
#print axioms case3SliceAt107

theorem case3SliceAt108 : case3RowBlockSlice 108 = case3R108 := by
  change (case3RowAt.drop 2162).take 6 = case3R108
  rw [case3RDrop108]
  exact List.take_left' (l₂ := case3RTail109) case3RLen108
#print axioms case3SliceAt108

theorem case3SliceAt109 : case3RowBlockSlice 109 = case3R109 := by
  change (case3RowAt.drop 2168).take 2 = case3R109
  rw [case3RDrop109]
  exact List.take_left' (l₂ := case3RTail110) case3RLen109
#print axioms case3SliceAt109

theorem case3SliceAt110 : case3RowBlockSlice 110 = case3R110 := by
  change (case3RowAt.drop 2170).take 1 = case3R110
  rw [case3RDrop110]
  exact List.take_left' (l₂ := case3RTail111) case3RLen110
#print axioms case3SliceAt110

theorem case3SliceAt111 : case3RowBlockSlice 111 = case3R111 := by
  change (case3RowAt.drop 2171).take 2 = case3R111
  rw [case3RDrop111]
  exact List.take_left' (l₂ := case3RTail112) case3RLen111
#print axioms case3SliceAt111

theorem case3SliceAt112 : case3RowBlockSlice 112 = case3R112 := by
  change (case3RowAt.drop 2173).take 4 = case3R112
  rw [case3RDrop112]
  exact List.take_left' (l₂ := case3RTail113) case3RLen112
#print axioms case3SliceAt112

theorem case3SliceAt113 : case3RowBlockSlice 113 = case3R113 := by
  change (case3RowAt.drop 2177).take 6 = case3R113
  rw [case3RDrop113]
  exact List.take_left' (l₂ := case3RTail114) case3RLen113
#print axioms case3SliceAt113

theorem case3SliceAt114 : case3RowBlockSlice 114 = case3R114 := by
  change (case3RowAt.drop 2183).take 4 = case3R114
  rw [case3RDrop114]
  exact List.take_left' (l₂ := case3RTail115) case3RLen114
#print axioms case3SliceAt114

theorem case3SliceAt115 : case3RowBlockSlice 115 = case3R115 := by
  change (case3RowAt.drop 2187).take 1 = case3R115
  rw [case3RDrop115]
  exact List.take_left' (l₂ := case3RTail116) case3RLen115
#print axioms case3SliceAt115

theorem case3SliceAt116 : case3RowBlockSlice 116 = case3R116 := by
  change (case3RowAt.drop 2188).take 0 = case3R116
  rw [case3RDrop116]
  exact List.take_left' (l₂ := case3RTail117) case3RLen116
#print axioms case3SliceAt116

theorem case3SliceAt117 : case3RowBlockSlice 117 = case3R117 := by
  change (case3RowAt.drop 2188).take 1 = case3R117
  rw [case3RDrop117]
  exact List.take_left' (l₂ := case3RTail118) case3RLen117
#print axioms case3SliceAt117

theorem case3SliceAt118 : case3RowBlockSlice 118 = case3R118 := by
  change (case3RowAt.drop 2189).take 2 = case3R118
  rw [case3RDrop118]
  exact List.take_left' (l₂ := case3RTail119) case3RLen118
#print axioms case3SliceAt118

theorem case3SliceAt119 : case3RowBlockSlice 119 = case3R119 := by
  change (case3RowAt.drop 2191).take 4 = case3R119
  rw [case3RDrop119]
  exact List.take_left' (l₂ := case3RTail120) case3RLen119
#print axioms case3SliceAt119

theorem case3SliceAt120 : case3RowBlockSlice 120 = case3R120 := by
  change (case3RowAt.drop 2195).take 2 = case3R120
  rw [case3RDrop120]
  exact List.take_left' (l₂ := case3RTail121) case3RLen120
#print axioms case3SliceAt120

theorem case3SliceAt121 : case3RowBlockSlice 121 = case3R121 := by
  change (case3RowAt.drop 2197).take 0 = case3R121
  rw [case3RDrop121]
  exact List.take_left' (l₂ := case3RTail122) case3RLen121
#print axioms case3SliceAt121

theorem case3SliceAt122 : case3RowBlockSlice 122 = case3R122 := by
  change (case3RowAt.drop 2197).take 0 = case3R122
  rw [case3RDrop122]
  exact List.take_left' (l₂ := case3RTail123) case3RLen122
#print axioms case3SliceAt122

theorem case3SliceAt123 : case3RowBlockSlice 123 = case3R123 := by
  change (case3RowAt.drop 2197).take 0 = case3R123
  rw [case3RDrop123]
  exact List.take_left' (l₂ := case3RTail124) case3RLen123
#print axioms case3SliceAt123

theorem case3SliceAt124 : case3RowBlockSlice 124 = case3R124 := by
  change (case3RowAt.drop 2197).take 1 = case3R124
  rw [case3RDrop124]
  exact List.take_left' (l₂ := case3RTail125) case3RLen124
#print axioms case3SliceAt124

theorem case3SliceAt125 : case3RowBlockSlice 125 = case3R125 := by
  change (case3RowAt.drop 2198).take 2 = case3R125
  rw [case3RDrop125]
  exact List.take_left' (l₂ := case3RTail126) case3RLen125
#print axioms case3SliceAt125

theorem case3SliceAt126 : case3RowBlockSlice 126 = case3R126 := by
  change (case3RowAt.drop 2200).take 1 = case3R126
  rw [case3RDrop126]
  exact List.take_left' (l₂ := case3RTail127) case3RLen126
#print axioms case3SliceAt126

theorem case3SliceAt127 : case3RowBlockSlice 127 = case3R127 := by
  change (case3RowAt.drop 2201).take 0 = case3R127
  rw [case3RDrop127]
  exact List.take_left' (l₂ := case3RTail128) case3RLen127
#print axioms case3SliceAt127

theorem case3SliceAt128 : case3RowBlockSlice 128 = case3R128 := by
  change (case3RowAt.drop 2201).take 0 = case3R128
  rw [case3RDrop128]
  exact List.take_left' (l₂ := case3RTail129) case3RLen128
#print axioms case3SliceAt128

theorem case3SliceAt129 : case3RowBlockSlice 129 = case3R129 := by
  change (case3RowAt.drop 2201).take 0 = case3R129
  rw [case3RDrop129]
  exact List.take_left' (l₂ := case3RTail130) case3RLen129
#print axioms case3SliceAt129

theorem case3SliceAt130 : case3RowBlockSlice 130 = case3R130 := by
  change (case3RowAt.drop 2201).take 0 = case3R130
  rw [case3RDrop130]
  exact List.take_left' (l₂ := case3RTail131) case3RLen130
#print axioms case3SliceAt130

theorem case3SliceAt131 : case3RowBlockSlice 131 = case3R131 := by
  change (case3RowAt.drop 2201).take 1 = case3R131
  rw [case3RDrop131]
  exact List.take_left' (l₂ := case3RTail132) case3RLen131
#print axioms case3SliceAt131

theorem case3PortCover0 : (List.range 0).flatMap case3RowBlockSlice ++ case3RTail0 = case3RowAt := rfl
#print axioms case3PortCover0

theorem case3PortCover1 : (List.range 1).flatMap case3RowBlockSlice ++ case3RTail1 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R0 case3RTail1 0 case3PortCover0 case3SliceAt0
#print axioms case3PortCover1

theorem case3PortCover2 : (List.range 2).flatMap case3RowBlockSlice ++ case3RTail2 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R1 case3RTail2 1 case3PortCover1 case3SliceAt1
#print axioms case3PortCover2

theorem case3PortCover3 : (List.range 3).flatMap case3RowBlockSlice ++ case3RTail3 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R2 case3RTail3 2 case3PortCover2 case3SliceAt2
#print axioms case3PortCover3

theorem case3PortCover4 : (List.range 4).flatMap case3RowBlockSlice ++ case3RTail4 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R3 case3RTail4 3 case3PortCover3 case3SliceAt3
#print axioms case3PortCover4

theorem case3PortCover5 : (List.range 5).flatMap case3RowBlockSlice ++ case3RTail5 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R4 case3RTail5 4 case3PortCover4 case3SliceAt4
#print axioms case3PortCover5

theorem case3PortCover6 : (List.range 6).flatMap case3RowBlockSlice ++ case3RTail6 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R5 case3RTail6 5 case3PortCover5 case3SliceAt5
#print axioms case3PortCover6

theorem case3PortCover7 : (List.range 7).flatMap case3RowBlockSlice ++ case3RTail7 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R6 case3RTail7 6 case3PortCover6 case3SliceAt6
#print axioms case3PortCover7

theorem case3PortCover8 : (List.range 8).flatMap case3RowBlockSlice ++ case3RTail8 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R7 case3RTail8 7 case3PortCover7 case3SliceAt7
#print axioms case3PortCover8

theorem case3PortCover9 : (List.range 9).flatMap case3RowBlockSlice ++ case3RTail9 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R8 case3RTail9 8 case3PortCover8 case3SliceAt8
#print axioms case3PortCover9

theorem case3PortCover10 : (List.range 10).flatMap case3RowBlockSlice ++ case3RTail10 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R9 case3RTail10 9 case3PortCover9 case3SliceAt9
#print axioms case3PortCover10

theorem case3PortCover11 : (List.range 11).flatMap case3RowBlockSlice ++ case3RTail11 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R10 case3RTail11 10 case3PortCover10 case3SliceAt10
#print axioms case3PortCover11

theorem case3PortCover12 : (List.range 12).flatMap case3RowBlockSlice ++ case3RTail12 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R11 case3RTail12 11 case3PortCover11 case3SliceAt11
#print axioms case3PortCover12

theorem case3PortCover13 : (List.range 13).flatMap case3RowBlockSlice ++ case3RTail13 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R12 case3RTail13 12 case3PortCover12 case3SliceAt12
#print axioms case3PortCover13

theorem case3PortCover14 : (List.range 14).flatMap case3RowBlockSlice ++ case3RTail14 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R13 case3RTail14 13 case3PortCover13 case3SliceAt13
#print axioms case3PortCover14

theorem case3PortCover15 : (List.range 15).flatMap case3RowBlockSlice ++ case3RTail15 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R14 case3RTail15 14 case3PortCover14 case3SliceAt14
#print axioms case3PortCover15

theorem case3PortCover16 : (List.range 16).flatMap case3RowBlockSlice ++ case3RTail16 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R15 case3RTail16 15 case3PortCover15 case3SliceAt15
#print axioms case3PortCover16

theorem case3PortCover17 : (List.range 17).flatMap case3RowBlockSlice ++ case3RTail17 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R16 case3RTail17 16 case3PortCover16 case3SliceAt16
#print axioms case3PortCover17

theorem case3PortCover18 : (List.range 18).flatMap case3RowBlockSlice ++ case3RTail18 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R17 case3RTail18 17 case3PortCover17 case3SliceAt17
#print axioms case3PortCover18

theorem case3PortCover19 : (List.range 19).flatMap case3RowBlockSlice ++ case3RTail19 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R18 case3RTail19 18 case3PortCover18 case3SliceAt18
#print axioms case3PortCover19

theorem case3PortCover20 : (List.range 20).flatMap case3RowBlockSlice ++ case3RTail20 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R19 case3RTail20 19 case3PortCover19 case3SliceAt19
#print axioms case3PortCover20

theorem case3PortCover21 : (List.range 21).flatMap case3RowBlockSlice ++ case3RTail21 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R20 case3RTail21 20 case3PortCover20 case3SliceAt20
#print axioms case3PortCover21

theorem case3PortCover22 : (List.range 22).flatMap case3RowBlockSlice ++ case3RTail22 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R21 case3RTail22 21 case3PortCover21 case3SliceAt21
#print axioms case3PortCover22

theorem case3PortCover23 : (List.range 23).flatMap case3RowBlockSlice ++ case3RTail23 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R22 case3RTail23 22 case3PortCover22 case3SliceAt22
#print axioms case3PortCover23

theorem case3PortCover24 : (List.range 24).flatMap case3RowBlockSlice ++ case3RTail24 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R23 case3RTail24 23 case3PortCover23 case3SliceAt23
#print axioms case3PortCover24

theorem case3PortCover25 : (List.range 25).flatMap case3RowBlockSlice ++ case3RTail25 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R24 case3RTail25 24 case3PortCover24 case3SliceAt24
#print axioms case3PortCover25

theorem case3PortCover26 : (List.range 26).flatMap case3RowBlockSlice ++ case3RTail26 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R25 case3RTail26 25 case3PortCover25 case3SliceAt25
#print axioms case3PortCover26

theorem case3PortCover27 : (List.range 27).flatMap case3RowBlockSlice ++ case3RTail27 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R26 case3RTail27 26 case3PortCover26 case3SliceAt26
#print axioms case3PortCover27

theorem case3PortCover28 : (List.range 28).flatMap case3RowBlockSlice ++ case3RTail28 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R27 case3RTail28 27 case3PortCover27 case3SliceAt27
#print axioms case3PortCover28

theorem case3PortCover29 : (List.range 29).flatMap case3RowBlockSlice ++ case3RTail29 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R28 case3RTail29 28 case3PortCover28 case3SliceAt28
#print axioms case3PortCover29

theorem case3PortCover30 : (List.range 30).flatMap case3RowBlockSlice ++ case3RTail30 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R29 case3RTail30 29 case3PortCover29 case3SliceAt29
#print axioms case3PortCover30

theorem case3PortCover31 : (List.range 31).flatMap case3RowBlockSlice ++ case3RTail31 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R30 case3RTail31 30 case3PortCover30 case3SliceAt30
#print axioms case3PortCover31

theorem case3PortCover32 : (List.range 32).flatMap case3RowBlockSlice ++ case3RTail32 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R31 case3RTail32 31 case3PortCover31 case3SliceAt31
#print axioms case3PortCover32

theorem case3PortCover33 : (List.range 33).flatMap case3RowBlockSlice ++ case3RTail33 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R32 case3RTail33 32 case3PortCover32 case3SliceAt32
#print axioms case3PortCover33

theorem case3PortCover34 : (List.range 34).flatMap case3RowBlockSlice ++ case3RTail34 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R33 case3RTail34 33 case3PortCover33 case3SliceAt33
#print axioms case3PortCover34

theorem case3PortCover35 : (List.range 35).flatMap case3RowBlockSlice ++ case3RTail35 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R34 case3RTail35 34 case3PortCover34 case3SliceAt34
#print axioms case3PortCover35

theorem case3PortCover36 : (List.range 36).flatMap case3RowBlockSlice ++ case3RTail36 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R35 case3RTail36 35 case3PortCover35 case3SliceAt35
#print axioms case3PortCover36

theorem case3PortCover37 : (List.range 37).flatMap case3RowBlockSlice ++ case3RTail37 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R36 case3RTail37 36 case3PortCover36 case3SliceAt36
#print axioms case3PortCover37

theorem case3PortCover38 : (List.range 38).flatMap case3RowBlockSlice ++ case3RTail38 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R37 case3RTail38 37 case3PortCover37 case3SliceAt37
#print axioms case3PortCover38

theorem case3PortCover39 : (List.range 39).flatMap case3RowBlockSlice ++ case3RTail39 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R38 case3RTail39 38 case3PortCover38 case3SliceAt38
#print axioms case3PortCover39

theorem case3PortCover40 : (List.range 40).flatMap case3RowBlockSlice ++ case3RTail40 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R39 case3RTail40 39 case3PortCover39 case3SliceAt39
#print axioms case3PortCover40

theorem case3PortCover41 : (List.range 41).flatMap case3RowBlockSlice ++ case3RTail41 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R40 case3RTail41 40 case3PortCover40 case3SliceAt40
#print axioms case3PortCover41

theorem case3PortCover42 : (List.range 42).flatMap case3RowBlockSlice ++ case3RTail42 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R41 case3RTail42 41 case3PortCover41 case3SliceAt41
#print axioms case3PortCover42

theorem case3PortCover43 : (List.range 43).flatMap case3RowBlockSlice ++ case3RTail43 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R42 case3RTail43 42 case3PortCover42 case3SliceAt42
#print axioms case3PortCover43

theorem case3PortCover44 : (List.range 44).flatMap case3RowBlockSlice ++ case3RTail44 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R43 case3RTail44 43 case3PortCover43 case3SliceAt43
#print axioms case3PortCover44

theorem case3PortCover45 : (List.range 45).flatMap case3RowBlockSlice ++ case3RTail45 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R44 case3RTail45 44 case3PortCover44 case3SliceAt44
#print axioms case3PortCover45

theorem case3PortCover46 : (List.range 46).flatMap case3RowBlockSlice ++ case3RTail46 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R45 case3RTail46 45 case3PortCover45 case3SliceAt45
#print axioms case3PortCover46

theorem case3PortCover47 : (List.range 47).flatMap case3RowBlockSlice ++ case3RTail47 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R46 case3RTail47 46 case3PortCover46 case3SliceAt46
#print axioms case3PortCover47

theorem case3PortCover48 : (List.range 48).flatMap case3RowBlockSlice ++ case3RTail48 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R47 case3RTail48 47 case3PortCover47 case3SliceAt47
#print axioms case3PortCover48

theorem case3PortCover49 : (List.range 49).flatMap case3RowBlockSlice ++ case3RTail49 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R48 case3RTail49 48 case3PortCover48 case3SliceAt48
#print axioms case3PortCover49

theorem case3PortCover50 : (List.range 50).flatMap case3RowBlockSlice ++ case3RTail50 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R49 case3RTail50 49 case3PortCover49 case3SliceAt49
#print axioms case3PortCover50

theorem case3PortCover51 : (List.range 51).flatMap case3RowBlockSlice ++ case3RTail51 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R50 case3RTail51 50 case3PortCover50 case3SliceAt50
#print axioms case3PortCover51

theorem case3PortCover52 : (List.range 52).flatMap case3RowBlockSlice ++ case3RTail52 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R51 case3RTail52 51 case3PortCover51 case3SliceAt51
#print axioms case3PortCover52

theorem case3PortCover53 : (List.range 53).flatMap case3RowBlockSlice ++ case3RTail53 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R52 case3RTail53 52 case3PortCover52 case3SliceAt52
#print axioms case3PortCover53

theorem case3PortCover54 : (List.range 54).flatMap case3RowBlockSlice ++ case3RTail54 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R53 case3RTail54 53 case3PortCover53 case3SliceAt53
#print axioms case3PortCover54

theorem case3PortCover55 : (List.range 55).flatMap case3RowBlockSlice ++ case3RTail55 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R54 case3RTail55 54 case3PortCover54 case3SliceAt54
#print axioms case3PortCover55

theorem case3PortCover56 : (List.range 56).flatMap case3RowBlockSlice ++ case3RTail56 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R55 case3RTail56 55 case3PortCover55 case3SliceAt55
#print axioms case3PortCover56

theorem case3PortCover57 : (List.range 57).flatMap case3RowBlockSlice ++ case3RTail57 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R56 case3RTail57 56 case3PortCover56 case3SliceAt56
#print axioms case3PortCover57

theorem case3PortCover58 : (List.range 58).flatMap case3RowBlockSlice ++ case3RTail58 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R57 case3RTail58 57 case3PortCover57 case3SliceAt57
#print axioms case3PortCover58

theorem case3PortCover59 : (List.range 59).flatMap case3RowBlockSlice ++ case3RTail59 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R58 case3RTail59 58 case3PortCover58 case3SliceAt58
#print axioms case3PortCover59

theorem case3PortCover60 : (List.range 60).flatMap case3RowBlockSlice ++ case3RTail60 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R59 case3RTail60 59 case3PortCover59 case3SliceAt59
#print axioms case3PortCover60

theorem case3PortCover61 : (List.range 61).flatMap case3RowBlockSlice ++ case3RTail61 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R60 case3RTail61 60 case3PortCover60 case3SliceAt60
#print axioms case3PortCover61

theorem case3PortCover62 : (List.range 62).flatMap case3RowBlockSlice ++ case3RTail62 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R61 case3RTail62 61 case3PortCover61 case3SliceAt61
#print axioms case3PortCover62

theorem case3PortCover63 : (List.range 63).flatMap case3RowBlockSlice ++ case3RTail63 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R62 case3RTail63 62 case3PortCover62 case3SliceAt62
#print axioms case3PortCover63

theorem case3PortCover64 : (List.range 64).flatMap case3RowBlockSlice ++ case3RTail64 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R63 case3RTail64 63 case3PortCover63 case3SliceAt63
#print axioms case3PortCover64

theorem case3PortCover65 : (List.range 65).flatMap case3RowBlockSlice ++ case3RTail65 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R64 case3RTail65 64 case3PortCover64 case3SliceAt64
#print axioms case3PortCover65

theorem case3PortCover66 : (List.range 66).flatMap case3RowBlockSlice ++ case3RTail66 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R65 case3RTail66 65 case3PortCover65 case3SliceAt65
#print axioms case3PortCover66

theorem case3PortCover67 : (List.range 67).flatMap case3RowBlockSlice ++ case3RTail67 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R66 case3RTail67 66 case3PortCover66 case3SliceAt66
#print axioms case3PortCover67

theorem case3PortCover68 : (List.range 68).flatMap case3RowBlockSlice ++ case3RTail68 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R67 case3RTail68 67 case3PortCover67 case3SliceAt67
#print axioms case3PortCover68

theorem case3PortCover69 : (List.range 69).flatMap case3RowBlockSlice ++ case3RTail69 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R68 case3RTail69 68 case3PortCover68 case3SliceAt68
#print axioms case3PortCover69

theorem case3PortCover70 : (List.range 70).flatMap case3RowBlockSlice ++ case3RTail70 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R69 case3RTail70 69 case3PortCover69 case3SliceAt69
#print axioms case3PortCover70

theorem case3PortCover71 : (List.range 71).flatMap case3RowBlockSlice ++ case3RTail71 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R70 case3RTail71 70 case3PortCover70 case3SliceAt70
#print axioms case3PortCover71

theorem case3PortCover72 : (List.range 72).flatMap case3RowBlockSlice ++ case3RTail72 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R71 case3RTail72 71 case3PortCover71 case3SliceAt71
#print axioms case3PortCover72

theorem case3PortCover73 : (List.range 73).flatMap case3RowBlockSlice ++ case3RTail73 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R72 case3RTail73 72 case3PortCover72 case3SliceAt72
#print axioms case3PortCover73

theorem case3PortCover74 : (List.range 74).flatMap case3RowBlockSlice ++ case3RTail74 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R73 case3RTail74 73 case3PortCover73 case3SliceAt73
#print axioms case3PortCover74

theorem case3PortCover75 : (List.range 75).flatMap case3RowBlockSlice ++ case3RTail75 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R74 case3RTail75 74 case3PortCover74 case3SliceAt74
#print axioms case3PortCover75

theorem case3PortCover76 : (List.range 76).flatMap case3RowBlockSlice ++ case3RTail76 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R75 case3RTail76 75 case3PortCover75 case3SliceAt75
#print axioms case3PortCover76

theorem case3PortCover77 : (List.range 77).flatMap case3RowBlockSlice ++ case3RTail77 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R76 case3RTail77 76 case3PortCover76 case3SliceAt76
#print axioms case3PortCover77

theorem case3PortCover78 : (List.range 78).flatMap case3RowBlockSlice ++ case3RTail78 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R77 case3RTail78 77 case3PortCover77 case3SliceAt77
#print axioms case3PortCover78

theorem case3PortCover79 : (List.range 79).flatMap case3RowBlockSlice ++ case3RTail79 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R78 case3RTail79 78 case3PortCover78 case3SliceAt78
#print axioms case3PortCover79

theorem case3PortCover80 : (List.range 80).flatMap case3RowBlockSlice ++ case3RTail80 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R79 case3RTail80 79 case3PortCover79 case3SliceAt79
#print axioms case3PortCover80

theorem case3PortCover81 : (List.range 81).flatMap case3RowBlockSlice ++ case3RTail81 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R80 case3RTail81 80 case3PortCover80 case3SliceAt80
#print axioms case3PortCover81

theorem case3PortCover82 : (List.range 82).flatMap case3RowBlockSlice ++ case3RTail82 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R81 case3RTail82 81 case3PortCover81 case3SliceAt81
#print axioms case3PortCover82

theorem case3PortCover83 : (List.range 83).flatMap case3RowBlockSlice ++ case3RTail83 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R82 case3RTail83 82 case3PortCover82 case3SliceAt82
#print axioms case3PortCover83

theorem case3PortCover84 : (List.range 84).flatMap case3RowBlockSlice ++ case3RTail84 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R83 case3RTail84 83 case3PortCover83 case3SliceAt83
#print axioms case3PortCover84

theorem case3PortCover85 : (List.range 85).flatMap case3RowBlockSlice ++ case3RTail85 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R84 case3RTail85 84 case3PortCover84 case3SliceAt84
#print axioms case3PortCover85

theorem case3PortCover86 : (List.range 86).flatMap case3RowBlockSlice ++ case3RTail86 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R85 case3RTail86 85 case3PortCover85 case3SliceAt85
#print axioms case3PortCover86

theorem case3PortCover87 : (List.range 87).flatMap case3RowBlockSlice ++ case3RTail87 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R86 case3RTail87 86 case3PortCover86 case3SliceAt86
#print axioms case3PortCover87

theorem case3PortCover88 : (List.range 88).flatMap case3RowBlockSlice ++ case3RTail88 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R87 case3RTail88 87 case3PortCover87 case3SliceAt87
#print axioms case3PortCover88

theorem case3PortCover89 : (List.range 89).flatMap case3RowBlockSlice ++ case3RTail89 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R88 case3RTail89 88 case3PortCover88 case3SliceAt88
#print axioms case3PortCover89

theorem case3PortCover90 : (List.range 90).flatMap case3RowBlockSlice ++ case3RTail90 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R89 case3RTail90 89 case3PortCover89 case3SliceAt89
#print axioms case3PortCover90

theorem case3PortCover91 : (List.range 91).flatMap case3RowBlockSlice ++ case3RTail91 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R90 case3RTail91 90 case3PortCover90 case3SliceAt90
#print axioms case3PortCover91

theorem case3PortCover92 : (List.range 92).flatMap case3RowBlockSlice ++ case3RTail92 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R91 case3RTail92 91 case3PortCover91 case3SliceAt91
#print axioms case3PortCover92

theorem case3PortCover93 : (List.range 93).flatMap case3RowBlockSlice ++ case3RTail93 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R92 case3RTail93 92 case3PortCover92 case3SliceAt92
#print axioms case3PortCover93

theorem case3PortCover94 : (List.range 94).flatMap case3RowBlockSlice ++ case3RTail94 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R93 case3RTail94 93 case3PortCover93 case3SliceAt93
#print axioms case3PortCover94

theorem case3PortCover95 : (List.range 95).flatMap case3RowBlockSlice ++ case3RTail95 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R94 case3RTail95 94 case3PortCover94 case3SliceAt94
#print axioms case3PortCover95

theorem case3PortCover96 : (List.range 96).flatMap case3RowBlockSlice ++ case3RTail96 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R95 case3RTail96 95 case3PortCover95 case3SliceAt95
#print axioms case3PortCover96

theorem case3PortCover97 : (List.range 97).flatMap case3RowBlockSlice ++ case3RTail97 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R96 case3RTail97 96 case3PortCover96 case3SliceAt96
#print axioms case3PortCover97

theorem case3PortCover98 : (List.range 98).flatMap case3RowBlockSlice ++ case3RTail98 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R97 case3RTail98 97 case3PortCover97 case3SliceAt97
#print axioms case3PortCover98

theorem case3PortCover99 : (List.range 99).flatMap case3RowBlockSlice ++ case3RTail99 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R98 case3RTail99 98 case3PortCover98 case3SliceAt98
#print axioms case3PortCover99

theorem case3PortCover100 : (List.range 100).flatMap case3RowBlockSlice ++ case3RTail100 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R99 case3RTail100 99 case3PortCover99 case3SliceAt99
#print axioms case3PortCover100

theorem case3PortCover101 : (List.range 101).flatMap case3RowBlockSlice ++ case3RTail101 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R100 case3RTail101 100 case3PortCover100 case3SliceAt100
#print axioms case3PortCover101

theorem case3PortCover102 : (List.range 102).flatMap case3RowBlockSlice ++ case3RTail102 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R101 case3RTail102 101 case3PortCover101 case3SliceAt101
#print axioms case3PortCover102

theorem case3PortCover103 : (List.range 103).flatMap case3RowBlockSlice ++ case3RTail103 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R102 case3RTail103 102 case3PortCover102 case3SliceAt102
#print axioms case3PortCover103

theorem case3PortCover104 : (List.range 104).flatMap case3RowBlockSlice ++ case3RTail104 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R103 case3RTail104 103 case3PortCover103 case3SliceAt103
#print axioms case3PortCover104

theorem case3PortCover105 : (List.range 105).flatMap case3RowBlockSlice ++ case3RTail105 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R104 case3RTail105 104 case3PortCover104 case3SliceAt104
#print axioms case3PortCover105

theorem case3PortCover106 : (List.range 106).flatMap case3RowBlockSlice ++ case3RTail106 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R105 case3RTail106 105 case3PortCover105 case3SliceAt105
#print axioms case3PortCover106

theorem case3PortCover107 : (List.range 107).flatMap case3RowBlockSlice ++ case3RTail107 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R106 case3RTail107 106 case3PortCover106 case3SliceAt106
#print axioms case3PortCover107

theorem case3PortCover108 : (List.range 108).flatMap case3RowBlockSlice ++ case3RTail108 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R107 case3RTail108 107 case3PortCover107 case3SliceAt107
#print axioms case3PortCover108

theorem case3PortCover109 : (List.range 109).flatMap case3RowBlockSlice ++ case3RTail109 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R108 case3RTail109 108 case3PortCover108 case3SliceAt108
#print axioms case3PortCover109

theorem case3PortCover110 : (List.range 110).flatMap case3RowBlockSlice ++ case3RTail110 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R109 case3RTail110 109 case3PortCover109 case3SliceAt109
#print axioms case3PortCover110

theorem case3PortCover111 : (List.range 111).flatMap case3RowBlockSlice ++ case3RTail111 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R110 case3RTail111 110 case3PortCover110 case3SliceAt110
#print axioms case3PortCover111

theorem case3PortCover112 : (List.range 112).flatMap case3RowBlockSlice ++ case3RTail112 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R111 case3RTail112 111 case3PortCover111 case3SliceAt111
#print axioms case3PortCover112

theorem case3PortCover113 : (List.range 113).flatMap case3RowBlockSlice ++ case3RTail113 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R112 case3RTail113 112 case3PortCover112 case3SliceAt112
#print axioms case3PortCover113

theorem case3PortCover114 : (List.range 114).flatMap case3RowBlockSlice ++ case3RTail114 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R113 case3RTail114 113 case3PortCover113 case3SliceAt113
#print axioms case3PortCover114

theorem case3PortCover115 : (List.range 115).flatMap case3RowBlockSlice ++ case3RTail115 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R114 case3RTail115 114 case3PortCover114 case3SliceAt114
#print axioms case3PortCover115

theorem case3PortCover116 : (List.range 116).flatMap case3RowBlockSlice ++ case3RTail116 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R115 case3RTail116 115 case3PortCover115 case3SliceAt115
#print axioms case3PortCover116

theorem case3PortCover117 : (List.range 117).flatMap case3RowBlockSlice ++ case3RTail117 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R116 case3RTail117 116 case3PortCover116 case3SliceAt116
#print axioms case3PortCover117

theorem case3PortCover118 : (List.range 118).flatMap case3RowBlockSlice ++ case3RTail118 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R117 case3RTail118 117 case3PortCover117 case3SliceAt117
#print axioms case3PortCover118

theorem case3PortCover119 : (List.range 119).flatMap case3RowBlockSlice ++ case3RTail119 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R118 case3RTail119 118 case3PortCover118 case3SliceAt118
#print axioms case3PortCover119

theorem case3PortCover120 : (List.range 120).flatMap case3RowBlockSlice ++ case3RTail120 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R119 case3RTail120 119 case3PortCover119 case3SliceAt119
#print axioms case3PortCover120

theorem case3PortCover121 : (List.range 121).flatMap case3RowBlockSlice ++ case3RTail121 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R120 case3RTail121 120 case3PortCover120 case3SliceAt120
#print axioms case3PortCover121

theorem case3PortCover122 : (List.range 122).flatMap case3RowBlockSlice ++ case3RTail122 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R121 case3RTail122 121 case3PortCover121 case3SliceAt121
#print axioms case3PortCover122

theorem case3PortCover123 : (List.range 123).flatMap case3RowBlockSlice ++ case3RTail123 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R122 case3RTail123 122 case3PortCover122 case3SliceAt122
#print axioms case3PortCover123

theorem case3PortCover124 : (List.range 124).flatMap case3RowBlockSlice ++ case3RTail124 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R123 case3RTail124 123 case3PortCover123 case3SliceAt123
#print axioms case3PortCover124

theorem case3PortCover125 : (List.range 125).flatMap case3RowBlockSlice ++ case3RTail125 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R124 case3RTail125 124 case3PortCover124 case3SliceAt124
#print axioms case3PortCover125

theorem case3PortCover126 : (List.range 126).flatMap case3RowBlockSlice ++ case3RTail126 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R125 case3RTail126 125 case3PortCover125 case3SliceAt125
#print axioms case3PortCover126

theorem case3PortCover127 : (List.range 127).flatMap case3RowBlockSlice ++ case3RTail127 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R126 case3RTail127 126 case3PortCover126 case3SliceAt126
#print axioms case3PortCover127

theorem case3PortCover128 : (List.range 128).flatMap case3RowBlockSlice ++ case3RTail128 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R127 case3RTail128 127 case3PortCover127 case3SliceAt127
#print axioms case3PortCover128

theorem case3PortCover129 : (List.range 129).flatMap case3RowBlockSlice ++ case3RTail129 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R128 case3RTail129 128 case3PortCover128 case3SliceAt128
#print axioms case3PortCover129

theorem case3PortCover130 : (List.range 130).flatMap case3RowBlockSlice ++ case3RTail130 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R129 case3RTail130 129 case3PortCover129 case3SliceAt129
#print axioms case3PortCover130

theorem case3PortCover131 : (List.range 131).flatMap case3RowBlockSlice ++ case3RTail131 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R130 case3RTail131 130 case3PortCover130 case3SliceAt130
#print axioms case3PortCover131

theorem case3PortCover132 : (List.range 132).flatMap case3RowBlockSlice ++ case3RTail132 = case3RowAt := case3CoverStep case3RowBlockSlice case3RowAt case3R131 case3RTail132 131 case3PortCover131 case3SliceAt131
#print axioms case3PortCover132

end Conjectures.Erdos.P931.FourThree
