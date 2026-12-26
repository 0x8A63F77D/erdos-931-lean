module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortAllRows
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceDefs
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow0
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow1
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow2
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow3
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow4
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow5
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow6
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow7
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceRow8
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB0
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB1
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB2
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB3
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB4
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB5
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB6
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB7

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2RowAt_sliceCover :
    case2RowAt = (List.range 126).flatMap case2RowBlockSlice := by
  simpa only [case2RTail126, List.append_nil] using case2PortCover126.symm

theorem case2PortSourcePrefix14 : case2RangeCheck case2RowBlockCheck 0 14 = true := by simpa only [case2RangeCheck, Nat.zero_add] using case2RowBlockChunk0

theorem case2PortSourcePrefix28 : case2RangeCheck case2RowBlockCheck 0 28 = true := case2RangeCheck_join case2RowBlockCheck 0 14 14 case2PortSourcePrefix14 case2RowBlockChunk1

theorem case2PortSourcePrefix42 : case2RangeCheck case2RowBlockCheck 0 42 = true := case2RangeCheck_join case2RowBlockCheck 0 28 14 case2PortSourcePrefix28 case2RowBlockChunk2

theorem case2PortSourcePrefix56 : case2RangeCheck case2RowBlockCheck 0 56 = true := case2RangeCheck_join case2RowBlockCheck 0 42 14 case2PortSourcePrefix42 case2RowBlockChunk3

theorem case2PortSourcePrefix70 : case2RangeCheck case2RowBlockCheck 0 70 = true := case2RangeCheck_join case2RowBlockCheck 0 56 14 case2PortSourcePrefix56 case2RowBlockChunk4

theorem case2PortSourcePrefix84 : case2RangeCheck case2RowBlockCheck 0 84 = true := case2RangeCheck_join case2RowBlockCheck 0 70 14 case2PortSourcePrefix70 case2RowBlockChunk5

theorem case2PortSourcePrefix98 : case2RangeCheck case2RowBlockCheck 0 98 = true := case2RangeCheck_join case2RowBlockCheck 0 84 14 case2PortSourcePrefix84 case2RowBlockChunk6

theorem case2PortSourcePrefix112 : case2RangeCheck case2RowBlockCheck 0 112 = true := case2RangeCheck_join case2RowBlockCheck 0 98 14 case2PortSourcePrefix98 case2RowBlockChunk7

theorem case2PortSourcePrefix126 : case2RangeCheck case2RowBlockCheck 0 126 = true := case2RangeCheck_join case2RowBlockCheck 0 112 14 case2PortSourcePrefix112 case2RowBlockChunk8

theorem case2RowBlockCheckAll :
    (List.range 126).all case2RowBlockCheck = true := by simpa only [case2RangeCheck, Nat.zero_add] using case2PortSourcePrefix126

theorem case2RowBlockEq_of_mem {bi : ℕ} (hbi : bi ∈ List.range 126) :
    case2RowBlockSlice bi = case2GenRowsBlock bi := by
  have h := List.all_eq_true.mp case2RowBlockCheckAll bi hbi
  unfold case2RowBlockCheck at h
  exact of_decide_eq_true h

theorem case2RowFlatMapCongr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp)]
    congr 1
    exact ih (fun x hx => h x (by simp [hx]))

theorem case2RowAtOK : case2RowAt = case2GenRows := by
  rw [case2RowAt_sliceCover]
  unfold case2GenRows
  exact case2RowFlatMapCongr (fun bi hbi => case2RowBlockEq_of_mem hbi)

theorem case2PortLength126 : case2RTail126.length = 0 := rfl
#print axioms case2PortLength126

theorem case2PortLength125 : case2RTail125.length = 1 := by rw [case2RTail125, List.length_append, case2RLen125, case2PortLength126]
#print axioms case2PortLength125

theorem case2PortLength124 : case2RTail124.length = 1 := by rw [case2RTail124, List.length_append, case2RLen124, case2PortLength125]
#print axioms case2PortLength124

theorem case2PortLength123 : case2RTail123.length = 1 := by rw [case2RTail123, List.length_append, case2RLen123, case2PortLength124]
#print axioms case2PortLength123

theorem case2PortLength122 : case2RTail122.length = 1 := by rw [case2RTail122, List.length_append, case2RLen122, case2PortLength123]
#print axioms case2PortLength122

theorem case2PortLength121 : case2RTail121.length = 1 := by rw [case2RTail121, List.length_append, case2RLen121, case2PortLength122]
#print axioms case2PortLength121

theorem case2PortLength120 : case2RTail120.length = 1 := by rw [case2RTail120, List.length_append, case2RLen120, case2PortLength121]
#print axioms case2PortLength120

theorem case2PortLength119 : case2RTail119.length = 2 := by rw [case2RTail119, List.length_append, case2RLen119, case2PortLength120]
#print axioms case2PortLength119

theorem case2PortLength118 : case2RTail118.length = 4 := by rw [case2RTail118, List.length_append, case2RLen118, case2PortLength119]
#print axioms case2PortLength118

theorem case2PortLength117 : case2RTail117.length = 5 := by rw [case2RTail117, List.length_append, case2RLen117, case2PortLength118]
#print axioms case2PortLength117

theorem case2PortLength116 : case2RTail116.length = 5 := by rw [case2RTail116, List.length_append, case2RLen116, case2PortLength117]
#print axioms case2PortLength116

theorem case2PortLength115 : case2RTail115.length = 5 := by rw [case2RTail115, List.length_append, case2RLen115, case2PortLength116]
#print axioms case2PortLength115

theorem case2PortLength114 : case2RTail114.length = 5 := by rw [case2RTail114, List.length_append, case2RLen114, case2PortLength115]
#print axioms case2PortLength114

theorem case2PortLength113 : case2RTail113.length = 5 := by rw [case2RTail113, List.length_append, case2RLen113, case2PortLength114]
#print axioms case2PortLength113

theorem case2PortLength112 : case2RTail112.length = 7 := by rw [case2RTail112, List.length_append, case2RLen112, case2PortLength113]
#print axioms case2PortLength112

theorem case2PortLength111 : case2RTail111.length = 11 := by rw [case2RTail111, List.length_append, case2RLen111, case2PortLength112]
#print axioms case2PortLength111

theorem case2PortLength110 : case2RTail110.length = 13 := by rw [case2RTail110, List.length_append, case2RLen110, case2PortLength111]
#print axioms case2PortLength110

theorem case2PortLength109 : case2RTail109.length = 14 := by rw [case2RTail109, List.length_append, case2RLen109, case2PortLength110]
#print axioms case2PortLength109

theorem case2PortLength108 : case2RTail108.length = 14 := by rw [case2RTail108, List.length_append, case2RLen108, case2PortLength109]
#print axioms case2PortLength108

theorem case2PortLength107 : case2RTail107.length = 14 := by rw [case2RTail107, List.length_append, case2RLen107, case2PortLength108]
#print axioms case2PortLength107

theorem case2PortLength106 : case2RTail106.length = 15 := by rw [case2RTail106, List.length_append, case2RLen106, case2PortLength107]
#print axioms case2PortLength106

theorem case2PortLength105 : case2RTail105.length = 19 := by rw [case2RTail105, List.length_append, case2RLen105, case2PortLength106]
#print axioms case2PortLength105

theorem case2PortLength104 : case2RTail104.length = 25 := by rw [case2RTail104, List.length_append, case2RLen104, case2PortLength105]
#print axioms case2PortLength104

theorem case2PortLength103 : case2RTail103.length = 29 := by rw [case2RTail103, List.length_append, case2RLen103, case2PortLength104]
#print axioms case2PortLength103

theorem case2PortLength102 : case2RTail102.length = 31 := by rw [case2RTail102, List.length_append, case2RLen102, case2PortLength103]
#print axioms case2PortLength102

theorem case2PortLength101 : case2RTail101.length = 32 := by rw [case2RTail101, List.length_append, case2RLen101, case2PortLength102]
#print axioms case2PortLength101

theorem case2PortLength100 : case2RTail100.length = 32 := by rw [case2RTail100, List.length_append, case2RLen100, case2PortLength101]
#print axioms case2PortLength100

theorem case2PortLength99 : case2RTail99.length = 34 := by rw [case2RTail99, List.length_append, case2RLen99, case2PortLength100]
#print axioms case2PortLength99

theorem case2PortLength98 : case2RTail98.length = 40 := by rw [case2RTail98, List.length_append, case2RLen98, case2PortLength99]
#print axioms case2PortLength98

theorem case2PortLength97 : case2RTail97.length = 50 := by rw [case2RTail97, List.length_append, case2RLen97, case2PortLength98]
#print axioms case2PortLength97

theorem case2PortLength96 : case2RTail96.length = 56 := by rw [case2RTail96, List.length_append, case2RLen96, case2PortLength97]
#print axioms case2PortLength96

theorem case2PortLength95 : case2RTail95.length = 60 := by rw [case2RTail95, List.length_append, case2RLen95, case2PortLength96]
#print axioms case2PortLength95

theorem case2PortLength94 : case2RTail94.length = 62 := by rw [case2RTail94, List.length_append, case2RLen94, case2PortLength95]
#print axioms case2PortLength94

theorem case2PortLength93 : case2RTail93.length = 64 := by rw [case2RTail93, List.length_append, case2RLen93, case2PortLength94]
#print axioms case2PortLength93

theorem case2PortLength92 : case2RTail92.length = 68 := by rw [case2RTail92, List.length_append, case2RLen92, case2PortLength93]
#print axioms case2PortLength92

theorem case2PortLength91 : case2RTail91.length = 78 := by rw [case2RTail91, List.length_append, case2RLen91, case2PortLength92]
#print axioms case2PortLength91

theorem case2PortLength90 : case2RTail90.length = 92 := by rw [case2RTail90, List.length_append, case2RLen90, case2PortLength91]
#print axioms case2PortLength90

theorem case2PortLength89 : case2RTail89.length = 101 := by rw [case2RTail89, List.length_append, case2RLen89, case2PortLength90]
#print axioms case2PortLength89

theorem case2PortLength88 : case2RTail88.length = 107 := by rw [case2RTail88, List.length_append, case2RLen88, case2PortLength89]
#print axioms case2PortLength88

theorem case2PortLength87 : case2RTail87.length = 111 := by rw [case2RTail87, List.length_append, case2RLen87, case2PortLength88]
#print axioms case2PortLength87

theorem case2PortLength86 : case2RTail86.length = 115 := by rw [case2RTail86, List.length_append, case2RLen86, case2PortLength87]
#print axioms case2PortLength86

theorem case2PortLength85 : case2RTail85.length = 122 := by rw [case2RTail85, List.length_append, case2RLen85, case2PortLength86]
#print axioms case2PortLength85

theorem case2PortLength84 : case2RTail84.length = 136 := by rw [case2RTail84, List.length_append, case2RLen84, case2PortLength85]
#print axioms case2PortLength84

theorem case2PortLength83 : case2RTail83.length = 158 := by rw [case2RTail83, List.length_append, case2RLen83, case2PortLength84]
#print axioms case2PortLength83

theorem case2PortLength82 : case2RTail82.length = 172 := by rw [case2RTail82, List.length_append, case2RLen82, case2PortLength83]
#print axioms case2PortLength82

theorem case2PortLength81 : case2RTail81.length = 181 := by rw [case2RTail81, List.length_append, case2RLen81, case2PortLength82]
#print axioms case2PortLength81

theorem case2PortLength80 : case2RTail80.length = 188 := by rw [case2RTail80, List.length_append, case2RLen80, case2PortLength81]
#print axioms case2PortLength80

theorem case2PortLength79 : case2RTail79.length = 196 := by rw [case2RTail79, List.length_append, case2RLen79, case2PortLength80]
#print axioms case2PortLength79

theorem case2PortLength78 : case2RTail78.length = 207 := by rw [case2RTail78, List.length_append, case2RLen78, case2PortLength79]
#print axioms case2PortLength78

theorem case2PortLength77 : case2RTail77.length = 230 := by rw [case2RTail77, List.length_append, case2RLen77, case2PortLength78]
#print axioms case2PortLength77

theorem case2PortLength76 : case2RTail76.length = 262 := by rw [case2RTail76, List.length_append, case2RLen76, case2PortLength77]
#print axioms case2PortLength76

theorem case2PortLength75 : case2RTail75.length = 284 := by rw [case2RTail75, List.length_append, case2RLen75, case2PortLength76]
#print axioms case2PortLength75

theorem case2PortLength74 : case2RTail74.length = 298 := by rw [case2RTail74, List.length_append, case2RLen74, case2PortLength75]
#print axioms case2PortLength74

theorem case2PortLength73 : case2RTail73.length = 310 := by rw [case2RTail73, List.length_append, case2RLen73, case2PortLength74]
#print axioms case2PortLength73

theorem case2PortLength72 : case2RTail72.length = 322 := by rw [case2RTail72, List.length_append, case2RLen72, case2PortLength73]
#print axioms case2PortLength72

theorem case2PortLength71 : case2RTail71.length = 340 := by rw [case2RTail71, List.length_append, case2RLen71, case2PortLength72]
#print axioms case2PortLength71

theorem case2PortLength70 : case2RTail70.length = 374 := by rw [case2RTail70, List.length_append, case2RLen70, case2PortLength71]
#print axioms case2PortLength70

theorem case2PortLength69 : case2RTail69.length = 425 := by rw [case2RTail69, List.length_append, case2RLen69, case2PortLength70]
#print axioms case2PortLength69

theorem case2PortLength68 : case2RTail68.length = 460 := by rw [case2RTail68, List.length_append, case2RLen68, case2PortLength69]
#print axioms case2PortLength68

theorem case2PortLength67 : case2RTail67.length = 485 := by rw [case2RTail67, List.length_append, case2RLen67, case2PortLength68]
#print axioms case2PortLength67

theorem case2PortLength66 : case2RTail66.length = 505 := by rw [case2RTail66, List.length_append, case2RLen66, case2PortLength67]
#print axioms case2PortLength66

theorem case2PortLength65 : case2RTail65.length = 527 := by rw [case2RTail65, List.length_append, case2RLen65, case2PortLength66]
#print axioms case2PortLength65

theorem case2PortLength64 : case2RTail64.length = 558 := by rw [case2RTail64, List.length_append, case2RLen64, case2PortLength65]
#print axioms case2PortLength64

theorem case2PortLength63 : case2RTail63.length = 613 := by rw [case2RTail63, List.length_append, case2RLen63, case2PortLength64]
#print axioms case2PortLength63

theorem case2PortLength62 : case2RTail62.length = 614 := by rw [case2RTail62, List.length_append, case2RLen62, case2PortLength63]
#print axioms case2PortLength62

theorem case2PortLength61 : case2RTail61.length = 614 := by rw [case2RTail61, List.length_append, case2RLen61, case2PortLength62]
#print axioms case2PortLength61

theorem case2PortLength60 : case2RTail60.length = 614 := by rw [case2RTail60, List.length_append, case2RLen60, case2PortLength61]
#print axioms case2PortLength60

theorem case2PortLength59 : case2RTail59.length = 614 := by rw [case2RTail59, List.length_append, case2RLen59, case2PortLength60]
#print axioms case2PortLength59

theorem case2PortLength58 : case2RTail58.length = 614 := by rw [case2RTail58, List.length_append, case2RLen58, case2PortLength59]
#print axioms case2PortLength58

theorem case2PortLength57 : case2RTail57.length = 614 := by rw [case2RTail57, List.length_append, case2RLen57, case2PortLength58]
#print axioms case2PortLength57

theorem case2PortLength56 : case2RTail56.length = 615 := by rw [case2RTail56, List.length_append, case2RLen56, case2PortLength57]
#print axioms case2PortLength56

theorem case2PortLength55 : case2RTail55.length = 617 := by rw [case2RTail55, List.length_append, case2RLen55, case2PortLength56]
#print axioms case2PortLength55

theorem case2PortLength54 : case2RTail54.length = 618 := by rw [case2RTail54, List.length_append, case2RLen54, case2PortLength55]
#print axioms case2PortLength54

theorem case2PortLength53 : case2RTail53.length = 618 := by rw [case2RTail53, List.length_append, case2RLen53, case2PortLength54]
#print axioms case2PortLength53

theorem case2PortLength52 : case2RTail52.length = 618 := by rw [case2RTail52, List.length_append, case2RLen52, case2PortLength53]
#print axioms case2PortLength52

theorem case2PortLength51 : case2RTail51.length = 618 := by rw [case2RTail51, List.length_append, case2RLen51, case2PortLength52]
#print axioms case2PortLength51

theorem case2PortLength50 : case2RTail50.length = 618 := by rw [case2RTail50, List.length_append, case2RLen50, case2PortLength51]
#print axioms case2PortLength50

theorem case2PortLength49 : case2RTail49.length = 620 := by rw [case2RTail49, List.length_append, case2RLen49, case2PortLength50]
#print axioms case2PortLength49

theorem case2PortLength48 : case2RTail48.length = 624 := by rw [case2RTail48, List.length_append, case2RLen48, case2PortLength49]
#print axioms case2PortLength48

theorem case2PortLength47 : case2RTail47.length = 626 := by rw [case2RTail47, List.length_append, case2RLen47, case2PortLength48]
#print axioms case2PortLength47

theorem case2PortLength46 : case2RTail46.length = 627 := by rw [case2RTail46, List.length_append, case2RLen46, case2PortLength47]
#print axioms case2PortLength46

theorem case2PortLength45 : case2RTail45.length = 627 := by rw [case2RTail45, List.length_append, case2RLen45, case2PortLength46]
#print axioms case2PortLength45

theorem case2PortLength44 : case2RTail44.length = 627 := by rw [case2RTail44, List.length_append, case2RLen44, case2PortLength45]
#print axioms case2PortLength44

theorem case2PortLength43 : case2RTail43.length = 628 := by rw [case2RTail43, List.length_append, case2RLen43, case2PortLength44]
#print axioms case2PortLength43

theorem case2PortLength42 : case2RTail42.length = 632 := by rw [case2RTail42, List.length_append, case2RLen42, case2PortLength43]
#print axioms case2PortLength42

theorem case2PortLength41 : case2RTail41.length = 638 := by rw [case2RTail41, List.length_append, case2RLen41, case2PortLength42]
#print axioms case2PortLength41

theorem case2PortLength40 : case2RTail40.length = 642 := by rw [case2RTail40, List.length_append, case2RLen40, case2PortLength41]
#print axioms case2PortLength40

theorem case2PortLength39 : case2RTail39.length = 644 := by rw [case2RTail39, List.length_append, case2RLen39, case2PortLength40]
#print axioms case2PortLength39

theorem case2PortLength38 : case2RTail38.length = 645 := by rw [case2RTail38, List.length_append, case2RLen38, case2PortLength39]
#print axioms case2PortLength38

theorem case2PortLength37 : case2RTail37.length = 645 := by rw [case2RTail37, List.length_append, case2RLen37, case2PortLength38]
#print axioms case2PortLength37

theorem case2PortLength36 : case2RTail36.length = 647 := by rw [case2RTail36, List.length_append, case2RLen36, case2PortLength37]
#print axioms case2PortLength36

theorem case2PortLength35 : case2RTail35.length = 653 := by rw [case2RTail35, List.length_append, case2RLen35, case2PortLength36]
#print axioms case2PortLength35

theorem case2PortLength34 : case2RTail34.length = 663 := by rw [case2RTail34, List.length_append, case2RLen34, case2PortLength35]
#print axioms case2PortLength34

theorem case2PortLength33 : case2RTail33.length = 669 := by rw [case2RTail33, List.length_append, case2RLen33, case2PortLength34]
#print axioms case2PortLength33

theorem case2PortLength32 : case2RTail32.length = 673 := by rw [case2RTail32, List.length_append, case2RLen32, case2PortLength33]
#print axioms case2PortLength32

theorem case2PortLength31 : case2RTail31.length = 675 := by rw [case2RTail31, List.length_append, case2RLen31, case2PortLength32]
#print axioms case2PortLength31

theorem case2PortLength30 : case2RTail30.length = 677 := by rw [case2RTail30, List.length_append, case2RLen30, case2PortLength31]
#print axioms case2PortLength30

theorem case2PortLength29 : case2RTail29.length = 681 := by rw [case2RTail29, List.length_append, case2RLen29, case2PortLength30]
#print axioms case2PortLength29

theorem case2PortLength28 : case2RTail28.length = 691 := by rw [case2RTail28, List.length_append, case2RLen28, case2PortLength29]
#print axioms case2PortLength28

theorem case2PortLength27 : case2RTail27.length = 705 := by rw [case2RTail27, List.length_append, case2RLen27, case2PortLength28]
#print axioms case2PortLength27

theorem case2PortLength26 : case2RTail26.length = 714 := by rw [case2RTail26, List.length_append, case2RLen26, case2PortLength27]
#print axioms case2PortLength26

theorem case2PortLength25 : case2RTail25.length = 720 := by rw [case2RTail25, List.length_append, case2RLen25, case2PortLength26]
#print axioms case2PortLength25

theorem case2PortLength24 : case2RTail24.length = 724 := by rw [case2RTail24, List.length_append, case2RLen24, case2PortLength25]
#print axioms case2PortLength24

theorem case2PortLength23 : case2RTail23.length = 728 := by rw [case2RTail23, List.length_append, case2RLen23, case2PortLength24]
#print axioms case2PortLength23

theorem case2PortLength22 : case2RTail22.length = 735 := by rw [case2RTail22, List.length_append, case2RLen22, case2PortLength23]
#print axioms case2PortLength22

theorem case2PortLength21 : case2RTail21.length = 749 := by rw [case2RTail21, List.length_append, case2RLen21, case2PortLength22]
#print axioms case2PortLength21

theorem case2PortLength20 : case2RTail20.length = 771 := by rw [case2RTail20, List.length_append, case2RLen20, case2PortLength21]
#print axioms case2PortLength20

theorem case2PortLength19 : case2RTail19.length = 785 := by rw [case2RTail19, List.length_append, case2RLen19, case2PortLength20]
#print axioms case2PortLength19

theorem case2PortLength18 : case2RTail18.length = 794 := by rw [case2RTail18, List.length_append, case2RLen18, case2PortLength19]
#print axioms case2PortLength18

theorem case2PortLength17 : case2RTail17.length = 801 := by rw [case2RTail17, List.length_append, case2RLen17, case2PortLength18]
#print axioms case2PortLength17

theorem case2PortLength16 : case2RTail16.length = 809 := by rw [case2RTail16, List.length_append, case2RLen16, case2PortLength17]
#print axioms case2PortLength16

theorem case2PortLength15 : case2RTail15.length = 820 := by rw [case2RTail15, List.length_append, case2RLen15, case2PortLength16]
#print axioms case2PortLength15

theorem case2PortLength14 : case2RTail14.length = 843 := by rw [case2RTail14, List.length_append, case2RLen14, case2PortLength15]
#print axioms case2PortLength14

theorem case2PortLength13 : case2RTail13.length = 875 := by rw [case2RTail13, List.length_append, case2RLen13, case2PortLength14]
#print axioms case2PortLength13

theorem case2PortLength12 : case2RTail12.length = 897 := by rw [case2RTail12, List.length_append, case2RLen12, case2PortLength13]
#print axioms case2PortLength12

theorem case2PortLength11 : case2RTail11.length = 911 := by rw [case2RTail11, List.length_append, case2RLen11, case2PortLength12]
#print axioms case2PortLength11

theorem case2PortLength10 : case2RTail10.length = 923 := by rw [case2RTail10, List.length_append, case2RLen10, case2PortLength11]
#print axioms case2PortLength10

theorem case2PortLength9 : case2RTail9.length = 935 := by rw [case2RTail9, List.length_append, case2RLen9, case2PortLength10]
#print axioms case2PortLength9

theorem case2PortLength8 : case2RTail8.length = 953 := by rw [case2RTail8, List.length_append, case2RLen8, case2PortLength9]
#print axioms case2PortLength8

theorem case2PortLength7 : case2RTail7.length = 987 := by rw [case2RTail7, List.length_append, case2RLen7, case2PortLength8]
#print axioms case2PortLength7

theorem case2PortLength6 : case2RTail6.length = 1038 := by rw [case2RTail6, List.length_append, case2RLen6, case2PortLength7]
#print axioms case2PortLength6

theorem case2PortLength5 : case2RTail5.length = 1073 := by rw [case2RTail5, List.length_append, case2RLen5, case2PortLength6]
#print axioms case2PortLength5

theorem case2PortLength4 : case2RTail4.length = 1098 := by rw [case2RTail4, List.length_append, case2RLen4, case2PortLength5]
#print axioms case2PortLength4

theorem case2PortLength3 : case2RTail3.length = 1118 := by rw [case2RTail3, List.length_append, case2RLen3, case2PortLength4]
#print axioms case2PortLength3

theorem case2PortLength2 : case2RTail2.length = 1140 := by rw [case2RTail2, List.length_append, case2RLen2, case2PortLength3]
#print axioms case2PortLength2

theorem case2PortLength1 : case2RTail1.length = 1171 := by rw [case2RTail1, List.length_append, case2RLen1, case2PortLength2]
#print axioms case2PortLength1

theorem case2PortLength0 : case2RTail0.length = 1226 := by rw [case2RTail0, List.length_append, case2RLen0, case2PortLength1]
#print axioms case2PortLength0

theorem case2RowAtLength : case2RowAt.length = 1226 := case2PortLength0

theorem case2BTableChunks :
    case2BTable = case2BBatch 0 ++ case2BBatch 1 ++ case2BBatch 2 ++ case2BBatch 3 ++ case2BBatch 4 ++ case2BBatch 5 ++ case2BBatch 6 ++ case2BBatch 7 := by
  simp only [case2BTable, case2BPartTail0, case2BPartTail1, case2BPartTail2, case2BPartTail3, case2BPartTail4, case2BPartTail5, case2BPartTail6, case2BPartTail7, case2BPartTail8, case2PortBatch0, case2PortBatch1, case2PortBatch2, case2PortBatch3, case2PortBatch4, case2PortBatch5, case2PortBatch6, case2PortBatch7, List.append_assoc, List.append_nil]

theorem case2BTableValid :
    case2BTable.all (fun e => decide (e.2 = case2BSparse e.1)) = true := by
  rw [case2BTableChunks]
  simp only [List.all_append]
  have h0 : (case2BBatch 0).all (fun e => decide (e.2 = case2BSparse e.1)) = true := case2BBatchValid0
  have h1 : (case2BBatch 1).all (fun e => decide (e.2 = case2BSparse e.1)) = true := case2BBatchValid1
  have h2 : (case2BBatch 2).all (fun e => decide (e.2 = case2BSparse e.1)) = true := case2BBatchValid2
  have h3 : (case2BBatch 3).all (fun e => decide (e.2 = case2BSparse e.1)) = true := case2BBatchValid3
  have h4 : (case2BBatch 4).all (fun e => decide (e.2 = case2BSparse e.1)) = true := case2BBatchValid4
  have h5 : (case2BBatch 5).all (fun e => decide (e.2 = case2BSparse e.1)) = true := case2BBatchValid5
  have h6 : (case2BBatch 6).all (fun e => decide (e.2 = case2BSparse e.1)) = true := case2BBatchValid6
  have h7 : (case2BBatch 7).all (fun e => decide (e.2 = case2BSparse e.1)) = true := case2BBatchValid7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp

theorem case2RowAtKeysOK :
    case2RowAt.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeysTail0

end Conjectures.Erdos.P931.FourThree
