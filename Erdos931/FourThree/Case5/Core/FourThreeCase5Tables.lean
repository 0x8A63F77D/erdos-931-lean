module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5TablesPart0
public import Erdos931.FourThree.Case5.Core.FourThreeCase5TablesPart1
public import Erdos931.FourThree.Case5.Core.FourThreeCase5TablesPart2
public import Erdos931.FourThree.Case5.Core.FourThreeCase5TablesPart3

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

noncomputable def case5BlockCache : List (List ℤ) := [
  case5BlockRow0, case5BlockRow1, case5BlockRow2, case5BlockRow3, case5BlockRow4, case5BlockRow5, case5BlockRow6, case5BlockRow7, case5BlockRow8, case5BlockRow9, case5BlockRow10, case5BlockRow11, case5BlockRow12, case5BlockRow13, case5BlockRow14, case5BlockRow15, case5BlockRow16, case5BlockRow17, case5BlockRow18, case5BlockRow19, case5BlockRow20, case5BlockRow21, case5BlockRow22, case5BlockRow23, case5BlockRow24, case5BlockRow25, case5BlockRow26, case5BlockRow27, case5BlockRow28, case5BlockRow29, case5BlockRow30, case5BlockRow31, case5BlockRow32, case5BlockRow33, case5BlockRow34, case5BlockRow35, case5BlockRow36, case5BlockRow37, case5BlockRow38, case5BlockRow39, case5BlockRow40, case5BlockRow41, case5BlockRow42, case5BlockRow43, case5BlockRow44, case5BlockRow45, case5BlockRow46, case5BlockRow47, case5BlockRow48, case5BlockRow49, case5BlockRow50, case5BlockRow51, case5BlockRow52, case5BlockRow53, case5BlockRow54, case5BlockRow55, case5BlockRow56, case5BlockRow57, case5BlockRow58, case5BlockRow59, case5BlockRow60, case5BlockRow61, case5BlockRow62, case5BlockRow63, case5BlockRow64, case5BlockRow65, case5BlockRow66, case5BlockRow67, case5BlockRow68, case5BlockRow69, case5BlockRow70, case5BlockRow71, case5BlockRow72, case5BlockRow73, case5BlockRow74, case5BlockRow75, case5BlockRow76, case5BlockRow77, case5BlockRow78, case5BlockRow79, case5BlockRow80, case5BlockRow81, case5BlockRow82, case5BlockRow83, case5BlockRow84, case5BlockRow85, case5BlockRow86, case5BlockRow87, case5BlockRow88, case5BlockRow89, case5BlockRow90, case5BlockRow91, case5BlockRow92, case5BlockRow93, case5BlockRow94, case5BlockRow95, case5BlockRow96, case5BlockRow97, case5BlockRow98, case5BlockRow99, case5BlockRow100, case5BlockRow101, case5BlockRow102, case5BlockRow103, case5BlockRow104, case5BlockRow105, case5BlockRow106, case5BlockRow107, case5BlockRow108, case5BlockRow109, case5BlockRow110, case5BlockRow111, case5BlockRow112, case5BlockRow113, case5BlockRow114, case5BlockRow115, case5BlockRow116, case5BlockRow117, case5BlockRow118, case5BlockRow119, case5BlockRow120, case5BlockRow121, case5BlockRow122, case5BlockRow123, case5BlockRow124, case5BlockRow125, case5BlockRow126, case5BlockRow127, case5BlockRow128, case5BlockRow129, case5BlockRow130, case5BlockRow131, case5BlockRow132, case5BlockRow133, case5BlockRow134, case5BlockRow135, case5BlockRow136, case5BlockRow137, case5BlockRow138, case5BlockRow139, case5BlockRow140, case5BlockRow141, case5BlockRow142, case5BlockRow143, case5BlockRow144, case5BlockRow145, case5BlockRow146, case5BlockRow147, case5BlockRow148, case5BlockRow149, case5BlockRow150, case5BlockRow151, case5BlockRow152, case5BlockRow153,
]

noncomputable def case5BlockOk (bi : ℕ) : Bool :=
  let p := case5BlockParam bi
  decide (case5LookupBlock case5BlockCache bi = case5RawBlock p.1 p.2.1 p.2.2)

end Conjectures.Erdos.P931.FourThree
