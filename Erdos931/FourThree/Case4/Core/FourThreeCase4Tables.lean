module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4TablesPart0
public import Erdos931.FourThree.Case4.Core.FourThreeCase4TablesPart1
public import Erdos931.FourThree.Case4.Core.FourThreeCase4TablesPart2
public import Erdos931.FourThree.Case4.Core.FourThreeCase4TablesPart3

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

noncomputable def case4BlockCache : List (List ℤ) := [
  case4BlockRow0, case4BlockRow1, case4BlockRow2, case4BlockRow3, case4BlockRow4, case4BlockRow5, case4BlockRow6, case4BlockRow7, case4BlockRow8, case4BlockRow9, case4BlockRow10, case4BlockRow11, case4BlockRow12, case4BlockRow13, case4BlockRow14, case4BlockRow15, case4BlockRow16, case4BlockRow17, case4BlockRow18, case4BlockRow19, case4BlockRow20, case4BlockRow21, case4BlockRow22, case4BlockRow23, case4BlockRow24, case4BlockRow25, case4BlockRow26, case4BlockRow27, case4BlockRow28, case4BlockRow29, case4BlockRow30, case4BlockRow31, case4BlockRow32, case4BlockRow33, case4BlockRow34, case4BlockRow35, case4BlockRow36, case4BlockRow37, case4BlockRow38, case4BlockRow39, case4BlockRow40, case4BlockRow41, case4BlockRow42, case4BlockRow43, case4BlockRow44, case4BlockRow45, case4BlockRow46, case4BlockRow47, case4BlockRow48, case4BlockRow49, case4BlockRow50, case4BlockRow51, case4BlockRow52, case4BlockRow53, case4BlockRow54, case4BlockRow55, case4BlockRow56, case4BlockRow57, case4BlockRow58, case4BlockRow59, case4BlockRow60, case4BlockRow61, case4BlockRow62, case4BlockRow63, case4BlockRow64, case4BlockRow65, case4BlockRow66, case4BlockRow67, case4BlockRow68, case4BlockRow69, case4BlockRow70, case4BlockRow71, case4BlockRow72, case4BlockRow73, case4BlockRow74, case4BlockRow75, case4BlockRow76, case4BlockRow77, case4BlockRow78, case4BlockRow79, case4BlockRow80, case4BlockRow81, case4BlockRow82, case4BlockRow83, case4BlockRow84, case4BlockRow85, case4BlockRow86, case4BlockRow87, case4BlockRow88, case4BlockRow89, case4BlockRow90, case4BlockRow91, case4BlockRow92, case4BlockRow93, case4BlockRow94, case4BlockRow95, case4BlockRow96, case4BlockRow97, case4BlockRow98, case4BlockRow99, case4BlockRow100, case4BlockRow101, case4BlockRow102, case4BlockRow103, case4BlockRow104, case4BlockRow105, case4BlockRow106, case4BlockRow107, case4BlockRow108, case4BlockRow109, case4BlockRow110, case4BlockRow111, case4BlockRow112, case4BlockRow113, case4BlockRow114, case4BlockRow115, case4BlockRow116, case4BlockRow117, case4BlockRow118, case4BlockRow119, case4BlockRow120, case4BlockRow121, case4BlockRow122, case4BlockRow123, case4BlockRow124, case4BlockRow125, case4BlockRow126, case4BlockRow127, case4BlockRow128, case4BlockRow129, case4BlockRow130, case4BlockRow131, case4BlockRow132, case4BlockRow133, case4BlockRow134, case4BlockRow135, case4BlockRow136, case4BlockRow137, case4BlockRow138, case4BlockRow139, case4BlockRow140, case4BlockRow141, case4BlockRow142, case4BlockRow143,
]

noncomputable def case4BlockOk (bi : ℕ) : Bool :=
  let p := case4BlockParam bi
  decide (case4LookupBlock case4BlockCache bi = case4RawBlock p.1 p.2.1 p.2.2)

end Conjectures.Erdos.P931.FourThree
