module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7TablesPart0
public import Erdos931.FourThree.Case7.Core.FourThreeCase7TablesPart1
public import Erdos931.FourThree.Case7.Core.FourThreeCase7TablesPart2
public import Erdos931.FourThree.Case7.Core.FourThreeCase7TablesPart3

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

noncomputable def case7BlockCache : List (List ℤ) := [
  case7BlockRow0, case7BlockRow1, case7BlockRow2, case7BlockRow3, case7BlockRow4, case7BlockRow5, case7BlockRow6, case7BlockRow7, case7BlockRow8, case7BlockRow9, case7BlockRow10, case7BlockRow11, case7BlockRow12, case7BlockRow13, case7BlockRow14, case7BlockRow15, case7BlockRow16, case7BlockRow17, case7BlockRow18, case7BlockRow19, case7BlockRow20, case7BlockRow21, case7BlockRow22, case7BlockRow23, case7BlockRow24, case7BlockRow25, case7BlockRow26, case7BlockRow27, case7BlockRow28, case7BlockRow29, case7BlockRow30, case7BlockRow31, case7BlockRow32, case7BlockRow33, case7BlockRow34, case7BlockRow35, case7BlockRow36, case7BlockRow37, case7BlockRow38, case7BlockRow39, case7BlockRow40, case7BlockRow41, case7BlockRow42, case7BlockRow43, case7BlockRow44, case7BlockRow45, case7BlockRow46, case7BlockRow47, case7BlockRow48, case7BlockRow49, case7BlockRow50, case7BlockRow51, case7BlockRow52, case7BlockRow53, case7BlockRow54, case7BlockRow55, case7BlockRow56, case7BlockRow57, case7BlockRow58, case7BlockRow59, case7BlockRow60, case7BlockRow61, case7BlockRow62, case7BlockRow63, case7BlockRow64, case7BlockRow65, case7BlockRow66, case7BlockRow67, case7BlockRow68, case7BlockRow69, case7BlockRow70, case7BlockRow71, case7BlockRow72, case7BlockRow73, case7BlockRow74, case7BlockRow75, case7BlockRow76, case7BlockRow77, case7BlockRow78, case7BlockRow79, case7BlockRow80, case7BlockRow81, case7BlockRow82, case7BlockRow83, case7BlockRow84, case7BlockRow85, case7BlockRow86, case7BlockRow87, case7BlockRow88, case7BlockRow89, case7BlockRow90, case7BlockRow91, case7BlockRow92, case7BlockRow93, case7BlockRow94, case7BlockRow95, case7BlockRow96, case7BlockRow97, case7BlockRow98, case7BlockRow99, case7BlockRow100, case7BlockRow101, case7BlockRow102, case7BlockRow103, case7BlockRow104, case7BlockRow105, case7BlockRow106, case7BlockRow107, case7BlockRow108, case7BlockRow109, case7BlockRow110, case7BlockRow111, case7BlockRow112, case7BlockRow113, case7BlockRow114, case7BlockRow115, case7BlockRow116, case7BlockRow117, case7BlockRow118, case7BlockRow119, case7BlockRow120, case7BlockRow121, case7BlockRow122, case7BlockRow123, case7BlockRow124, case7BlockRow125, case7BlockRow126, case7BlockRow127, case7BlockRow128, case7BlockRow129, case7BlockRow130, case7BlockRow131, case7BlockRow132, case7BlockRow133, case7BlockRow134, case7BlockRow135, case7BlockRow136, case7BlockRow137, case7BlockRow138, case7BlockRow139, case7BlockRow140, case7BlockRow141, case7BlockRow142, case7BlockRow143,
]

noncomputable def case7BlockOk (bi : ℕ) : Bool :=
  let p := case7BlockParam bi
  decide (case7LookupBlock case7BlockCache bi = case7RawBlock p.1 p.2.1 p.2.2)

end Conjectures.Erdos.P931.FourThree
