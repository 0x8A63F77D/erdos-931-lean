module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk88 : case3RowSlice 1760 20 = true := case3PortSlice 1760 20 (by decide)

end Conjectures.Erdos.P931.FourThree
