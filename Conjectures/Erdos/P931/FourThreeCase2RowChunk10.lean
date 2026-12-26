module
public import Conjectures.Erdos.P931.FourThreeCase2RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2RowChunk10 : case2RowSlice 1010 101 = true := case2PortSlice 1010 101 (by decide)

end Conjectures.Erdos.P931.FourThree
