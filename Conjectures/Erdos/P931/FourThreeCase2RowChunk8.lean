module
public import Conjectures.Erdos.P931.FourThreeCase2RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2RowChunk8 : case2RowSlice 808 101 = true := case2PortSlice 808 101 (by decide)

end Conjectures.Erdos.P931.FourThree
