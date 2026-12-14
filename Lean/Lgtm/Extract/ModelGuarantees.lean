module

public import Lgtm.Extract.Guarantees
import Lgtm.Model.CommentManager.Properties
import Lgtm.Model.CommentThreads.Properties
import Lgtm.Model.CommentThreads.Properties.Assemble
import Lgtm.Model.CommentThreads.Properties.Nodup
import Lgtm.Model.CommentThreads.Properties.Sorted
import Lgtm.Model.Interface.Properties
import Lgtm.Model.Interface.Properties.StateOps
import Lgtm.Model.Location.Properties
import Lgtm.Model.Repositories.Properties

/-! # The model's guarantees

Imports every model `Properties` module so `lgtm_guarantees%` sees every tagged theorem. -/

@[expose] public section

def modelGuarantees : Extract.Guarantees := lgtm_guarantees%

end
