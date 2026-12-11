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

Every model `Properties` module is imported, so every tagged theorem is seen. -/

@[expose] public section

/-- The guarantee theorems of the model's functions. -/
def modelGuarantees : Extract.Guarantees := lgtm_guarantees%

end
