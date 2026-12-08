module

public import LgtmDeepLean.Extract.Guarantees
import LgtmDeepLean.Model.CommentManager.Properties
import LgtmDeepLean.Model.CommentThreads.Properties
import LgtmDeepLean.Model.CommentThreads.Properties.Assemble
import LgtmDeepLean.Model.CommentThreads.Properties.Nodup
import LgtmDeepLean.Model.CommentThreads.Properties.Sorted
import LgtmDeepLean.Model.Interface.Properties
import LgtmDeepLean.Model.Location.Properties
import LgtmDeepLean.Model.Repositories.Properties

/-! # The model's guarantees

Every model `Properties` module is imported, so every tagged theorem is seen. -/

@[expose] public section

/-- The guarantee theorems of the model's functions. -/
def modelGuarantees : Extract.Guarantees := lgtm_guarantees%

end
