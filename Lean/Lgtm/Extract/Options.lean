module

/-! # Extraction options -/

@[expose] public section

namespace Extract

structure ExtractOptions where
  /-- Error mode: translate `unreachable` as a `lgtm-unreachable` signal.  The default mode instead
  drops every `unreachable` branch of a match or `if`, which `checkGuarantees` justifies.
  [tag:unreachable_branch_dropping] -/
  unreachableAsError : Bool := false
  /-- Run `checkGuarantees` in the default mode.  Only the test driver turns this off, to test branch
  dropping on functions the checks reject. -/
  checkGuarantees : Bool := true
  /-- Make every function a root.  Only the test driver sets this, to test internal functions. -/
  allRoots : Bool := false
  deriving Repr, Inhabited

end Extract

end
