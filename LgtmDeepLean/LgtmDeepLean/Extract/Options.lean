module

/-! # Extraction options -/

@[expose] public section

namespace Extract

structure ExtractOptions where
  /-- Translate `unreachable` as a signalled `lgtm-unreachable` error rather than dropping its
  branch. -/
  unreachableAsError : Bool := false
  /-- Run the guarantee checks (`checkGuarantees`) in the default mode.  Only the test driver turns them
  off, to test branch dropping on a program that fails them; `lake exe extract` never does. -/
  checkGuarantees : Bool := true
  /-- Extract every function, each as a root, not just those reachable from `extractionRoots`.  Only
  the test driver sets it, to test internal functions directly; `lake exe extract` never does. -/
  allRoots : Bool := false
  deriving Repr, Inhabited

end Extract

end
