This document describes the design of LGTM.

# Overview

LGTM is divided into three layers:

1. The data parsing and handling core
2. The UI rendering the data and providing interaction
3. Forge-specific backends that adapt data into LGTM's internal representation

Most of the core is implemented in Lean (see `Lean/README.md` for details).  The core is proved correct with respect to some invariants over the internal state, with extra focus on comment thread handling and repository handling.  The Lean model is extracted to elisp (`lgtm-core-lean.el`), so the logic that is verified is what really runs.  As such, `lgtm-core-lean.el` should never be modified by hand.
