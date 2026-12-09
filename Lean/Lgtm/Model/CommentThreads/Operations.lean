module

public import Lgtm.Model.Basic
meta import Lgtm.Lang.Syntax

public import Lgtm.Model.CommentManager.Operations
public import Lgtm.Model.Location.Operations

@[expose] public section


@[lgtm] def CommentThreads.isEmpty (threads : struct CommentThreads) : bool :=
  List.length(Map.toList(threads.locationRoots)) == 0

@[lgtm] def CommentThreads.commentCount (threads : struct CommentThreads) : int :=
  List.length(Map.toList(threads.commentTreeNodes))

-- Sort the thread lists at each thread location
@[lgtm] def CommentThreads.asAlist.sortThreadLists (threads : struct CommentThreads) (manager : struct CommentManager) (commentThreadRoots : tuple(inductive ThreadLocation, list (struct Comment))) : tuple(inductive ThreadLocation, list (struct CommentThread)) :=
  let sortedRoots := List.sortOn(commentThreadRoots.1, fun (c : struct Comment) => c.createdTimestamp);
  let lookupThreadForComment := fun (c : struct Comment) => match threads.commentTreeNodes[c.ref] with
      | none => (unreachable "Comments are required to have entries in CommentManager" : struct CommentThread)
      | some(thread) => thread;
  let sortedThreads := List.map(sortedRoots, lookupThreadForComment);
  tuple(commentThreadRoots.0, sortedThreads)

@[lgtm] def CommentThreads.asAlist (threads : struct CommentThreads) (manager : struct CommentManager) : list (tuple(inductive ThreadLocation, list (struct CommentThread))) :=
  let refToComment := fun (commentRef : struct CommentRef) =>
      match CommentManager.get(manager, commentRef) with
      | none => (unreachable "Comment references must be in the CommentManager" : struct Comment)
      | some(c) => c;
  let lookupCommentForRef := fun (entry : tuple(inductive ThreadLocation, list (struct CommentRef))) =>
      let loc := entry.0;
      let threadsAtLoc := entry.1;
      let rootCommentsAtLoc := List.map(threadsAtLoc, refToComment);
      tuple(loc, rootCommentsAtLoc);
  let locatedRootComments := List.map(Map.toList(threads.locationRoots), lookupCommentForRef);
  let sortThreadsAtLocation := fun (locatedThreads : tuple(inductive ThreadLocation, list (struct Comment))) =>
         (CommentThreads.asAlist.sortThreadLists(threads, manager, locatedThreads));
  let threadsSortedAtLocations := List.map(locatedRootComments, sortThreadsAtLocation);
  List.sortBy(threadsSortedAtLocations, fun (lt1 : tuple(inductive ThreadLocation, list (struct CommentThread))) (lt2 : tuple(inductive ThreadLocation, list (struct CommentThread))) => ThreadLocation.compare(lt1.0, lt2.0))

@[lgtm] def CommentThreads.toThreadsOrdered (threads : struct CommentThreads) (manager : struct CommentManager) : list (struct CommentThread) :=
  List.flatMap(CommentThreads.asAlist(threads, manager), fun (locThreads : tuple(inductive ThreadLocation, list (struct CommentThread))) => locThreads.1)

@[lgtm] def CommentThreads.rootComments (threads : struct CommentThreads) (manager : struct CommentManager) : list (struct Comment) :=
  List.map(CommentThreads.toThreadsOrdered(threads, manager), fun (tree : struct CommentThread) => match CommentManager.get(manager, tree.value) with
    | none => (unreachable "Comments must be defined in the CommentManager" : struct Comment)
    | some(c) => c)

/-- Given a current SELECTION, select the next available thread (if any).

The VERSION is included because the user can switch files; as there is
only one global selection, if the user selects the next comment in a
different file, the whole selection resets.  With no SELECTION, or one in
another version, the first thread is selected.

The linear order is as established in the ordering defined by THREADS.
The MANAGER is required to get information about comments. -/
@[lgtm] def CommentThreads.nextThread (threads : struct CommentThreads) (manager : struct CommentManager) (version : inductive FileVersion) (selection : option (struct SelectedComment)) : option (struct SelectedComment) :=
  let orderedThreads := CommentThreads.toThreadsOrdered(threads, manager);
  let expectThreadAt := fun (idx : int) => match orderedThreads[idx] with
    | none => (unreachable "Thread indexing is required to be total" : struct CommentThread)
    | some(thread) => thread;
  -- The selection to move on from: only one in this version counts
  let current := match selection with
    | none => (none : struct SelectedComment)
    | some(s) => if version == s.version then ( some(s) ) else ( (none : struct SelectedComment) );
  match current with
    | none => (
      match orderedThreads with
        | [] => (none : struct SelectedComment)
        | firstThread :: _rest => some (new SelectedComment { version = version, thread = firstThread, comment = firstThread.value })
      )
    | some(selection) =>
      match List.findIndex(orderedThreads, fun (thread : struct CommentThread) => thread.value == selection.thread.value) with
        | none => (none : struct SelectedComment)
        | some(currentIndex) =>
          let nextIndex := Comparable.min(currentIndex + 1, List.length(orderedThreads) - 1);
          let nextThread := expectThreadAt(nextIndex);
          some (new SelectedComment { version = version, thread = nextThread, comment = nextThread.value })

/-- Given a current SELECTION, select the previous available thread (if any).

The VERSION is included because the user can switch files; as there is
only one global selection, if the user selects the next comment in a
different file, the whole selection resets.  With no SELECTION, or one in
another version, the last thread is selected.

The linear order is as established in the ordering defined by THREADS.
The MANAGER is required to get information about comments. -/
@[lgtm] def CommentThreads.previousThread (threads : struct CommentThreads) (manager : struct CommentManager) (version : inductive FileVersion) (selection : option (struct SelectedComment)) : option (struct SelectedComment) :=
  let orderedThreads := CommentThreads.toThreadsOrdered(threads, manager);
  let expectThreadAt := fun (idx : int) => match orderedThreads[idx] with
    | none => (unreachable "Thread indexing is required to be total" : struct CommentThread)
    | some(thread) => thread;
  -- The selection to move on from: only one in this version counts
  let current := match selection with
    | none => (none : struct SelectedComment)
    | some(s) => if version == s.version then ( some(s) ) else ( (none : struct SelectedComment) );
  match current with
    | none => (
      match orderedThreads with
        | [] => (none : struct SelectedComment)
        | firstThread :: rest => match List.reverse(firstThread :: rest) with
          | [] => (unreachable "Already proved that the list is non-empty" : option (struct SelectedComment))
          | last :: _rest => some(new SelectedComment { version = version, thread = last, comment = last.value })
      )
    | some(selection) =>
      match List.findIndex(orderedThreads, fun (thread : struct CommentThread) => thread.value == selection.thread.value) with
        | none => (none : struct SelectedComment)
        | some(currentIndex) =>
          let previousIndex := if currentIndex == 0 then ( 0 ) else ( currentIndex - 1 );
          let previousThread := expectThreadAt(previousIndex);
          some (new SelectedComment { version = version, thread = previousThread, comment = previousThread.value })

@[lgtm, forward] def CommentThread.linearize (threads : struct CommentThreads) (manager : struct CommentManager) (thread : struct CommentThread) : list (struct Comment)

@[lgtm] def CommentThread.linearize (threads : struct CommentThreads) (manager : struct CommentManager) (thread : struct CommentThread) : list (struct Comment) :=
  let expectComment := fun (ref : struct CommentRef) => match CommentManager.get(manager, ref) with
    | none => (unreachable "Comments are required to be present in the manager" : struct Comment)
    | some(c) => c;
  let comparisonFunction := fun (a : struct CommentRef) (b : struct CommentRef) => expectComment(a).createdTimestamp <= expectComment(b).createdTimestamp;
  let sortedChildren := List.sortBy(thread.children, comparisonFunction);
  expectComment(thread.value) :: List.flatMap(sortedChildren, fun (childRef : struct CommentRef) => match threads.commentTreeNodes[childRef] with
    | none => (unreachable "All comments must have an entry in commentTreeNodes" : list (struct Comment))
    | some(childThread) => CommentThread.linearize(threads, manager, childThread))

@[lgtm, forward] def CommentThread.linearizeWithDepth (threads : struct CommentThreads) (manager : struct CommentManager) (depth : int) (thread : struct CommentThread) : list (tuple(int, struct Comment))

/-- Linearize THREAD as `CommentThread.linearize` does, pairing each comment with its nesting
    level in the reply tree, counting from DEPTH at the root.  The renderer indents comments by
    this level. -/
@[lgtm, public_api] def CommentThread.linearizeWithDepth (threads : struct CommentThreads) (manager : struct CommentManager) (depth : int) (thread : struct CommentThread) : list (tuple(int, struct Comment)) :=
  let expectComment := fun (ref : struct CommentRef) => match CommentManager.get(manager, ref) with
    | none => (unreachable "Comments are required to be present in the manager" : struct Comment)
    | some(c) => c;
  let comparisonFunction := fun (a : struct CommentRef) (b : struct CommentRef) => expectComment(a).createdTimestamp <= expectComment(b).createdTimestamp;
  let sortedChildren := List.sortBy(thread.children, comparisonFunction);
  tuple(depth, expectComment(thread.value)) :: List.flatMap(sortedChildren, fun (childRef : struct CommentRef) => match threads.commentTreeNodes[childRef] with
    | none => (unreachable "All comments must have an entry in commentTreeNodes" : list (tuple(int, struct Comment)))
    | some(childThread) => CommentThread.linearizeWithDepth(threads, manager, depth + 1, childThread))

/-- Given a SELECTION, select the next comment in the linear order.

    This requires the comment MANAGER to sort comments and the THREADS
    structure to find the other comments in the thread. -/
@[lgtm] def CommentThreads.nextCommentInThread (threads : struct CommentThreads) (manager : struct CommentManager) (selection : struct SelectedComment) : struct SelectedComment :=
  let selectedThread := selection.thread;
  let linearizedComments := CommentThread.linearize(threads, manager, selectedThread);
  let linearizedCommentRefs := List.map(linearizedComments, fun (c : struct Comment) => c.ref);
  let currentlySelectedRef := selection.comment;
  let matchesSelectedRef := fun (ref : struct CommentRef) => ref == currentlySelectedRef;
  let currentlySelectedIndex := match List.findIndex(linearizedCommentRefs, matchesSelectedRef) with
    | none => (unreachable "The selected comment must exist in the linearized thread" : int)
    | some(idx) => idx;
  let nextIndex := Comparable.min(currentlySelectedIndex + 1, List.length(linearizedCommentRefs) - 1);
  let nextCommentRef := match linearizedCommentRefs[nextIndex] with
    | none => (unreachable "The next comment index must exist in the linearized comment list" : struct CommentRef)
    | some(r) => r;
  new SelectedComment { version = selection.version, thread = selection.thread, comment = nextCommentRef }

/-- Given a SELECTION, select the previous comment in the linear order.

    This requires the comment MANAGER to sort comments and the THREADS
    structure to find the other comments in the thread. -/
@[lgtm] def CommentThreads.previousCommentInThread (threads : struct CommentThreads) (manager : struct CommentManager) (selection : struct SelectedComment) : struct SelectedComment :=
  let selectedThread := selection.thread;
  let linearizedComments := CommentThread.linearize(threads, manager, selectedThread);
  let linearizedCommentRefs := List.map(linearizedComments, fun (c : struct Comment) => c.ref);
  let currentlySelectedRef := selection.comment;
  let matchesSelectedRef := fun (ref : struct CommentRef) => ref == currentlySelectedRef;
  let currentlySelectedIndex := match List.findIndex(linearizedCommentRefs, matchesSelectedRef) with
    | none => (unreachable "The selected comment must exist in the linearized thread" : int)
    | some(idx) => idx;
  let nextIndex := Comparable.max(0, currentlySelectedIndex - 1);
  let nextCommentRef := match linearizedCommentRefs[nextIndex] with
    | none => (unreachable "The next comment index must exist in the linearized comment list" : struct CommentRef)
    | some(r) => r;
  new SelectedComment { version = selection.version, thread = selection.thread, comment = nextCommentRef }

@[lgtm] def CommentManager.topLevelUnpublishedComments (manager : struct CommentManager) : list (struct Comment) :=
  let threads := CommentThreads.toThreadsOrdered(manager.topLevelThreads, manager);
  let allComments := List.flatMap(threads, fun (thread : struct CommentThread) => CommentThread.linearize(manager.topLevelThreads, manager, thread));
  List.filter(allComments, fun (c : struct Comment) => not c.isPublished)

@[lgtm, forward] def registerServerCommentIds (comments : list (struct Comment)) (state0 : struct CommentThreads) : struct CommentThreads

@[lgtm] def registerServerCommentIds (comments : list (struct Comment)) (state0 : struct CommentThreads) : struct CommentThreads :=
  match comments with
    | [] => state0
    | comment :: rest =>
      let treeNode := new CommentThread { value = comment.ref, children = [:struct CommentRef] };
      let serverId := match comment.backendId with
        | none => (unreachable "Comments being assembled into threads must have server ids" : struct ServerId)
        | some(sid) => sid;
      let state1 := { state0 with commentTreeNodes := Map.insert(state0.commentTreeNodes, comment.ref, treeNode)
                                , serverCommentIds := Map.insert(state0.serverCommentIds, serverId, comment.ref)
                    };
      registerServerCommentIds(rest, state1)

@[lgtm] def CommentThread.addChild (tree : struct CommentThread) (child : struct CommentRef) : struct CommentThread :=
  new CommentThread { value = tree.value, children = child :: tree.children }

@[lgtm, forward] def linkReplies (serverCommentIds : hashmap (struct ServerId) (struct CommentRef)) (comments : list (struct Comment)) (state0 : struct CommentThreads) : struct CommentThreads

@[lgtm] def linkReplies (serverCommentIds : hashmap (struct ServerId) (struct CommentRef)) (comments : list (struct Comment)) (state0 : struct CommentThreads) : struct CommentThreads :=
  match comments with
    | [] => state0
    | comment :: rest =>
      match comment.parent with
        | none =>
          let threadLoc := CommentLocation.asThreadLocation(comment.location);
          let newRoots := match state0.locationRoots[threadLoc] with
            | none => Map.insert(state0.locationRoots, threadLoc, [comment.ref : struct CommentRef])
            | some(refs) => Map.insert(state0.locationRoots, threadLoc, comment.ref :: refs);
          let state1 := { state0 with locationRoots := newRoots };
          linkReplies(serverCommentIds, rest, state1)
        | some(parentId) =>
          let parentNodeRef := match serverCommentIds[parentId] with
            | none => (unreachable "Parent nodes must have their server ids registered" : struct CommentRef)
            | some(ref) => ref;
          let parentTreeNode := match state0.commentTreeNodes[parentNodeRef] with
            | none => (unreachable "All tree nodes must be registered in the tree node map" : struct CommentThread)
            | some(node) => node;
          let state1 := { state0 with commentTreeNodes := Map.insert(state0.commentTreeNodes, parentNodeRef, CommentThread.addChild(parentTreeNode, comment.ref)) };
          linkReplies(serverCommentIds, rest, state1)

/-- Assemble a list of COMMENTS into their respective threads.

This creates trees of comments with each tree rooted at a comment with
a known location.  All of the comments must be in the same file or all
be top-level comments.

Note that this function is only used when receiving new comments from the
server.  In that context, all of the comments should have a backend id.
We use that when constructing the serverCommentIds map.  Comments created
interactively are added to the tree separately (but even then they have a
backend id since we only add them to the tree after we get the id from the
server). -/
@[lgtm] def assembleCommentTrees (comments : list (struct Comment)) : struct CommentThreads :=
  let emptyState := new CommentThreads { commentTreeNodes = hashmap(struct CommentRef, struct CommentThread)
                                       , serverCommentIds = hashmap(struct ServerId, struct CommentRef)
                                       , locationRoots = hashmap(inductive ThreadLocation, list (struct CommentRef))
                                       };
  let state1 := registerServerCommentIds(comments, emptyState);
  linkReplies(state1.serverCommentIds, comments, state1)

/-- Add COMMENT to COMMENT-THREADS.

    This is an incremental update to the `lgtm--comment-threads' structure
    while maintaining all of the required invariants. -/
@[lgtm] def CommentThreads.addComment (commentThreads : struct CommentThreads) (comment : struct Comment) : struct CommentThreads :=
  let commentThread := new CommentThread { value = comment.ref, children = [:struct CommentRef] };
  let updatedTreeNodes := Map.insert(commentThreads.commentTreeNodes, comment.ref, commentThread);
  let threadLoc := CommentLocation.asThreadLocation(comment.location);
  let serverId := match comment.backendId with
    | none => (unreachable "Comments must exist on the server before being added to a comment tree" : struct ServerId)
    | some(serverId) => serverId;
  match comment.parent with
    | none =>
      let newRootsAt := match commentThreads.locationRoots[threadLoc] with
        | none => Map.insert(commentThreads.locationRoots, threadLoc, [comment.ref : struct CommentRef])
        | some(refs) => Map.insert(commentThreads.locationRoots, threadLoc, comment.ref :: refs);
      { commentThreads with commentTreeNodes := updatedTreeNodes,
                            serverCommentIds := Map.insert(commentThreads.serverCommentIds, serverId, comment.ref),
                            locationRoots := newRootsAt }
    | some(parentServerId) =>
      let parentThreadRef := match commentThreads.serverCommentIds[parentServerId] with
        | none => (unreachable "All server ids must be registered in serverCommentIds" : struct CommentRef)
        | some(ref) => ref;
      let parentThread := match commentThreads.commentTreeNodes[parentThreadRef] with
        | none => (unreachable "All comments must have an entry in commentTreeNodes" : struct CommentThread)
        | some(thread) => thread;
      let updatedParentThread := new CommentThread { value = parentThread.value, children = comment.ref :: parentThread.children };
      { commentThreads with commentTreeNodes := Map.insert(updatedTreeNodes, parentThreadRef, updatedParentThread),
                            serverCommentIds := Map.insert(commentThreads.serverCommentIds, serverId, comment.ref),
                            locationRoots := commentThreads.locationRoots }

def Model.CommentThreads.funcDecls : List FuncDecl :=
  [ CommentThreads.isEmpty
  , CommentThreads.commentCount
  , CommentThreads.asAlist.sortThreadLists
  , CommentThreads.asAlist
  , CommentThreads.toThreadsOrdered
  , CommentThreads.rootComments
  , CommentThreads.nextThread
  , CommentThreads.previousThread
  , CommentThreads.nextCommentInThread
  , CommentThreads.previousCommentInThread
  , CommentThread.addChild
  , CommentThread.linearize
  , CommentThread.linearizeWithDepth
  , CommentManager.topLevelUnpublishedComments
  , assembleCommentTrees
  , registerServerCommentIds
  , linkReplies
  , CommentThreads.addComment
  ]

end
