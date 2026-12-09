module

import Lgtm.Lang.Interp
import Lgtm.Model.Program
meta import Lgtm.Lang.Interp
meta import Lgtm.Model.Program

/-! # Tests for the concrete interpreter -/

/-- The outcome is a value `Value.beq?` calls equal to `v`. -/
def Outcome.is (o : Outcome) (v : Value) : Bool :=
  match o with
  | .value w => Value.beq? w v == some true
  | _ => false

def Outcome.isStuck : Outcome → Bool
  | .stuck => true
  | _ => false

def Outcome.isOutOfFuel : Outcome → Bool
  | .outOfFuel => true
  | _ => false

def Outcome.unreachableWhy : Outcome → Option String
  | .unreachable why => some why
  | _ => none

def Outcome.value? : Outcome → Option Value
  | .value v => some v
  | _ => none

namespace Interp.Tests

def run (e : Expression) (env : Env := ∅) : Outcome := e.interp 1000 {} env

def int (i : Int) : Expression := .intLit i
def ints (is : List Int) : Expression := is.foldr (fun i l => .lcons (int i) l) (.lnil .int)
def intsV (is : List Int) : Value := .list (is.map .int)

/-! ## Literals, arithmetic, booleans -/

#guard (run (.plus (int 2) (int 3))).is (.int 5)
#guard (run (.minus (int 2) (int 3))).is (.int (-1))
#guard (run (.prim (.builtin .intMin) [] [int 2, int 3])).is (.int 2)
#guard (run (.prim (.builtin .intMax) [] [int 2, int 3])).is (.int 3)
#guard (run (.prim (.builtin .stringLength) [] [.stringLit "abc"])).is (.int 3)
#guard (run (.prim (.builtin .filePathFileName) []
    [.stringLit "/a/b.txt"])).is (.option (some (.string "b.txt")))
#guard (run (.prim (.builtin .filePathFileName) [] [.stringLit "a/.."])).is (.option none)
#guard (run (.prim (.builtin .filePathFileName) [] [.stringLit "a/"])).is (.option none)
#guard (run (.ite (.lt (int 1) (int 2)) (int 10) (int 20))).is (.int 10)
#guard (run (.ite (.le (int 3) (int 2)) (int 10) (int 20))).is (.int 20)
#guard (run (.boolAnd (.boolLit false) (.unreachable .bool "short circuit"))).is (.bool false)
#guard (run (.boolOr (.boolLit true) (.unreachable .bool "short circuit"))).is (.bool true)
#guard (run (.boolNot (.equals (int 1) (int 1)))).is (.bool false)
#guard (run (.plus (.boolLit true) (int 1))).isStuck
#guard (run (.varRef "x")).isStuck
#guard (run (.equals (.lam [] (int 1)) (.lam [] (int 1)))).isStuck

/-! ## Binding and calls -/

#guard (run (.let_ "x" (int 4) (.plus (.varRef "x") (.varRef "x")))).is (.int 8)
#guard (run (.app (.lam [("x", .int), ("y", .int)] (.minus (.varRef "x") (.varRef "y")))
  [int 7, int 2])).is (.int 5)
-- Ill-typed arguments are stuck, as `ArgsHaveType` makes them.
#guard (run (.app (.lam [("x", .int)] (.varRef "x")) [.stringLit "no"])).isStuck
#guard (run (.app (.lam [("x", .int)] (.varRef "x")) [int 1, int 2])).isStuck
-- A closure argument is checked against the parameter's function type.
#guard (run (.app (.lam [("f", .fn [.int] .int)] (.app (.varRef "f") [int 3]))
  [.lam [("n", .int)] (.plus (.varRef "n") (int 1))])).is (.int 4)
#guard (run (.app (.lam [("f", .fn [.int] .int)] (.app (.varRef "f") [int 3]))
  [.lam [("n", .int)] (.boolLit true)])).isStuck

/-! ## Opaque values -/

-- An opaque value is passed through untouched, but cannot be compared, even with itself.
def opaqueEnv : Env := ⟨[("o", .opaque 7)], []⟩

#guard (run (.app (.lam [("x", .opaque)] (.tupleNew [.varRef "x", int 1])) [.varRef "o"])
  opaqueEnv).value? matches some (.tuple [.opaque 7, .int 1])
#guard (run (.app (.lam [("x", .int)] (.varRef "x")) [.varRef "o"]) opaqueEnv).isStuck
#guard (run (.equals (.varRef "o") (.varRef "o")) opaqueEnv).isStuck

/-! ## Options, excepts, tuples -/

#guard (run (.optionMatch (.optionSome (int 3)) (int 0) "x" (.plus (.varRef "x") (int 1)))).is
  (.int 4)
#guard (run (.optionMatch (.optionNone .int) (int 0) "x" (.varRef "x"))).is (.int 0)
#guard (run (.exceptMatch (.exceptError .int (.stringLit "e")) "m" (.prim (.builtin .stringLength) [] [.varRef "m"])
  "x" (.varRef "x"))).is (.int 1)
#guard (run (.exceptMatch (.exceptOk .string (int 9)) "m" (int 0) "x" (.varRef "x"))).is (.int 9)
#guard (run (.tupleGet (.tupleNew [int 1, .stringLit "b"]) 1)).is (.string "b")
#guard (run (.tupleGet (.tupleNew [int 1]) 1)).isStuck

/-! ## Lists -/

#guard (run (.prim (.builtin .listLength) [] [ints [1, 2, 3]])).is (.int 3)
#guard (run (.prim (.builtin .listReverse) [] [ints [1, 2, 3]])).is (intsV [3, 2, 1])
#guard (run (.prim (.builtin .listIndex) [] [ints [1, 2, 3], int 1])).is (.option (some (.int 2)))
#guard (run (.prim (.builtin .listIndex) [] [ints [1, 2, 3], int 5])).is (.option none)

/-! ## Arrays -/

#guard (run (.prim (.builtin .arrayFromList) []
    [ints [1, 2, 3]])).is (.array #[.int 1, .int 2, .int 3])
#guard (run (.prim (.builtin .arrayToList) []
    [.prim (.builtin .arrayFromList) [] [(ints [1, 2, 3])]])).is (intsV [1, 2, 3])
#guard (run (.prim (.builtin .arrayIndex) []
    [.prim (.builtin .arrayFromList) [] [(ints [1, 2, 3])], int 2])).is (.option (some (.int 3)))
#guard (run (.prim (.builtin .arrayIndex) []
    [.prim (.builtin .arrayFromList) [] [(ints [1, 2, 3])], int 3])).is (.option none)
#guard (run (.prim (.builtin .arrayIndex) []
    [.prim (.builtin .arrayFromList) [] [(ints [1, 2, 3])], int (-1)])).is (.option none)
#guard (run (.equals (.prim (.builtin .arrayFromList) []
    [ints [1, 2]]) (.prim (.builtin .arrayFromList) [] [ints [1, 2]]))).is (.bool true)
#guard (run (.equals (.prim (.builtin .arrayFromList) []
    [ints [1, 2]]) (.prim (.builtin .arrayFromList) [] [ints [2]]))).is (.bool false)
#guard (run (.prim (.builtin .arrayToList) [] [ints [1]])).isStuck
#guard (run (.prim (.builtin .arrayFromList) []
    [.prim (.builtin .arrayFromList) [] [(ints [1])]])).isStuck
#guard (run (.listMatch (ints [1, 2]) (int 0) "h" "t" (.prim (.builtin .listLength) []
    [.varRef "t"]))).is (.int 1)
#guard (run (.prim (.builtin .listMap) []
    [ints [1, 2], .lam [("n", .int)] (.plus (.varRef "n") (int 10))])).is
  (intsV [11, 12])
#guard (run (.prim (.builtin .listFilter) []
    [ints [1, 2, 3, 4], .lam [("n", .int)] (.lt (int 2) (.varRef "n"))])).is
  (intsV [3, 4])
#guard (run (.prim (.builtin .listFlatMap) []
    [ints [1, 2], .lam [("n", .int)] (.lcons (.varRef "n") (.lcons (.varRef "n") (.lnil .int)))])).is
  (intsV [1, 1, 2, 2])
#guard (run (.prim (.builtin .listFindIndex) []
    [ints [5, 6, 7], .lam [("n", .int)] (.equals (.varRef "n") (int 6))])).is
  (.option (some (.int 1)))
#guard (run (.prim (.builtin .listFindIndex) []
    [ints [5, 6, 7], .lam [("n", .int)] (.equals (.varRef "n") (int 0))])).is
  (.option none)
-- The search stops at the first match: the stuck call on `"x"` is never made.
#guard (run (.prim (.builtin .listFindIndex) []
    [.lcons (int 6) (.lcons (.stringLit "x") (.lnil .int)),
     .lam [("n", .int)] (.equals (.varRef "n") (int 6))])).is (.option (some (.int 0)))
#guard (run (.prim (.builtin .listSortOn) []
    [ints [3, 1, 2], .lam [("n", .int)] (.minus (int 0) (.varRef "n"))])).is
  (intsV [3, 2, 1])
#guard (run (.prim (.builtin .listSortBy) []
    [ints [3, 1, 2], .lam [("a", .int), ("b", .int)] (.le (.varRef "a") (.varRef "b"))])).is (intsV [1, 2, 3])
-- The comparison is asked about every pair, so one it cannot answer is stuck.
#guard (run (.prim (.builtin .listSortBy) []
    [ints [3, 1, 2],
     .lam [("a", .int), ("b", .int)] (.ite (.equals (.varRef "a") (int 2)) (int 0) (.boolLit true))])).isStuck
-- And a projection whose keys cannot be compared.
#guard (run (.prim (.builtin .listSortOn) []
    [ints [1, 2], .lam [("n", .int)] (.lam [] (.varRef "n"))])).isStuck
-- A fold runs from the left, the accumulator first.
#guard (run (.prim (.builtin .listFoldl) []
    [(ints [1, 2, 3]), (int 0), (.lam [("acc", .int), ("x", .int)]
    (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.plus (.plus
      (.varRef "acc") (.varRef "acc")) (.varRef "acc")) (.varRef "acc")) (.varRef "acc"))
      (.varRef "acc")) (.varRef "acc")) (.varRef "acc")) (.varRef "acc")) (.varRef "acc"))
      (.varRef "x")))])).is (.int 123)
#guard (run (.prim (.builtin .listFoldl) []
    [.lnil .int, .stringLit "init", .lam [("a", .string), ("x", .int)] (.varRef "a")])).is
  (.string "init")
-- A step whose arguments do not fit is stuck.
#guard (run (.prim (.builtin .listFoldl) []
    [ints [1], .stringLit "s", .lam [("a", .int), ("x", .int)] (.varRef "a")])).isStuck

/-! ## Hashmaps, structs, inductives -/

def m12 : Expression :=
  .prim (.builtin .hashmapPut) []
      [.prim (.builtin .hashmapPut) []
          [(.prim (.builtin .hashmapEmpty) [.int, .string] []), (int 1), (.stringLit "a")],
       int 2, .stringLit "b"]

#guard (run (.prim (.builtin .hashmapGet) [] [m12, int 1])).is (.option (some (.string "a")))
#guard (run (.prim (.builtin .hashmapGet) [] [m12, int 3])).is (.option none)
#guard (run (.prim (.builtin .hashmapToList) []
    [.prim (.builtin .hashmapPut) [] [m12, (int 1), (.stringLit "c")]])).is
  (.list [.tuple [.int 1, .string "c"], .tuple [.int 2, .string "b"]])
#guard (run (.prim (.builtin .hashmapToList) []
    [.prim (.builtin .hashmapMap) []
        [m12,
         (.lam [("k", .int), ("v", .string)] (.plus (.varRef "k") (.prim (.builtin .stringLength) []
             [(.varRef "v")])))]])).is
  (.list [.tuple [.int 2, .int 3], .tuple [.int 1, .int 2]])
#guard (run (.structGet (.structUpdate (.structNew "P" [("x", int 1), ("y", int 2)])
  [("x", int 5)]) "x")).is (.int 5)
#guard (run (.structGet (.structNew "P" [("x", int 1)]) "y")).isStuck
#guard (run (.indMatch (.indNew "Shape" "Sq" [int 3])
  [("Pt", [], int 0), ("Sq", ["s"], .plus (.varRef "s") (.varRef "s"))])).is (.int 6)
#guard (run (.indMatch (.indNew "Shape" "Tri" []) [("Pt", [], int 0)])).isStuck

/-! ## Unreachable and fuel -/

#guard (run (.plus (int 1) (.unreachable .int "never"))).unreachableWhy == some "never"
-- The first non-value in evaluation order wins.
#guard (run (.plus (.unreachable .int "first") (.unreachable .int "second"))).unreachableWhy ==
  some "first"
#guard (run (.plus (.boolLit true) (.unreachable .int "second"))).isStuck
#guard (Expression.interp 2 {} ∅ (.plus (int 1) (.plus (int 1) (int 1)))).isOutOfFuel
#guard (Expression.interp 3 {} ∅ (.plus (int 1) (.plus (int 1) (int 1)))).is (.int 3)

/-! ## The model -/

def td : TypeDecls := modelProgram.typeDecls

def str (s : String) : Value := .string s
def strct (name : String) (fvs : List (String × Value)) : Value := .struct name fvs
def emptyThreads : Value :=
  strct "CommentThreads"
    [("commentTreeNodes", .hashmap []), ("serverCommentIds", .hashmap []),
      ("locationRoots", .hashmap [])]
def commentRef (id : String) : Value := strct "CommentRef" [("id", str id)]

def comment (id content : String) : Value :=
  strct "Comment"
    [("ref", commentRef id), ("backendId", .option none),
      ("location", .ind "CommentLocation" "TopLevel" []), ("author", str "me"),
      ("createdTimestamp", .int 1), ("updatedTimestamp", .int 1), ("parent", .option none),
      ("replyToId", .option none), ("content", str content), ("isPublished", .bool false)]

/-- A server that hands out the one id `srv-1`. -/
def createComment : Value :=
  .closure [] [] [("m", .struct "ModifiedFileManager"), ("c", .struct "Comment")]
    (.optionSome (.structNew "ServerId" [("id", .stringLit "srv-1")]))

def getRemoteConversations : Value :=
  .closure [] [] [("m", .struct "ModifiedFileManager")] (.optionNone (.list (.struct "Comment")))

def updateReviewComment : Value :=
  .closure [] [] [("c", .struct "Comment")]
    (.optionSome (.structNew "ServerId" [("id", .stringLit "srv-1")]))

def deleteReviewComment : Value :=
  .closure [] [] [("c", .struct "Comment")] (.stringLit "")

/-- A nullary hook that answers the empty string. -/
def nullaryHook : Value := .closure [] [] [] (.stringLit "")

def manager (comments : List (Value × Value)) (threads : Value) : Value :=
  strct "CommentManager"
    [("comments", .hashmap comments), ("topLevelThreads", threads),
      ("selectedComment", .option none)]

def state (editing : Option Value) : Value :=
  strct "State"
    [("configuration", strct "Configuration"
        [("user", str "me"), ("changesetId", str "cs"), ("repositories", .list []),
          ("author", str "me"), ("changesetUrl", str "url"), ("createdAt", .int 0),
          ("state", strct "ChangesetStatus" [("status", str "open")]),
          ("changesetTitle", str "title"), ("changesetDescription", str "desc"),
          ("reviewStateBackend", .opaque 0),
          ("createReviewCommentFunction", createComment),
          ("getRemoteConversationsFunction", getRemoteConversations),
          ("updateReviewCommentFunction", updateReviewComment),
          ("deleteReviewCommentFunction", deleteReviewComment),
          ("submitReviewFunction", nullaryHook),
          ("approveReviewFunction", nullaryHook),
          ("shutdownHook", nullaryHook)]),
      ("activeReviewedFile", .option none),
      ("commentBeingEdited", .option editing),
      ("commentManager", manager [] emptyThreads),
      ("fileManager", strct "ModifiedFileManager"
        [("state", .hashmap []), ("modifiedFiles", .list [])])]

#guard (state (some (comment "c1" ""))).hasTypeB td (.struct "State")
-- A field of the wrong type is caught.
#guard !(strct "CommentRef" [("id", .int 1)]).hasTypeB td (.struct "CommentRef")

def call (name : String) (args : List Value) : Outcome :=
  modelProgram.interpCall 10000 name args

/-- Read a path of fields out of a value. -/
def fields (v : Value) : List String → Option Value
  | [] => some v
  | f :: fs => v.field? f >>= (fields · fs)

/-- `o` holds a value `Value.beq?` calls equal to `v`. -/
def isSome (o : Option Value) (v : Value) : Bool :=
  match o with
  | some w => Value.beq? w v == some true
  | none => false

def okState : Outcome → Option Value
  | .value (.except (.ok s)) => some s
  | _ => none

def okComment : Outcome → Option Value
  | .value (.except (.ok (.tuple [_, c]))) => some c
  | _ => none

#guard isSome ((okState (call "cancelCommentCreation" [state (some (comment "c1" "draft"))])).bind
  (fields · ["commentBeingEdited"])) (.option none)
#guard (call "cancelCommentCreation" [.int 1]).isStuck
#guard (call "noSuchFunction" []).isStuck

def completed : Outcome :=
  call "completeCommentWithContent" [state (some (comment "c1" "")), str "hello"]

#guard isSome ((okComment completed).bind (fields · ["backendId"]))
  (.option (some (strct "ServerId" [("id", str "srv-1")])))
#guard isSome ((okComment completed).bind (fields · ["content"])) (str "hello")
#guard (call "completeCommentWithContent" [state none, str "hello"]).is
  (.except (.error (str "No active comment")))
#guard (call "completeCommentWithContent" [state (some (comment "c1" "")), str ""]).is
  (.except (.error (str "Comments cannot be empty")))

/-- The thread table and comment manager of the state `completed` produced. -/
def completedManager : Option Value :=
  match completed with
  | .value (.except (.ok (.tuple [s, _]))) => fields s ["commentManager"]
  | _ => none

-- `asAlist` sorts with both `sortOn` and `sortBy`; one top-level thread holding `c1`.
def asAlistOfCompleted : Outcome :=
  match completedManager, completedManager.bind (fields · ["topLevelThreads"]) with
  | some m, some threads => call "CommentThreads.asAlist" [threads, m]
  | _, _ => .stuck

#guard asAlistOfCompleted.is
  (.list [.tuple [.ind "ThreadLocation" "TopLevel" [],
    .list [strct "CommentThread" [("value", commentRef "c1"), ("children", .list [])]]]])

-- A root the comment manager does not hold reaches an `unreachable`.
#guard (call "CommentThreads.asAlist"
    [strct "CommentThreads"
      [("commentTreeNodes", .hashmap []), ("serverCommentIds", .hashmap []),
        ("locationRoots", .hashmap [(.ind "ThreadLocation" "TopLevel" [], .list [commentRef "x"])])],
     manager [] emptyThreads]).unreachableWhy ==
  some "Comment references must be in the CommentManager"

end Interp.Tests
