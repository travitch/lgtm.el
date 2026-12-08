import LgtmDeepLean.Model.Program
import LgtmDeepLean.Extract
import LgtmDeepLean.Extract.ModelGuarantees

/-! `lake exe extract [--unreachable-as-error] [OUT]`: write the extracted model to `OUT`
(default `lgtm-core-lean.el`). -/

def usage : String := "usage: lake exe extract [--unreachable-as-error] [OUT]"

/-- Where the prelude's source lives, relative to the package root. -/
def preludeSource : System.FilePath := "LgtmDeepLean" / "Extract" / "prelude.el"

def main (args : List String) : IO UInt32 := do
  let (flags, rest) := args.partition (·.startsWith "--")
  if flags.any (· != "--unreachable-as-error") || rest.length > 1 then
    IO.eprintln usage
    return 2
  -- Lake does not track `include_str`, so an edited prelude may not have been rebuilt in.
  if ← preludeSource.pathExists then
    if (← IO.FS.readFile preludeSource) != Extract.prelude then
      IO.eprintln s!"the embedded prelude is older than {preludeSource}; remove \
        .lake/build/lib/lean/LgtmDeepLean/Extract/Program.trace and rebuild"
      return 1
  let opts : Extract.ExtractOptions := { unreachableAsError := flags.contains "--unreachable-as-error" }
  let out := rest.headD Extract.fileName
  try
    Extract.writeExtraction opts modelGuarantees modelProgram out
    return 0
  catch e =>
    IO.eprintln e
    return 1
