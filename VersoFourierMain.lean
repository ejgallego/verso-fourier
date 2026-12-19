import VersoManual
import VersoBlueprint.PreviewManifest
import VersoFourier
import FourierResources
import VersoLeanRun.Publish

open Verso Doc
open Verso.Genre Manual

-- Blueprint dependency inference runs while `main` elaborates, over every formal
-- declaration; the default heartbeat budget no longer covers the whole project.
set_option maxHeartbeats 800000 in
def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData (%doc VersoFourier) args
    (extensionImpls := by exact extension_impls%)
    (extraSteps := [fun p => VersoLeanRun.publish fourierResources #[] p.mode p.config.toConfig p.state p.text])
