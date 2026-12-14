import VersoManual
import VersoBlueprint.PreviewManifest
import VersoFourier
import FourierResources
import VersoLeanRun.Publish

open Verso Doc
open Verso.Genre Manual

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData (%doc VersoFourier) args
    (extensionImpls := by exact extension_impls%)
    (extraSteps := [fun p => VersoLeanRun.publish fourierResources #[] p.mode p.config.toConfig p.state p.text])
