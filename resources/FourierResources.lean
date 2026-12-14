module
public import Vir.Resources.Assets

/-- Everything the published site needs to run the computed chapter's examples. -/
public def fourierResources : Vir.Resources.ResourceSet :=
  include_vir_assets (modules := #[FourierComputed])
