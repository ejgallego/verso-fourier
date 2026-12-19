import VersoManual
import VersoBlueprint
import VersoFourier.MathlibFourier
import VersoFourier.SineSeries
import VersoFourier.SquareWave
import VersoFourier.Heat
import VersoFourier.Gibbs
import VersoFourier.Sources
import FourierComputed

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Fourier series: a blueprint" =>

This blueprint has two goals:

- *Fourier's solution of the heat equation* ({bpref "thm:fourier-heat"}[]): for any
  initial temperature in $`L^2(0, \pi)`, the sine series with decaying coefficients
  solves the heat equation on a rod whose ends are held at $`0`.
- *The Gibbs phenomenon* ({bpref "thm:gibbs"}[]): the partial sums of the square
  wave overshoot their jump, and as they keep more terms the overshoot tends to about
  $`8.95\%` of the jump instead of vanishing.

The first chapter is a look at both goals before any proof: it runs Lean code in
your browser to plot partial sums of the square wave and a cooling rod.
The foundations, Fourier coefficients, orthonormality, $`L^2` convergence and
Parseval's identity, are already in Mathlib, and the Mathlib chapter links to them.
The sine-series chapter turns them into the sine expansions both goals use, and the
square-wave chapter applies them to the running example. The steps from Mathlib to
$`1 + \frac{1}{9} + \frac{1}{25} + \cdots = \frac{\pi^2}{8}`
({bpref "cor:odd-basel"}[]), at the end of the square-wave chapter, are formalized.
Beyond that point every node has a Lean statement, and both goals are proved from
their lemmas; the analytic lemmas themselves are open, and the graph shows which.

{include 0 FourierComputed}

{include 0 VersoFourier.MathlibFourier}

{include 0 VersoFourier.SineSeries}

{include 0 VersoFourier.SquareWave}

{include 0 VersoFourier.Heat}

{include 0 VersoFourier.Gibbs}

{include 0 VersoFourier.Sources}

# How this blueprint is built

This blueprint is a Verso document, and each of its parts uses a different piece of
the Verso tooling:

- *Prose and nodes.* The chapters are Verso Manual documents. Definitions, lemmas and
  theorems are Blueprint nodes, whose `{uses}` references build the dependency
  graph at the end.
- *A formal layer.* The `FourierFormal` library proves results over the reals with
  Mathlib. Its declarations carry `@[blueprint "label"]` attributes, which attach them
  to the nodes of the chapters, and `autoDeps` infers the graph edges between them
  from the proofs.
- *Several realizations per node.* The square wave and its partial sums are also
  realized in `Float` Lean code and in Rust, next to the formal definitions.
- *Mathlib links.* The Mathlib chapter points its nodes at existing declarations,
  which the site renders with their signatures and documentation.
- *Code that runs in the reader's browser.* With `verso-run`, the computed chapter
  runs Lean code in the reader's browser to plot partial sums and the cooling rod.
- *Sources.* Nodes taken from Fourier's book or from the papers on the Gibbs
  phenomenon carry source chips, and the citations are collected in the
  bibliography.

# Progress and dependency graph

{blueprint_summary}

{blueprint_graph}
