import VersoManual
import VersoBlueprint
import VersoFourier.SquareWave
import VersoFourier.MathlibFourier
import VersoFourier.Heat
import VersoFourier.Gibbs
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
  wave overshoot its jump by about $`8.95\%`, however many terms they keep.

The foundations, Fourier coefficients, orthonormality, $`L^2` convergence and
Parseval's identity, are already in Mathlib, and the Mathlib chapter links to them.
The steps between them and the goals are written in prose and are open to be
formalized. The square-wave chapter shows small realizations in Lean and Rust, and
the last chapter computes partial sums and the heat equation in the browser.

{include 0 VersoFourier.SquareWave}

{include 0 VersoFourier.MathlibFourier}

{include 0 VersoFourier.Heat}

{include 0 VersoFourier.Gibbs}

{include 0 FourierComputed}

# Progress and dependency graph

{blueprint_summary}

{blueprint_graph}
