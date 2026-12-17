import VersoManual
import VersoBlueprint
import VersoFourier.Bibliography

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Sources" =>
%%%
tag := "sources"
%%%

Nodes taken from a historical text carry a source chip naming the passage. Three
texts are recorded as source documents:

- Fourier's _Théorie analytique de la chaleur_ (1822): Articles 177, 220 and 222 for
  the square wave and sine coefficients, and Article 240 for the heat equation. The
  article numbers are those of the original; the page numbers are those of
  Freeman's English translation, _The Analytical Theory of Heat_ (1878).
- Gibbs's second letter to _Nature_ (1899), for the statement of the Gibbs
  phenomenon.
- Wilbraham's paper of 1848, which already computed the overshoot.

:::source_document "fourier-1822"
%%%
title := "Fourier, Théorie analytique de la chaleur (1822), trans. Freeman (1878)"
kind := .text
%%%
:::

:::source_document "gibbs-1899"
%%%
title := "Gibbs, Fourier's series, Nature 59 (1899)"
kind := .text
%%%
:::

:::source_document "wilbraham-1848"
%%%
title := "Wilbraham, On a certain periodic function (1848)"
kind := .text
%%%
:::

The Gibbs phenomenon was found by {Informal.citet wilbraham1848}[] half a century before
{Informal.citet gibbs1899}[] described the overshoot, correcting {Informal.citet gibbs1898}[]; {Informal.citet hewitt1979}[]
tell the story. Pointwise convergence at points of continuity, for functions like
the square wave, is due to {Informal.citet dirichlet1829}[].

{blueprint_bibliography}
