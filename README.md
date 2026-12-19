# Fourier series: a Verso Blueprint

A [Verso Blueprint](https://github.com/leanprover/verso-blueprint) about
Fourier series, with two goals. The rendered site is at
<https://ejgallego.github.io/verso-fourier/>.

- **Fourier's solution of the heat equation** (`thm:fourier-heat`): for any
  initial temperature in L²(0, π), the series
  u(x, t) = Σ bₖ e^(−k²t) sin kx solves the heat equation on a rod whose ends
  are held at 0, and tends to the initial temperature in L² as t → 0⁺.
- **The Gibbs phenomenon** (`thm:gibbs`): the partial sums of the square wave
  overshoot their jump, and as they keep more terms the overshoot tends to
  (2/π)·Si(π) − 1 ≈ 0.179, about 8.95% of the jump, instead of vanishing.

The foundations (Fourier coefficients, orthonormality, L² convergence,
Parseval's identity) are already in Mathlib, and the Mathlib chapter links to
them. The steps between them and the goals are written in prose, and every one
has a Lean statement in `formal/`. The first are proved: Parseval's identity for
sine series, the coefficients of the square wave, and 1 + 1/9 + 1/25 + ⋯ = π²/8
(`cor:odd-basel`). Both goals are proved from their lemmas, as are the boundary
conditions and the cooling rod; the analytic lemmas are open (`sorry`).
The page also runs Lean in the reader's browser: partial sums of the square wave
on a canvas and the heat equation as a 3D surface, through
[verso-run](https://github.com/ejgallego/verso-run).

The blueprint also shows the Verso tooling at work:

- **Formal layer.** `formal/` is an ordinary Mathlib library. Its declarations
  carry `@[blueprint "label"]` attributes that attach them to the nodes of the
  chapters, and `autoDeps` infers the graph edges between them from the proofs.
- **Several realizations per node.** The square wave and its partial sums also
  have `Float` Lean code, close to the code that runs in the browser, and the
  partial sum has a Rust version.
- **Sources and citations.** Nodes taken from Fourier's book or from the papers
  on the Gibbs phenomenon carry source chips; the papers are in a bibliography.

## Chapters

| File | Chapter | State |
|---|---|---|
| `computed/FourierComputed.lean` | Fourier series, computed | first look at both goals: runnable plots |
| `blueprint/VersoFourier/MathlibFourier.lean` | Fourier analysis in Mathlib | complete: every node is a Mathlib declaration |
| `blueprint/VersoFourier/SineSeries.lean` | Sine series | sine coefficients and Parseval formalized; the L² expansion stated |
| `blueprint/VersoFourier/SquareWave.lean` | The square wave | formalized through π²/8; `Float` Lean and Rust realizations; pointwise convergence kept as low-priority background |
| `blueprint/VersoFourier/Heat.lean` | Goal: the heat equation | every node stated in Lean; the goal, the PDE and boundary step, and the cooling rod proved from the open analytic lemmas; Fourier's ring as a variant |
| `blueprint/VersoFourier/Gibbs.lean` | Goal: the Gibbs phenomenon | every node stated in Lean; the goal proved from the open peak lemmas; the bound on Si(π) |
| `blueprint/VersoFourier/Sources.lean` | Sources | source documents and bibliography |
| `blueprint/VersoFourier.lean` | top-level file | goals, how the blueprint is built, progress summary, dependency graph |

| File | Formal layer |
|---|---|
| `formal/FourierFormal/SineSeries.lean` | sine coefficients, the odd extension, Parseval's identity for sine series |
| `formal/FourierFormal/SquareWave.lean` | the square wave, its coefficients, those of the constant function, π²/8, the partial sums |
| `formal/FourierFormal/Heat.lean` | the heat problem and heat series, the steps of Fourier's theorem, the cooling rod, the ring |
| `formal/FourierFormal/Gibbs.lean` | the sine integral, the peak lemmas, the bound on Si(π), the Gibbs phenomenon |

`VersoFourierMain.lean` renders the site; `resources/FourierResources.lean`
embeds the browser runtime for the runnable chapter.

## Build

Install [elan](https://github.com/leanprover/elan), then:

```sh
lake exe cache get        # Mathlib's prebuilt files
lake build
lake exe vbp build
python3 -m http.server 8000 --bind 127.0.0.1 --directory _out/site/html-multi
```

`scripts/ci-pages.sh` runs the same steps and checks the output; the
`Blueprint Pages` workflow runs it on every push and pull request, and deploys
the site from `main`.

## Versions

Lean v4.37.0-rc2, VersoBlueprint `6586cbbf` (`v4.37.0`), verso-run `f9951cdf`,
Mathlib `0c200c9b` (`v4.37.0-rc2`). `subverso` is pinned explicitly to the
revision VersoBlueprint was validated with.

## Origin

This blueprint grew out of the live demo at the Lean FRO all-hands on
2026-12-14, where its nodes were revealed step by step in VS Code. That demo
needs the Blueprint infoview panel, which is not yet in a VersoBlueprint
release, so it is not part of this repository yet.
