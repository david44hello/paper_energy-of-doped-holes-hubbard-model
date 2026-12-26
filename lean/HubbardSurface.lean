-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Model
public import HubbardSurface.Defs
public import HubbardSurface.Witness
public import HubbardSurface.Sec1Constants
public import HubbardSurface.Sec1Joint
public import HubbardSurface.Utility
public import HubbardSurface.Sec2Surface
public import HubbardSurface.Sec6Upper
public import HubbardSurface.CellMeas
public import HubbardSurface.Sec3Few
public import HubbardSurface.Sec4Boxes
public import HubbardSurface.Sec5Localize
public import HubbardSurface.Sec5Main
public import HubbardSurface.Sec7Palm
public import HubbardSurface.Sec7Caratheodory
public import HubbardSurface.Sec7Lem71Base
public import HubbardSurface.Sec7Lem71
public import HubbardSurface.Sec7TypicalBase
public import HubbardSurface.Sec7TypicalWin
public import HubbardSurface.Sec7WindowComparison
public import HubbardSurface.Sec7WindowPalm
public import HubbardSurface.Sec7GridLimit
public import HubbardSurface.Sec7TorusGrid
public import HubbardSurface.Sec7SiteToHole
public import HubbardSurface.Sec7GoodWindows
public import HubbardSurface.Sec7Ensemble
public import HubbardSurface.Sec7Volume
public import HubbardSurface.Sec7Selection
public import HubbardSurface.Sec7Plateau
public import HubbardSurface.Sec7LocalRows
public import HubbardSurface.Sec7Turning
public import HubbardSurface.Sec7VolumeConclusion
public import HubbardSurface.Sec7Flip
public import HubbardSurface.Sec7SpinCells
public import HubbardSurface.Sec7SpinTransfer
public import HubbardSurface.Sec7Alignment
public import HubbardSurface.Sec7SpinAverage
public import HubbardSurface.Sec7SpinLimit
public import HubbardSurface.Sec7Typical
public import HubbardSurface.Sec7Assembly

/-!
# HubbardSurface

Root module for the Lean 4 formalization of *Strong Repulsion Gives the Holes in the
Hubbard Model the Energy of a Liquid Drop at Every Light Doping* by Dave Goel.
- Theorem 1.1 (volume and surface bounds for `X_h` and `Y_h`)
- Corollary 1.2 (every low doping at fixed repulsion)
- Corollary 1.3 (fixed number of holes)
- Corollary 1.4 (clusters in `H_{tJ}` ground states, parts (a) and (b))
- Theorem 1.5 (the neighborhood of a typical hole in `H_{tJ}`, parts (i) and (ii))
- Corollary 1.6 (the jump of the chemical potential at half filling)
- Supporting results: Lemma 2.1, Proposition 2.2, Theorem 2.3, Proposition 3.1, Lemma 4.1,
  Proposition 4.2, a form of Proposition 5.1, Lemma 6.1, a form of Lemma 7.1, Proposition 7.2, and the
  Shirai–Takahashi reduced Palm determinantal point process theorem.
-/
