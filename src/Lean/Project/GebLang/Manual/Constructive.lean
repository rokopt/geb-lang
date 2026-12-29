/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import GebLang.Classical.Category.Adjunction
import GebLang.Classical.Category.Cat
import GebLang.Classical.Category.Functor
import GebLang.Classical.Category.Grothendieck
import GebLang.Constructive.Category.Adjunction
import GebLang.Constructive.Category.Cat
import GebLang.Constructive.Category.Functor
import GebLang.Constructive.Category.Grothendieck

/-!
# Constructive analogues

Here we catalogue the concepts which exist within Lean libraries (principally
{lit}`mathlib`) but whose implementations there depend unnecessarily on
{name}`Classical.choice`, and for which we define constructive (i.e.
non-choice-dependent) analogues. In each case we exhibit whatever correspondence
between our constructive and the library's choice-dependent version that we can.

## Implementations

: *{lit}`Cat`*

  * Constructive: {name}`GebLang.Category.ConstructiveCat.category`
  * Correspondence: {name}`GebLang.Category.ConstructiveCat.category_eq_catCategory`

: *Functor categories*

  * Constructive: {name}`GebLang.Category.ConstructiveFunctorCat.category`
  * Correspondence: {name}`GebLang.Category.ConstructiveFunctorCat.category_eq_functorCategory`

: *Adjunctions*

  * Constructive: {name}`GebLang.Category.ConstructiveAdjunction`
  * Correspondence: {name}`GebLang.Category.AdjunctionIso.iso`

: *Grothendieck constructions*

  * Constructive:

    * {name}`GebLang.Category.ConstructiveGrothendieck.Obj`
    * {name}`GebLang.Category.ConstructiveGrothendieck.Hom`

  * Correspondence:

    * {name}`GebLang.Category.GrothendieckIso.objIso`
    * {name}`GebLang.Category.GrothendieckIso.homIsoConstructiveObj`
    * {name}`GebLang.Category.GrothendieckIso.homIsoClassicalObj`

## Previous

{module -checked}`GebLang.Manual.TitlePage`

## Next

{module -checked}`GebLang.Manual.DataStructures`
-/
