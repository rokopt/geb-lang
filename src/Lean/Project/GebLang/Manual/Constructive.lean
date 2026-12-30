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
# Constructive library analogues

We use a number of concepts for which {lit}`mathlib` has implementations that
depend unnecessarily on {name}`Classical.choice`.  In each such case, we define
a constructive analogue and exhibit whatever correspondence exists between that
constructive version and the choice-dependent one (in a given case, that might
be definitional equality, categorical isomorphism, or categorical equivalence,
for example).

## Implementations

: *{lit}`Cat`*

  * Composition of functors:

    * Constructive: {name}`GebLang.Category.ConstructiveFunctor.comp`
    * Correspondence: {name}`GebLang.Category.FunctorCompIso.comp_eq_functorComp`

  * {lit}`Cat` with constructive functor composition as morphism composition

    * Constructive: {name}`GebLang.Category.ConstructiveCat.category`
    * Correspondence: {name}`GebLang.Category.CatIso.category_eq_catCategory`

: *Functor categories*

  * Constructive: {name}`GebLang.Category.ConstructiveFunctorCat.category`
  * Correspondence: {name}`GebLang.Category.FunctorCatIso.category_eq_functorCategory`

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

{module -checked}`GebLang.Manual.TypeFam`
-/
