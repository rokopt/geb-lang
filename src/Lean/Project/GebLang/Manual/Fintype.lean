/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import GebLang.Constructive.Category.Fintype

/-!
# Finite types

Utilities related to {name}`FintypeCat.Skeleton`.

## Implementation

{module}`GebLang.Constructive.Category.Fintype` defines:

- The inclusion of {name}`FintypeCat.Skeleton` into {lean}`Type`:
  {name}`GebLang.Category.SkelType.incl`

- A {name}`CategoryTheory.LargeCategory` instance for {lean}`Type`
  sliced over a {name}`Fin` type: {name}`GebLang.Category.SkelType.instSlObjCat`

## Previous

{module -checked}`GebLang.Manual.TypeFam`

## Next

{module -checked}`GebLang.Manual.PolynomialFunctors`
-/
