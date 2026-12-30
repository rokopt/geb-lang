/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import GebLang.Constructive.Category.TypeFam
import GebLang.Constructive.DataStructures.SlicePolyFunc.Functors

/-!
# Type families

{module}`GebLang.Constructive.Category.TypeFam` provides some utilities
relating to type families in {lean}`Type*` indexed by individual types:

- It shows that the families indexed by a given type form the objects of a category
  ({name}`GebLang.Category.FamSl.instCat`) which is a specialization of mathlib's
  {name}`CategoryTheory.pi` ({name}`GebLang.Category.FamSl.piIso`).

  For a particular index type {lit}`X`, the category of {lit}`X`-indexed types
  may be viewed as the category of presheaves over {lit}`X` viewed as a discrete
  category. As such it is also equivalent to the slice category of {lean}`Type*`
  over {lit}`X`.

- It defines some operations on the category of elements of a type family
  (viewed as a presheaf over a discrete category), such as an order-swapping
  isomorphism, {name}`GebLang.Category.FamSl.elSwapIso`, between categories
  of families indexed by nested dependent-sum types, which can be used in
  building slice polynomial functors (see
  {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.raIsoDPCompBC`).

## Previous

{module -checked}`GebLang.Manual.Constructive`

## Next

{module -checked}`GebLang.Manual.Fintype`
-/
