/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import GebLang.Constructive.DataStructures.SlicePolyFunc.Functors

/-!
# Polynomial-functor components

Base change, dependent-sum, and dependent-product functors across indexed
type families in {lean}`Type*` (which form categories equivalent to slice
categories), in two formulations: induced by diagrams, and induced by
dependent type families.

For the diagram formulation, see, for example,
[nlab's polynomial-functor page][ncatlabPolynomialFunctor].
For the type-family formulation, see, for example,
[nlab's parametric right adjoint page][ncatlabParametricRight],
treating type families as presheaves over discrete categories.

[ncatlabPolynomialFunctor]: https://ncatlab.org/nlab/show/polynomial+functor
[ncatlabParametricRight]: https://ncatlab.org/nlab/show/parametric+right+adjoint

## Implementation

{module}`GebLang.Constructive.DataStructures.SlicePolyFunc.Functors`
defines the following functors in each of the formulations (diagram
and type-family):

- Base change:

  - Diagram: {name}`GebLang.DataStructures.SlicePolyFunc.HomAdj.bc`
  - Type-family: {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.bc`

- Dependent sum (left adjoint of base change):

  - Diagram: {name}`GebLang.DataStructures.SlicePolyFunc.HomAdj.ds`
  - Type-family: {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.ds`

- Dependent product (right adjoint of base change):

  - Diagram: {name}`GebLang.DataStructures.SlicePolyFunc.HomAdj.dp`
  - Type-family: {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.dp`

- Dependent product after base change (right-adjoint component of polynomial functor):

  - Diagram: {name}`GebLang.DataStructures.SlicePolyFunc.HomAdj.ra`
  - Type-family:

    - {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.dpCompBC`

        A form using explicit composition, which uses
        {name}`GebLang.Category.FamSl.elSwap` to connect the codomain
        of the base change to the domain of the dependent product.

    - {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.ra`

        A form defined directly, shown to be naturally isomorphic to
        {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.dpCompBC` by
        {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.raIsoDPCompBC`.

- Dependent sum after dependent product after base change (polynomial functor):

  - Diagram: {name}`GebLang.DataStructures.SlicePolyFunc.HomAdj.pf`
  - Type-family: {name}`GebLang.DataStructures.SlicePolyFunc.FamAdj.pf`

## Previous

{module -checked}`GebLang.Manual.Fintype`

## Next

{module -checked}`GebLang.Manual.DataStructures`
-/
