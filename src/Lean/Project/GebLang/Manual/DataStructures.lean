/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import GebLang.Constructive.DataStructures.SlicePolyFunc.Container

/-!
# Data structures
-/

namespace GebLang.Manual.DataStructures

/-!
Geb's data structures are founded on initial algebras of finitary slice
polynomial functors, in two equivalent formulations:
{name}`GebLang.DataStructures.SlicePolyFunc.HomSPF.Fix` and
{name}`GebLang.DataStructures.SlicePolyFunc.FamSPF.Fix`.

## Naming conventions

We use the following names for slice-polynomial-functor concepts:

: *container*

  Either of the two equivalent ways of specifying a slice polynomial functor:

    - a diagram (in the usual category theory sense) with a type
      corresponding to the total space of the type family in the type-family
      formulation, a type corresponding to the index-type in the type-family
      formulation, and morphisms from total space to domain, total space
      to index-type, and index-type to codomain
      ({name}`GebLang.DataStructures.SlicePolyFunc.HomSPF.Cont`)
    - the pair of a codomain-dependent type and a type family indexed by it and
      the domain type
      ({name}`GebLang.DataStructures.SlicePolyFunc.FamSPF.Cont`)

: *shape-type*

  Or "*shapes*"; the codomain-dependent index-type of a container

: *shape*

  A (generalized, but often global) element of the shape-type

: *direction-type*

  Or "*directions*"; the type family of a container

: *direction*

  A (generalized, but often global) element of the direction-type

: *(assignment) morphism*

  An arrow from a direction-type at a given shape to the argument type of the functor

: *element (of the polynomial functor)*

  A choice of shape and assignment morphism together; this corresponds to an
  object of category theory's "category of elements"

: *element (at a direction)*

  The evaluation of an assignment morphism at a particular direction (i.e. the
  assignment of one particular direction at a given shape to an element of the
  argument type); this corresponds to category theory's "generalized element" of
  the argument type, which we can obtain by composing the assignment morphism
  after a direction

In particular we avoid "position" because the Topos Institute
polynomial-functor community tends to use it to refer to what we call "shape",
whereas the container community tends to use it to refer to what we call
"direction" (as noted in [Niu and Spivak's book][niu2023polynomial]). Thus we
use the container community's "shape" and the Topos Institute's "direction".

[niu2023polynomial]: https://arxiv.org/abs/2312.00990

## Implementation

See {module}`GebLang.Constructive.DataStructures.SlicePolyFunc.Container`.
-/

end GebLang.Manual.DataStructures
