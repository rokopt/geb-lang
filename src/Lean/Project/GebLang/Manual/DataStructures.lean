/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import GebLang.Constructive.DataStructures.SlicePolyFunc.Container

/-!
# Data structures

Geb's data structures are founded on initial algebras of slice
polynomial functors between slices of {lean}`Type` over finite types, with
finite shape-types and direction-types (see the definitions below), in two
categorically-equivalent formulations; the algebras' carriers (object components)
are {name}`GebLang.DataStructures.SlicePolyFunc.HomSPF.Fix` and
{name}`GebLang.DataStructures.SlicePolyFunc.FamSPF.Fix`, their actions (morphism
components) are {name}`GebLang.DataStructures.SlicePolyFunc.HomSPF.Fix.in` and
{name}`GebLang.DataStructures.SlicePolyFunc.FamSPF.Fix.in`, the actions'
inverses are {name}`GebLang.DataStructures.SlicePolyFunc.HomSPF.Fix.out` and
{name}`GebLang.DataStructures.SlicePolyFunc.FamSPF.Fix.out`, and
the carrier-morphism components of the catamorphisms are
{name}`GebLang.DataStructures.SlicePolyFunc.HomSPF.Fix.cata` and
{name}`GebLang.DataStructures.SlicePolyFunc.FamSPF.Fix.cata`.
The functors themselves are
{name}`GebLang.DataStructures.SlicePolyFunc.HomSPF.pf` and
{name}`GebLang.DataStructures.SlicePolyFunc.FamSPF.pf`; see
{module -checked}`GebLang.Manual.PolynomialFunctors` for details
on how those functors are constructed.

## Slice-polynomial-functor and container concepts and names

We use the following names for slice-polynomial-functor concepts:

: *container*

  Either of two ways of specifying a slice polynomial functor (each form
  together with its natural transformations constitutes a full subcategory
  of the category of functors between slices of {lean}`Type`, and those
  subcategories are equivalent):

    - a diagram (in the usual category theory sense) in {lean}`Type` with
      four objects (types) {lit}`W` (the domain), {lit}`X`, {lit}`Y`, {lit}`Z`
      (the codomain) and three morphisms (functions) {lit}`f`, {lit}`g`,
      {lit}`h` as follows:

        {lit}`W ← f ─ X ─ g → Y ─ h → Z`

      ({name}`GebLang.DataStructures.SlicePolyFunc.HomSPF.Cont`)
    - the pair of a codomain-dependent type and a type family indexed by it and
      the domain type
      ({name}`GebLang.DataStructures.SlicePolyFunc.FamSPF.Cont`)

  In Geb's containers, in either formulation, all the types are finite,
  so we call the containers themselves finite.

: *shape-type*

  Or "*shapes*"; {lit}`Y` in the diagram formulation of a container as notated
  above (fibered over the codomain {lit}`Z` by {lit}`h`), or the
  codomain-dependent index-type in the type-family formulation

: *shape*

  A (generalized, but often global) element of the shape-type

: *direction-type*

  Or "*directions*"; {lit}`X` in the diagram formulation of a container as
  notated above (fibered over the domain {lit}`W` by {lit}`f` and the shape-type
  {lit}`Y` by {lit}`g`), or the type family in the type-family formulation

: *direction*

  A (generalized, but often global) element of the direction-type

: *(assignment) morphism*

  A morphism (in the domain slice category) from a direction-type at a given
  shape to the argument type of the functor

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

## Previous

{module -checked}`GebLang.Manual.PolynomialFunctors`

## Next

{module -checked}`GebLang.Manual.Index`
-/
