/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Fintype
public import GebLang.Constructive.DataStructures.SlicePolyFunc.Functors

import Batteries.Linter.Basic

/-!
# Finitary slice polynomial functors

Structures ("containers") representing a finitary sub-category of slice
polynomial functors.

The fixpoints of the induced functors are the only recursive types in
Geb, and they wrap their recursive ({kw}`inductive`) implementations
in private definitions so that other modules can interact with them -- and
therefore with induction itself -- only through their universal properties.
-/

namespace GebLang.DataStructures.SlicePolyFunc

/-!
## Naming conventions

We use the following names for slice-polynomial-functor concepts:

: *container*

  Either of the two equivalent ways of specifying a slice polynomial functor:

    - the pair of a codomain-dependent type and a type family indexed by it and
      the domain type
      ({name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`FamSPF.Cont`)
    - a diagram (in the usual category theory sense) with a type
      corresponding to the total space of the type family in the type-family
      formulation, a type corresponding to the index-type in the type-family
      formulation, and morphisms from total space to domain, total space
      to index-type, and index-type to codomain
      ({name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`HomSPF.Cont`)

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
-/

/-!
## Finitary slice polynomial functors as containers (diagram formulation)
-/

namespace HomSPF

open GebLang.Category (SkelType.Obj SkelType.SlObj SkelType.map FamSl.Hom FamSl.comp)
open scoped CategoryTheory
open FintypeCat (Skeleton)

/--
Container for a polynomial functor internal to {name}`FintypeCat.Skeleton`,
in the diagram formulation with two objects ({name}`HomSPF.Cont.dir` and {name}`HomSPF.Cont.shape`)
between the domain ({name}`W`) and codomain ({name}`Z`), and morphisms from directions to domain,
directions to shapes, and shapes to codomain.
-/
public structure Cont (W Z : Skeleton) : Type 0 where
  /-- Number of directions. -/
  dir : Skeleton
  /-- Number of shapes. -/
  shape : Skeleton
  /-- Base change: map directions to domain. -/
  bc : dir ⟶ W
  /-- Dependent product: map directions to shapes. -/
  dp : dir ⟶ shape
  /-- Dependent sum: map shapes to codomain. -/
  ds : shape ⟶ Z

/--
The induced polynomial functor across slices of {lean}`Type 0` over
{name}`Fin` types.
-/
@[expose]
public def pf {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W ⥤ SkelType.SlObj Z :=
  HomAdj.pf (SkelType.map C.bc) (SkelType.map C.dp) (SkelType.map C.ds)

/--
The object-map component of the induced polynomial functor across
slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def Obj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  (pf C).obj

/-- Explicit form of {name}`HomSPF.Obj`, for documentation and rewriting. -/
@[expose]
public def ObjExplicit {W Z : Skeleton} (C : Cont W Z) (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Type 0 :=
  Σ s : { s' : SkelType.Obj C.shape // SkelType.map C.ds s' = z },
    (d : SkelType.Obj C.dir) → SkelType.map C.dp d = s → A (SkelType.map C.bc d)

/-- Proof that the "explicit form" {name}`HomSPF.ObjExplicit` does equal {name}`HomSPF.Obj`. -/
public theorem obj_eq_objExplicit {W Z : Skeleton} (C : Cont W Z)
    (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Obj C A z = ObjExplicit C A z :=
  HomAdj.pf_obj_eq_pfExplicit (SkelType.map C.bc) (SkelType.map C.dp) (SkelType.map C.ds) A z

/-- Curried form of {name}`HomSPF.Obj`. -/
@[expose]
public def ObjCurried {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  HomAdj.PFCurried (SkelType.map C.bc) (SkelType.map C.dp) (SkelType.map C.ds)

/--
The morphism-map component of the induced polynomial functor across
slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def map {W Z : Skeleton} (C : Cont W Z)
    {A B : SkelType.SlObj W} : FamSl.Hom A B → FamSl.Hom (Obj C A) (Obj C B) :=
  (pf C).map

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We make it private
and use it in a private {kw}`def` below, and use that in turn to hide that
{name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`HomSPF.Fix`
uses this type, which is exported because all {kw}`inductive`s are.
-/
private inductive FixPriv (W : Skeleton) (C : Cont W W) : SkelType.SlObj W where
  /-- Provides every constructor (differentiated via shape) of {name}`HomSPF.FixPriv`. -/
  | mk (w : SkelType.Obj W)
    (s : SkelType.Obj C.shape)
    (s_prop : SkelType.map C.ds s = w)
    (m :
      (d : SkelType.Obj C.dir) → SkelType.map C.dp d = s →
      FixPriv W C (SkelType.map C.bc d)) :
    FixPriv W C w

/--
The private version of the morphism component of the initial algebra of the functor
induced by a {name}`HomSPF.Cont`.
-/
private def FixPriv.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (FixPriv W C)) (FixPriv W C) :=
  fun w pfel ↦ FixPriv.mk w pfel.1.val pfel.1.property pfel.2

/--
The inverse of the private version of the morphism component of the initial algebra of
the functor induced by a {name}`HomSPF.Cont`.
-/
private def FixPriv.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (FixPriv W C) (Obj C (FixPriv W C)) :=
  fun w fel ↦ match fel with
    | FixPriv.mk w s s_prop m => ⟨⟨s, s_prop⟩, m⟩

/--
A private {kw}`def` wrapper for {name}`HomSPF.FixPriv` which we use below in
{name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`HomSPF.Fix`
because even a private {kw}`inductive` is exported, whereas
a private {kw}`def` is not.
-/
private def FixInternal (W : Skeleton) (C : Cont W W) (w : SkelType.Obj W) : Type 0 :=
  FixPriv W C w

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We give it only a
private field of a private type to ensure that external uses can only be
through its exported universal properties.

This structure cannot be in {lean}`Prop`, but as of this writing a linter bug
causes an internal error when {lit}`lint` is run on it, so we skip linting
that aspect of it.
-/
@[nolint structureInType]
public structure Fix (W : Skeleton) (C : Cont W W) (w : SkelType.Obj W) : Type 0 where
  /-- The private definition which in turn wraps the {kw}`inductive`. -/
  private internal : FixInternal W C w

/-- Make a {name}`HomSPF.Fix` from a {name}`HomSPF.FixPriv`. -/
private def fixMk {W : Skeleton} {C : Cont W W} : FamSl.Hom (FixPriv W C) (Fix W C) :=
  fun _ ↦ Fix.mk

/-- Extract the {name}`HomSPF.FixPriv` from a {name}`HomSPF.Fix`. -/
private def fixInternal {W : Skeleton} {C : Cont W W} : FamSl.Hom (Fix W C) (FixPriv W C) :=
  fun _ ↦ Fix.internal

/--
The first part of the morphism component of the initial algebra of the functor
induced by a {name}`HomSPF.Cont` -- taking a public (opaque) representation
({name}`HomSPF.Fix`), but returning a private (transparent) one ({name}`HomSPF.FixPriv`).
Thus the functor in the algebra signature is applied to a public representation.
-/
private def FixInternal.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (Fix W C)) (FixPriv W C) :=
  FamSl.comp (map C fixInternal) FixPriv.in

/--
The morphism component of the initial algebra of the functor induced
by a {name}`HomSPF.Cont`.
-/
public protected def Fix.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (Fix W C)) (Fix W C) :=
  FamSl.comp FixInternal.in fixMk

/--
The first part of the inverse of the morphism component of the initial algebra of the functor
induced by a {name}`HomSPF.Cont` -- taking a public (opaque) representation
({name}`HomSPF.Fix`), but returning a private (transparent) one ({name}`HomSPF.FixPriv`).
Thus the functor in the coalgebra signature is applied to a private representation.
-/
private def FixInternal.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Fix W C) (Obj C (FixPriv W C)) :=
  FamSl.comp fixInternal FixPriv.out

/--
The inverse of the morphism component of the initial algebra of the functor induced
by a {name}`HomSPF.Cont`.
-/
public protected def Fix.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Fix W C) (Obj C (Fix W C)) :=
  FamSl.comp FixInternal.out (map C fixMk)

end HomSPF

/-!
## Finitary slice polynomial functors as containers (type-family formulation)
-/

namespace FamSPF

open GebLang.Category (SkelType.Obj SkelType.SlObj FamSl.Hom FamSl.comp)
open scoped CategoryTheory
open FintypeCat (Skeleton)

/--
Container for a polynomial functor internal to {name}`FintypeCat.Skeleton`,
in the type-family formulation with a (finite) slice of the codomain {name}`Z` (the
type of shapes, {name}`FamSPF.Cont.shape`) and a mapping from its sigma type to a (finite)
slice of the domain {name}`W` (the type of directions, {name}`FamSPF.Cont.dir`).
-/
public structure Cont (W Z : Skeleton) : Type 0 where
  /-- Number of shapes per codomain element. -/
  shape : SkelType.Obj Z → Skeleton
  /--
  Number of directions per codomain element, shape at that element,
  and domain element.
  -/
  dir : (z : SkelType.Obj Z) → SkelType.Obj (shape z) → SkelType.Obj W → Skeleton

/--
The induced polynomial functor across slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def pf {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W ⥤ SkelType.SlObj Z :=
  FamAdj.pf (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2)

/--
The object-map component of the induced polynomial functor across
slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def Obj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  (pf C).obj

/-- Explicit form of {name}`FamSPF.Obj`, for documentation and rewriting. -/
@[expose]
public def ObjExplicit {W Z : Skeleton} (C : Cont W Z) (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Type 0 :=
  Σ s : SkelType.Obj (C.shape z), (w : SkelType.Obj W) → SkelType.Obj (C.dir z s w) → A w

/-- Proof that the "explicit form" {name}`FamSPF.ObjExplicit` does equal {name}`FamSPF.Obj`. -/
public theorem obj_eq_objExplicit {W Z : Skeleton} (C : Cont W Z)
    (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Obj C A z = ObjExplicit C A z :=
  FamAdj.pf_obj_eq_pfExplicit (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2) A z

/--
The morphism-map component of the induced polynomial functor across
slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def map {W Z : Skeleton} (C : Cont W Z)
    {A B : SkelType.SlObj W} : FamSl.Hom A B → FamSl.Hom (Obj C A) (Obj C B) :=
  (pf C).map

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We make it private
and use it in a private {kw}`def` below, and use that in turn to hide that
{name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`FamSPF.Fix`
uses this type, which is exported because all {kw}`inductive`s are.
-/
private inductive FixPriv (W : Skeleton) (C : Cont W W) : SkelType.SlObj W where
  /-- Provides every constructor (differentiated via shape) of {name}`FamSPF.FixPriv`. -/
  | mk (w : SkelType.Obj W)
    (s : SkelType.Obj (C.shape w))
    (m : (d : SkelType.Obj W) → SkelType.Obj (C.dir w s d) → FixPriv W C d) :
    FixPriv W C w

/--
The private version of the morphism component of the initial algebra of the functor
induced by a {name}`FamSPF.Cont`.
-/
private def FixPriv.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (FixPriv W C)) (FixPriv W C) :=
  fun w pfel ↦ FixPriv.mk w pfel.1 pfel.2

/--
The inverse of the private version of the morphism component of the initial algebra of
the functor induced by a {name}`FamSPF.Cont`.
-/
private def FixPriv.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (FixPriv W C) (Obj C (FixPriv W C)) :=
  fun w fel ↦ match fel with | FixPriv.mk w s m => ⟨s, m⟩

/--
A private {kw}`def` wrapper for {name}`FamSPF.FixPriv` which we use below in
{name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`FamSPF.Fix`
because even a private {kw}`inductive` is exported, whereas
a private {kw}`def` is not.
-/
private def FixInternal (W : Skeleton) (C : Cont W W) (w : SkelType.Obj W) : Type 0 :=
  FixPriv W C w

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We give it only a
private field of a private type to ensure that external uses can only be
through its exported universal properties.

This structure cannot be in {lean}`Prop`, but as of this writing a linter bug
causes an internal error when {lit}`lint` is run on it, so we skip linting
that aspect of it.
-/
@[nolint structureInType]
public structure Fix (W : Skeleton) (C : Cont W W) (w : SkelType.Obj W) : Type 0 where
  /-- The private definition which in turn wraps the {kw}`inductive`. -/
  private internal : FixInternal W C w

/-- Make a {name}`FamSPF.Fix` from a {name}`FamSPF.FixPriv`. -/
private def fixMk {W : Skeleton} {C : Cont W W} : FamSl.Hom (FixPriv W C) (Fix W C) :=
  fun _ ↦ Fix.mk

/-- Extract the {name}`FamSPF.FixPriv` from a {name}`FamSPF.Fix`. -/
private def fixInternal {W : Skeleton} {C : Cont W W} : FamSl.Hom (Fix W C) (FixPriv W C) :=
  fun _ ↦ Fix.internal

/--
The first part of the morphism component of the initial algebra of the functor
induced by a {name}`FamSPF.Cont` -- taking a public (opaque) representation
({name}`FamSPF.Fix`), but returning a private (transparent) one ({name}`FamSPF.FixPriv`).
Thus the functor in the algebra signature is applied to a public representation.
-/
private def FixInternal.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (Fix W C)) (FixPriv W C) :=
  FamSl.comp (map C fixInternal) FixPriv.in

/--
The morphism component of the initial algebra of the functor induced
by a {name}`FamSPF.Cont`.
-/
public protected def Fix.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (Fix W C)) (Fix W C) :=
  FamSl.comp FixInternal.in fixMk

/--
The first part of the inverse of the morphism component of the initial algebra of the functor
induced by a {name}`FamSPF.Cont` -- taking a public (opaque) representation
({name}`FamSPF.Fix`), but returning a private (transparent) one ({name}`FamSPF.FixPriv`).
Thus the functor in the coalgebra signature is applied to a private representation.
-/
private def FixInternal.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Fix W C) (Obj C (FixPriv W C)) :=
  FamSl.comp fixInternal FixPriv.out

/--
The inverse of the morphism component of the initial algebra of the functor induced
by a {name}`FamSPF.Cont`.
-/
public protected def Fix.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Fix W C) (Obj C (Fix W C)) :=
  FamSl.comp FixInternal.out (map C fixMk)

end FamSPF

end GebLang.DataStructures.SlicePolyFunc
