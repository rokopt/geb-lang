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
Geb, and they wrap their recursive ({lit}`inductive`) implementations
in private definitions so that other modules can interact with them -- and
therefore with induction itself -- only through their universal properties.
-/

namespace GebLang.DataStructures.SlicePolyFunc

/-!
## Naming conventions

We use the following names for slice-polynomial-functor concepts:

- *container* for either of the two equivalent ways of specifying
  a slice polynomial functor:
    - the pair of a codomain-dependent type and a type family indexed by it and
      the domain type
      ({name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`FamSPF.Cont`)
    - a diagram (in the usual category theory sense) with a type
      corresponding to the total space of the type family in the type-family
      formulation, a type corresponding to the index-type in the type-family
      formulation, and morphisms from total space to domain, total space
      to index-type, and index-type to codomain
      ({name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`HomSPF.Cont`)
- *shape-type* or *shapes* for the codomain-dependent index-type of a container
- *shape* for a (generalized, but often global) element of the shape-type
- *direction-type* or *directions* for the type family of a container
- *direction* for a (generalized, but often global) element of the direction-type
- *(assignment) morphism* for an arrow from a direction-type at a given shape to
  the argument type of the functor
- *element (of the polynomial functor)* for a choice of shape and assignment morphism
  together; this corresponds to an object of category theory's "category of elements"
- *element (at a direction)* for the evaluation of an assignment morphism at a particular
  direction (i.e. the assignment of one particular direction at a given shape
  to an element of the argument type); this corresponds to category theory's
  "generalized element" of the argument type, which we can obtain by composing
  the assignment morphism after a direction

In particular we avoid "position" because the Topos Institute
polynomial-functor community tends to use it to refer to what we call "shape",
whereas the container community tends to use it to refer to what we call
"direction" (as noted in [Niu and Spivak's book][niu2023polynomial]). Thus we
use the container community's "shape" and the Topos Institute's "direction".

[niu2023polynomial]: https://arxiv.org/abs/2312.00990
-/

/-!
## Finitary slice polynomial functors as containers
-/

namespace HomSPF

open GebLang.Category (SkelType.Obj SkelType.SlObj SkelType.map FamSl.Hom FamSl.comp)
open scoped CategoryTheory
open FintypeCat (Skeleton)

/--
Container for a polynomial functor internal to {name}`FintypeCat.Skeleton`,
in the diagram formulation with two objects ({name}`Cont.dir` and {name}`Cont.shape`)
between the domain ({name}`W`) and codomain ({name}`Z`), and morphisms from directions to domain,
directions to shapes, and shapes to codomain.
-/
public structure Cont (W Z : Skeleton.{0}) : Type 0 where
  /-- Number of directions -/
  dir : Skeleton.{0}
  /-- Number of shapes -/
  shape : Skeleton.{0}
  /-- Base change: map directions to domain -/
  bc : dir ⟶ W
  /-- Dependent product: map directions to shapes -/
  dprod : dir ⟶ shape
  /-- Dependent sum: map shapes to codomain -/
  dsum : shape ⟶ Z

/--
The induced polynomial functor across slices of {lean}`Type` over
{name}`Fin` types.
-/
@[expose]
public def pf {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W ⥤ SkelType.SlObj Z :=
  HomAdj.pf (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)

/--
The object-map component of the induced polynomial functor across
slices of {lean}`Type` over {name}`Fin` types.
-/
@[expose]
public def Obj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  (pf C).obj

/-- Explicit form of {name}`Obj`, for documentation and rewriting. -/
@[expose]
public def ObjExplicit {W Z : Skeleton} (C : Cont W Z) (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Type 0 :=
  Σ s : { s' : SkelType.Obj C.shape // SkelType.map C.dsum s' = z },
    ((d : SkelType.Obj C.dir) → SkelType.map C.dprod d = s →
      A (SkelType.map C.bc d))

/-- Proof that the "explicit form" {name}`ObjExplicit` does equal {name}`Obj`. -/
public theorem obj_eq_objExplicit {W Z : Skeleton} (C : Cont W Z)
    (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Obj C A z = ObjExplicit C A z :=
  HomAdj.pf_obj_eq_pfExplicit
    (W := SkelType.Obj W) (X := SkelType.Obj C.dir)
    (Y := SkelType.Obj C.shape) (Z := SkelType.Obj Z)
    (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)
    A z

/-- Curried form of {name}`Obj`. -/
@[expose]
public def ObjCurried {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  HomAdj.PfCurried
    (W := SkelType.Obj W) (X := SkelType.Obj C.dir)
    (Y := SkelType.Obj C.shape) (Z := SkelType.Obj Z)
    (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)

/--
The morphism-map component of the induced polynomial functor across
slices of {lean}`Type` over {name}`Fin` types.
-/
@[expose]
public def map {W Z : Skeleton} (C : Cont W Z)
    {A B : SkelType.SlObj W} : FamSl.Hom A B → FamSl.Hom (Obj C A) (Obj C B) :=
  (pf C).map

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We make it private
and use it in a private {lit}`def` below, and use that in turn to hide that
{lit}`Fix` uses this type, which is exported because all {lit}`inductive`s are.
-/
private inductive FixPriv (W : Skeleton.{0}) (C : Cont W W) : SkelType.SlObj W where
  /-- Provides every constructor (differentiated via shape) of {name}`FixPriv`. -/
  | mk (w : SkelType.Obj W)
    (s : SkelType.Obj C.shape)
    (s_prop : SkelType.map C.dsum s = w)
    (m :
      (d : SkelType.Obj C.dir) → SkelType.map C.dprod d = s →
      FixPriv W C (SkelType.map C.bc d)) :
    FixPriv W C w

/--
The private version of the morphism component of the initial algebra of the functor
induced by a {name}`Cont`.
-/
private def FixPriv.in {W : Skeleton.{0}} {C : Cont W W} :
    FamSl.Hom (X := SkelType.Obj W) (Obj C (FixPriv W C)) (FixPriv W C) :=
  fun w pfel ↦ FixPriv.mk w pfel.1.val pfel.1.property pfel.2

/--
The inverse of the private version of the morphism component of the initial algebra of
the functor induced by a {name}`Cont`.
-/
private def FixPriv.out {W : Skeleton.{0}} {C : Cont W W} :
    FamSl.Hom (X := SkelType.Obj W) (FixPriv W C) (Obj C (FixPriv W C)) :=
  fun w fel ↦ match fel with
    | FixPriv.mk w s s_prop m => ⟨⟨s, s_prop⟩, m⟩

/--
A private {lit}`def` wrapper for {name}`FixPriv` which we use below in
{lit}`Fix` because even a private {lit}`inductive` is exported, whereas
a private {lit}`def` is not.
-/
private def FixInternal (W : Skeleton.{0}) (C : Cont W W) (w : SkelType.Obj W) : Type 0 :=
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
public structure Fix (W : Skeleton.{0}) (C : Cont W W) (w : SkelType.Obj W) : Type 0 where
  /-- The private definition which in turn wraps the {lit}`inductive`. -/
  private internal : FixInternal W C w

/-- Make a {name}`Fix` from a {name}`FixPriv`. -/
private def fixMk {W : Skeleton.{0}} {C : Cont W W} : FamSl.Hom (FixPriv W C) (Fix W C) :=
  fun _ ↦ Fix.mk

/-- Extract the {name}`FixPriv` from a {name}`Fix`. -/
private def fixPriv {W : Skeleton.{0}} {C : Cont W W} : FamSl.Hom (Fix W C) (FixPriv W C) :=
  fun _ ↦ Fix.internal

/--
The morphism component of the initial algebra of the functor induced
by a {name}`Cont`.
-/
public protected def Fix.in {W : Skeleton.{0}} {C : Cont W W} :
    FamSl.Hom (X := SkelType.Obj W) (Obj C (Fix W C)) (Fix W C) :=
  FamSl.comp (map C fixPriv) (FamSl.comp FixPriv.in fixMk)

/--
The inverse of the morphism component of the initial algebra of the functor induced
by a {name}`Cont`.
-/
public protected def Fix.out {W : Skeleton.{0}} {C : Cont W W} :
    FamSl.Hom (X := SkelType.Obj W) (Fix W C) (Obj C (Fix W C)) :=
  FamSl.comp fixPriv (FamSl.comp FixPriv.out (map C fixMk))

end HomSPF

namespace FamSPF

open GebLang.Category (SkelType.Obj SkelType.SlObj FamSl.Hom FamSl.comp)
open scoped CategoryTheory
open FintypeCat (Skeleton)

/--
Container for a polynomial functor internal to {name}`FintypeCat.Skeleton`,
in the type-family formulation with a (finite) slice of the codomain {name}`Z` (the
type of shapes, {name}`Cont.shape`) and a mapping from its sigma type to a (finite)
slice of the domain {name}`W` (the type of directions, {name}`Cont.dir`).
-/
public structure Cont (W Z : Skeleton.{0}) : Type 0 where
  /-- Number of shapes per codomain element -/
  shape : SkelType.Obj Z → Skeleton.{0}
  /-- Number of directions per codomain element, shape at that element,
  and domain element -/
  dir : (z : SkelType.Obj Z) → SkelType.Obj (shape z) → SkelType.Obj W → Skeleton.{0}

/--
The induced polynomial functor across slices of {lean}`Type` over {name}`Fin` types.
-/
@[expose]
public def pf {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W ⥤ SkelType.SlObj Z :=
  FamAdj.pf
    (W := SkelType.Obj W) (Z := SkelType.Obj Z)
    (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2)

/--
The object-map component of the induced polynomial functor across
slices of {lean}`Type` over {name}`Fin` types.
-/
@[expose]
public def Obj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  (pf C).obj

/-- Explicit form of {name}`Obj`, for documentation and rewriting. -/
@[expose]
public def ObjExplicit {W Z : Skeleton} (C : Cont W Z) (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Type 0 :=
  Σ s : SkelType.Obj (C.shape z), (w : SkelType.Obj W) → SkelType.Obj (C.dir z s w) → A w

/-- Proof that the "explicit form" {name}`ObjExplicit` does equal {name}`Obj`. -/
public theorem obj_eq_objExplicit {W Z : Skeleton} (C : Cont W Z)
    (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Obj C A z = ObjExplicit C A z :=
  FamAdj.pf_obj_eq_pfExplicit
    (W := SkelType.Obj W) (Z := SkelType.Obj Z)
    (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2)
    A z

/--
The morphism-map component of the induced polynomial functor across
slices of {lean}`Type` over {name}`Fin` types.
-/
@[expose]
public def map {W Z : Skeleton} (C : Cont W Z)
    {A B : SkelType.SlObj W} : FamSl.Hom A B → FamSl.Hom (Obj C A) (Obj C B) :=
  (pf C).map

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We make it private
and use it in a private {lit}`def` below, and use that in turn to hide that
{lit}`Fix` uses this type, which is exported because all {lit}`inductive`s are.
-/
private inductive FixPriv (W : Skeleton.{0}) (C : Cont W W) : SkelType.SlObj W where
  /-- Provides every constructor (differentiated via shape) of {name}`FixPriv`. -/
  | mk (w : SkelType.Obj W)
    (s : SkelType.Obj (C.shape w))
    (m : (d : SkelType.Obj W) → SkelType.Obj (C.dir w s d) → FixPriv W C d) :
    FixPriv W C w

/--
The private version of the morphism component of the initial algebra of the functor
induced by a {name}`Cont`.
-/
private def FixPriv.in {W : Skeleton.{0}} {C : Cont W W} :
    FamSl.Hom (X := SkelType.Obj W) (Obj C (FixPriv W C)) (FixPriv W C) :=
  fun w pfel ↦ FixPriv.mk w pfel.1 pfel.2

/--
The inverse of the private version of the morphism component of the initial algebra of
the functor induced by a {name}`Cont`.
-/
private def FixPriv.out {W : Skeleton.{0}} {C : Cont W W} :
    FamSl.Hom (X := SkelType.Obj W) (FixPriv W C) (Obj C (FixPriv W C)) :=
  fun w fel ↦ match fel with | FixPriv.mk w s m => ⟨s, m⟩

/--
A private {lit}`def` wrapper for {name}`FixPriv` which we use below in
{lit}`Fix` because even a private {lit}`inductive` is exported, whereas
a private {lit}`def` is not.
-/
private def FixInternal (W : Skeleton.{0}) (C : Cont W W) (w : SkelType.Obj W) : Type 0 :=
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
public structure Fix (W : Skeleton.{0}) (C : Cont W W) (w : SkelType.Obj W) : Type 0 where
  /-- The private definition which in turn wraps the {lit}`inductive`. -/
  private internal : FixInternal W C w

/-- Make a {name}`Fix` from a {name}`FixPriv`. -/
private def fixMk {W : Skeleton.{0}} {C : Cont W W} : FamSl.Hom (FixPriv W C) (Fix W C) :=
  fun _ ↦ Fix.mk

/-- Extract the {name}`FixPriv` from a {name}`Fix`. -/
private def fixPriv {W : Skeleton.{0}} {C : Cont W W} : FamSl.Hom (Fix W C) (FixPriv W C) :=
  fun _ ↦ Fix.internal

/--
The morphism component of the initial algebra of the functor induced
by a {name}`Cont`.
-/
public protected def Fix.in {W : Skeleton.{0}} {C : Cont W W} :
    FamSl.Hom (X := SkelType.Obj W) (Obj C (Fix W C)) (Fix W C) :=
  FamSl.comp (map C fixPriv) (FamSl.comp FixPriv.in fixMk)

/--
The inverse of the morphism component of the initial algebra of the functor induced
by a {name}`Cont`.
-/
public protected def Fix.out {W : Skeleton.{0}} {C : Cont W W} :
    FamSl.Hom (X := SkelType.Obj W) (Fix W C) (Obj C (Fix W C)) :=
  FamSl.comp fixPriv (FamSl.comp FixPriv.out (map C fixMk))

end FamSPF

end GebLang.DataStructures.SlicePolyFunc
