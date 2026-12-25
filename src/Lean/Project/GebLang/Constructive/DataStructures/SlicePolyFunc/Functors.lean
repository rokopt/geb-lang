/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Functor
public import GebLang.Constructive.Category.TypeFam

/-!
# Slice polynomial functors

For an extensive reference on polynomial functors, see
[Polynomial Functors: A Mathematical Theory of Interaction][niu2023polynomial].

[niu2023polynomial]: https://arxiv.org/abs/2312.00990

## Naming conventions

We use the following names for slice-polynomial-functor concepts:

- *container* for either of the two equivalent ways of specifying
  a slice polynomial functor:
    - the pair of a codomain-dependent type and a type family indexed by it and
      the domain type
    - a diagram (in the usual category theory sense) with a type
      corresponding to the total space of the type family in the type-family
      formulation, a type corresponding to the index-type in the type-family
      formulation, and morphisms from total space to domain, total space
      to index-type, and index-type to codomain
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
-/

/-!
## Base change and adjoints induced by diagrams in {lean}`Type`
-/

namespace GebLang.DataStructures.SlicePolyFunc

open scoped CategoryTheory
open CategoryTheory (Cat.of)
open GebLang.Category (ConstructiveFunctor.comp FamSl.Obj FamSl.Hom FamSl.comp)

universe u

namespace HomAdj

/-- The base-change functor across slices of {lean}`Type` induced by a diagram
(comprising a pair of objects and a single morphism). -/
@[expose]
public def bc {X Y : Type u} (f : Y ⟶ X) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A := A ∘ f
  map g q := g (f q)

/-- The dependent-sum functor across slices of {lean}`Type` induced by a diagram
(comprising a pair of objects and a single morphism). -/
@[expose]
public def ds {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A y := Σ (x : { x' : X // f x' = y }), A x
  map g _ dsel := ⟨⟨dsel.1.val, dsel.1.property⟩, g dsel.1.val dsel.2⟩

/-- The dependent-product functor across slices of {lean}`Type` induced by a diagram
(comprising a pair of objects and a single morphism). -/
@[expose]
public def dp {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A y := (x : X) → f x = y → A x
  map g _ dpel x x_prop := g x <| dpel x x_prop

/--
Dependent product following base change -- the right-adjoint component of a
polynomial functor across slices of {lean}`Type` induced by a diagram.
-/
@[expose]
public def ra {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (bc f) (dp g)

/--
Dependent sum following dependent product following base change --
the polynomial functor across slices of {lean}`Type` induced by a diagram.
-/
@[expose]
public def pf {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
    FamSl.Obj W ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (ra f g) (ds h)

/-- Explicit form of {lean}`(pf f g h).obj`, for documentation and rewriting. -/
@[expose]
public def PfExplicit {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) : Type u :=
  Σ s : { s' : Y // h s' = z }, ((d : X) → g d = s → A (f d))

/-- Proof that the "explicit form" {name}`PfExplicit` does equal {lean}`(pf f g h).obj`. -/
public theorem pf_obj_eq_pfExplicit {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) :
    (pf f g h).obj A z = PfExplicit f g h A z :=
  rfl

/-- Curried form of {lean}`(pf f g h).obj`. -/
public structure Cobj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) : Type u where
  /-- A choice of shape. -/
  s : Y
  /-- A proof that {name}`Cobj.s` has the expected codomain. -/
  s_prop : h s = z
  /-- A morphism from the direction-type at the chosen shape to {name}`A`. -/
  m : (d : X) → (d_prop : g d = s) → A (f d)

/-- Curry {lean}`(pf f g h).obj`. -/
@[expose]
public def curryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : FamSl.Hom ((pf f g h).obj A) (Cobj f g h A) :=
  fun _ pfel ↦ { s := pfel.1.val, s_prop := pfel.1.property, m := pfel.2 }

/-- Uncurry {lean}`(pf f g h).obj`. -/
@[expose]
public def uncurryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : FamSl.Hom (X := Z) (Cobj f g h A) ((pf f g h).obj A) :=
  fun _ cel ↦ ⟨⟨cel.s, cel.s_prop⟩, cel.m⟩

/-- {lean}`(pf f g h).obj` and {name}`Cobj` are isomorphic. -/
@[expose]
public def curryObjIso {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : (pf f g h).obj A ≅ Cobj f g h A where
  hom := curryObj f g h A
  inv := uncurryObj f g h A

end HomAdj

/-!
## Base change and adjoints induced by {lean}`Type` families
-/

namespace FamAdj

open GebLang.Category (ConstructiveFunctorCat.category FamSl.El FamSl.fe1
  FamSl.elSwap FamSl.ElSl1 FamSl.ElSl2 FamSl.El1 FamSl.El2)

/-- The base-change functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def bc {X : Type u} (Y : FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj (FamSl.El Y) :=
  HomAdj.bc (FamSl.fe1 (X := X) (Y := Y))

/-- The dependent-sum functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def ds {Y : Type u} (X : FamSl.Obj Y) : FamSl.Obj (FamSl.El X) ⥤ FamSl.Obj Y where
  obj A y := Σ x : X y, A ⟨y, x⟩
  map g y dsel := ⟨dsel.1, g ⟨y, dsel.1⟩ dsel.2⟩

/-- The dependent-product functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def dp {Y : Type u} (X : FamSl.Obj Y) : FamSl.Obj (FamSl.El X) ⥤ FamSl.Obj Y where
  obj A y := (x : X y) → A ⟨y, x⟩
  map g y dpel x := g ⟨y, x⟩ (dpel x)

/--
Dependent product following base change -- the right-adjoint component of a
polynomial functor across slices of {lean}`Type` induced by type families.
-/
@[expose]
public def ra {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z where
  obj A z := FamSl.Hom (E z) A
  map g _ rael := FamSl.comp rael g

/--
Compose the isomorphism {name}`FamSl.elSwap` before {name}`dp` to flip the
parameters of the sigma type of the domain slice object, thus making it match
the codomain of the base change which, when composed before the composite,
produces the right-adjoint component of a polynomial functor.
-/
@[expose]
public def dpCompSwap {X Z : Type u} (E : Z → FamSl.Obj X) :
    FamSl.Obj (FamSl.El2 E) ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp
    (C := Cat.of (FamSl.Obj (FamSl.El2 E)))
    (D := Cat.of (FamSl.Obj (FamSl.El1 E)))
    (E := Cat.of (FamSl.Obj Z))
    (FamSl.elSwap E)
    (dp (FamSl.ElSl1 E))

/--
Compose {name}`dp` and {name}`bc` (connected by an isomorphism of
{name}`FamSl.Obj` categories given by {name}`FamSl.elSwap`).
-/
@[expose]
public def dpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp
    (C := Cat.of (FamSl.Obj X))
    (D := Cat.of (FamSl.Obj (FamSl.El2 E)))
    (E := Cat.of (FamSl.Obj Z))
    (bc (FamSl.ElSl2 E))
    (dpCompSwap (X := X) (Z := Z) E)

/--
{name}`ra` is (naturally isomorphic to) a composite of
{name}`dp` and {name}`bc` (connected by an isomorphism of
{name}`FamSl.Obj` categories given by {name}`FamSl.elSwap`).
-/
@[expose]
public def raIsoDpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) :
    @CategoryTheory.Iso (FamSl.Obj X ⥤ FamSl.Obj Z) ConstructiveFunctorCat.category
      (ra (X := X) (Z := Z) E) (dpCompBC (X := X) (Z := Z) E) where
  hom.app A z rael xd := rael xd.1 xd.2
  hom.naturality A B g := rfl
  inv.app A z dpbcel x d := dpbcel ⟨x, d⟩
  inv.naturality A B g := rfl

/--
Dependent sum following dependent product following base change --
the polynomial functor across slices of {lean}`Type` induced by type families.
-/
@[expose]
public def pf {W Z : Type u} (Shape : FamSl.Obj Z) (Dir : FamSl.El Shape → FamSl.Obj W) :
    FamSl.Obj W ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (ra Dir) (ds Shape)

/-- Explicit form of {lean}`(pf Shape Dir).obj`, for documentation and rewriting. -/
@[expose]
public def PfExplicit {W Z : Type u} (Shape : FamSl.Obj Z) (Dir : FamSl.El Shape → FamSl.Obj W)
    (A : FamSl.Obj W) (z : Z) : Type u :=
  Σ s : Shape z, (w : W) → Dir ⟨z, s⟩ w → A w

/-- Proof that the "explicit form" {name}`PfExplicit` does equal {lean}`(pf Shape Dir).obj`. -/
public theorem pf_obj_eq_pfExplicit {W Z : Type u} (Shape : FamSl.Obj Z)
    (Dir : FamSl.El Shape → FamSl.Obj W) (A : FamSl.Obj W) (z : Z) :
    (pf Shape Dir).obj A z = PfExplicit Shape Dir A z :=
  rfl

end FamAdj

end GebLang.DataStructures.SlicePolyFunc
