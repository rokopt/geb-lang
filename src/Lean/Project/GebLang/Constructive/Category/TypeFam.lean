/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

/-!
# Type families

Families of {lean}`Type*`s indexed by individual types, as a category.
-/

namespace GebLang.Category

open scoped CategoryTheory
open CategoryTheory (LargeCategory Cat.of Cat)

universe u

namespace FamSl

/-- A slice object of {lean}`Type u` as a type family. -/
@[expose]
public def Obj (X : Type u) : Type (u + 1) := X → Type u

/-- A slice morphism of {lean}`Type u` as a type family. -/
@[expose]
public def Hom {X : Type u} (A B : Obj X) : Type u := (x : X) → A x → B x

/-- The identity of a {name}`FamSl.Obj`. -/
@[expose]
public protected def id {X : Type u} (A : Obj X) : Hom A A := fun _ a ↦ a

/-- The composition of two {name}`FamSl.Hom`s. -/
@[expose]
public protected def comp {X : Type u} {A B C : Obj X} (f : Hom A B) (g : Hom B C) : Hom A C :=
  fun x ↦ g x ∘ f x

/--
Category instance for {name}`FamSl.Obj`. We show with
{name (scope := "GebLang.Constructive.Category.TypeFam")}`FamSl.piIso` below that
it is effectively a specialization of mathlib's {name}`CategoryTheory.pi`.
-/
public instance instCat (X : Type u) : LargeCategory.{u} (Obj X) where
  Hom := Hom
  id := FamSl.id
  comp := FamSl.comp

/-- Category object for {name}`FamSl.Obj`. -/
@[expose]
public def catObj (X : Type u) : Cat.{u, u + 1} :=
  @Cat.of (Obj X) (instCat X)

/-- Mathlib's {name}`CategoryTheory.pi` as a category object. -/
@[expose]
public def piCatObj (X : Type u) : Cat.{u, u + 1} :=
  @Cat.of (Obj X) (@CategoryTheory.pi X (fun _ ↦ Type u) (fun _ ↦ CategoryTheory.types))

/--
Interpret a {name}`FamSl.Obj` as an object of a specialization
of mathlib's {name}`CategoryTheory.pi`.
-/
@[expose]
public def toPi (X : Type u) : catObj X ⥤ piCatObj X where
  obj A := A
  map {_A} {_} g x := ↾(fun a ↦ g x a)

/--
Interpret a particular kind of specialization of mathlib's
{name}`CategoryTheory.pi` as a {name}`FamSl.Obj`.
-/
@[expose]
public def fromPi (X : Type u) : piCatObj X ⥤ catObj X where
  obj A := A
  map g x := g x

/--
This isomorphism (not just equivalence) in the category of categories
shows that {name}`FamSl.Obj` is effectively the specialization of {name}`CategoryTheory.pi`
to {name}`CategoryTheory.types` (we have simply elided the morphism wrappers around
functions of {lean}`Type u`).
-/
@[expose]
public def piIso (X : Type u) :
    @CategoryTheory.Iso.{u + 1, u + 2} Cat.{u, u + 1} ConstructiveCat.category.{u, u + 1}
      (catObj X) (piCatObj X) where
  hom := Cat.Hom.ofFunctor (toPi X)
  inv := Cat.Hom.ofFunctor (fromPi X)

/--
Interpret a parameterized {name}`FamSl.Obj` as parameterized over the
base type of the slice category (by swapping parameters).
-/
@[expose]
public def Swap {X Z : Type u} : (Z → Obj X) → (X → Obj Z) :=
  Function.swap

open Sigma (fst)

/--
Shorthand for spelled-out {name}`Sigma` -- the category of elements of
a type family viewed as a presheaf over the underlying type viewed as
a discrete category.
-/
@[expose]
public def El {X : Type u} : Obj X → Type u := Sigma

/-- First projection of {name}`FamSl.El`. -/
@[expose]
public def elProj {X : Type u} {Y : Obj X} : El Y ⟶ X := ↾fst

/--
Interpret a parameterized {name}`FamSl.Obj` as a {name}`FamSl.Obj` of a
dependent-sum type parameterized by the first (outside the {name}`FamSl.Obj`) parameter
(by summing over the inner parameter) -- so it is a slice over the outer
parameter, whose fibers are sums over the inner parameter.
-/
@[expose]
public def ElSlOut {X Z : Type u} (E : Z → Obj X) : Obj Z :=
  El ∘ E

/--
Interpret a parameterized {name}`FamSl.Obj` as a {name}`FamSl.Obj` of a
dependent-sum type parameterized by the second (inside the {name}`FamSl.Obj`) parameter
(by summing over the outer parameter) -- so it is a slice over the inner
parameter, whose fibers are sums over the outer parameter.
-/
@[expose]
public def ElSlIn {X Z : Type u} : (Z → Obj X) → Obj X :=
  ElSlOut ∘ Swap

/--
Interpret a parameterized {name}`FamSl.Obj` as a {lean}`Type u` by summing over
the outer parameter after producing a {name}`FamSl.ElSlOut` by summing over the
inner parameter.
-/
@[expose]
public def ElOutIn {X Z : Type u} : (Z → Obj X) → Type u :=
  El ∘ ElSlOut

/--
Interpret a parameterized {name}`FamSl.Obj` as a {lean}`Type u` by summing over
the inner parameter after producing a {name}`FamSl.ElSlIn` by summing over the
outer parameter.
-/
@[expose]
public def ElInOut {X Z : Type u} : (Z → Obj X) → Type u :=
  El ∘ ElSlIn

/--
Swap between representations of a parameterized {name}`FamSl.Obj` as
a {name}`FamSl.Obj` of a (discrete) category of elements.
-/
@[expose]
public def elSwap {X Z : Type u} (E : Z → Obj X) :
    Obj (ElInOut E) ⥤ Obj (ElOutIn E) where
  obj A e := A ⟨e.2.1, e.1, e.2.2⟩
  map g e := g ⟨e.2.1, e.1, e.2.2⟩

/-- Invert {name}`FamSl.elSwap`. -/
@[expose]
public def elSwapInv {X Z : Type u} (E : Z → Obj X) :
    Obj (ElOutIn E) ⥤ Obj (ElInOut E) where
  obj A e := A ⟨e.2.1, e.1, e.2.2⟩
  map g e := g ⟨e.2.1, e.1, e.2.2⟩

/-- {name}`FamSl.elSwap` as a morphism in the category of categories. -/
@[expose]
public def elSwapIsoHom {X Z : Type u} (E : Z → Obj X) :
    ConstructiveCat.Hom (Cat.of (Obj (ElInOut E))) (Cat.of (Obj (ElOutIn E))) :=
  Cat.Hom.ofFunctor <| elSwap E

/-- {name}`FamSl.elSwapInv` as a morphism in the category of categories. -/
@[expose]
public def elSwapIsoInv {X Z : Type u} (E : Z → Obj X) :
    ConstructiveCat.Hom (Cat.of (Obj (ElOutIn E))) (Cat.of (Obj (ElInOut E))) :=
  Cat.Hom.ofFunctor <| elSwapInv E

/--
{name}`FamSl.elSwap` and {name}`FamSl.elSwapInv` form an isomorphism in
{name}`CategoryTheory.Cat`.
-/
@[expose]
public def elSwapIso {X Z : Type u} (E : Z → Obj X) :
    @CategoryTheory.Iso.{u + 1, u + 2} Cat.{u, u + 1} ConstructiveCat.category.{u, u + 1}
      (Cat.of (Obj (ElInOut E))) (Cat.of (Obj (ElOutIn E))) where
  hom := elSwapIsoHom E
  inv := elSwapIsoInv E

end FamSl

end GebLang.Category
