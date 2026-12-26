/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

/-!
# Type families

Families of {lean}`Type`s indexed by individual {lean}`Type`s, as a category.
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

/-- The identity of an {name}`Obj`. -/
@[expose]
public protected def id {X : Type u} (A : Obj X) : Hom A A := fun _ a ↦ a

/-- The composition of two {name}`Hom`s. -/
@[expose]
public protected def comp {X : Type u} {A B C : Obj X} (f : Hom A B) (g : Hom B C) : Hom A C :=
  fun x ↦ g x ∘ f x

/-- Category instance for {name}`Obj`. -/
public instance instCat (X : Type u) : LargeCategory.{u} (Obj X) where
  Hom := Hom
  id := FamSl.id
  comp := FamSl.comp

/-- Category object for {name}`Obj`. -/
@[expose]
public def catObj (X : Type u) : Cat.{u, u + 1} :=
  @Cat.of (Obj X) (instCat X)

/-- Mathlib's {name}`CategoryTheory.pi` as a category object. -/
@[expose]
public def piCatObj (X : Type u) : Cat.{u, u + 1} :=
  @Cat.of (Obj X) (@CategoryTheory.pi X (fun _ ↦ Type u) (fun _ ↦ CategoryTheory.types))

/--
Interpret an {name}`Obj` as an object of a specialization
of mathlib's {name}`CategoryTheory.pi`.
-/
@[expose]
public def toPi (X : Type u) : catObj X ⥤ piCatObj X where
  obj A := A
  map {_A} {_} g x := ↾(fun a ↦ g x a)

/--
Interpret a particular kind of specialization of mathlib's
{name}`CategoryTheory.pi` as an {name}`Obj`.
-/
@[expose]
public def fromPi (X : Type u) : piCatObj X ⥤ catObj X where
  obj A := A
  map g x := g x

/--
This isomorphism (not just equivalence) in the category of categories
shows that {name}`Obj` is effectively the specialization of {name}`CategoryTheory.pi`
to {name}`CategoryTheory.types` (we have simply elided the morphism wrappers around
functions of {lean}`Type`).
-/
@[expose]
public def piIso (X : Type u) :
    @CategoryTheory.Iso _ ConstructiveCat.category.{u + 1, u} (catObj X) (piCatObj X) where
  hom := Cat.Hom.ofFunctor (toPi X)
  inv := Cat.Hom.ofFunctor (fromPi X)

/--
Interpret a parameterized {name}`Obj` as parameterized over the
base type of the slice category (by swapping parameters).
-/
@[expose]
public def Swap {X Z : Type u} : (Z → Obj X) → (X → Obj Z) :=
  Function.swap

open Sigma (fst)

/--
Shorthand for spelled-out {lit}`Σ` -- the category of elements of
a type family viewed as a presheaf over the underlying type viewed as
a discrete category.
-/
@[expose]
public def El {X : Type u} : Obj X → Type u := Sigma

/-- First projection of {name}`El`. -/
@[expose]
public def elProj {X : Type u} {Y : Obj X} : El Y ⟶ X := ↾fst

/--
Interpret a parameterized {name}`Obj` as an {name}`Obj` of a
dependent-sum type parameterized by the first (outside the {name}`Obj`) parameter.
This makes it a slice over the total space of a slice of {lean}`Type` --
equivalently, a slice in the slice category over the base space.
-/
@[expose]
public def ElSlOut {X Z : Type u} (E : Z → Obj X) : Obj Z :=
  El ∘ E

/--
Interpret a parameterized {name}`Obj` as an {name}`Obj` of a
dependent-sum type parameterized by the second (inside the {name}`Obj`) parameter.
As with {name}`ElSlOut`, this makes it a slice over the total space of a slice of
{lean}`Type` -- equivalently, a slice in the slice category over the base space.
-/
@[expose]
public def ElSlIn {X Z : Type u} : (Z → Obj X) → Obj X :=
  ElSlOut ∘ Swap

/-- The (discrete) category of elements of an {name}`ElSlOut`. -/
@[expose]
public def ElOut {X Z : Type u} : (Z → Obj X) → Type u :=
  El ∘ ElSlOut

/-- The (discrete) category of elements of an {name}`ElSlIn`. -/
@[expose]
public def ElIn {X Z : Type u} : (Z → Obj X) → Type u :=
  El ∘ ElSlIn

/--
Swap between representations of a parameterized {name}`Obj` as
an {name}`Obj` of a (discrete) category of elements.
-/
@[expose]
public def elSwap {X Z : Type u} (E : Z → Obj X) :
    Obj (ElIn E) ⥤ Obj (ElOut E) where
  obj eIn eOut := eIn ⟨eOut.2.1, eOut.1, eOut.2.2⟩
  map g eOut := g ⟨eOut.2.1, eOut.1, eOut.2.2⟩

/-- Invert {name}`elSwap`. -/
@[expose]
public def elSwapInv {X Z : Type u} (E : Z → Obj X) :
    Obj (ElOut E) ⥤ Obj (ElIn E) where
  obj eOut eIn := eOut ⟨eIn.2.1, eIn.1, eIn.2.2⟩
  map g eIn := g ⟨eIn.2.1, eIn.1, eIn.2.2⟩

/-- {name}`elSwap` as a morphism in the category of categories. -/
@[expose]
public def elSwapIsoHom {X Z : Type u} (E : Z → Obj X) :
    ConstructiveCat.Hom (Cat.of (Obj (ElIn E))) (Cat.of (Obj (ElOut E))) :=
  Cat.Hom.ofFunctor <| elSwap E

/-- {name}`elSwapInv` as a morphism in the category of categories. -/
@[expose]
public def elSwapIsoInv {X Z : Type u} (E : Z → Obj X) :
    ConstructiveCat.Hom (Cat.of (Obj (ElOut E))) (Cat.of (Obj (ElIn E))) :=
  Cat.Hom.ofFunctor <| elSwapInv E

/-- {name}`elSwap` and {name}`elSwapInv` form an isomorphism in {name}`Cat`. -/
@[expose]
public def elSwapIso {X Z : Type u} (E : Z → Obj X) :
    @CategoryTheory.Iso Cat ConstructiveCat.category
      (Cat.of (Obj (ElIn E))) (Cat.of (Obj (ElOut E))) where
  hom := elSwapIsoHom E
  inv := elSwapIsoInv E

end FamSl

end GebLang.Category
