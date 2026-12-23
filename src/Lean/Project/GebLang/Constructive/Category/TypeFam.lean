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
open CategoryTheory (CategoryStruct LargeCategory Cat.of Functor.toCatHom Cat)

universe u

namespace TypeFam

namespace FamSl

/-- A slice object of {lean}`Type u` as a type family. -/
@[expose]
public def Obj (X : Type u) : Type (u + 1) := X → Type u

/-- A slice morphism of {lean}`Type u` as a type family. -/
@[expose]
public def Hom {X : Type u} (A B : Obj X) : Type u := (x : X) → A x → B x

/-- The identity of a {name}`FamSl.Obj`. -/
@[expose]
public def id {X : Type u} (A : Obj X) : Hom A A := fun _ a ↦ a

/-- The composition of two {name}`FamSl.Hom`s. -/
@[expose]
public def comp {X : Type u} {A B C : Obj X} (f : Hom A B) (g : Hom B C) : Hom A C :=
  fun x ↦ g x ∘ f x

/-- Category instance for {name}`FamSl.Obj`. -/
public instance famSlCat (X : Type u) : LargeCategory.{u} (Obj X) where
  Hom := Hom
  id := id
  comp := comp

/--
Interpret a parameterized {name}`FamSl.Obj` as parameterized over the
base type of the slice category (by swapping parameters).
-/
@[expose]
public def FamSlSwap {X Z : Type u} : (Z → FamSl.Obj.{u} X) → (X → FamSl.Obj.{u} Z) :=
  Function.swap

namespace FamElCat

open Sigma (fst)
open ConstructiveCat (constructiveCat)

/--
Shorthand for spelled-out {lit}`Σ` -- the category of elements of
a type family viewed as a presheaf over the underlying type viewed as
a discrete category.
-/
@[expose]
public def FamEl {X : Type u} : FamSl.Obj.{u} X → Type u := Sigma

/-- First projection of {name}`FamEl`. -/
@[expose]
public def fe1 {X : Type u} {Y : FamSl.Obj.{u} X} : FamEl Y ⟶ X := ↾fst

/--
Interpret a parameterized {name}`FamSl.Obj` as a {name}`FamSl.Obj` of a
dependent-sum type (by uncurrying the second parameter).
-/
@[expose]
public def FamSl2 {X Z : Type u} (E : Z → FamSl.Obj.{u} X) : FamSl.Obj.{u} Z :=
  FamEl ∘ E

/--
Interpret a parameterized {name}`FamSl.Obj` as a {name}`FamSl.Obj` of a
dependent-sum type (by uncurrying the first parameter).
-/
@[expose]
public def FamSl1 {X Z : Type u} : (Z → FamSl.Obj.{u} X) → FamSl.Obj.{u} X :=
  FamSl2 ∘ FamSlSwap

/-- The (discrete) category of elements of a {name}`FamSl2`. -/
@[expose]
public def FamEl2 {X Z : Type u} : (Z → FamSl.Obj.{u} X) → Type u :=
  FamEl ∘ FamSl2

/-- The (discrete) category of elements of a {name}`FamSl1`. -/
@[expose]
public def FamEl1 {X Z : Type u} : (Z → FamSl.Obj.{u} X) → Type u :=
  FamEl ∘ FamSl1

/--
Swap between representations of a parameterized {name}`FamSl.Obj` as
a {name}`FamSl.Obj` of a dependent-sum type.
-/
@[expose]
public def famElSwap {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    FamSl.Obj (FamEl1 E) ⥤ FamSl.Obj (FamEl2 E) where
  obj e f := e ⟨f.2.1, f.1, f.2.2⟩
  map e f := e ⟨f.2.1, f.1, f.2.2⟩

/-- Invert {name}`famElSwap`. -/
@[expose]
public def famElSwapInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    FamSl.Obj (FamEl2 E) ⥤ FamSl.Obj (FamEl1 E) where
  obj e f := e ⟨f.2.1, f.1, f.2.2⟩
  map e f := e ⟨f.2.1, f.1, f.2.2⟩

/-- {name}`famElSwap` as a morphism in the category of categories. -/
@[expose]
public def famElSwapIsoHom {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    Cat.of (FamSl.Obj (FamEl1 E)) ⟶ Cat.of (FamSl.Obj (FamEl2 E)) :=
  Functor.toCatHom <| famElSwap E

/-- {name}`famElSwapInv` as a morphism in the category of categories. -/
@[expose]
public def famElSwapIsoInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    Cat.of (FamSl.Obj (FamEl2 E)) ⟶ Cat.of (FamSl.Obj (FamEl1 E)) :=
  Functor.toCatHom <| famElSwapInv E

/-- {name}`famElSwap` and {name}`famElSwapInv` form an isomorphism in {name}`Cat`. -/
@[expose]
public def famElSwapIso {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    @CategoryTheory.Iso Cat constructiveCat
      (Cat.of (FamSl.Obj (FamEl1 E))) (Cat.of (FamSl.Obj (FamEl2 E))) where
  hom := famElSwapIsoHom E
  inv := famElSwapIsoInv E

end FamElCat

end FamSl

end TypeFam

end GebLang.Category
