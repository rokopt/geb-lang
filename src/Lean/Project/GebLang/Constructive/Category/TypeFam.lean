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
public protected def id {X : Type u} (A : Obj X) : Hom A A := fun _ a ↦ a

/-- The composition of two {name}`FamSl.Hom`s. -/
@[expose]
public protected def comp {X : Type u} {A B C : Obj X} (f : Hom A B) (g : Hom B C) : Hom A C :=
  fun x ↦ g x ∘ f x

/-- Category instance for {name}`FamSl.Obj`. -/
public instance instFamSlCat (X : Type u) : LargeCategory.{u} (Obj X) where
  Hom := Hom
  id := FamSl.id
  comp := FamSl.comp

/-- Category object for {name}`FamSl.Obj`. -/
@[expose]
public def catObj (X : Type u) : Cat.{u, u + 1} :=
  @Cat.of (Obj X) (instFamSlCat X)

/-- Mathlib's {name}`CategoryTheory.pi` as a category object. -/
@[expose]
public def piCatObj (X : Type u) : Cat.{u, u + 1} :=
  @Cat.of (Obj X) (@CategoryTheory.pi X (fun _ ↦ Type u) (fun _ ↦ CategoryTheory.types))

/--
Interpret a {name}`FamSl.Obj` as an object of a specialization
of mathlib's {name}`CategoryTheory.pi`.
-/
@[expose]
public def famSlToPi (X : Type u) : catObj X ⥤ piCatObj X where
  obj A := A
  map f x := ↾(fun h ↦ f x h)

/--
Interpret a particular kind of specialization of mathlib's
{name}`CategoryTheory.pi` as a {name}`FamSl.Obj`.
-/
@[expose]
public def piToFamSl (X : Type u) : piCatObj X ⥤ catObj X where
  obj A := A
  map f x := f x

/--
This isomorphism (not just equivalence) in the category of categories
shows that {name}`FamSl.Obj` is effectively the specialization of {name}`CategoryTheory.pi`
to {name}`CategoryTheory.types` (we have simply elided the morphism wrappers around
functions of {lean}`Type`).
-/
@[expose]
public def famSlPiIso (X : Type u) :
    @CategoryTheory.Iso _ ConstructiveCat.category.{u + 1, u} (catObj X) (piCatObj X) where
  hom := Cat.Hom.ofFunctor (famSlToPi X)
  inv := Cat.Hom.ofFunctor (piToFamSl X)

/--
Interpret a parameterized {name}`FamSl.Obj` as parameterized over the
base type of the slice category (by swapping parameters).
-/
@[expose]
public def Swap {X Z : Type u} : (Z → FamSl.Obj.{u} X) → (X → FamSl.Obj.{u} Z) :=
  Function.swap

namespace FamElCat

open Sigma (fst)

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
dependent-sum type parameterized by the first (outside the {name}`FamSl.Obj`) parameter.
-/
@[expose]
public def FamSl1 {X Z : Type u} (E : Z → FamSl.Obj.{u} X) : FamSl.Obj.{u} Z :=
  FamEl ∘ E

/--
Interpret a parameterized {name}`FamSl.Obj` as a {name}`FamSl.Obj` of a
dependent-sum type parameterized by the second (inside the {name}`FamSl.Obj`) parameter.
-/
@[expose]
public def FamSl2 {X Z : Type u} : (Z → FamSl.Obj.{u} X) → FamSl.Obj.{u} X :=
  FamSl1 ∘ Swap

/-- The (discrete) category of elements of a {name}`FamSl1`. -/
@[expose]
public def FamEl1 {X Z : Type u} : (Z → FamSl.Obj.{u} X) → Type u :=
  FamEl ∘ FamSl1

/-- The (discrete) category of elements of a {name}`FamSl2`. -/
@[expose]
public def FamEl2 {X Z : Type u} : (Z → FamSl.Obj.{u} X) → Type u :=
  FamEl ∘ FamSl2

/--
Swap between representations of a parameterized {name}`FamSl.Obj` as
a {name}`FamSl.Obj` of a (discrete) category of elements.
-/
@[expose]
public def famElSwap {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    FamSl.Obj (FamEl2 E) ⥤ FamSl.Obj (FamEl1 E) where
  obj e2 e1 := e2 ⟨e1.2.1, e1.1, e1.2.2⟩
  map m e1 := m ⟨e1.2.1, e1.1, e1.2.2⟩

/-- Invert {name}`famElSwap`. -/
@[expose]
public def famElSwapInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    FamSl.Obj (FamEl1 E) ⥤ FamSl.Obj (FamEl2 E) where
  obj e1 e2 := e1 ⟨e2.2.1, e2.1, e2.2.2⟩
  map m e2 := m ⟨e2.2.1, e2.1, e2.2.2⟩

/-- {name}`famElSwap` as a morphism in the category of categories. -/
@[expose]
public def famElSwapIsoHom {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    ConstructiveCat.category.Hom (Cat.of (FamSl.Obj (FamEl2 E))) (Cat.of (FamSl.Obj (FamEl1 E))) :=
  Cat.Hom.ofFunctor <| famElSwap E

/-- {name}`famElSwapInv` as a morphism in the category of categories. -/
@[expose]
public def famElSwapIsoInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    ConstructiveCat.category.Hom (Cat.of (FamSl.Obj (FamEl1 E))) (Cat.of (FamSl.Obj (FamEl2 E))) :=
  Cat.Hom.ofFunctor <| famElSwapInv E

/-- {name}`famElSwap` and {name}`famElSwapInv` form an isomorphism in {name}`Cat`. -/
@[expose]
public def famElSwapIso {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
    @CategoryTheory.Iso Cat ConstructiveCat.category
      (Cat.of (FamSl.Obj (FamEl2 E))) (Cat.of (FamSl.Obj (FamEl1 E))) where
  hom := famElSwapIsoHom E
  inv := famElSwapIsoInv E

end FamElCat

end FamSl

end TypeFam

end GebLang.Category
