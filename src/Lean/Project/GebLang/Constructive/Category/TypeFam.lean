/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

/-! # Type families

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
public def id {X : Type u} (A : Obj X) : Hom A A := fun x ↦ _root_.id (α := A x)

/-- The composition of two {name}`FamSl.Hom`s. -/
@[expose]
public def comp {X : Type u} {A B C : Obj X} (f : Hom A B) (g : Hom B C) : Hom A C :=
  fun x ↦ g x ∘ f x

/-- Underlying quiver for {name}`FamSl.Obj`. -/
public instance famSlQuiv (X : Type u) : Quiver (Obj X) where
  Hom := Hom

/-- Category data for {name}`FamSl.Obj`. -/
public instance famSlCStr (X : Type u) : CategoryStruct.{u, u + 1} (Obj X) where
  id := id
  comp := comp

/-- Left-identity for {name}`FamSl.Obj`. -/
public theorem id_comp {X : Type u} {A B : Obj X} (f : A ⟶ B) : comp (𝟙 A) f = f :=
  funext <| fun _ ↦ rfl

/-- Right-identity for {name}`FamSl.Obj`. -/
public theorem comp_id {X : Type u} {A B : Obj X} (f : A ⟶ B) : comp f (𝟙 B) = f :=
  funext <| fun _ ↦ rfl

/-- Associativity for {name}`FamSl.Obj`. -/
public theorem assoc {X : Type u} {A B C D : Obj X} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
  (f ≫ g) ≫ h = f ≫ g ≫ h :=
    funext <| fun _ ↦ rfl

/-- Category instance for {name}`FamSl.Obj`. -/
public instance famSlCat (X : Type u) : LargeCategory.{u} (Obj X) where
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

namespace FamElCat

open Sigma (fst)
open ConstructiveCat (constructiveCat)

/-- Shorthand for spelled-out {lit}`Σ` -- the category of elements of
a type family viewed as a presheaf over the underlying type viewed as
a discrete category. -/
@[expose]
public def FamEl {X : Type u} : FamSl.Obj.{u} X → Type u := Sigma

/-- First projection of {name}`FamEl`. -/
@[expose]
public def fe1 {X : Type u} {Y : FamSl.Obj.{u} X} : FamEl Y ⟶ X := TypeCat.ofHom fst

/-- Swap between representations of a parameterized {name}`FamSl.Obj` as
a {name}`FamSl.Obj` of a dependent-sum type. -/
@[expose]
public def famElSwap {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x)) ⥤
  FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)) :=
    {
      obj := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
      map := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
    }

/-- Invert {name}`famElSwap`. -/
@[expose]
public def famElSwapInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)) ⥤
  FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x)) :=
    {
      obj := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
      map := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
    }

/-- {name}`famElSwap` as a morphism in the category of categories. -/
@[expose]
public def famElSwapIsoHom {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))) ⟶
  Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x))) :=
    Functor.toCatHom <| famElSwap E

/-- {name}`famElSwapInv` as a morphism in the category of categories. -/
@[expose]
public def famElSwapIsoInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x))) ⟶
  Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))) :=
    Functor.toCatHom <| famElSwapInv E

/-- {name}`famElSwap` and {name}`famElSwapInv` form an isomorphism in {name}`Cat`. -/
@[expose]
public def famElSwapIso {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  @CategoryTheory.Iso Cat constructiveCat
    (Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))))
    (Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)))) :=
    {
      hom := famElSwapIsoHom E
      inv := famElSwapIsoInv E
    }

end FamElCat

end FamSl

end TypeFam

end GebLang.Category
