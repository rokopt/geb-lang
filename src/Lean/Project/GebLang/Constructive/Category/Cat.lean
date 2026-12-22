/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.Category.Cat

/-!
# Constructive {name}`CategoryTheory.Category` instance for {name}`CategoryTheory.Cat`

Since mathlib's {name}`CategoryTheory.Cat.category` instance of {name}`CategoryTheory.Category` for
{name}`CategoryTheory.Cat` -- exhibiting the category of categories as a category --
depends (unnecessarily) on {name}`Classical.choice`, we implement a
definitionally-equal constructive version.
-/

namespace GebLang.Category

open scoped CategoryTheory
open CategoryTheory (Category Cat Functor.id CategoryStruct LargeCategory)

universe u v u₁ u₂ u₃ v₁ v₂ v₃

namespace ConstructiveFunctorComp

/-- Functor composition without {name}`Classical.choice`. -/
@[expose]
public def comp {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [CCat : Category.{v₁, u₁} C] [DCat : Category.{v₂, u₂} D] [ECat : Category.{v₃, u₃} E]
    (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj A := G.obj (F.obj A)
  map m := G.map (F.map m)
  map_id C := by simp
  map_comp f g := by simp

/-- Left-identity law of functor composition, without {name}`Classical.choice`. -/
public theorem id_comp : ∀ {X : Cat.{v, u}} {Y : Cat.{v₁, u₁}} (f : X ⥤ Y),
    comp (Functor.id X) f = f :=
  fun _ ↦ rfl

/-- Right-identity law of functor composition, without {name}`Classical.choice`. -/
public theorem comp_id : ∀ {X : Cat.{v, u}} {Y : Cat.{v₁, u₁}} (f : X ⥤ Y),
    comp f (Functor.id Y) = f :=
  fun _ ↦ rfl

/-- Associativity law of functor composition, without {name}`Classical.choice`. -/
public theorem comp_assoc :
    ∀ {W : Cat.{v, u}} {X : Cat.{v₁, u₁}} {Y : Cat.{v₂, u₂}} {Z : Cat.{v₃, u₃}}
    (f : ↑W ⥤ ↑X) (g : ↑X ⥤ ↑Y) (h : ↑Y ⥤ ↑Z),
    comp (comp f g) h = comp f (comp g h) :=
  fun _ _ _ ↦ rfl

end ConstructiveFunctorComp

namespace ConstructiveCat

/--
Abbreviation for mathlib's type of morphisms in the category of
categories, which we reuse.
-/
public abbrev Hom : Cat.{v, u} → Cat.{v, u} → Type (max u v) := CategoryTheory.Cat.Hom.{v, u}

/-- Identity in the category of categories, without {name}`Classical.choice`. -/
@[expose]
public def id (X : Cat.{v, u}) : Hom X X := { toFunctor := Functor.id X }

/-- Composition in the category of categories, without {name}`Classical.choice`. -/
@[expose]
public def comp {X Y Z : Cat.{v, u}} (F : Hom X Y) (G : Hom Y Z) : (Hom X Z) where
  toFunctor :=
    ConstructiveFunctorComp.comp
      (CategoryTheory.Cat.Hom.toFunctor F)
      (CategoryTheory.Cat.Hom.toFunctor G)

/-- Operations in the category of categories, without {name}`Classical.choice`. -/
public instance categoryStruct : CategoryStruct.{max v u} Cat.{v, u} where
  Hom := Hom
  id := id
  comp := comp

/-- Left-identity law in the wrapped category of categories, without {name}`Classical.choice`. -/
public theorem id_comp : ∀ {X Y : Cat.{v, u}} (f : Hom X Y), comp (id X) f = f :=
  fun _ ↦ rfl

/-- Right-identity law in the wrapped category of categories, without {name}`Classical.choice`. -/
public theorem comp_id : ∀ {X Y : Cat.{v, u}} (f : Hom X Y), comp f (id Y) = f :=
  fun _ ↦ rfl

/-- Associativity law in the wrapped category of categories, without {name}`Classical.choice`. -/
public theorem assoc {W X Y Z : Cat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ g ≫ h := by
  aesop_cat

/--
{name}`LargeCategory` instance for the wrapped category of categories,
without {name}`Classical.choice`.
-/
public instance constructiveCat : LargeCategory.{max v u} Cat.{v, u} where
  toCategoryStruct := categoryStruct
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

end ConstructiveCat

end GebLang.Category
