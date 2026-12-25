/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.Category.Cat

/-!
# Constructive {name}`CategoryTheory.Category` instantiation for {name}`CategoryTheory.Cat`

Since mathlib's {name}`CategoryTheory.Cat.category` instance of {name}`CategoryTheory.Category` for
{name}`CategoryTheory.Cat` -- exhibiting the category of categories as a category --
depends (unnecessarily) on {name}`Classical.choice`, we implement a
definitionally-equal constructive version.
-/

namespace GebLang.Category

open scoped CategoryTheory
open CategoryTheory (Category Cat Functor.id LargeCategory)

universe u v u₁ u₂ u₃ v₁ v₂ v₃

namespace ConstructiveFunctorComp

/-- Functor composition without {name}`Classical.choice`. -/
@[expose]
public protected def comp {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [Category.{v₁, u₁} C] [Category.{v₂, u₂} D] [Category.{v₃, u₃} E]
    (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj A := G.obj (F.obj A)
  map m := G.map (F.map m)
  map_id _ := by simp
  map_comp _ _ := by simp

/-- Left-identity law of functor composition, without {name}`Classical.choice`. -/
public protected theorem id_comp {X : Cat.{v, u}} {Y : Cat.{v₁, u₁}} (f : X ⥤ Y) :
    ConstructiveFunctorComp.comp (Functor.id X) f = f :=
  rfl

/-- Right-identity law of functor composition, without {name}`Classical.choice`. -/
public protected theorem comp_id {X : Cat.{v, u}} {Y : Cat.{v₁, u₁}} (f : X ⥤ Y) :
    ConstructiveFunctorComp.comp f (Functor.id Y) = f :=
  rfl

/-- Associativity law of functor composition, without {name}`Classical.choice`. -/
public protected theorem assoc
    {W : Cat.{v, u}} {X : Cat.{v₁, u₁}} {Y : Cat.{v₂, u₂}} {Z : Cat.{v₃, u₃}}
    (f : ↑W ⥤ ↑X) (g : ↑X ⥤ ↑Y) (h : ↑Y ⥤ ↑Z) :
    ConstructiveFunctorComp.comp (ConstructiveFunctorComp.comp f g) h =
    ConstructiveFunctorComp.comp f (ConstructiveFunctorComp.comp g h) :=
  rfl

end ConstructiveFunctorComp

namespace ConstructiveCat

/--
Abbreviation for mathlib's type of morphisms in the category of
categories, which we reuse.
-/
public abbrev CatHom : Cat.{v, u} → Cat.{v, u} → Type (max u v) := Cat.Hom.{v, u}

/-- Identity in the category of categories, without {name}`Classical.choice`. -/
@[expose]
public protected def id (X : Cat.{v, u}) : CatHom X X := { toFunctor := Functor.id X }

/-- Composition in the category of categories, without {name}`Classical.choice`. -/
@[expose]
public protected def comp {X Y Z : Cat.{v, u}} (F : CatHom X Y) (G : CatHom Y Z) : CatHom X Z where
  toFunctor :=
    ConstructiveFunctorComp.comp
      (Cat.Hom.toFunctor F)
      (Cat.Hom.toFunctor G)

/--
{name}`LargeCategory` instantiation for the category of categories,
without {name}`Classical.choice`.
-/
@[expose, instance_reducible]
public protected def category : LargeCategory.{max v u} Cat.{v, u} where
  Hom := CatHom
  id := ConstructiveCat.id
  comp := ConstructiveCat.comp

end ConstructiveCat

end GebLang.Category
