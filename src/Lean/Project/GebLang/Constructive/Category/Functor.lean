/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.NatTrans

/-!
# Constructive {name}`CategoryTheory.Category` instantiation for {name}`CategoryTheory.Functor`

Since mathlib's
{name (scope := "Mathlib.CategoryTheory.Functor.Category")}`CategoryTheory.Functor.category`
instance of {name}`CategoryTheory.Category` for functor categories (with natural transformations as
morphisms) depends (unnecessarily) on {name}`Classical.choice`, we implement a definitionally-equal
constructive version.
-/

namespace GebLang.Category.ConstructiveFunctorCat

open scoped CategoryTheory
open CategoryTheory (Category NatTrans)

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [CCat : Category.{v₁, u₁} C] {D : Type u₂} [DCat : Category.{v₂, u₂} D]

/--
Abbreviation for mathlib's type of natural transformations between
functors from {name}`C` to {name}`D`.
-/
public abbrev Hom : C ⥤ D → C ⥤ D → Type (max u₁ v₂) := @NatTrans C CCat D DCat

/-- Identity in the functor category, without {name}`Classical.choice`. -/
@[expose]
public protected def id (F : C ⥤ D) : Hom F F where
  app X := 𝟙 (F.obj X)
  naturality X Y f := by simp

/-- Composition in the functor category, without {name}`Classical.choice`. -/
@[expose]
public protected def comp {F G H : C ⥤ D} (α : Hom F G) (β : Hom G H) : Hom F H where
  app X := α.app X ≫ β.app X
  naturality X Y f := by simp

/-- Left-identity law in the functor category, without {name}`Classical.choice`. -/
public protected theorem id_comp {F G : C ⥤ D} (α : Hom F G) :
    ConstructiveFunctorCat.comp (ConstructiveFunctorCat.id F) α = α := by
  unfold ConstructiveFunctorCat.comp ConstructiveFunctorCat.id
  simp

/-- Right-identity law in the functor category, without {name}`Classical.choice`. -/
public protected theorem comp_id {F G : C ⥤ D} (α : Hom F G) :
    ConstructiveFunctorCat.comp α (ConstructiveFunctorCat.id G) = α := by
  unfold ConstructiveFunctorCat.comp ConstructiveFunctorCat.id
  simp

/-- Associativity law in the functor category, without {name}`Classical.choice`. -/
public protected theorem assoc {F G H I : C ⥤ D} (α : Hom F G) (β : Hom G H) (γ : Hom H I) :
    ConstructiveFunctorCat.comp (ConstructiveFunctorCat.comp α β) γ =
    ConstructiveFunctorCat.comp α (ConstructiveFunctorCat.comp β γ) := by
  unfold ConstructiveFunctorCat.comp
  simp

/-- Constructive {name}`CategoryTheory.Category` instantiation for functor categories. -/
@[expose, instance_reducible]
public protected def category : Category.{max u₁ v₂} (C ⥤ D) where
  Hom := Hom
  id := ConstructiveFunctorCat.id
  comp := ConstructiveFunctorCat.comp
  id_comp := ConstructiveFunctorCat.id_comp
  comp_id := ConstructiveFunctorCat.comp_id
  assoc := ConstructiveFunctorCat.assoc

end GebLang.Category.ConstructiveFunctorCat
