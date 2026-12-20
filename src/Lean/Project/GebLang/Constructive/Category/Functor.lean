/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.CategoryTheory.NatTrans

/-! # Constructive {lean}`CategoryTheory.Category` instance for {lean}`CategoryTheory.Functor`

Since mathlib's {lit}`CategoryTheory.Functor.category` instance of
{lean}`CategoryTheory.Category` for functor categories (with natural
transformations as morphisms) depends (unnecessarily) on {lean}`Classical.choice`,
we implement a definitionally-equal constructive version.
-/

open CategoryTheory

universe u₁ u₂ v₁ v₂

namespace GebLang.Constructive.Category.ConstructiveFunctorCat

variable {C : Type u₁} {D : Type u₂}
variable {CCat : Category.{v₁, u₁} C} {DCat : Category.{v₂, u₂} D}

/-- Abbreviation for mathlib's type of natural transformations between
functors from {lean}`CCat` to {lean}`DCat`.
-/
public abbrev Hom := @NatTrans C CCat D DCat

/-- Identity in the functor category, without {lean}`Classical.choice`. -/
@[expose]
public def id (F : C ⥤ D) : Hom F F :=
  {
    app := fun X ↦ 𝟙 (F.obj X)
    naturality := fun X Y f ↦ by simp only [Category.id_comp, Category.comp_id]
  }

/-- Composition in the functor category, without {lean}`Classical.choice`. -/
@[expose]
public def comp {F G H : C ⥤ D} (α : Hom F G) (β : Hom G H) : (Hom F H) :=
  {
    app := fun X ↦ α.app X ≫ β.app X
    naturality := fun X Y f ↦ by simp
  }

/-- Operations in the functor category, without {lean}`Classical.choice`. -/
public instance categoryStruct : CategoryStruct.{max u₁ v₂} (C ⥤ D) :=
  {
    Hom := Hom
    id := id
    comp := comp
  }

/-- Left-identity law in the functor category, without {lean}`Classical.choice`. -/
public theorem id_comp {F G : C ⥤ D} (α : Hom F G) : comp (id F) α = α :=
  by unfold comp id; simp

/-- Right-identity law in the functor category, without {lean}`Classical.choice`. -/
public theorem comp_id {F G : C ⥤ D} (α : Hom F G) : comp α (id G) = α :=
  by unfold comp id; simp

/-- Associativity law in the functor category, without {lean}`Classical.choice`. -/
public theorem assoc {F G H J : C ⥤ D} (α : Hom F G) (β : Hom G H) (γ : Hom H J) :
  comp (comp α β) γ = comp α (comp β γ) :=
    by unfold comp; simp

/-- Constructive {lean}`Category` instance for functor categories. -/
public instance constructiveCategory : Category.{max u₁ v₂} (C ⥤ D) where
  Hom := NatTrans
  id := id
  comp := comp
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

end GebLang.Constructive.Category.ConstructiveFunctorCat
