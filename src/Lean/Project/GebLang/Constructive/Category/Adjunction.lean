/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat
public import GebLang.Constructive.Category.Functor

/-!
# Constructive {module -checked}`Mathlib.CategoryTheory.Adjunction.Basic` definitions

Since mathlib's
{name (scope := "Mathlib.CategoryTheory.Adjunction.Basic")}`CategoryTheory.Adjunction`
depends (unnecessarily) on {name}`Classical.choice`, we implement an isomorphic
constructive version.
-/

namespace GebLang.Category

open scoped CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C]
variable {D : Type u₂} [CategoryTheory.Category.{v₂, u₂} D]

/--
A definition of adjunction which is isomorphic to mathlib's
{name (scope := "Mathlib.CategoryTheory.Adjunction.Basic")}`CategoryTheory.Adjunction`
but uses constructive functor composition rather than mathlib's composition
(which depends on {name}`Classical.choice`).
-/
public structure ConstructiveAdjunction (F : C ⥤ D) (G : D ⥤ C) where
  /-- Unit natural transformation. -/
  unit : ConstructiveFunctorCat.Hom (𝟭 C) (ConstructiveFunctor.comp F G)
  /-- Counit natural transformation. -/
  counit : ConstructiveFunctorCat.Hom (ConstructiveFunctor.comp G F) (𝟭 D)
  /--
  Componentwise identity of composition of counit after unit with
  identity natural transformation.
  -/
  left_triangle_components (X : C) :
    F.map (unit.app X) ≫ counit.app (F.obj X) = 𝟙 (F.obj X)
  /--
  Componentwise identity of composition of unit after counit with
  identity natural transformation.
  -/
  right_triangle_components (Y : D) :
    unit.app (G.obj Y) ≫ G.map (counit.app Y) = 𝟙 (G.obj Y)

end GebLang.Category
