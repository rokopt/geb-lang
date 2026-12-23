/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat
public import GebLang.Constructive.Category.Functor

/-!
# Constructive {lit}`CategoryTheory.Adjunction` definitions

Since mathlib's {lit}`CategoryTheory.Adjunction` depends (unnecessarily) on
{name}`Classical.choice`, we implement an isomorphic constructive version.
-/

namespace GebLang.Category

universe u₁ u₂ v₁ v₂

open ConstructiveFunctorCat (Hom)
open ConstructiveFunctorComp (comp)
open scoped CategoryTheory

variable {C : Type u₁} {D : Type u₂}
variable [CCat : CategoryTheory.Category.{v₁, u₁} C]
variable [DCat : CategoryTheory.Category.{v₂, u₂} D]

/--
A definition of adjunction which is practically equal to
mathlib's but uses constructive functor composition rather
than mathlib's composition which depends on {name}`Classical.choice`.
-/
public structure ConstructiveAdjunction (F : C ⥤ D) (G : D ⥤ C) where
  /-- Unit natural transformation -/
  unit : ConstructiveFunctorCat.Hom (𝟭 C) (comp F G)
  /-- Counit natural transformation -/
  counit : ConstructiveFunctorCat.Hom (comp G F) (𝟭 D)
  /--
  Componentwise identity of composition of counit after unit with
  identity natural transformation
  -/
  left_triangle_components (X : C) :
    F.map (unit.app X) ≫ counit.app (F.obj X) = 𝟙 (F.obj X)
  /--
  Componentwise identity of composition of unit after counit with
  identity natural transformation
  -/
  right_triangle_components (Y : D) :
    unit.app (G.obj Y) ≫ G.map (counit.app Y) = 𝟙 (G.obj Y)

namespace ConstructiveAdjunction

end ConstructiveAdjunction

end GebLang.Category
