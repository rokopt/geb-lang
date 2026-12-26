/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Isomorphism of {name}`CategoryTheory.Adjunction` definitions

We show that our constructive definition of {name}`CategoryTheory.Adjunction`
is isomorphic to mathlib's version (which depends unnecessarily
on {name}`Classical.choice`).
-/

namespace GebLang.Category

open scoped CategoryTheory

namespace AdjunctionIso

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C]
variable {D : Type u₂} [CategoryTheory.Category.{v₂, u₂} D]
variable (F : C ⥤ D) (G : D ⥤ C)

/--
Isomorphism (in {lean}`Type (max u₁ u₂ v₁ v₂)`) of constructive and classical definitions
of adjunctions.
-/
@[expose]
public protected def iso :
    ConstructiveAdjunction.{v₁, v₂, u₁, u₂} F G ≅
    CategoryTheory.Adjunction.{v₁, v₂, u₁, u₂} F G where
  hom :=
    ↾(fun A ↦ ⟨A.unit, A.counit, A.left_triangle_components, A.right_triangle_components⟩)
  inv :=
    ↾(fun A ↦ ⟨A.unit, A.counit, A.left_triangle_components, A.right_triangle_components⟩)

end AdjunctionIso

end GebLang.Category
