/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! # Isomorphism of {name}`CategoryTheory.Adjunction` definitions

We show that our constructive definition of {name}`CategoryTheory.Adjunction`
is isomorphic to mathlib's version (which depends unnecessarily
on {name}`Classical.choice`).
-/

namespace GebLang.Category

open scoped CategoryTheory

namespace AdjunctionIso

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} {D : Type u₂}
variable [CCat : CategoryTheory.Category.{v₁, u₁} C]
variable [DCat : CategoryTheory.Category.{v₂, u₂} D]
variable (F : C ⥤ D) (G : D ⥤ C)

/-- Isomorphism (in {lean}`Type`) of constructive and classical definitions
of adjunctions.
-/
public def adjIso :
  ConstructiveAdjunction.{u₁, u₂, v₁, v₂} F G ≅
  CategoryTheory.Adjunction.{v₁, v₂, u₁, u₂} F G :=
    {
      hom :=
        ↾ (fun A ↦ ⟨ A.unit , A.counit , A.left_triangle_components, A.right_triangle_components ⟩)
      inv :=
        ↾ (fun A ↦ ⟨ A.unit , A.counit , A.left_triangle_components, A.right_triangle_components ⟩)
    }

end AdjunctionIso

end GebLang.Category
