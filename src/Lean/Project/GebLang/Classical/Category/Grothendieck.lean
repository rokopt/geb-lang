/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Grothendieck
public import Mathlib.CategoryTheory.Grothendieck

/-! # Isomorphisms of {lit}`CategoryTheory.Grothendieck` definitions

We show that our constructive definition of {lit}`CategoryTheory.Grothendieck`
is isomorphic to mathlib's version (which depends unnecessarily
on {lean}`Classical.choice`).
-/

universe u v u₂ v₂

namespace GebLang.Classical.Category.GrothendieckIso

open CategoryTheory
open GebLang.Category

variable {C : Type u} [CCat : Category.{v, u} C]
variable
  (F :
    @CategoryTheory.Functor.{v, max u₂ v₂, u, max u₂ v₂ + 1} C CCat Cat.{v₂, u₂}
      ConstructiveCat.constructiveCategory.{u₂, v₂})

/-- Isomorphism (in {lean}`Type`) of constructive and classical definitions
of objects of Grothendieck constructions.
-/
public def grothendieckIso :
  ConstructiveGrothendieck.Obj.{u, v, u₂, v₂} F ≅
  CategoryTheory.Grothendieck.{u, v, u₂, v₂} F :=
    {
      hom := ↾ (fun G ↦ ⟨ G.base, G.fiber ⟩)
      inv := ↾ (fun G ↦ ⟨ G.base, G.fiber ⟩)
    }

end GebLang.Classical.Category.GrothendieckIso
