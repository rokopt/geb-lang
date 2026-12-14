/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

/-! # Constructive {lit}`CategoryTheory.Grothendieck` definitions

Since mathlib's {lit}`CategoryTheory.Grothendieck` depends (unnecessarily) on
{lean}`Classical.choice`, we implement a definitionally-equal constructive version.
-/

universe u v u₂ v₂

namespace ConstructiveGrothendieck

open CategoryTheory
open ConstructiveCat

variable {C : Type u} [CCat : Category.{v, u} C]
variable
  (F :
    @CategoryTheory.Functor.{v, max u₂ v₂, u, max u₂ v₂ + 1} C CCat Cat.{v₂, u₂}
      ConstructiveCat.constructiveCategory.{u₂, v₂})

/-- Constructive version of mathlib's {lit}`CategoryTheory.Grothendieck`. -/
public structure Obj : Type (max u u₂) where
  /-- The underlying object in {lean}`C` -/
  base : C
  /-- The object in the fiber of the base object. -/
  fiber : F.obj base

end ConstructiveGrothendieck
