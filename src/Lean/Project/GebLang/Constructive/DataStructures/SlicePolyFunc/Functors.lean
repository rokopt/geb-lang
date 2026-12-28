/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Functor
public import GebLang.Constructive.Category.TypeFam

/-!
# Slice polynomial functors

For an extensive reference on polynomial functors, see
[Polynomial Functors: A Mathematical Theory of Interaction][niu2023polynomial].

[niu2023polynomial]: https://arxiv.org/abs/2312.00990
-/

/-!
## Base change and adjoints induced by diagrams in {lean}`Type*`
-/

namespace GebLang.DataStructures.SlicePolyFunc

open scoped CategoryTheory
open CategoryTheory (Cat.of)
open GebLang.Category (ConstructiveFunctor.comp FamSl.Obj FamSl.Hom FamSl.comp)

universe u

namespace HomAdj

/--
The base-change functor across slices of {lean}`Type u` induced by a diagram
(comprising a pair of objects and a single morphism).
-/
@[expose]
public def bc {X Y : Type u} (f : Y ⟶ X) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A := A ∘ f
  map g y := g (f y)

/--
The dependent-sum functor across slices of {lean}`Type u` induced by a diagram
(comprising a pair of objects and a single morphism).
-/
@[expose]
public def ds {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A y := Σ x : { x' : X // f x' = y }, A x
  map g _ dsel := ⟨⟨dsel.1.val, dsel.1.property⟩, g dsel.1.val dsel.2⟩

/--
The dependent-product functor across slices of {lean}`Type u` induced by a diagram
(comprising a pair of objects and a single morphism).
-/
@[expose]
public def dp {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A y := (x : X) → f x = y → A x
  map g _ dpel x x_prop := g x <| dpel x x_prop

/--
Dependent product following base change -- the right-adjoint component of a
polynomial functor across slices of {lean}`Type u` induced by a diagram.
-/
@[expose]
public def ra {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (bc f) (dp g)

/--
Dependent sum following dependent product following base change --
the polynomial functor across slices of {lean}`Type u` induced by a diagram.
-/
@[expose]
public def pf {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
    FamSl.Obj W ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (ra f g) (ds h)

/-- Explicit form of {lean}`HomAdj.pf f g h`, for documentation and rewriting. -/
@[expose]
public def PFExplicit {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) : Type u :=
  Σ s : { s' : Y // h s' = z }, (d : X) → g d = s → A (f d)

/--
Proof that the "explicit form" {name}`HomAdj.PFExplicit` does equal
{lean}`HomAdj.pf f g h`'s object map.
-/
public theorem pf_obj_eq_pfExplicit {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) :
    (pf f g h).obj A z = PFExplicit f g h A z :=
  rfl

/-- Curried form of {lean}`HomAdj.pf f g h`. -/
public structure PFCurried {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) : Type u where
  /-- A choice of shape. -/
  s : Y
  /-- A proof that {name}`HomAdj.PFCurried.s` has the expected codomain. -/
  s_prop : h s = z
  /-- A morphism from the direction-type at the chosen shape to {name}`A`. -/
  m : (d : X) → (d_prop : g d = s) → A (f d)

/-- Curry {lean}`HomAdj.pf f g h`. -/
@[expose]
public def curryPF {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : FamSl.Hom ((pf f g h).obj A) (PFCurried f g h A) :=
  fun _ pfel ↦ { s := pfel.1.val, s_prop := pfel.1.property, m := pfel.2 }

/-- Uncurry {lean}`HomAdj.pf f g h`. -/
@[expose]
public def uncurryPF {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : FamSl.Hom (PFCurried f g h A) ((pf f g h).obj A) :=
  fun _ cel ↦ ⟨⟨cel.s, cel.s_prop⟩, cel.m⟩

/-- {lean}`HomAdj.pf f g h` and {name}`HomAdj.PFCurried` are object-wise isomorphic. -/
@[expose]
public def curryPFIso {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : (pf f g h).obj A ≅ PFCurried f g h A where
  hom := curryPF f g h A
  inv := uncurryPF f g h A

end HomAdj

/-!
## Base change and adjoints induced by {lean}`Type u` families
-/

namespace FamAdj

open GebLang.Category (ConstructiveFunctorCat.category FamSl.El FamSl.elProj
  FamSl.elSwap FamSl.ElSlOut FamSl.ElSlIn FamSl.ElOutIn FamSl.ElInOut)

/-- The base-change functor across slices of {lean}`Type u` induced by a type family. -/
@[expose]
public def bc {X : Type u} (Y : FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj (FamSl.El Y) :=
  HomAdj.bc FamSl.elProj

/-- The dependent-sum functor across slices of {lean}`Type u` induced by a type family. -/
@[expose]
public def ds {Y : Type u} (X : FamSl.Obj Y) : FamSl.Obj (FamSl.El X) ⥤ FamSl.Obj Y where
  obj A y := Σ x : X y, A ⟨y, x⟩
  map g y dsel := ⟨dsel.1, g ⟨y, dsel.1⟩ dsel.2⟩

/-- The dependent-product functor across slices of {lean}`Type u` induced by a type family. -/
@[expose]
public def dp {Y : Type u} (X : FamSl.Obj Y) : FamSl.Obj (FamSl.El X) ⥤ FamSl.Obj Y where
  obj A y := (x : X y) → A ⟨y, x⟩
  map g y dpel x := g ⟨y, x⟩ (dpel x)

/--
Dependent product following base change -- the right-adjoint component of a
polynomial functor across slices of {lean}`Type u` induced by type families.
-/
@[expose]
public def ra {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z where
  obj A z := FamSl.Hom (E z) A
  map g _ rael := FamSl.comp rael g

/--
Compose the isomorphism {name}`GebLang.Category.FamSl.elSwap` before {name}`FamAdj.dp`
to flip the parameters of the sigma type of the domain slice object, thus making it
match the codomain of the base change which, when composed before the composite,
produces the right-adjoint component of a polynomial functor.
-/
@[expose]
public def dpCompSwap {X Z : Type u} (E : Z → FamSl.Obj X) :
    FamSl.Obj (FamSl.ElInOut E) ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp
    (C := Cat.of (FamSl.Obj (FamSl.ElInOut E)))
    (D := Cat.of (FamSl.Obj (FamSl.ElOutIn E)))
    (E := Cat.of (FamSl.Obj Z))
    (FamSl.elSwap E)
    (dp (FamSl.ElSlOut E))

/--
Compose {name}`FamAdj.dp` and {name}`FamAdj.bc` (connected by an isomorphism of
{name}`GebLang.Category.FamSl.Obj` categories given by
{name}`GebLang.Category.FamSl.elSwap`).
-/
@[expose]
public def dpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp
    (C := Cat.of (FamSl.Obj X))
    (D := Cat.of (FamSl.Obj (FamSl.ElInOut E)))
    (E := Cat.of (FamSl.Obj Z))
    (bc (FamSl.ElSlIn E))
    (dpCompSwap E)

/--
{name}`FamAdj.ra` is (naturally isomorphic to) a composite of
{name}`FamAdj.dp` and {name}`FamAdj.bc` (connected by an isomorphism of
{name}`GebLang.Category.FamSl.Obj` categories given by
{name}`GebLang.Category.FamSl.elSwap`).
-/
@[expose]
public def raIsoDPCompBC {X Z : Type u} (E : Z → FamSl.Obj X) :
    @CategoryTheory.Iso (FamSl.Obj X ⥤ FamSl.Obj Z) ConstructiveFunctorCat.category
      (ra E) (dpCompBC E) where
  hom.app A z rael xd := rael xd.1 xd.2
  hom.naturality A B g := rfl
  inv.app A z dpbcel x d := dpbcel ⟨x, d⟩
  inv.naturality A B g := rfl

/--
Dependent sum following dependent product following base change --
the polynomial functor across slices of {lean}`Type u` induced by type families.
-/
@[expose]
public def pf {W Z : Type u} (Shape : FamSl.Obj Z) (Dir : FamSl.El Shape → FamSl.Obj W) :
    FamSl.Obj W ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (ra Dir) (ds Shape)

/-- Explicit form of {lean}`FamAdj.pf Shape Dir`, for documentation and rewriting. -/
@[expose]
public def PFExplicit {W Z : Type u} (Shape : FamSl.Obj Z) (Dir : FamSl.El Shape → FamSl.Obj W)
    (A : FamSl.Obj W) (z : Z) : Type u :=
  Σ s : Shape z, (w : W) → Dir ⟨z, s⟩ w → A w

/--
Proof that the "explicit form" {name}`FamAdj.PFExplicit` does equal
{lean}`FamAdj.pf Shape Dir`'s object map.
-/
public theorem pf_obj_eq_pfExplicit {W Z : Type u} (Shape : FamSl.Obj Z)
    (Dir : FamSl.El Shape → FamSl.Obj W) (A : FamSl.Obj W) (z : Z) :
    (pf Shape Dir).obj A z = PFExplicit Shape Dir A z :=
  rfl

end FamAdj

end GebLang.DataStructures.SlicePolyFunc
