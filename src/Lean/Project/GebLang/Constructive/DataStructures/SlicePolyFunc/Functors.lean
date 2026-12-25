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
## Base change and adjoints induced by {lean}`Type` morphisms
-/

namespace GebLang.DataStructures.SlicePolyFunc

open scoped CategoryTheory
open CategoryTheory (Cat.of)
open GebLang.Category (ConstructiveFunctor.comp)
open GebLang.Category.TypeFam (FamSl.Obj FamSl.Hom)

universe u

namespace HomAdj

/-- The base-change functor across slices of {lean}`Type` induced by a morphism. -/
@[expose]
public def bc {X Y : Type u} (f : Y ⟶ X) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A := A ∘ f
  map g q := g (f q)

/-- The dependent-sum functor across slices of {lean}`Type` induced by a morphism. -/
@[expose]
public def ds {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A y := Σ (x : { x' : X // f x' = y }), A x
  map g _ a := ⟨⟨a.1.val, a.1.property⟩, g a.1.val a.2⟩

/-- The dependent-product functor across slices of {lean}`Type` induced by a morphism. -/
@[expose]
public def dp {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A y := (x : X) → f x = y → A x
  map g _ a x in_image := g x <| a x in_image

/--
Dependent product following base change -- the right-adjoint component of a
polynomial functor across slices of {lean}`Type` induced by morphisms.
-/
@[expose]
public def ra {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (bc f) (dp g)

/--
Dependent sum following dependent product following base change --
the polynomial functor across slices of {lean}`Type` induced by morphisms.
-/
@[expose]
public def pf {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
    FamSl.Obj W ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (ra f g) (ds h)

/-- Explicit form of {lean}`(pf f g h).obj`, for documentation and rewriting. -/
@[expose]
public def PfExplicit {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) : Type u :=
  Σ s : { s' : Y // h s' = z }, ((d : X) → g d = s → A (f d))

/-- Proof that the "explicit form" {name}`PfExplicit` does equal {lean}`(pf f g h).obj`. -/
public theorem pf_obj_eq_pfExplicit {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) :
    (pf f g h).obj A z = PfExplicit f g h A z :=
  rfl

/-- Curried form of {lean}`(pf f g h).obj`. -/
public structure Cobj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) : Type u where
  /-- A choice of shape. -/
  pfs : Y
  /-- A proof that {name}`Cobj.pfs` has the expected codomain. -/
  pfs_prop : h pfs = z
  /-- An assignment of a domain element to each direction at the chosen shape. -/
  pfd : (d : X) → (dir_prop : g d = pfs) → A (f d)

/-- Curry {lean}`(pf f g h).obj`. -/
@[expose]
public def curryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : FamSl.Hom ((pf f g h).obj A) (Cobj f g h A) :=
  fun _ el ↦ { pfs := el.1.val, pfs_prop := el.1.property, pfd := el.2 }

/-- Uncurry {lean}`(pf f g h).obj`. -/
@[expose]
public def uncurryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : FamSl.Hom (X := Z) (Cobj f g h A) ((pf f g h).obj A) :=
  fun _ el ↦ ⟨⟨el.pfs, el.pfs_prop⟩, el.pfd⟩

/-- {lean}`(pf f g h).obj` and {name}`Cobj` are isomorphic. -/
@[expose]
public def curryObjIso {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : (pf f g h).obj A ≅ Cobj f g h A where
  hom := curryObj f g h A
  inv := uncurryObj f g h A

end HomAdj

/-!
## Base change and adjoints induced by {lean}`Type` families
-/

namespace FamAdj

open GebLang.Category (ConstructiveFunctorCat.category)
open GebLang.Category.TypeFam (FamSl.FamEl FamSl.fe1 FamSl.famElSwap FamSl.FamSl1 FamSl.FamSl2
  FamSl.FamEl1 FamSl.FamEl2)

/-- The base-change functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def bc {X : Type u} (Y : FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj (FamSl.FamEl Y) :=
  HomAdj.bc (FamSl.fe1 (X := X) (Y := Y))

/-- The dependent-sum functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def ds {Y : Type u} (X : FamSl.Obj Y) : FamSl.Obj (FamSl.FamEl X) ⥤ FamSl.Obj Y where
  obj A y := Σ x : X y, A ⟨y, x⟩
  map g y a := ⟨a.1, g ⟨y, a.1⟩ a.2⟩

/-- The dependent-product functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def dp {Y : Type u} (X : FamSl.Obj Y) : FamSl.Obj (FamSl.FamEl X) ⥤ FamSl.Obj Y where
  obj A y := (x : X y) → A ⟨y, x⟩
  map g y a x := g ⟨y, x⟩ (a x)

/--
Dependent product following base change -- the right-adjoint component of a
polynomial functor across slices of {lean}`Type` induced by type families.
-/
@[expose]
public def ra {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z where
  obj A z := (x : X) → E z x → A x
  map f _ a x := f x ∘ a x

/--
Compose the isomorphism {name}`FamSl.famElSwap` before {name}`dp` to flip the
parameters of the sigma type of the domain slice object, thus making it match
the codomain of the base change which, when composed before the composite,
produces the right-adjoint component of a polynomial functor.
-/
@[expose]
public def dpCompSwap {X Z : Type u} (E : Z → FamSl.Obj X) :
    FamSl.Obj (FamSl.FamEl2 E) ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp
    (C := Cat.of (FamSl.Obj (FamSl.FamEl2 E)))
    (D := Cat.of (FamSl.Obj (FamSl.FamEl1 E)))
    (E := Cat.of (FamSl.Obj Z))
    (FamSl.famElSwap E)
    (dp (FamSl.FamSl1 E))

/--
Compose {name}`dp` and {name}`bc` (connected by an isomorphism of
{name}`FamSl.Obj` categories given by {name}`FamSl.famElSwap`).
-/
@[expose]
public def dpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp
    (C := Cat.of (FamSl.Obj X))
    (D := Cat.of (FamSl.Obj (FamSl.FamEl2 E)))
    (E := Cat.of (FamSl.Obj Z))
    (bc (FamSl.FamSl2 E))
    (dpCompSwap (X := X) (Z := Z) E)

/--
{name}`ra` is (naturally isomorphic to) a composite of
{name}`dp` and {name}`bc` (connected by an isomorphism of
{name}`FamSl.Obj` categories given by {name}`FamSl.famElSwap`).
-/
@[expose]
public def raIsoDpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) :
    @CategoryTheory.Iso (FamSl.Obj X ⥤ FamSl.Obj Z) ConstructiveFunctorCat.category
      (ra (X := X) (Z := Z) E) (dpCompBC (X := X) (Z := Z) E) where
  hom.app A z f e := f e.1 e.2
  hom.naturality A B f := rfl
  inv.app A z f x e := f ⟨x, e⟩
  inv.naturality A B f := rfl

/--
Dependent sum following dependent product following base change --
the polynomial functor across slices of {lean}`Type` induced by type families.
-/
@[expose]
public def pf {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamSl.FamEl T1 → FamSl.Obj W) :
    FamSl.Obj W ⥤ FamSl.Obj Z :=
  ConstructiveFunctor.comp (ra E_T) (ds T1)

/-- Explicit form of {lean}`(pf T1 E_T).obj`, for documentation and rewriting. -/
@[expose]
public def PfExplicit {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamSl.FamEl T1 → FamSl.Obj W)
    (A : FamSl.Obj W) (z : Z) : Type u :=
  Σ s : T1 z, (w : W) → E_T ⟨z, s⟩ w → A w

/-- Proof that the "explicit form" {name}`PfExplicit` does equal {lean}`(pf T1 E_T).obj`. -/
public theorem pf_obj_eq_pfExplicit {W Z : Type u} (T1 : FamSl.Obj Z)
    (E_T : FamSl.FamEl T1 → FamSl.Obj W) (A : FamSl.Obj W) (z : Z) :
    (pf T1 E_T).obj A z = PfExplicit T1 E_T A z :=
  rfl

end FamAdj

end GebLang.DataStructures.SlicePolyFunc
