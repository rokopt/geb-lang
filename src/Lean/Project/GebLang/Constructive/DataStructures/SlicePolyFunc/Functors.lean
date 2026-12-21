/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import Mathlib.Tactic.SetLike
public import GebLang.Constructive.Category.Functor
public import GebLang.Constructive.Category.TypeFam

/-! # Slice polynomial functors

For an extensive reference on polynomial functors, see
[Polynomial Functors: A Mathematical Theory of Interaction][niu2023polynomial].

[niu2023polynomial]: https://arxiv.org/abs/2312.00990
-/

/-! ## Base change and adjoints induced by {lean}`Type` morphisms -/

namespace GebLang.DataStructures.SlicePolyFunc

open CategoryTheory
open GebLang.Category.ConstructiveFunctorComp renaming comp → fcomp
open GebLang.Category.ConstructiveCat
open GebLang.Category.TypeFam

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
  map g _ a := ⟨ ⟨ a.1.val , a.1.property ⟩ , g a.1.val a.2 ⟩

/-- The dependent-product functor across slices of {lean}`Type` induced by a morphism. -/
@[expose]
public def dp {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj A y := (x : X) → f x = y → A x
  map g _ a x in_image := g x <| a x in_image

/-- Dependent product following base change -- the right-adjoint component of a
polynomial functor across slices of {lean}`Type` induced by morphisms. -/
@[expose]
public def ra {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  fcomp (bc f) (dp g)

/-- Dependent sum following dependent product following base change --
the polynomial functor across slices of {lean}`Type` induced by morphisms. -/
@[expose]
public def pf {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
    FamSl.Obj W ⥤ FamSl.Obj Z :=
  fcomp (ra f g) (ds h)

/-- Explicit form of {lean}`(pf f g h).obj`, for documentation and rewriting. -/
public theorem PF.obj_eq {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) :
        (pf f g h).obj A z =
        Σ s : { s' : Y // h s' = z }, ((d : X) → g d = s → A (f d)) :=
  rfl

/-- Curried form of {lean}`(pf f g h).obj`. -/
public structure PF.Cobj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) (z : Z) : Type u where
  /-- A choice of shape. -/
  pfs : Y
  /-- A proof that {lean}`Cobj.pfs` has the expected codomain. -/
  pfs_prop : h pfs = z
  /-- An assignment of a domain element to each direction at the chosen shape. -/
  pfd : (d : X) → (dir_prop : g d = pfs) → A (f d)

/-- Curry {lean}`(pf f g h).obj`. -/
public def PF.curryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) : FamSl.Hom ((pf f g h).obj A) (PF.Cobj f g h A) :=
    fun _ el ↦ { pfs := el.1.val , pfs_prop := el.1.property , pfd := el.2 }

/-- Uncurry {lean}`(pf f g h).obj`. -/
public def PF.uncurryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : FamSl.Hom (X := Z) (PF.Cobj f g h A) ((pf f g h).obj A) :=
  fun _ el ↦ ⟨ ⟨ el.pfs, el.pfs_prop ⟩ , el.pfd ⟩

/-- {lean}`(pf f g h).obj` and {lean}`PF.Cobj` are isomorphic. -/
public def PF.curryObjIso {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : FamSl.Obj W) : Iso (C := FamSl.Obj Z) ((pf f g h).obj A) (PF.Cobj f g h A) :=
  {
    hom := PF.curryObj f g h A
    inv := PF.uncurryObj f g h A
  }

end HomAdj

/-! ## Base change and adjoints induced by {lean}`Type` families -/

namespace FamAdj

open GebLang.Category.ConstructiveFunctorCat
open GebLang.Category.TypeFam.FamSl.FamElCat

/-- The base-change functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def bc (X : Type u) (Y : FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj (FamEl Y) :=
  HomAdj.bc (fe1 (X := X) (Y := Y))

/-- The dependent-sum functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def ds (Y : Type u) (X : FamSl.Obj Y) : FamSl.Obj (FamEl X) ⥤ FamSl.Obj Y where
  obj A y := Σ x : X y, A ⟨ y , x ⟩
  map g y a := ⟨ a.1 , g ⟨ y, a.1 ⟩ a.2 ⟩

/-- The dependent-product functor across slices of {lean}`Type` induced by a type family. -/
@[expose]
public def dp (Y : Type u) (X : FamSl.Obj Y) : FamSl.Obj (FamEl X) ⥤ FamSl.Obj Y where
  obj A y := (x : X y) → A ⟨ y, x ⟩
  map g y a x := g ⟨ y, x ⟩ (a x)

/-- Dependent product following base change -- the right-adjoint component of a
polynomial functor across slices of {lean}`Type` induced by type families. -/
@[expose]
public def ra {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z where
  obj A z := (x : X) → E z x → A x
  map f _ a x := f x ∘ a x

/-- Compose {lean}`dp` and {lean}`bc` (connected by an isomorphism of
{lean}`FamSl.Obj` categories given by {lean}`famElSwap`). -/
@[expose]
public def dpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  fcomp
    (C := Cat.of (FamSl.Obj X))
    (D := Cat.of (FamSl.Obj (FamEl fun x ↦ (z : Z) × E z x)))
    (E := Cat.of (FamSl.Obj Z))
    (bc X (fun x ↦ Σ z : Z, E z x))
  <| fcomp
    (C := Cat.of (FamSl.Obj (FamEl fun x ↦ (z : Z) × E z x)))
    (D := Cat.of (FamSl.Obj (FamEl fun z ↦ (x : X) × E z x)))
    (E := Cat.of (FamSl.Obj Z))
    (famElSwap E)
    (dp Z (fun z ↦ Σ x : X, E z x))

/-- {lean}`ra` is (naturally isomorphic to) a composite of
{lean}`dp` and {lean}`bc` (connected by an isomorphism of
{lean}`FamSl.Obj` categories given by {lean}`famElSwap`). -/
public def raIsodpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) :
  @CategoryTheory.Iso (FamSl.Obj X ⥤ FamSl.Obj Z) constructiveFunctorCat
    (ra (X := X) (Z := Z) E) (dpCompBC (X := X) (Z := Z) E) :=
    {
      hom := {
        app A z f e := f e.1 e.2
        naturality A B f := rfl
      }
      inv := {
        app A z f x e := f ⟨ x , e ⟩
        naturality A B f := rfl
      }
    }

/-- Dependent sum following dependent product following base change --
the object-map component of the polynomial functor across slices of {lean}`Type`
induced by type families. -/
@[expose]
public def PF.Obj {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W) :
  FamSl.Obj W → FamSl.Obj Z :=
    (ds Z T1).obj ∘ (ra E_T).obj

/-- Dependent sum following dependent product following base change --
the morphism-map component of the polynomial functor across slices of {lean}`Type`
induced by type families. -/
public def PF.map {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W)
  {A B : FamSl.Obj W} : (A ⟶ B) → (PF.Obj T1 E_T A ⟶ PF.Obj T1 E_T B) :=
    (ds Z T1).map ∘ (ra E_T).map

/-- Functoriality of {lean}`PF.map`. -/
public def pfFunc {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W) :
  FamSl.Obj W ⥤ FamSl.Obj Z where
    obj := PF.Obj T1 E_T
    map := PF.map T1 E_T

/-- Identity law for {lean}`PF.map`. -/
public theorem PF.map_id {W Z : Type u} {T1 : FamSl.Obj Z} (E_T : FamEl T1 → FamSl.Obj.{u} W) :
  ∀ (A : FamSl.Obj W), PF.map T1 E_T (𝟙 A) = 𝟙 (PF.Obj T1 E_T A) :=
    CategoryTheory.Functor.map_id (pfFunc T1 E_T)

/-- Composition law for {lean}`PF.map`. -/
public theorem PF.map_comp {W Z : Type u} {T1 : FamSl.Obj Z} {E_T : FamEl T1 → FamSl.Obj.{u} W}
  {A B C : FamSl.Obj W} :
    ∀ (g : A ⟶ B) (h : B ⟶ C),
      PF.map T1 E_T (g ≫ h) = PF.map T1 E_T g ≫ PF.map T1 E_T h :=
        CategoryTheory.Functor.map_comp (pfFunc T1 E_T)

/-- Explicit form of {lean}`PF.Obj`, for documentation and rewriting. -/
public theorem PF.obj_eq {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W)
  (A : FamSl.Obj W) (z : Z) :
    PF.Obj (W := W) (Z := Z) T1 E_T A z =
    Σ s : T1 z, (w : W) → E_T ⟨ z, s ⟩ w → A w :=
      rfl

end FamAdj

end GebLang.DataStructures.SlicePolyFunc
