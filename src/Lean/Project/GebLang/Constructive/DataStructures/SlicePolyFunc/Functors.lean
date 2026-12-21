/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import Mathlib.Tactic.SetLike
public import GebLang.Constructive.Category.Cat
public import GebLang.Constructive.Category.Functor
public import GebLang.Constructive.Category.TypeFam

/-! # Slice polynomial functors

For an extensive reference on polynomial functors, see
[Polynomial Functors: A Mathematical Theory of Interaction][niu2023polynomial].

[niu2023polynomial]: https://arxiv.org/abs/2312.00990
-/

universe u

/-! ## Base change and adjoints induced by {lean}`Type` morphisms -/

namespace GebLang.Constructive.DataStructures.SlicePolyFunc.HomAdj

open CategoryTheory
open GebLang.Constructive.Category.ConstructiveCat
open GebLang.Constructive.Category.TypeFam

/-- The object-map component of the base-change functor across
slices of {lean}`Type` induced by a morphism.
-/
@[expose]
public def BC.Obj {X Y : Type u} (f : Y ⟶ X) : FamSl.Obj X → FamSl.Obj Y :=
  fun A y ↦ A (f y)

/-- The morphism-map component of the base-change functor across
slices of {lean}`Type` induced by a morphism.
-/
public def BC.map {X Y : Type u} (f : Y ⟶ X) {A B : FamSl.Obj X} :
  (A ⟶ B) → (BC.Obj f A ⟶ BC.Obj f B) :=
    fun g q ↦ g (f q)

/-- Functoriality of {lean}`BC.map`. -/
public def bcFunc {X Y : Type u} (f : Y ⟶ X) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj := BC.Obj f
  map := BC.map f

/-- Identity law for {lean}`BC.map`. -/
public theorem BC.map_id {X Y : Type u} (f : Y ⟶ X) :
  ∀ (A : FamSl.Obj X), BC.map f (𝟙 A) = 𝟙 (BC.Obj f A) :=
    CategoryTheory.Functor.map_id (bcFunc f)

/-- Composition law for {lean}`BC.map`. -/
public theorem BC.map_comp {X Y : Type u} (f : Y ⟶ X) {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C), BC.map f (g ≫ h) = BC.map f g ≫ BC.map f h :=
    CategoryTheory.Functor.map_comp (bcFunc f)

/-- The object-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a morphism.
-/
@[expose]
public def DS.Obj {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X → FamSl.Obj Y :=
  fun A y ↦ Σ (x : { x' : X // f x' = y }), A x

/-- The morphism-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a morphism.
-/
public def DS.map {X Y : Type u} (f : X ⟶ Y) {A B : FamSl.Obj X} :
  (A ⟶ B) → (DS.Obj f A ⟶ DS.Obj f B) :=
    fun g _ a ↦ ⟨ ⟨ a.1.val , a.1.property ⟩ , g a.1.val a.2 ⟩

/-- Functoriality of {lean}`DS.map`. -/
public def dsFunc {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj := DS.Obj f
  map := DS.map f

/-- Identity law for {lean}`DS.map`. -/
public theorem DS.map_id {X Y : Type u} (f : X ⟶ Y) :
  ∀ (A : FamSl.Obj X), DS.map f (𝟙 A) = 𝟙 (DS.Obj f A) :=
    CategoryTheory.Functor.map_id (dsFunc f)

/-- Composition law for {lean}`DS.map`. -/
public theorem DS.map_comp {X Y : Type u} (f : X ⟶ Y) {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C), DS.map f (g ≫ h) = DS.map f g ≫ DS.map f h :=
    CategoryTheory.Functor.map_comp (dsFunc f)

/-- The object-map component of the dependent-product functor across
slices of {lean}`Type u` induced by a morphism.
-/
@[expose]
public def DP.Obj {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X → FamSl.Obj Y :=
  fun A y ↦ (x : X) → f x = y → A x

/-- The morphism-map component of the dependent-product functor across
slices of {lean}`Type` induced by a morphism.
-/
public def DP.map {X Y : Type u} (f : X ⟶ Y) {A B : FamSl.Obj X} :
  (A ⟶ B) → (DP.Obj f A ⟶ DP.Obj f B) :=
    fun g _ a x in_image ↦ g x <| a x in_image

/-- Functoriality of {lean}`DP.map`. -/
public def dpFunc {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj := DP.Obj f
  map := DP.map f

/-- Identity law for {lean}`DP.map`. -/
public theorem DP.map_id {X Y : Type u} (f : X ⟶ Y) :
  ∀ (A : FamSl.Obj X), DP.map f (𝟙 A) = 𝟙 (DP.Obj f A) :=
    CategoryTheory.Functor.map_id (dpFunc f)

/-- Composition law for {lean}`DP.map`. -/
public theorem DP.map_comp {X Y : Type u} (f : X ⟶ Y) {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C), DP.map f (g ≫ h) = DP.map f g ≫ DP.map f h :=
    CategoryTheory.Functor.map_comp (dpFunc f)

/-- Dependent product following base change -- the object-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by morphisms. -/
@[expose]
public def RA.Obj {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) :
  FamSl.Obj X → FamSl.Obj Z :=
    DP.Obj g ∘ BC.Obj f

/-- Dependent product following base change -- the morphism-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by morphisms. -/
public def RA.map {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) {A B : FamSl.Obj X} :
  (A ⟶ B) → (RA.Obj f g A ⟶ RA.Obj f g B) :=
    DP.map (X := Y) (Y := Z) (A := BC.Obj f A) (B := BC.Obj f B) g ∘
    BC.map (X := X) (Y := Y) (A := A) (B := B) f

/-- Functoriality of {lean}`RA.map`. -/
public def raFunc {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) : FamSl.Obj X ⥤ FamSl.Obj Z where
  obj := RA.Obj f g
  map := RA.map f g

/-- Identity law for {lean}`RA.map`. -/
public theorem RA.map_id {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) :
  ∀ (A : FamSl.Obj X), RA.map f g (𝟙 A) = 𝟙 (RA.Obj f g A) :=
    CategoryTheory.Functor.map_id (raFunc f g)

/-- Composition law for {lean}`RA.map`. -/
public theorem RA.map_comp {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) {A B C : FamSl.Obj X} :
  ∀ (h : A ⟶ B) (j : B ⟶ C), RA.map f g (h ≫ j) = RA.map f g h ≫ RA.map f g j :=
    CategoryTheory.Functor.map_comp (raFunc f g)

/-- Dependent sum following dependent product following base change --
the object-map component of the polynomial functor across slices of {lean}`Type`
induced by morphisms. -/
@[expose]
public def PF.Obj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
  FamSl.Obj W → FamSl.Obj Z :=
    DS.Obj h ∘ RA.Obj f g

/-- Dependent sum following dependent product following base change --
the morphism-map component of the polynomial functor across slices of {lean}`Type`
induced by morphisms. -/
public def PF.map {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  {A B : FamSl.Obj W} : (A ⟶ B) → (PF.Obj f g h A ⟶ PF.Obj f g h B) :=
    DS.map (X := Y) (Y := Z) (A := RA.Obj f g A) (B := RA.Obj f g B) h ∘
    RA.map (X := W) (Y := X) (Z := Y) f g

/-- Functoriality of {lean}`PF.map`. -/
public def pfFunc {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
  FamSl.Obj W ⥤ FamSl.Obj Z where
    obj := PF.Obj f g h
    map := PF.map f g h

/-- Identity law for {lean}`PF.map`. -/
public theorem PF.map_id {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
  ∀ (A : FamSl.Obj W), PF.map f g h (𝟙 A) = 𝟙 (PF.Obj f g h A) :=
    CategoryTheory.Functor.map_id (pfFunc f g h)

/-- Composition law for {lean}`PF.map`. -/
public theorem PF.map_comp {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  {A B C : FamSl.Obj W} :
    ∀ (j : A ⟶ B) (k : B ⟶ C), PF.map f g h (j ≫ k) = PF.map f g h j ≫ PF.map f g h k :=
      CategoryTheory.Functor.map_comp (pfFunc f g h)

/-- Explicit form of {lean}`PF.Obj`, for documentation and rewriting. -/
public theorem PF.obj_eq {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) (z : Z) :
    PF.Obj (W := W) (X := X) (Y := Y) (Z := Z) f g h A z =
    Σ s : { s' : Y // h s' = z },
      ((d : X) → g d = s → A (f d))
        :=
    rfl

/-- Curried form of {lean}`PF.Obj`. -/
public structure PF.Cobj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) (z : Z) : Type u where
    /-- A choice of shape. -/
    pfs : Y
    /-- A proof that {lean}`Cobj.pfs` has the expected codomain. -/
    pfs_prop : h pfs = z
    /-- An assignment of a domain element to each direction at the chosen shape. -/
    pfd :
      (d : X) → (dir_prop : g d = pfs) →
      A (f d)

/-- Curry {lean}`PF.Obj`. -/
public def PF.curryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) : FamSl.Hom (PF.Obj f g h A) (PF.Cobj f g h A) :=
    fun _ el ↦ { pfs := el.1.val , pfs_prop := el.1.property , pfd := el.2 }

/-- Uncurry {lean}`PF.Obj`. -/
public def PF.uncurryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) : FamSl.Hom (X := Z) (PF.Cobj f g h A) (PF.Obj f g h A) :=
    fun _ el ↦ ⟨ ⟨ el.pfs, el.pfs_prop ⟩ , el.pfd ⟩

/-- {lean}`PF.Obj` and {lean}`PF.Cobj` are isomorphic. -/
public def PF.curryObjIso {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) : Iso (C := FamSl.Obj Z) (PF.Obj f g h A) (PF.Cobj f g h A) :=
    {
      hom := PF.curryObj f g h A
      inv := PF.uncurryObj f g h A
    }

end GebLang.Constructive.DataStructures.SlicePolyFunc.HomAdj

/-! ## Base change and adjoints induced by {lean}`Type` families -/

namespace GebLang.Constructive.DataStructures.SlicePolyFunc.FamAdj

open CategoryTheory
open GebLang.Constructive.Category
open GebLang.Constructive.Category.TypeFam
open GebLang.Constructive.Category
open GebLang.Constructive.Category.ConstructiveFunctorCat
open Sigma

/-- Shorthand for spelled-out {lit}`Σ` -- the category of elements of
a type family viewed as a presheaf over the underlying type viewed as
a discrete category. -/
@[expose]
public def FamEl {X : Type u} : FamSl.Obj.{u} X → Type u := Sigma

/-- First projection of {lean}`FamEl`. -/
public def fe1 {X : Type u} {Y : FamSl.Obj.{u} X} : FamEl Y ⟶ X := TypeCat.ofHom fst

/-- Swap between representations of a parameterized {lean}`FamSl.Obj` as
a {lean}`FamSl.Obj` of a dependent-sum type. -/
@[expose]
public def famElSwap {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x)) ⥤
  FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)) :=
    {
      obj := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
      map := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
    }

/-- Invert {lean}`famElSwap`. -/
@[expose]
public def famElSwapInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)) ⥤
  FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x)) :=
    {
      obj := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
      map := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
    }

/-- {lean}`famElSwap` as a morphism in the category of categories. -/
public def famElSwapIsoHom {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))) ⟶
  Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x))) :=
    Functor.toCatHom <| famElSwap E

/-- {lean}`famElSwapInv` as a morphism in the category of categories. -/
public def famElSwapIsoInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x))) ⟶
  Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))) :=
    Functor.toCatHom <| famElSwapInv E

/-- {lean}`famElSwap` and {lean}`famElSwapInv` form an isomorphism in {lean}`Cat`. -/
public def famElSwapIso {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  @CategoryTheory.Iso Cat ConstructiveCat.constructiveCategory
    (Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))))
    (Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)))) :=
    {
      hom := famElSwapIsoHom E
      inv := famElSwapIsoInv E
    }

/-- The object-map component of the base-change functor across
slices of {lean}`Type` induced by a type family.
-/
@[expose]
public def BC.Obj (X : Type u) (Y : FamSl.Obj.{u} X) :
  FamSl.Obj.{u} X → FamSl.Obj.{u} (FamEl Y) :=
    HomAdj.BC.Obj (X := X) (Y := FamEl Y) fe1

/-- The morphism-map component of the base-change functor across
slices of {lean}`Type` induced by a morphism.
-/
public def BC.map {X : Type u} {Y : FamSl.Obj X} {A B : FamSl.Obj X} :
  (A ⟶ B) → (BC.Obj X Y A ⟶ BC.Obj X Y B) :=
    HomAdj.BC.map (X := X) (Y := FamEl Y) fe1

/-- Functoriality of {lean}`BC.map`. -/
@[expose]
public def bcFunc (X : Type u) (Y : FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj (FamEl Y) where
  obj := BC.Obj X Y
  map := BC.map (X := X) (Y := Y)

/-- Identity law for {lean}`BC.map`. -/
public theorem BC.map_id (X : Type u) (Y : FamSl.Obj.{u} X) :
  ∀ (A : FamSl.Obj X), BC.map (X := X) (Y := Y) (𝟙 A) = 𝟙 (BC.Obj X Y A) :=
    CategoryTheory.Functor.map_id (bcFunc X Y)

/-- Composition law for {lean}`BC.map`. -/
public theorem BC.map_comp {X : Type u} {Y : FamSl.Obj.{u} X} {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C),
    BC.map (X := X) (Y := Y) (g ≫ h) = BC.map g ≫ BC.map h :=
      CategoryTheory.Functor.map_comp (bcFunc X Y)

/-- The object-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a morphism.
-/
@[expose]
public def DS.Obj (Y : Type u) (X : FamSl.Obj.{u} Y) : FamSl.Obj (FamEl X) → FamSl.Obj Y :=
  fun A y ↦ Σ x : X y, A ⟨ y , x ⟩

/-- The morphism-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a morphism.
-/
public def DS.map {Y : Type u} {X : FamSl.Obj.{u} Y} {A B : FamSl.Obj (FamEl X)} :
  (A ⟶ B) → (DS.Obj Y X A ⟶ DS.Obj Y X B) :=
    fun g y a ↦ ⟨ a.1 , g ⟨ y, a.1 ⟩ a.2 ⟩

/-- Functoriality of {lean}`DS.map`. -/
public def dsFunc (Y : Type u) (X : FamSl.Obj Y) : FamSl.Obj (FamEl X) ⥤ FamSl.Obj Y where
  obj := DS.Obj Y X
  map := DS.map (Y := Y) (X := X)

/-- Identity law for {lean}`DS.map`. -/
public theorem DS.map_id (Y : Type u) (X : FamSl.Obj.{u} Y) :
  ∀ (A : FamSl.Obj (FamEl X)), DS.map (X := X) (Y := Y) (𝟙 A) = 𝟙 (DS.Obj Y X A) :=
    CategoryTheory.Functor.map_id (dsFunc Y X)

/-- Composition law for {lean}`DS.map`. -/
public theorem DS.map_comp {Y : Type u} {X : FamSl.Obj.{u} Y} {A B C : FamSl.Obj (FamEl X)} :
  ∀ (g : A ⟶ B) (h : B ⟶ C),
    DS.map (X := X) (Y := Y) (g ≫ h) = DS.map g ≫ DS.map h :=
      CategoryTheory.Functor.map_comp (dsFunc Y X)

/-- The object-map component of the dependent-product functor across
slices of {lean}`Type u` induced by a morphism.
-/
@[expose]
public def DP.Obj (Y : Type u) (X : FamSl.Obj.{u} Y) : FamSl.Obj (FamEl X) → FamSl.Obj Y :=
  fun A y ↦ (x : X y) → A ⟨ y, x ⟩

/-- The morphism-map component of the dependent-product functor across
slices of {lean}`Type` induced by a morphism.
-/
@[expose]
public def DP.map {Y : Type u} {X : FamSl.Obj.{u} Y} {A B : FamSl.Obj (FamEl X)} :
  (A ⟶ B) → (DP.Obj Y X A ⟶ DP.Obj Y X B) :=
    fun g y a x ↦ g ⟨ y, x ⟩ (a x)

/-- Functoriality of {lean}`DP.map`. -/
@[expose]
public def dpFunc (Y : Type u) (X : FamSl.Obj Y) : FamSl.Obj (FamEl X) ⥤ FamSl.Obj Y where
  obj := DP.Obj Y X
  map := DP.map (Y := Y) (X := X)

/-- Identity law for {lean}`DP.map`. -/
public theorem DP.map_id (Y : Type u) (X : FamSl.Obj.{u} Y) :
  ∀ (A : FamSl.Obj (FamEl X)), DP.map (X := X) (Y := Y) (𝟙 A) = 𝟙 (DP.Obj Y X A) :=
    CategoryTheory.Functor.map_id (dpFunc Y X)

/-- Composition law for {lean}`DP.map`. -/
public theorem DP.map_comp {Y : Type u} {X : FamSl.Obj.{u} Y} {A B C : FamSl.Obj (FamEl X)} :
  ∀ (g : A ⟶ B) (h : B ⟶ C),
    DP.map (X := X) (Y := Y) (g ≫ h) = DP.map g ≫ DP.map h :=
      CategoryTheory.Functor.map_comp (dpFunc Y X)

/-- Dependent product following base change -- the object-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by type families. -/
@[expose]
public def RA.Obj {X Z : Type u} (E : Z → FamSl.Obj X) :
  FamSl.Obj X → FamSl.Obj Z :=
    fun A z ↦ (x : X) → E z x → A x

/-- Dependent product following base change -- the morphism-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by type families. -/
@[expose]
public def RA.map {X Z : Type u} (E : Z → FamSl.Obj X)
  {A B : FamSl.Obj X} :
    (A ⟶ B) → (RA.Obj E A ⟶ RA.Obj E B) :=
      fun f _ a x ↦ f x ∘ a x

/-- Functoriality of {lean}`RA.map`. -/
@[expose]
public def raFunc {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z where
  obj := RA.Obj E
  map := RA.map E

/-- Identity law for {lean}`RA.map`. -/
public theorem RA.map_id {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  ∀ (A : FamSl.Obj X), RA.map E (𝟙 A) = 𝟙 (RA.Obj E A) :=
    CategoryTheory.Functor.map_id (raFunc E)

/-- Composition law for {lean}`RA.map`. -/
public theorem RA.map_comp {X Z : Type u} {E : Z → FamSl.Obj.{u} X} {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C),
    RA.map E (g ≫ h) = RA.map E g ≫ RA.map E h :=
      CategoryTheory.Functor.map_comp (raFunc E)

/-- Compose {lean}`dpFunc` and {lean}`bcFunc` (connected by an isomorphism of
{lean}`FamSl.Obj` categories given by {lean}`famElSwap`). -/
@[expose]
public def dpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z :=
  ConstructiveCat.fcomp
    (C := Cat.of (FamSl.Obj X))
    (D := Cat.of (FamSl.Obj (FamEl fun x ↦ (z : Z) × E z x)))
    (E := Cat.of (FamSl.Obj Z))
    (bcFunc X (fun x ↦ Σ z : Z, E z x))
  <| ConstructiveCat.fcomp
    (C := Cat.of (FamSl.Obj (FamEl fun x ↦ (z : Z) × E z x)))
    (D := Cat.of (FamSl.Obj (FamEl fun z ↦ (x : X) × E z x)))
    (famElSwap E)
    (dpFunc Z (fun z ↦ Σ x : X, E z x))

/-- {lean}`raFunc` is (naturally isomorphic to) a composite of
{lean}`dpFunc` and {lean}`bcFunc` (connected by an isomorphism of
{lean}`FamSl.Obj` categories given by {lean}`famElSwap`). -/
public def raIsodpCompBC {X Z : Type u} (E : Z → FamSl.Obj X) :
  @CategoryTheory.Iso (FamSl.Obj X ⥤ FamSl.Obj Z) ConstructiveFunctorCat.constructiveCategory
    (raFunc (X := X) (Z := Z) E) (dpCompBC (X := X) (Z := Z) E) :=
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
    DS.Obj Z T1 ∘ RA.Obj E_T

/-- Dependent sum following dependent product following base change --
the morphism-map component of the polynomial functor across slices of {lean}`Type`
induced by type families. -/
public def PF.map {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W)
  {A B : FamSl.Obj W} : (A ⟶ B) → (PF.Obj T1 E_T A ⟶ PF.Obj T1 E_T B) :=
    DS.map (Y := Z) (X := T1) ∘ RA.map (X := W) (Z := FamEl T1) E_T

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

end GebLang.Constructive.DataStructures.SlicePolyFunc.FamAdj
