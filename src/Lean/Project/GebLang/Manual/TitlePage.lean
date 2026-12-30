/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import GebLang.Manual.Constructive
import GebLang.Manual.DataStructures
import GebLang.Manual.Fintype
import GebLang.Manual.Index
import GebLang.Manual.PolynomialFunctors
import GebLang.Manual.TypeFam

/-!
# Reference manual

A bottom-up guide to the core concepts of Geb, with links to the detailed
documentation.

See the [Geb documentation hub](https://rokopt.github.io/geb-lang/) for
a blog, and links to other documentation formats.

## Constructive analogues

We use a number of concepts for which {lit}`mathlib` has implementations that
depend unnecessarily on {name}`Classical.choice`.  In each such case, we define
a constructive analogue and exhibit whatever correspondence exists between that
constructive version and the choice-dependent one (in a given case, that might
be definitional equality, categorical isomorphism, or categorial equivalence,
for example). See {module}`GebLang.Manual.Constructive`.

## Type families

{module}`GebLang.Manual.TypeFam`

## Finite types

{module}`GebLang.Manual.Fintype`

## Polynomial functor components

{module}`GebLang.Manual.PolynomialFunctors`

## Data structures

{module}`GebLang.Manual.DataStructures`

## Index

{module}`GebLang.Manual.Index`

## Next

{module}`GebLang.Manual.Constructive`
-/
