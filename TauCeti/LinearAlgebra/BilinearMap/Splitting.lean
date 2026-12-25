/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearMap.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps compatible with a perfect pairing are split injections

Let $`p`, a linear map from $`U` to the linear maps from $`U'` to $`W`, and $`q`, a linear map from
$`V` to the linear maps from $`V'` to $`W'`, be bilinear maps, $`\varphi` from $`W` to $`W'` a
linear map and $`a` from $`U` to $`V`, $`b` from $`U'` to $`V'` linear maps compatible with the
pairings, in the sense that $`q(a(x), b(y)) = \varphi(p(x, y))`, i.e. $`q` composed via
{name}`LinearMap.compl₁₂` with $`a` and $`b` equals $`p` composed via {name}`LinearMap.compr₂` with
$`\varphi`. If $`p` is perfect ($`p` is bijective onto the linear maps from $`U'` to $`W` and the
flip of $`p` ({name}`LinearMap.flip`) is injective) and $`\varphi` is an isomorphism, then $`a` and
$`b` are injective and the range of $`a` has the complement

  $`\{v \mid \forall y,\ q(v, b(y)) = 0\}`, the kernel of {name}`LinearMap.compl₂` of $`q` and $`b`,

the annihilator of the range of $`b` in the first argument of $`q`. No hypothesis on $`q` is needed.

This is the linear algebra behind the classical argument that a multiplicative map $`f : A \to B` of
graded algebras satisfying Poincaré duality, which is an isomorphism in the top degree $`n`, is a
split injection in every degree: take $`U = A^i`, $`U' = A^{n-i}`, $`V = B^i`, $`V' = B^{n-i}`, let
$`p` and $`q` be the products into the top degree, $`a` and $`b` the components of $`f`, and
$`\varphi` the component of $`f` in degree $`n`. Then $`B^i = f(A^i) \oplus f(A^{n-i})^{\perp}`. For
scalar pairings ($`W = W'` the base ring) and $`\varphi = c \cdot id` with $`c` a unit, this is the
familiar form $`q(a(x), b(y)) = c \cdot p(x, y)`. The equivariant version, where the decomposition
is one of subrepresentations, is
{name (scope := "TauCeti.RepresentationTheory.Intertwining.Splitting")}`Representation.IntertwiningMap.isCompl_range_ker_lcomp_comp`.

## Main results

* {forward}`LinearMap.compl₂_comp_eq_compl₁₂`: {name}`LinearMap.compl₂` of $`q` and $`b`,
  composed with $`a`, is {name}`LinearMap.compl₁₂` of $`q`, $`a` and $`b`.
* {forward}`LinearMap.injective_left_of_compl₁₂_eq_compr₂`,
  {forward}`LinearMap.injective_right_of_compl₁₂_eq_compr₂`: the maps $`a` and $`b` are injective.
* {forward}`LinearMap.isCompl_range_ker_compl₂_of_compl₁₂_eq_compr₂`: the range of $`a` and the
  annihilator (the kernel of {name}`LinearMap.compl₂` of $`q` and $`b`) are complementary.

## References

* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), conclusion of the proof of
  Theorem 9.6.
-/

public section

namespace LinearMap

open Function

/-- Precomposing {lean}`q.compl₂ b` with {lean}`a` is {lean}`q.compl₁₂ a b`. -/
theorem compl₂_comp_eq_compl₁₂ {R₁ R₂ M N P Q Q' : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R₂ N]
    [AddCommMonoid P] [Module R₁ P] [Module R₂ P] [SMulCommClass R₂ R₁ P]
    [AddCommMonoid Q] [Module R₁ Q] [AddCommMonoid Q'] [Module R₂ Q']
    (q : M →ₗ[R₁] N →ₗ[R₂] P) (a : Q →ₗ[R₁] M) (b : Q' →ₗ[R₂] N) :
    q.compl₂ b ∘ₗ a = q.compl₁₂ a b :=
  rfl

section CommSemiring

variable {R U U' V V' W W' : Type*} [CommSemiring R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module R U']
  [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V']
  [AddCommMonoid W] [Module R W] [AddCommMonoid W'] [Module R W']
  {p : U →ₗ[R] U' →ₗ[R] W} {q : V →ₗ[R] V' →ₗ[R] W'} {a : U →ₗ[R] V} {b : U' →ₗ[R] V'}

/-- If $`q(a(x), b(y)) = \varphi(p(x, y))` with {lean}`p` and {lean}`φ` injective, then {lean}`a` is
injective. -/
theorem injective_left_of_compl₁₂_eq_compr₂ {φ : W →ₗ[R] W'} (h : q.compl₁₂ a b = p.compr₂ φ)
    (hp : Injective p) (hφ : Injective φ) : Injective a := by
  refine Injective.of_comp (f := q.compl₂ b) ?_
  rw [← coe_comp, compl₂_comp_eq_compl₁₂, h]
  exact injective_compr₂_of_injective p φ hp hφ

/-- If $`q(a(x), b(y)) = \varphi(p(x, y))` with {lean}`p.flip` and {lean}`φ` injective, then
{lean}`b` is injective. -/
theorem injective_right_of_compl₁₂_eq_compr₂ {φ : W →ₗ[R] W'} (h : q.compl₁₂ a b = p.compr₂ φ)
    (hp : Injective p.flip) (hφ : Injective φ) : Injective b :=
  injective_left_of_compl₁₂_eq_compr₂ (q := q.flip) (a := b) (b := a)
    (ext₂ fun y x ↦ by simpa using congr_fun₂ h x y) hp hφ

end CommSemiring

section CommRing

variable {R U U' V V' W W' : Type*} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  {p : U →ₗ[R] U' →ₗ[R] W} {q : V →ₗ[R] V' →ₗ[R] W'} {a : U →ₗ[R] V} {b : U' →ₗ[R] V'}

/-- *Splitting along a perfect pairing.* If $`q(a(x), b(y)) = \varphi(p(x, y))`, where {lean}`p` is
bijective onto the linear maps from $`U'` to $`W` and {lean}`φ` is a linear isomorphism, then the
range of {lean}`a` is complementary to the annihilator {lean}`{v | ∀ y, q v (b y) = 0}` of the range
of {lean}`b`. -/
theorem isCompl_range_ker_compl₂_of_compl₁₂_eq_compr₂ {φ : W ≃ₗ[R] W'}
    (h : q.compl₁₂ a b = p.compr₂ φ.toLinearMap) (hp : Bijective p) :
    IsCompl (range a) (ker (q.compl₂ b)) := by
  -- `y ↦ q · (b y)` after `a` is `p` followed by `φ`, which is bijective.
  refine (bijective_comp_iff.1 ?_).2.1
  rw [compl₂_comp_eq_compl₁₂, h]
  exact bijective_compr₂_of_equiv p φ hp

end CommRing

end LinearMap
