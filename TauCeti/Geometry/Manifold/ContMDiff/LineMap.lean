/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of line maps on manifolds

Two maps $`f_1 f_2 : M \to V` from a manifold into a normed space and a scalar map
$`c : M \to \mathbb{k}` give the point $`x \mapsto \operatorname{lineMap}(f_1(x), f_2(x), c(x))`
(see {name}`AffineMap.lineMap`) on the segment from $`f_1 x` to $`f_2 x`. It is $`C^n` wherever
$`f_1`, $`f_2` and $`c` are: at a point within a set, at a point, on a set, and globally.
Composing with a retraction $`R : V \to M` which is $`C^n` near the segments, through
{name}`ContMDiffOn.comp_contMDiff` or {name}`ContMDiffAt.comp`, makes the retracted
straight homotopy from $`R \circ f_1` to $`R \circ f_2` as smooth as its data.

## Main results

* {forward}`ContMDiffWithinAt.lineMap`, {forward}`ContMDiffAt.lineMap`,
  {forward}`ContMDiffOn.lineMap`, {forward}`ContMDiff.lineMap`: $`C^n` regularity of
  $`x \mapsto \operatorname{lineMap}(f_1(x), f_2(x), c(x))`.
* {forward}`ContMDiff.add_mul_sub`: for maps into a normed algebra $`A` and a constant $`c : A`,
  $`C^n` regularity of the point $`x \mapsto f(x) + c \cdot (g(x) - f(x))` of the segment from
  $`f(x)` to $`g(x)`.

## Formal sources

These lemmas are the manifold versions of {name}`ContDiffWithinAt.lineMap` and its siblings in
{module}`Mathlib.Analysis.Calculus.AddTorsor.AffineMap`.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {f₁ f₂ : M → V} {c : M → 𝕜} {s : Set M} {x : M} {n : ℕ∞ω}

/-- The point {lean}`AffineMap.lineMap (f₁ x) (f₂ x) (c x)` depends $`C^n`-smoothly on {lean}`x`
within {lean}`s` at {lean}`x` when {lean}`f₁`, {lean}`f₂` and {lean}`c` do. -/
theorem ContMDiffWithinAt.lineMap (h₁ : ContMDiffWithinAt I 𝓘(𝕜, V) n f₁ s x)
    (h₂ : ContMDiffWithinAt I 𝓘(𝕜, V) n f₂ s x) (hc : ContMDiffWithinAt I 𝓘(𝕜) n c s x) :
    ContMDiffWithinAt I 𝓘(𝕜, V) n (fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x)) s x :=
  (contDiff_fst.lineMap (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd) :
    ContDiff 𝕜 n fun p : V × V × 𝕜 ↦ AffineMap.lineMap p.1 p.2.1 p.2.2).comp_contMDiffWithinAt
      (h₁.prodMk_space (h₂.prodMk_space hc))

/-- The point {lean}`AffineMap.lineMap (f₁ x) (f₂ x) (c x)` depends $`C^n`-smoothly on {lean}`x` at
{lean}`x` when {lean}`f₁`, {lean}`f₂` and {lean}`c` do. -/
nonrec theorem ContMDiffAt.lineMap (h₁ : ContMDiffAt I 𝓘(𝕜, V) n f₁ x)
    (h₂ : ContMDiffAt I 𝓘(𝕜, V) n f₂ x) (hc : ContMDiffAt I 𝓘(𝕜) n c x) :
    ContMDiffAt I 𝓘(𝕜, V) n (fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x)) x :=
  h₁.lineMap h₂ hc

/-- The point {lean}`AffineMap.lineMap (f₁ x) (f₂ x) (c x)` depends $`C^n`-smoothly on {lean}`x` on
{lean}`s` when {lean}`f₁`, {lean}`f₂` and {lean}`c` do. -/
theorem ContMDiffOn.lineMap (h₁ : ContMDiffOn I 𝓘(𝕜, V) n f₁ s)
    (h₂ : ContMDiffOn I 𝓘(𝕜, V) n f₂ s) (hc : ContMDiffOn I 𝓘(𝕜) n c s) :
    ContMDiffOn I 𝓘(𝕜, V) n (fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x)) s :=
  fun x hx ↦ (h₁ x hx).lineMap (h₂ x hx) (hc x hx)

/-- The point {lean}`AffineMap.lineMap (f₁ x) (f₂ x) (c x)` depends $`C^n`-smoothly on {lean}`x`
when {lean}`f₁`, {lean}`f₂` and {lean}`c` do. -/
theorem ContMDiff.lineMap (h₁ : ContMDiff I 𝓘(𝕜, V) n f₁) (h₂ : ContMDiff I 𝓘(𝕜, V) n f₂)
    (hc : ContMDiff I 𝓘(𝕜) n c) :
    ContMDiff I 𝓘(𝕜, V) n fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x) :=
  fun x ↦ (h₁ x).lineMap (h₂ x) (hc x)

/-- For maps $`f g : M \to A` into a normed algebra and a constant $`c : A`, the point
{lean}`f x + c * (g x - f x)` of the segment from {lean}`f x` to {lean}`g x` depends $`C^n`-smoothly
on {lean}`x` when {lean}`f` and {lean}`g` do. For $`A = \mathbb{C}` over $`\mathbb{k} = \mathbb{R}`
and real {lean}`c`, this is the point at {lean}`c` of the segment. -/
theorem ContMDiff.add_mul_sub {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {f g : M → A}
    (hf : ContMDiff I 𝓘(𝕜, A) n f) (hg : ContMDiff I 𝓘(𝕜, A) n g) (c : A) :
    ContMDiff I 𝓘(𝕜, A) n fun x ↦ f x + c * (g x - f x) :=
  (contDiff_fst.add (contDiff_const.mul (contDiff_snd.sub contDiff_fst)) :
    ContDiff 𝕜 n fun p : A × A ↦ p.1 + c * (p.2 - p.1)).comp_contMDiff (hf.prodMk_space hg)

end
