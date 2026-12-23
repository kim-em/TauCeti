/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Homotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating twisting chain systems into Moore loops

Let $`P` be a set of indices, and let $`M x y` be spaces indexed by pairs of elements of $`P`, with
composition maps $`\iota x z y : M x z \times M z y \to M x y`. The basic example is the family of
compactified spaces of connecting trajectories of a Morse function on a space $`B`, where
$`\iota x z y` includes the broken trajectories through $`z` into the boundary of $`M x y`.

Let each $`x \in P` sit at a point $`c x` of $`B`, for instance the critical points. A broken
trajectory runs along a path from $`c x` to $`c y`: this gives evaluation maps
$`e x y : M x y \to P_{c x \to c y} B` into Moore paths, and since trajectories are parametrized by
length, concatenating at a breaking point is concatenation of Moore paths,

$`e x y (\iota x z y (u, v)) = e x z u \cdot e z y v`.

To obtain loops, compose with a map $`\theta : B \to X` sending every $`c x` to one point $`x_0`,
such as the collapse of a tree in $`B` through the critical points. The images $`\theta \circ e x y`
are Moore loops at $`x_0` ({forward}`TauCeti.mooreLoopEvaluation`), and they are multiplicative
along the composition maps ({forward}`TauCeti.mooreLoopEvaluation_mul`). So every twisting chain
system on the $`M x y` gives a twisting cocycle over the chains $`C^{\square}_*(\Omega_{x_0} X; R)`
on the Moore loop space ({forward}`TauCeti.TwistingChainSystem.mooreTwistingCocycle`). All of this
is natural in the target: for a based map $`g : (X, x_0) \to (X', x_1)`, collapsing through
$`g \circ \theta` is collapsing through $`\theta` and then applying $`\Omega g`, so the cocycle for
$`g \circ \theta` is the image of the one for $`\theta` under the morphism $`C_*(\Omega g)` of chain
algebras. Applied to a representing chain system, with $`e` the trajectory evaluation and $`\theta`
the collapse of a tree through the critical points, this is the Barraud–Cornea cocycle: evaluate
into Moore paths, then into $`C_*(\Omega X)`.

## Main definitions

* {forward}`TauCeti.mooreLoopEvaluation`: the evaluation $`M x y \to \Omega_{x_0} X`,
  $`u \mapsto \theta \circ e x y u`.
* {forward}`TauCeti.TwistingChainSystem.mooreTwistingCocycle`: the twisting cocycle over
  $`C^{\square}_*(\Omega_{x_0} X; R)` of a twisting chain system.

## Main results

* {forward}`TauCeti.mooreLoopEvaluation_mul`: the evaluation into Moore loops is multiplicative
  along the composition maps.
* {forward}`TauCeti.TwistingChainSystem.mooreTwistingCocycle_m`: the entries of the cocycle over the
  Moore loops.
* {forward}`TauCeti.mooreLoopEvaluation_comp`,
  {forward}`TauCeti.TwistingChainSystem.map_loopChainMap_mooreTwistingCocycle` and
  {forward}`TauCeti.TwistingChainSystem.Homotopy.loopChainMap_continuationCocycle_mooreLoopEvaluation_ν`:
  the evaluation, the cocycle and the continuation cocycles of homotopies are natural in the target.

## References

* J.-F. Barraud, O. Cornea, _Lagrangian intersections and the Serre spectral sequence_, Ann. of
  Math. 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

namespace TauCeti

variable {R : Type*} [CommRing R] {P : Type*} {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {x₀ : X} {c : P → B} {e : ∀ x y, C(M x y, MoorePath B)}
  (he₀ : ∀ x y u, (e x y u).source = c x) (he₁ : ∀ x y u, (e x y u).target = c y)
  {θ : C(B, X)} (hθ : ∀ x, θ (c x) = x₀)

/-- The *evaluation of {lean}`M x y` into Moore loops*: the Moore path {lean}`e x y` applied to $`u`
from {lean}`c x` to {lean}`c y`, mapped along $`\theta : B \to X`, which sends every {lean}`c x` to
{lean}`x₀`. -/
def mooreLoopEvaluation (x y : P) : C(M x y, MooreLoopSpace X x₀) where
  toFun u := ⟨(e x y u).map θ, by simp [he₀, hθ], by simp [he₁, hθ]⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    (MoorePath.continuous_map θ).comp (e x y).continuous

/-- The Moore path underlying the evaluation of a point of {lean}`M x y`. -/
@[simp]
theorem toMoorePath_mooreLoopEvaluation (x y : P) (u : M x y) :
    (mooreLoopEvaluation he₀ he₁ hθ x y u).toMoorePath = (e x y u).map θ :=
  (rfl)

/-- *The evaluation into Moore loops is multiplicative along the composition maps*, as soon as
the evaluation into Moore paths takes the composition maps to concatenations. -/
theorem mooreLoopEvaluation_mul {ι : ∀ x y z, C(M x y × M y z, M x z)}
    (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
      (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))
    (x z y : P) (u : M x z) (v : M z y) :
    mooreLoopEvaluation he₀ he₁ hθ x y (ι x z y (u, v)) =
      mooreLoopEvaluation he₀ he₁ hθ x z u * mooreLoopEvaluation he₀ he₁ hθ z y v :=
  MooreLoopSpace.ext <| by simp [he]

namespace TwistingChainSystem

variable [Fintype P] {ι : ∀ x y z, C(M x y × M y z, M x z)}
  (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
    (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))

/-- *The twisting cocycle over the Moore loops of a twisting chain system* whose spaces are
evaluated into Moore paths, concatenating along the composition maps, and then collapsed to loops at
{lean}`x₀` by {lean}`θ`. When {lean}`S` is a representing chain system on the trajectory spaces of a
Morse function, {lean}`e` is the evaluation of trajectories into Moore paths, and {lean}`θ` is the
collapse of a tree through the critical points, this is the Barraud–Cornea cocycle with values in
$`C^{\square}_*(\Omega_{x_0} X; R)`. -/
@[expose] def mooreTwistingCocycle (S : TwistingChainSystem ind ι R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra X x₀ R)
      (cubicalChainGrading (MooreLoopSpace X x₀) R)
      (cubicalChainDifferential (MooreLoopSpace X x₀) R) P ind :=
  S.twistingCocycle (mooreLoopEvaluation he₀ he₁ hθ) (mooreLoopEvaluation_mul he₀ he₁ hθ he)

/-- The entries of the twisting cocycle over the Moore loops are the push-forwards of the chains
along the evaluations into Moore loops. -/
@[simp]
theorem mooreTwistingCocycle_m (S : TwistingChainSystem ind ι R) (x y : P) :
    (S.mooreTwistingCocycle he₀ he₁ hθ he).m x y =
      cubicalChainSumMap R (mooreLoopEvaluation he₀ he₁ hθ x y) (S.chain x y) :=
  S.twistingCocycle_m _ x y

end TwistingChainSystem

/-! ### Naturality in the target -/

section Target

variable {X' : Type*} [TopologicalSpace X'] {x₁ : X'} (g : C(X, X')) (hg : g x₀ = x₁)
  (hgθ : ∀ x, g.comp θ (c x) = x₁)

/-- *The evaluation into Moore loops is natural in the target*: evaluating through $`g \circ \theta`
is evaluating through {lean}`θ` and then applying $`\Omega g`. -/
theorem mooreLoopEvaluation_comp (x y : P) :
    mooreLoopEvaluation he₀ he₁ hgθ x y =
      (MooreLoopSpace.map g hg).toContinuousMap.comp (mooreLoopEvaluation he₀ he₁ hθ x y) :=
  ContinuousMap.ext fun _ ↦ MooreLoopSpace.ext <| by simp [MoorePath.map_map]

namespace TwistingChainSystem

variable [Fintype P] {ι : ∀ x y z, C(M x y × M y z, M x z)}
  (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
    (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))

/-- *The twisting cocycle over the Moore loops is natural in the target*: the cocycle of {lean}`S`
for $`g \circ \theta` is the image of the cocycle for {lean}`θ` under the morphism $`C_*(\Omega g)`
of chain algebras. -/
@[simp]
theorem map_loopChainMap_mooreTwistingCocycle (S : TwistingChainSystem ind ι R) :
    (S.mooreTwistingCocycle he₀ he₁ hθ he).map (loopChainMap R g hg) =
      S.mooreTwistingCocycle he₀ he₁ hgθ he :=
  TwistingCocycle.ext fun x y ↦ by
    rw [TwistingCocycle.map_m, mooreTwistingCocycle_m, mooreTwistingCocycle_m,
      loopChainMap_cubicalChainSumMap, mooreLoopEvaluation_comp he₀ he₁ hθ g hg]

/-- *The continuation cocycle of a homotopy is natural in the target*: its entries for the
evaluation through $`g \circ \theta` are the images under $`C_*(\Omega g)` of its entries for the
evaluation through {lean}`θ`. -/
theorem Homotopy.loopChainMap_continuationCocycle_mooreLoopEvaluation_ν [DecidableEq P]
    {S S' : TwistingChainSystem ind ι R} (T : S.Homotopy S') (x y : P) :
    loopChainMap R g hg ((T.continuationCocycle (mooreLoopEvaluation he₀ he₁ hθ)
        (mooreLoopEvaluation_mul he₀ he₁ hθ he)).ν x y) =
      (T.continuationCocycle (mooreLoopEvaluation he₀ he₁ hgθ)
        (mooreLoopEvaluation_mul he₀ he₁ hgθ he)).ν x y := by
  rw [Homotopy.continuationCocycle_ν, Homotopy.continuationCocycle_ν, map_add,
    loopChainMap_cubicalChainSumMap, mooreLoopEvaluation_comp he₀ he₁ hθ g hg, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

end TwistingChainSystem

end Target

end TauCeti
