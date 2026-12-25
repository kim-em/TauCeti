/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.Topology.Algebra.PointTopology.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Adelic points of an affine group scheme

Let $`R` be a Dedekind domain with fraction field $`K`, and let $`H` be a bialgebra over $`K`; when
$`H` is a commutative Hopf algebra it is the coordinate ring of the affine group scheme
$`G = \operatorname{Spec} H`. This file defines the groups of points of $`G` over Mathlib's
$`\operatorname{AdeleRing}(R, K) = K_{\infty} \times \mathbb{A}_{K,f}`, written $`\mathbb{A}_K`,
over its two factors and over the completions at the finite places of $`R`,

* {forward}`TauCeti.AdelicPoints` of $`R`, $`K`, $`H`, the points
  $`G(\mathbb{A}_K) = \operatorname{WithConv}(H \to_{K\text{-alg}} \mathbb{A}_K)`;
* {forward}`TauCeti.AdelicPoints.FiniteAdelicPoints` of $`R`, $`K`, $`H`, the points
  $`G(\mathbb{A}_{K,f})` over the finite adeles;
* {forward}`TauCeti.AdelicPoints.InfinitePoints` of $`K`, $`H`, the points $`G(K_{\infty})` over the
  infinite adeles;
* {forward}`TauCeti.AdelicPoints.LocalPoints` of $`R`, $`K`, $`H`, $`v`, the points $`G(K_v)` over
  the completion at a finite place $`v`,

each with the convolution product and Tau Ceti's point topology, the coarsest topology making every
evaluation $`x \mapsto x h` continuous. For a Hopf algebra $`H` these are topological groups
({name}`TauCeti.PointTopology.isTopologicalGroup`). The point topology on $`G(\mathbb{A}_K)` is in
general not the subspace topology of $`\mathbb{A}_K` under a chosen coordinate: for the
multiplicative group it is the topology of the ideles, not that of $`\mathbb{A}_K`.

When $`K` is a number field and $`R = \mathcal{O} K`, $`\operatorname{AdeleRing}(R, K)` is the adele
ring of $`K` and these are the adelic points of $`G` in the usual sense. For other $`R` it is not
the adele ring of $`K`: for a function field $`K` the factor $`K_{\infty}` is trivial, and for
$`R = \mathbb{Z}[1/2]` the places over $`2` are missing.

The rational diagonals and the projections are changes of coefficients {name}`AlgHom.mapValue` along
algebra maps of the coefficient rings:

* the rational diagonals $`G(K) \to G(\mathbb{A}_K)`, $`G(K) \to G(\mathbb{A}_{K,f})` and
  $`G(K) \to G(K_{\infty})` along the diagonal embeddings of $`K`;
* the projections $`G(\mathbb{A}_K) \to G(\mathbb{A}_{K,f})` and
  $`G(\mathbb{A}_K) \to G(K_{\infty})` to the finite and infinite components;
* the projections $`p_v : G(\mathbb{A}_K) \to G(K_v)` to the points over the completion at a finite
  place $`v`, and $`p_w : G(\mathbb{A}_K) \to G(K_w)` at an infinite place $`w`.

Precomposition via {name}`BialgHom.mapDomain` commutes with the rational diagonal by
{forward}`TauCeti.AdelicPoints.mapDomain_diagonal`.

The projections are continuous, and each of them carries the rational diagonal to the corresponding
rational diagonal; in particular $`p_v` sends a rational point to its image in $`G(K_v)`. Finally,
the splitting $`\mathbb{A}_K = K_{\infty} \times \mathbb{A}_{K,f}` gives an isomorphism of
topological groups $`G(\mathbb{A}_K) \simeq G(K_{\infty}) \times G(\mathbb{A}_{K,f})`, and through
it the embedding {forward (full := TauCeti.AdelicPoints.finiteEmbed)}`finiteEmbed`,
$`G(\mathbb{A}_{K,f}) \to G(\mathbb{A}_K)`, $`x \mapsto (1, x)`, of a finite adelic point as the
adelic point with trivial infinite component. This is an embedding of groups of points: it is
not induced by a ring map $`\mathbb{A}_{K,f} \to \mathbb{A}_K`, and its infinite coordinate is the
identity point, not zero.

## Main declarations

* {forward}`TauCeti.AdelicPoints`, {forward}`TauCeti.AdelicPoints.FiniteAdelicPoints`,
  {forward}`TauCeti.AdelicPoints.InfinitePoints`, {forward}`TauCeti.AdelicPoints.LocalPoints`.
* {forward}`TauCeti.AdelicPoints.diagonal`, {forward}`TauCeti.AdelicPoints.finiteDiagonal`,
  {forward}`TauCeti.AdelicPoints.infiniteDiagonal`: the rational diagonals.
* {forward}`TauCeti.AdelicPoints.diagonal_injective`: for a number field the rational diagonal into
  the adelic points is injective.
* {forward}`TauCeti.AdelicPoints.finiteDiagonal_injective`: when $`R` is not a field the rational
  diagonal into the finite adelic points is injective.
* {forward}`TauCeti.AdelicPoints.finiteProjection`,
  {forward}`TauCeti.AdelicPoints.infiniteProjection`: the finite and infinite components.
* {forward}`TauCeti.AdelicPoints.localProjection`,
  {forward}`TauCeti.AdelicPoints.infinitePlaceProjection`: the components at a finite and at an
  infinite place, factoring through {forward}`TauCeti.AdelicPoints.finiteLocalProjection` and
  {forward}`TauCeti.AdelicPoints.infiniteLocalProjection`.
* {forward}`TauCeti.AdelicPoints.localProjection_diagonal`,
  {forward}`TauCeti.AdelicPoints.infinitePlaceProjection_diagonal`: the local components of a
  rational point are its images in the local points.
* {forward}`TauCeti.AdelicPoints.prodContinuousMulEquiv`: an isomorphism of topological groups from
  $`G(\mathbb{A}_K)` to $`G(K_{\infty}) \times G(\mathbb{A}_{K,f})`, with
  {forward}`TauCeti.AdelicPoints.prodContinuousMulEquiv_finiteEmbed`.
* {forward}`TauCeti.AdelicPoints.finiteEmbed`, with
  {forward}`TauCeti.AdelicPoints.finiteProjection_finiteEmbed` and
  {forward}`TauCeti.AdelicPoints.infiniteProjection_finiteEmbed`.
* {forward}`TauCeti.AdelicPoints.ext_iff_projection`: an adelic point is determined by its infinite
  and finite components.
* {forward}`TauCeti.AdelicPoints.exists_finiteEmbed_eq_iff`,
  {forward}`TauCeti.AdelicPoints.mrange_finiteEmbed`,
  {forward}`TauCeti.AdelicPoints.isEmbedding_finiteEmbed`:
  {forward (full := TauCeti.AdelicPoints.finiteEmbed)}`finiteEmbed` is a topological embedding onto
  the adelic points with trivial infinite component.

## References

* B. Conrad, _Weil and Grothendieck approaches to adelic points_, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2, and §3.
* J. Arthur, _An introduction to the trace formula_, Clay Math. Proc. 4 (2005), §2, p. 11.
-/

public section

open IsDedekindDomain NumberField WithConv

namespace TauCeti

variable (R K H : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [Bialgebra K H]

/-- The points $`G(\mathbb{A}_K)`, the $`K`-algebra maps from $`H` to $`\mathbb{A}_K` with the
convolution structure of $`G = \operatorname{Spec} H` over Mathlib's $`\mathbb{A}_K` =
{lean}`AdeleRing R K`. They are the adelic points of $`G` when {lean}`K` is a number field and
$`R = \mathcal{O} K`; for other {lean}`R`, {lean}`AdeleRing R K` is not the adele ring of {lean}`K`.
They carry the convolution product and the point topology; for a Hopf algebra {lean}`H` they form a
topological group. -/
abbrev AdelicPoints := WithConv (H →ₐ[K] AdeleRing R K)

namespace AdelicPoints

/-- The points $`G(\mathbb{A}_{K,f})` = {lean}`WithConv (H →ₐ[K] FiniteAdeleRing R K)` of
$`G = \operatorname{Spec} H` over the finite adele ring $`\mathbb{A}_{K,f}` =
{lean}`FiniteAdeleRing R K`, the restricted product over the height-one primes of {lean}`R`, with
the convolution product and the point topology. They are the finite adelic points of $`G` when
{lean}`K` is a number field and $`R = \mathcal{O} K`. -/
abbrev FiniteAdelicPoints := WithConv (H →ₐ[K] FiniteAdeleRing R K)

/-- The infinite points $`G(K_{\infty})` = {lean}`WithConv (H →ₐ[K] InfiniteAdeleRing K)` of
$`G = \operatorname{Spec} H`, over the infinite adele ring $`K_{\infty} = \prod_{w | \infty} K_w`,
with the convolution product and the point topology. -/
abbrev InfinitePoints := WithConv (H →ₐ[K] InfiniteAdeleRing K)

/-- The local points $`G(K_v)` = {lean}`WithConv (H →ₐ[K] v.adicCompletion K)` of
$`G = \operatorname{Spec} H` at the finite place {lean}`v`, over the completion $`K_v` of {lean}`K`
at {lean}`v`, with the convolution product and the point topology. -/
abbrev LocalPoints (v : HeightOneSpectrum R) := WithConv (H →ₐ[K] v.adicCompletion K)

open TauCeti.PointTopology

/-! ### Rational diagonals -/

/-- The rational diagonal $`G(K) \to G(\mathbb{A}_K)`: a rational point composed with the diagonal
embedding $`K \to \mathbb{A}_K`. -/
noncomputable def diagonal : WithConv (H →ₐ[K] K) →* AdelicPoints R K H :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- The rational diagonal $`G(K) \to G(\mathbb{A}_{K,f})` into the finite adelic points. -/
noncomputable def finiteDiagonal : WithConv (H →ₐ[K] K) →* FiniteAdelicPoints R K H :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- The rational diagonal $`G(K) \to G(K_{\infty})` into the infinite points. -/
noncomputable def infiniteDiagonal : WithConv (H →ₐ[K] K) →* InfinitePoints K H :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- The rational diagonal is change of coefficients along the diagonal embedding
$`K \to \mathbb{A}_K`. -/
theorem diagonal_def : diagonal R K H = AlgHom.mapValue (Algebra.ofId K (AdeleRing R K)) := (rfl)

/-- The finite rational diagonal is change of coefficients along $`K \to \mathbb{A}_{K,f}`. -/
theorem finiteDiagonal_def :
    finiteDiagonal R K H = AlgHom.mapValue (Algebra.ofId K (FiniteAdeleRing R K)) := (rfl)

/-- The infinite rational diagonal is change of coefficients along $`K \to K_{\infty}`. -/
theorem infiniteDiagonal_def :
    infiniteDiagonal K H = AlgHom.mapValue (Algebra.ofId K (InfiniteAdeleRing K)) := (rfl)

variable {R K H}

/-- The rational diagonal is post-composition with the structure map $`K \to \mathbb{A}_K`. -/
theorem diagonal_eq_mapValue :
    diagonal R K H = AlgHom.mapValue (Algebra.ofId K (AdeleRing R K)) :=
  (rfl)

@[simp]
theorem diagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    diagonal R K H g h = algebraMap K (AdeleRing R K) (g h) := by
  simp [diagonal]

@[simp]
theorem finiteDiagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    finiteDiagonal R K H g h = algebraMap K (FiniteAdeleRing R K) (g h) := by
  simp [finiteDiagonal]

@[simp]
theorem infiniteDiagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    infiniteDiagonal K H g h = algebraMap K (InfiniteAdeleRing K) (g h) := by
  simp [infiniteDiagonal]

/-- For a number field {lean}`K`, the rational diagonal $`G(K) \to G(\mathbb{A}_K)` is injective,
since {lean}`K` embeds in $`\mathbb{A}_K`. -/
theorem diagonal_injective [NumberField K] : Function.Injective (diagonal R K H) :=
  AlgHom.mapValue_injective (AdeleRing.algebraMap_injective R K)

/-- When {lean}`R` is not a field, the rational diagonal $`G(K) \to G(\mathbb{A}_{K,f})` is
injective, since {lean}`K` then embeds in $`\mathbb{A}_{K,f}`. -/
theorem finiteDiagonal_injective (hR : ¬IsField R) : Function.Injective (finiteDiagonal R K H) :=
  AlgHom.mapValue_injective (FiniteAdeleRing.algebraMap_injective K hR)

variable (R) {H': Type*} [Semiring H'] [Bialgebra K H'] in
/-- Precomposition by the bialgebra homomorphism {lean}`φ` commutes with the rational diagonal
$`G(K) \to G(\mathbb{A}_K)`. -/
theorem mapDomain_diagonal (φ : H →ₐc[K] H') (g : WithConv (H' →ₐ[K] K)) :
    BialgHom.mapDomain φ (diagonal R K H' g) = diagonal R K H (BialgHom.mapDomain φ g) :=
  BialgHom.mapDomain_mapValue_apply φ (Algebra.ofId K (AdeleRing R K)) g

/-! ### Finite and infinite components -/

variable (R K H)

/-- The finite component $`G(\mathbb{A}_K) \to G(\mathbb{A}_{K,f})`, along the projection
$`\mathbb{A}_K \to \mathbb{A}_{K,f}`. -/
noncomputable def finiteProjection : AdelicPoints R K H →* FiniteAdelicPoints R K H :=
  AlgHom.mapValue (AlgHom.snd K _ _)

/-- The infinite component $`G(\mathbb{A}_K) \to G(K_{\infty})`, along the projection
$`\mathbb{A}_K \to K_{\infty}`. -/
noncomputable def infiniteProjection : AdelicPoints R K H →* InfinitePoints K H :=
  AlgHom.mapValue (AlgHom.fst K _ _)

/-- The finite component projection is change of coefficients along
$`\mathbb{A}_K \to \mathbb{A}_{K,f}`. -/
theorem finiteProjection_def :
    finiteProjection R K H =
      AlgHom.mapValue (AlgHom.snd K (InfiniteAdeleRing K) (FiniteAdeleRing R K)) := (rfl)

/-- The infinite component projection is change of coefficients along
$`\mathbb{A}_K \to K_{\infty}`. -/
theorem infiniteProjection_def :
    infiniteProjection R K H =
      AlgHom.mapValue (AlgHom.fst K (InfiniteAdeleRing K) (FiniteAdeleRing R K)) := (rfl)

variable {R K H}

@[simp]
theorem finiteProjection_apply_apply (x : AdelicPoints R K H) (h : H) :
    finiteProjection R K H x h = (x h).2 := by
  -- `AdeleRing R K` is a type synonym of the product, so `simp` does not see `AlgHom.snd_apply`
  simp only [finiteProjection, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  exact AlgHom.snd_apply (R := K) (A := InfiniteAdeleRing K) (B := FiniteAdeleRing R K) _

@[simp]
theorem infiniteProjection_apply_apply (x : AdelicPoints R K H) (h : H) :
    infiniteProjection R K H x h = (x h).1 := by
  -- `AdeleRing R K` is a type synonym of the product, so `simp` does not see `AlgHom.fst_apply`
  simp only [infiniteProjection, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  exact AlgHom.fst_apply (R := K) (A := InfiniteAdeleRing K) (B := FiniteAdeleRing R K) _

@[fun_prop]
theorem continuous_finiteProjection : Continuous (finiteProjection R K H) :=
  AlgHom.continuous_mapValue continuous_snd

@[fun_prop]
theorem continuous_infiniteProjection : Continuous (infiniteProjection R K H) :=
  AlgHom.continuous_mapValue continuous_fst

/-- The finite component of the diagonal image of a rational point is its finite diagonal image. -/
@[simp]
theorem finiteProjection_diagonal (g : WithConv (H →ₐ[K] K)) :
    finiteProjection R K H (diagonal R K H g) = finiteDiagonal R K H g :=
  AlgHom.mapValue_mapValue_ofId _ g

/-- The infinite component of the diagonal image of a rational point is its infinite diagonal
image. -/
@[simp]
theorem infiniteProjection_diagonal (g : WithConv (H →ₐ[K] K)) :
    infiniteProjection R K H (diagonal R K H g) = infiniteDiagonal K H g :=
  AlgHom.mapValue_mapValue_ofId _ g

/-! ### Components at a single place -/

variable (R K H)

/-- The component $`G(\mathbb{A}_{K,f}) \to G(K_v)` of a finite adelic point at the finite place
{lean}`v`, along the projection $`\mathbb{A}_{K,f} \to K_v` onto the completion at {lean}`v`. -/
noncomputable def finiteLocalProjection (v : HeightOneSpectrum R) :
    FiniteAdelicPoints R K H →* LocalPoints R K H v :=
  AlgHom.mapValue (FiniteAdeleRing.proj K v).toAlgHom

/-- The component $`p_v : G(\mathbb{A}_K) \to G(K_v)` of an adelic point at the finite place
{lean}`v`: the finite component followed by {name}`TauCeti.AdelicPoints.finiteLocalProjection`. -/
noncomputable def localProjection (v : HeightOneSpectrum R) :
    AdelicPoints R K H →* LocalPoints R K H v :=
  (finiteLocalProjection R K H v).comp (finiteProjection R K H)

/-- The component $`G(K_{\infty}) \to G(K_w)` of an infinite point at the infinite place {lean}`w`,
along the projection $`K_{\infty} \to K_w` onto the completion at {lean}`w`. -/
noncomputable def infiniteLocalProjection (w : InfinitePlace K) :
    InfinitePoints K H →* WithConv (H →ₐ[K] w.Completion) :=
  AlgHom.mapValue (Pi.evalAlgHom K _ w)

/-- The component $`p_w : G(\mathbb{A}_K) \to G(K_w)` of an adelic point at the infinite place
{lean}`w`: the infinite component followed by {name}`TauCeti.AdelicPoints.infiniteLocalProjection`.
-/
noncomputable def infinitePlaceProjection (w : InfinitePlace K) :
    AdelicPoints R K H →* WithConv (H →ₐ[K] w.Completion) :=
  (infiniteLocalProjection K H w).comp (infiniteProjection R K H)

/-- The finite local projection is change of coefficients along $`\mathbb{A}_{K,f} \to K_v`. -/
theorem finiteLocalProjection_def (v : HeightOneSpectrum R) :
    finiteLocalProjection R K H v = AlgHom.mapValue (FiniteAdeleRing.proj K v).toAlgHom := (rfl)

/-- The infinite local projection is change of coefficients along $`K_{\infty} \to K_w`. -/
theorem infiniteLocalProjection_def (w : InfinitePlace K) :
    infiniteLocalProjection K H w =
      AlgHom.mapValue (Pi.evalAlgHom K (fun u : InfinitePlace K ↦ u.Completion) w) := (rfl)

variable {R K H}

@[simp]
theorem finiteLocalProjection_apply_apply (v : HeightOneSpectrum R) (x : FiniteAdelicPoints R K H)
    (h : H) : finiteLocalProjection R K H v x h = x h v := by
  simp [finiteLocalProjection, FiniteAdeleRing.proj_apply]

theorem localProjection_apply (v : HeightOneSpectrum R) (x : AdelicPoints R K H) :
    localProjection R K H v x = finiteLocalProjection R K H v (finiteProjection R K H x) :=
  (rfl)

@[simp]
theorem localProjection_apply_apply (v : HeightOneSpectrum R) (x : AdelicPoints R K H) (h : H) :
    localProjection R K H v x h = (x h).2 v := by
  simp [localProjection_apply]

@[simp]
theorem infiniteLocalProjection_apply_apply (w : InfinitePlace K) (x : InfinitePoints K H)
    (h : H) : infiniteLocalProjection K H w x h = x h w := by
  -- `InfiniteAdeleRing K` is a type synonym of the product of the completions, so `simp` does not
  -- see `Pi.evalAlgHom_apply`
  simp only [infiniteLocalProjection, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  exact Pi.evalAlgHom_apply ..

theorem infinitePlaceProjection_apply (w : InfinitePlace K) (x : AdelicPoints R K H) :
    infinitePlaceProjection R K H w x =
      infiniteLocalProjection K H w (infiniteProjection R K H x) :=
  (rfl)

@[simp]
theorem infinitePlaceProjection_apply_apply (w : InfinitePlace K) (x : AdelicPoints R K H)
    (h : H) : infinitePlaceProjection R K H w x h = (x h).1 w := by
  simp [infinitePlaceProjection_apply]

@[fun_prop]
theorem continuous_finiteLocalProjection (v : HeightOneSpectrum R) :
    Continuous (finiteLocalProjection R K H v) :=
  AlgHom.continuous_mapValue (FiniteAdeleRing.proj K v).cont

/-- The component $`p_v` at a finite place is continuous. -/
@[fun_prop]
theorem continuous_localProjection (v : HeightOneSpectrum R) :
    Continuous (localProjection R K H v) :=
  (continuous_finiteLocalProjection v).comp continuous_finiteProjection

@[fun_prop]
theorem continuous_infiniteLocalProjection (w : InfinitePlace K) :
    Continuous (infiniteLocalProjection K H w) :=
  AlgHom.continuous_mapValue (continuous_apply w)

/-- The component $`p_w` at an infinite place is continuous. -/
@[fun_prop]
theorem continuous_infinitePlaceProjection (w : InfinitePlace K) :
    Continuous (infinitePlaceProjection R K H w) :=
  (continuous_infiniteLocalProjection w).comp continuous_infiniteProjection

/-- The component at a finite place {lean}`v` of the finite diagonal image of a rational point is
its image in $`G(K_v)`. -/
@[simp]
theorem finiteLocalProjection_finiteDiagonal (v : HeightOneSpectrum R)
    (g : WithConv (H →ₐ[K] K)) :
    finiteLocalProjection R K H v (finiteDiagonal R K H g) =
      (AlgHom.mapValue (Algebra.ofId K (v.adicCompletion K)) g : LocalPoints R K H v) :=
  AlgHom.mapValue_mapValue_ofId _ g

/-- The component $`p_v` at a finite place {lean}`v` of the diagonal image of a rational point is
its image in $`G(K_v)`. -/
@[simp]
theorem localProjection_diagonal (v : HeightOneSpectrum R) (g : WithConv (H →ₐ[K] K)) :
    localProjection R K H v (diagonal R K H g) =
      (AlgHom.mapValue (Algebra.ofId K (v.adicCompletion K)) g : LocalPoints R K H v) := by
  rw [localProjection_apply, finiteProjection_diagonal, finiteLocalProjection_finiteDiagonal]

/-- The component at an infinite place {lean}`w` of the infinite diagonal image of a rational point
is its image in $`G(K_w)`. -/
@[simp]
theorem infiniteLocalProjection_infiniteDiagonal (w : InfinitePlace K)
    (g : WithConv (H →ₐ[K] K)) :
    infiniteLocalProjection K H w (infiniteDiagonal K H g) =
      AlgHom.mapValue (Algebra.ofId K w.Completion) g :=
  AlgHom.mapValue_mapValue_ofId _ g

/-- The component $`p_w` at an infinite place {lean}`w` of the diagonal image of a rational point is
its image in $`G(K_w)`. -/
@[simp]
theorem infinitePlaceProjection_diagonal (w : InfinitePlace K) (g : WithConv (H →ₐ[K] K)) :
    infinitePlaceProjection R K H w (diagonal R K H g) =
      AlgHom.mapValue (Algebra.ofId K w.Completion) g := by
  rw [infinitePlaceProjection_apply, infiniteProjection_diagonal,
    infiniteLocalProjection_infiniteDiagonal]

/-! ### The infinite and finite splitting -/

variable (R K H)

/-- The splitting $`\mathbb{A}_K = K_{\infty} \times \mathbb{A}_{K,f}` as an isomorphism of
topological groups of points $`G(\mathbb{A}_K) \simeq G(K_{\infty}) \times G(\mathbb{A}_{K,f})`,
sending an adelic point to its infinite and finite components. -/
noncomputable def prodContinuousMulEquiv :
    AdelicPoints R K H ≃ₜ* InfinitePoints K H × FiniteAdelicPoints R K H :=
  PointTopology.prodContinuousMulEquiv K H (InfiniteAdeleRing K) (FiniteAdeleRing R K)

variable {R K H}

@[simp]
theorem prodContinuousMulEquiv_apply (x : AdelicPoints R K H) :
    prodContinuousMulEquiv R K H x = (infiniteProjection R K H x, finiteProjection R K H x) := by
  rw [prodContinuousMulEquiv, PointTopology.prodContinuousMulEquiv_apply, infiniteProjection,
    finiteProjection]

/-- The adelic point with infinite component $`y` and finite component $`x` takes the value
$`(y(h), x(h))` at {lean}`h`. -/
@[simp]
theorem prodContinuousMulEquiv_symm_apply_apply
    (p : InfinitePoints K H × FiniteAdelicPoints R K H) (h : H) :
    (prodContinuousMulEquiv R K H).symm p h = (p.1 h, p.2 h) := by
  rw [prodContinuousMulEquiv, PointTopology.prodContinuousMulEquiv_symm_apply_apply]

variable (R K H)

/-- The embedding $`G(\mathbb{A}_{K,f}) \to G(\mathbb{A}_K)`, $`x \mapsto (1, x)`, of a finite
adelic point as the adelic point with finite component $`x` and trivial infinite component, through
the splitting {name}`TauCeti.AdelicPoints.prodContinuousMulEquiv`. -/
noncomputable def finiteEmbed : FiniteAdelicPoints R K H →* AdelicPoints R K H :=
  (prodContinuousMulEquiv R K H).symm.toMonoidHom.comp (MonoidHom.inr _ _)

variable {R K H}

theorem finiteEmbed_apply (x : FiniteAdelicPoints R K H) :
    finiteEmbed R K H x = (prodContinuousMulEquiv R K H).symm (1, x) :=
  (rfl)

@[simp]
theorem finiteEmbed_apply_apply (x : FiniteAdelicPoints R K H) (h : H) :
    finiteEmbed R K H x h = (algebraMap K (InfiniteAdeleRing K) (Coalgebra.counit h), x h) := by
  rw [finiteEmbed_apply, prodContinuousMulEquiv_symm_apply_apply, AlgHom.convOne_apply]

/-- The splitting sends {forward_lean}`finiteEmbed x` to $`(1, x)`. -/
theorem prodContinuousMulEquiv_finiteEmbed (x : FiniteAdelicPoints R K H) :
    prodContinuousMulEquiv R K H (finiteEmbed R K H x) = (1, x) :=
  (prodContinuousMulEquiv R K H).apply_symm_apply (1, x)

/-- The finite component of {forward_lean}`finiteEmbed x` is {lean}`x`. -/
@[simp]
theorem finiteProjection_finiteEmbed (x : FiniteAdelicPoints R K H) :
    finiteProjection R K H (finiteEmbed R K H x) = x :=
  congr_arg Prod.snd ((prodContinuousMulEquiv_apply _).symm.trans
    (prodContinuousMulEquiv_finiteEmbed x))

/-- The infinite component of {forward_lean}`finiteEmbed x` is the identity point. -/
@[simp]
theorem infiniteProjection_finiteEmbed (x : FiniteAdelicPoints R K H) :
    infiniteProjection R K H (finiteEmbed R K H x) = 1 :=
  congr_arg Prod.fst ((prodContinuousMulEquiv_apply _).symm.trans
    (prodContinuousMulEquiv_finiteEmbed x))

/-- The embedding of finite adelic points into adelic points is continuous. -/
@[fun_prop]
theorem continuous_finiteEmbed : Continuous (finiteEmbed R K H) :=
  (prodContinuousMulEquiv R K H).symm.continuous.comp (continuous_const.prodMk continuous_id)

/-- An adelic point is determined by its infinite and finite components. -/
theorem ext_iff_projection {x y : AdelicPoints R K H} :
    x = y ↔ infiniteProjection R K H x = infiniteProjection R K H y ∧
      finiteProjection R K H x = finiteProjection R K H y := by
  rw [← (prodContinuousMulEquiv R K H).injective.eq_iff, prodContinuousMulEquiv_apply,
    prodContinuousMulEquiv_apply, Prod.ext_iff]

/-- An adelic point is determined by its infinite and finite components. -/
theorem ext_projection {x y : AdelicPoints R K H}
    (h₁ : infiniteProjection R K H x = infiniteProjection R K H y)
    (h₂ : finiteProjection R K H x = finiteProjection R K H y) : x = y :=
  ext_iff_projection.mpr ⟨h₁, h₂⟩

/-- The component of {forward_lean}`finiteEmbed x` at a finite place {lean}`v` is the component of
{lean}`x` at {lean}`v`. -/
@[simp]
theorem localProjection_finiteEmbed (v : HeightOneSpectrum R) (x : FiniteAdelicPoints R K H) :
    localProjection R K H v (finiteEmbed R K H x) = finiteLocalProjection R K H v x := by
  rw [localProjection_apply, finiteProjection_finiteEmbed]

/-- The component of {forward_lean}`finiteEmbed x` at an infinite place {lean}`w` is the identity
point. -/
@[simp]
theorem infinitePlaceProjection_finiteEmbed (w : InfinitePlace K) (x : FiniteAdelicPoints R K H) :
    infinitePlaceProjection R K H w (finiteEmbed R K H x) = 1 := by
  rw [infinitePlaceProjection_apply, infiniteProjection_finiteEmbed, map_one]

/-- {name}`finiteEmbed` is injective: {name}`finiteProjection` is a left inverse. -/
theorem finiteEmbed_injective : Function.Injective (finiteEmbed R K H) :=
  Function.LeftInverse.injective finiteProjection_finiteEmbed

/-- The image of {name}`finiteEmbed` consists of the adelic points with trivial infinite component.
-/
theorem mrange_finiteEmbed :
    MonoidHom.mrange (finiteEmbed R K H) = MonoidHom.mker (infiniteProjection R K H) := by
  ext y
  rw [MonoidHom.mem_mker]
  constructor
  · rintro ⟨x, rfl⟩
    exact infiniteProjection_finiteEmbed x
  · intro h
    exact ⟨finiteProjection R K H y, ext_projection (by rw [h, infiniteProjection_finiteEmbed])
      (finiteProjection_finiteEmbed _)⟩

/-- An adelic point is in the image of {name}`finiteEmbed` exactly when its infinite component is
the identity point. As a simp lemma, it rewrites the existence of a finite adelic preimage to the
condition that the infinite component is the identity point. -/
@[simp]
theorem exists_finiteEmbed_eq_iff {y : AdelicPoints R K H} :
    (∃ x, finiteEmbed R K H x = y) ↔ infiniteProjection R K H y = 1 := by
  rw [← MonoidHom.mem_mrange, mrange_finiteEmbed, MonoidHom.mem_mker]

/-- {name}`finiteEmbed` is a topological embedding: it has the continuous left inverse
{name}`finiteProjection`. -/
theorem isEmbedding_finiteEmbed : Topology.IsEmbedding (finiteEmbed R K H) :=
  Function.LeftInverse.isEmbedding finiteProjection_finiteEmbed continuous_finiteProjection
    continuous_finiteEmbed

end AdelicPoints

end TauCeti
