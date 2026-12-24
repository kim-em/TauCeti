/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.Geometry.Manifold.PontryaginThom.FundamentalClass
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating the class pulled back by a Pontryagin–Thom collapse

Let $`\tau : S \times V \to M` be a framed tube around $`f : S \to M`
({name}`TauCeti.IsFramedTube`), with $`S` compact and $`M` Hausdorff. Let $`c : M \to V^+` be its
collapse, $`o` a class of $`H_{p+1}(V, V \setminus 0)` and $`u` a class of
$`H^{p+1}(V^+, V^+ \setminus 0)`. If the image of a class $`z \in H_{p+q+1}(M)` relative to the
complement of the core is the image under the tube of $`o \times x` for a class $`x \in H_q(S)`, the
convention "fibre followed by core", then capping $`z` with the class $`c^* u` pulled back by the
collapse gives $`\langle u, o\rangle \cdot f_* x`
({name}`TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse`). This file reads the same
statement through the Kronecker pairing of $`c^* u` with homology classes of $`M`.

For a class $`\varphi \in H^q(M)`,

$`\langle c^* u, z \frown \varphi \rangle = (-1)^{(p + 1) q} \langle u, o\rangle \langle \varphi, f_* x\rangle`

({forward}`TauCeti.IsFramedTube.singularKronecker_pontryaginThomCollapse_singularCap`): exchanging
the two classes of the pairing,
$`\langle c^* u, z \frown \varphi \rangle = (-1)^{(p + 1) q} \langle \varphi, z \frown c^* u\rangle`
({name}`TopCat.singularCap_comp_singularKronecker_gradedComm`, from the cup–cap relation and graded
commutativity of the cup product), brings it to the cap formula.

When $`S` is a compact manifold of dimension $`q`, $`V` has dimension $`p + 1` and $`o` generates
$`H_{p+1}(V, V \setminus 0)`, the class $`y` of the core in the orientation convention of Barraud,
Damian, Humilière and Oancea, "core followed by fibre" (their Remark 9.2.4), differs from $`x` by
the same sign
({name}`TauCeti.IsFramedTube.shriek_eq_neg_one_pow_smul_of_singularHomologyToLocalHomology_eq`), and
the two signs cancel:

$`\langle c^* u, z \frown \varphi \rangle = \langle u, o\rangle \langle \varphi, f_* y\rangle`

({forward (full := TauCeti.IsFramedTube.singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq)}`singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq`).
When capping with $`z` is a bijection $`D`, as capping with the fundamental class $`[M]` of a closed
oriented manifold is (Poincaré duality), this evaluates $`c^* u` on every class $`w` of degree
$`p + 1`: $`\langle c^* u, w\rangle = \langle u, o\rangle \langle D^{-1} w, f_* y\rangle`
({forward}`TauCeti.IsFramedTube.singularKronecker_pontryaginThomCollapse_of_bijective`). For
$`\langle u, o\rangle = 1`, $`z = [M]` and $`y = [N]` this is
$`\langle c^* u, w\rangle = \langle D_M^{-1} w, i_*[N]\rangle`, the cohomological reading of the cap
formula $`[M] \frown c^* u = (-1)^{(p + 1) q} i_*[N]`: the sign there is the one that graded
commutativity of the cup product removes.

## Main results

All in the namespace {name}`TauCeti.IsFramedTube`:

* {forward (full := TauCeti.IsFramedTube.singularKronecker_pontryaginThomCollapse_singularCap)}`singularKronecker_pontryaginThomCollapse_singularCap`:
  $`\langle c^* u, z \frown \varphi \rangle = (-1)^{(p + 1) q} \langle u, o\rangle \langle \varphi, f_* x\rangle`
  for the class $`x` of the convention "fibre followed by core".
* {forward (full := TauCeti.IsFramedTube.singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq)}`singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq`:
  $`\langle c^* u, z \frown \varphi \rangle = \langle u, o\rangle \langle \varphi, f_* y\rangle` for
  the class $`y` of the convention "core followed by fibre".
* {forward (full := TauCeti.IsFramedTube.singularKronecker_pontryaginThomCollapse_of_bijective)}`singularKronecker_pontryaginThomCollapse_of_bijective`:
  $`\langle c^* u, w\rangle = \langle u, o\rangle \langle D^{-1} w, f_* y\rangle` when capping with
  $`z` is a bijection $`D`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3
  (the cup–cap relation $`\psi(\sigma \frown \varphi) = (\varphi \smile \psi)(\sigma)` and Poincaré
  duality) and Section 3.2, Theorem 3.11 (graded commutativity).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remarks 9.2.4 and 9.2.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Set
open Module (finrank)

universe w

namespace TauCeti

namespace IsFramedTube

variable {S M : Type w} [TopologicalSpace S] [TopologicalSpace M] {f : S → M} [CompactSpace S]
  [T2Space M] {k : Type w} [CommRing k] {L : ModuleCat.{w} k} {p q : ℕ}

section FibreFirst

variable {V : Type w} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
  [ContinuousAdd V] {τ : S × V → M} {R : ModuleCat.{w} k}

/-- *Evaluating the class pulled back by a Pontryagin–Thom collapse.* Let $`\tau : S \times V \to M`
be a framed tube around $`f : S \to M`, with compact {lean}`S` and Hausdorff {lean}`M`,
$`c : M \to V^+` its collapse, and $`u \in H^{p+1}(V^+, V^+ \setminus 0)`. Suppose that the image in
$`H_{p+}q_{+1}(M, M \setminus f(S))` of a class $`z \in H_{p+}q_{+1}(M)` is the image under the tube
of the relative cross product $`o \times x` of $`o \in H_{p+1}(V, V \setminus 0)` and
$`x \in H_q(S)`, the convention "fibre followed by core". Then for every class
$`\varphi \in H^q(M)`, evaluating $`c^* u` on the cap product $`z \frown \varphi` gives
$`\langle c^* u, z \frown \varphi \rangle = (-1)^{(p + 1) q} \langle u, o\rangle \langle \varphi, f_* x\rangle`,
where $`\langle u, o\rangle` is the Kronecker pairing of the restriction of {lean}`u` to
$`(V, V \setminus 0)` with {lean}`o`. -/
theorem singularKronecker_pontryaginThomCollapse_singularCap (h : IsFramedTube f τ)
    (u : (onePointThomPair V).singularCohomology R k (𝟙_ (ModuleCat.{w} k)) (p + 1))
    (o : ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularHomology R (p + 1) :
      ModuleCat.{w} k))
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).obj (TopCat.of S))
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + q + 1)).obj (R ⊗ L)).obj (TopCat.of M))
    (hz : (TopPair.ofSubset (X := TopCat.of M) (range f)ᶜ).singularHomologyπ (R ⊗ L) (p + q + 1) z =
      TopPair.singularHomologyMap h.tubePairMap (R ⊗ L) (p + q + 1)
        (TopCat.singularHomologyCrossRel (TopCat.of V) (TopCat.of S) {(0 : V)}ᶜ R L (p + 1) q
          (p + q + 1) (by omega) (o ⊗ₜ x)))
    (φ : (TopCat.of M).singularCohomology L k (𝟙_ (ModuleCat.{w} k)) q) :
    ((TopCat.of M).singularKronecker k (p + 1)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap h.isOpenEmbedding))
          (p + 1) ((onePointThomPair V).singularCohomologyπ R k (𝟙_ _) (p + 1) u))
        ((TopCat.of M).singularCap k (β_ R L).hom (λ_ R).hom q (p + 1) (p + q + 1) (by omega)
          φ z) : k) =
      (-1) ^ ((p + 1) * q) *
        ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1)
          (TopPair.singularCohomologyMap (onePointThomPairIncl V) (p + 1) u) o : k) *
        ((TopCat.of M).singularKronecker k q φ
          (((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
            (TopCat.ofHom ⟨f, h.continuous⟩) x) : k) := by
  -- `⟨c^* u, z ⌢ φ⟩ = (-1)^((p + 1) q) ⟨φ, z ⌢ c^* u⟩`, to which the cap formula applies
  have hswap := ConcreteCategory.congr_hom
    ((TopCat.of M).singularCap_comp_singularKronecker_gradedComm k (Category.id_comp _)
      (p := p + 1) (q := q) (n := p + q + 1) (by omega) (by omega)
      (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap h.isOpenEmbedding))
        (p + 1) ((onePointThomPair V).singularCohomologyπ R k (𝟙_ _) (p + 1) u)) φ) z
  rw [ConcreteCategory.comp_apply] at hswap
  rw [hswap]
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, ConcreteCategory.comp_apply]
  rw [h.singularCap_pontryaginThomCollapse u o x z hz, map_smul, smul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

end FibreFirst

section CoreFirst

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {τ : S × V → M} {E : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S] (L)

/-- *Evaluating the class pulled back by a Pontryagin–Thom collapse, in the orientation convention
"core followed by fibre".* Let $`\tau : S \times V \to M` be a framed tube around {lean}`f`, with
{lean}`S` a compact manifold of dimension {lean}`q`, {lean}`M` Hausdorff and {lean}`V` of dimension
$`p + 1`, let $`c : M \to V^+` be its collapse, {lean}`o` a generator of
$`H_{p+1}(V, V \setminus 0; k)` and $`u \in H^{p+1}(V^+, V^+ \setminus 0; k)`. Let
$`y \in H_q(S; L)` be related to $`z \in H_{p+q+1}(M; k \otimes L)` by the convention "core followed
by fibre": at every point $`s` of {lean}`S`, the image of {lean}`z` in the local homology at $`f(s)`
is the image under the tube of $`y \times o`. Then for every class $`\varphi \in H^q(M)`,
$`\langle c^* u, z \frown \varphi \rangle = \langle u, o\rangle \langle \varphi, f_* y\rangle`, with
no sign. -/
theorem singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq
    (h : IsFramedTube f τ) (hr : finrank ℝ V = p + 1) (hS : finrank ℝ E = q)
    {o : (TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularHomology
      (C := ModuleCat.{w} k) (𝟙_ _) (p + 1)} (ho : Submodule.span k {o} = ⊤)
    (u : (onePointThomPair V).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
      (p + 1))
    {z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + q + 1)).obj
      (𝟙_ (ModuleCat.{w} k) ⊗ L)).obj (TopCat.of M)}
    {y : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).obj (TopCat.of S)}
    (hy : ∀ s : S, singularHomologyToLocalHomology (𝟙_ (ModuleCat.{w} k) ⊗ L) (f s) (p + q + 1) z =
      (h.localCross L s q (p + 1) (p + q + 1) (by omega)).hom
          (singularHomologyToLocalHomology L s q y ⊗ₜ o))
    (φ : (TopCat.of M).singularCohomology L k (𝟙_ (ModuleCat.{w} k)) q) :
    ((TopCat.of M).singularKronecker k (p + 1)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap h.isOpenEmbedding))
          (p + 1) ((onePointThomPair V).singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k (𝟙_ _) (p + 1)
            u))
        ((TopCat.of M).singularCap k (β_ (𝟙_ (ModuleCat.{w} k)) L).hom
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom q (p + 1) (p + q + 1) (by omega) φ z) : k) =
      ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1)
          (TopPair.singularCohomologyMap (onePointThomPairIncl V) (p + 1) u) o : k) *
        ((TopCat.of M).singularKronecker k q φ
          (((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
            (TopCat.ofHom ⟨f, h.continuous⟩) y) : k) := by
  -- In the convention "fibre followed by core" the class of the core is the shriek class, which
  -- is `(-1)^((p + 1) q) • y`; the two signs cancel.
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hr
  have hx := h.singularHomologyπ_eq_shriek L h.isClosed_range hr o ho q (p + q + 1) (by omega) z
  have hsq : (-1 : k) ^ ((p + 1) * q) * (-1) ^ ((p + 1) * q) = 1 := by
    rw [← mul_pow]
    simp
  rw [h.singularKronecker_pontryaginThomCollapse_singularCap u o _ z hx φ,
    h.shriek_eq_neg_one_pow_smul_of_singularHomologyToLocalHomology_eq L hr hS ho hy, map_smul,
    map_smul, smul_eq_mul]
  linear_combination
    ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1)
          (TopPair.singularCohomologyMap (onePointThomPairIncl V) (p + 1) u) o : k) *
      ((TopCat.of M).singularKronecker k q φ
          (((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
            (TopCat.ofHom ⟨f, h.continuous⟩) y) : k) * hsq

/-- *The Pontryagin–Thom collapse through Poincaré duality.* In the setting of
{name}`singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq`,
suppose that capping with {lean}`z` is a bijection $`D : H^q(M) \to H_{p+1}(M; k)`, as capping with
the fundamental class of a closed oriented manifold is (Poincaré duality). Then for every class
$`w \in H_{p+1}(M; k)`,
$`\langle c^* u, w\rangle = \langle u, o\rangle \langle D^{-1} w, f_* y\rangle`. For the fundamental
classes $`z = [M]`, $`y = [N]` and $`\langle u, o\rangle = 1` this is
$`\langle c^* u, w\rangle = \langle D_M^{-1} w, i_*[N]\rangle`. -/
theorem singularKronecker_pontryaginThomCollapse_of_bijective
    (h : IsFramedTube f τ) (hr : finrank ℝ V = p + 1) (hS : finrank ℝ E = q)
    {o : (TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularHomology
      (C := ModuleCat.{w} k) (𝟙_ _) (p + 1)} (ho : Submodule.span k {o} = ⊤)
    (u : (onePointThomPair V).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
      (p + 1))
    {z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + q + 1)).obj
      (𝟙_ (ModuleCat.{w} k) ⊗ L)).obj (TopCat.of M)}
    {y : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).obj (TopCat.of S)}
    (hy : ∀ s : S, singularHomologyToLocalHomology (𝟙_ (ModuleCat.{w} k) ⊗ L) (f s) (p + q + 1) z =
      (h.localCross L s q (p + 1) (p + q + 1) (by omega)).hom
          (singularHomologyToLocalHomology L s q y ⊗ₜ o))
    (hD : Function.Bijective fun φ : (TopCat.of M).singularCohomology L k
        (𝟙_ (ModuleCat.{w} k)) q ↦
      (TopCat.of M).singularCap k (β_ (𝟙_ (ModuleCat.{w} k)) L).hom
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom q (p + 1) (p + q + 1) (by omega) φ z)
    (w : ((singularHomologyFunctor (ModuleCat.{w} k) (p + 1)).obj (𝟙_ (ModuleCat.{w} k))).obj
      (TopCat.of M)) :
    ((TopCat.of M).singularKronecker k (p + 1)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap h.isOpenEmbedding))
          (p + 1) ((onePointThomPair V).singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k (𝟙_ _) (p + 1)
            u)) w : k) =
      ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1)
          (TopPair.singularCohomologyMap (onePointThomPairIncl V) (p + 1) u) o : k) *
        ((TopCat.of M).singularKronecker k q ((Equiv.ofBijective _ hD).symm w)
          (((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
            (TopCat.ofHom ⟨f, h.continuous⟩) y) : k) := by
  conv_lhs => rw [← Equiv.ofBijective_apply_symm_apply _ hD w]
  exact h.singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq
    L hr hS ho u hy _

end CoreFirst

end IsFramedTube

end TauCeti
