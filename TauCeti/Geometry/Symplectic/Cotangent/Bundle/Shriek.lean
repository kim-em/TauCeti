/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Sublevel
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.FiberBundle.ChartedSpaceProd
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Thom
public import TauCeti.Topology.FiberBundle.Separation
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# The shriek map of the unit codisc bundle

Let $`M` be a compact Riemannian manifold without boundary, modelled on a finite-dimensional real
normed space $`E`, with unit codisc bundle $`D\cdot M = \{\|p\| \le 1\}` and unit cosphere bundle
$`S\cdot M = \{\|p\| = 1\}` ({name}`TauCeti.CotangentBundle.codiscBundle`,
{name}`TauCeti.CotangentBundle.cosphereBundle`). This file shows that $`D\cdot M` is a compact
oriented manifold with collared boundary $`S\cdot M`, in the sense in which shriek maps through
Lefschetz duality are defined ({name}`TauCeti.HomologicalOrientation.shriekIntoRel`), and that for
an orientation of $`M` the shriek map of the projection $`\pi : D\cdot M \to M`,

$`\pi_! = D_{D\cdot M} \circ \pi^* \circ D_M^{-1} : H_q(M; L) \to H_{q + n}(D\cdot M, S\cdot M; L)`,
$`n = \dim M`,

is an isomorphism ({forward}`TauCeti.CotangentBundle.bijective_shriekIntoRel_codiscBundle`). This is
the Thom isomorphism of the cotangent criterion of Barraud, Damian, Humilière and Oancea (their
Proposition 5.9): there, for a domain $`U \subseteq D\cdot M`, the shriek map $`\pi_{U!}` is
$`\pi_!` followed by the codimension-zero shriek map $`j_{U!}` of $`U \subseteq D\cdot M`, and
{name}`TauCeti.HomologicalOrientation.subdomainShriek_shriekIntoRel` identifies the composite with
the shriek map of the projection of $`U`.

The three inputs are the following.

* *The interior is oriented.* The open unit codisc bundle $`\{\|p\| < 1\}`
  ({name}`TauCeti.CotangentBundle.openCodiscBundle`) is open in $`T\cdot M`, and $`T\cdot M` is
  oriented by its canonical symplectic form
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`), read in the charts of $`T\cdot M`
  with values in $`E \times E^*` ({name}`TauCeti.chartedSpaceTotalSpaceProd`). Restricting gives the
  orientation {forward}`TauCeti.CotangentBundle.openCodiscOrientation` of the interior of
  $`D\cdot M`.
* *The boundary is collared.* The cosphere bundle is the sphere bundle of the fibre gauge
  $`z \mapsto \|z_2\|` ({name}`TauCeti.CotangentBundle.isFiberGauge_norm_snd`), so it is collared in
  the codisc bundle by shrinking along the rays
  ({name}`TauCeti.IsFiberGauge.isCollared_inclusion_gaugeSphereBundle`,
  {name}`TauCeti.CotangentBundle.isCollared_inclusion_cosphereBundle`), and its complement there is
  the open unit codisc bundle ({name}`TauCeti.CotangentBundle.range_inclusion_openCodiscBundle`). It
  is a manifold of one dimension less
  ({name}`TauCeti.CotangentBundle.instIsManifoldCosphereBundle`), as Lefschetz duality requires.
* *The projection is a homotopy equivalence*, with homotopy inverse the zero section
  ({name}`TauCeti.CotangentBundle.codiscBundleProjHomotopyEquiv`), so it induces isomorphisms on
  cohomology.

With these, $`\pi_!` is the composite of the inverse of Poincaré duality of $`M`, the isomorphism
$`\pi^*` and Lefschetz duality of $`D\cdot M`
({name}`TauCeti.HomologicalOrientation.bijective_shriekIntoRel`), for any orientation of the
interior of $`D\cdot M`.

For a continuous one-form $`\sigma` and $`0 < c` with $`\|\sigma\| + c \le 1`, let
$`\bar{U} = \{\|p - \sigma\| \le c\} \subseteq D\cdot M` be the codisc bundle of radius $`c` centred
at $`\sigma` ({name}`TauCeti.CotangentBundle.centeredCodiscMap`). Its map
$`\pi_{U!} = j_{U!} \circ \pi_!` in the cotangent criterion is bijective
({forward}`TauCeti.CotangentBundle.bijective_subdomainShriek_shriekIntoRel_centeredCodiscMap`): it
is the shriek map of the projection {forward_lean}`Ū → M`
({name}`TauCeti.HomologicalOrientation.subdomainShriek_shriekIntoRel`), and {forward_lean}`Ū` is a
copy of $`D\cdot M` over $`M`. So $`\ker \pi_{U!} = 0`. This holds also when $`c < \|\sigma\|`
everywhere, so that {forward_lean}`Ū` misses the zero section
({name}`TauCeti.CotangentBundle.snd_centeredCodiscMap_ne_zero`), for instance for a suitably scaled
one-form without zeros, which exists on $`S^3`: the criterion's shriek condition is not confined to
domains containing the zero section (Barraud, Damian, Humilière and Oancea, Proposition 5.13).

For a smooth $`F : T\cdot M \to \mathbb{R}` with regular value $`c` and compact sublevel
$`\bar{U} = \{F \le c\}`, the closure of the domain $`U = \{F < c\}` bounded by the hypersurface
$`F^{-1}(c)`, the shriek map $`\pi_{U!} : H_q(M; L) \to H_{q'}(\bar{U}, F^{-1}(c); L)` of the
projection {forward_lean}`Ū → M` is defined through Lefschetz duality of {forward_lean}`Ū`, with
$`U` oriented by the symplectic form. If $`\varphi : S \to T\cdot M` maps a closed oriented manifold
of dimension $`\dim M` into {forward_lean}`Ū` and $`(\pi \circ \varphi)_*[S] = k \cdot [M]`, then
its kernel is $`k`-torsion
({forward}`TauCeti.CotangentBundle.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`), Proposition
5.13 of Barraud, Damian, Humilière and Oancea for the domains of their Theorem 5.10.

## Main definitions

* {forward}`TauCeti.CotangentBundle.openCodiscOrientation`: the symplectic orientation of the open
  unit codisc bundle.

## Main results

* {forward}`TauCeti.CotangentBundle.bijective_shriekIntoRel_codiscBundle`: the shriek map of the
  projection $`D\cdot M \to M` is bijective.
* {forward}`TauCeti.CotangentBundle.bijective_subdomainShriek_shriekIntoRel_centeredCodiscMap`: the
  map $`\pi_{U!}` of a codisc bundle centred at a one-form is bijective.
* {forward}`TauCeti.CotangentBundle.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`: the kernel of
  the map $`\pi_{U!}` of a domain bounded by a regular level is annihilated by the degree $`k` of
  $`\pi \circ \varphi`, so it is torsion when $`k \ne 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.9 and its proof,
  Proposition 5.13, and Theorem 5.10.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.43 (Lefschetz duality), and Section 4.D (the Thom isomorphism).
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

/-! ### The orientation of the interior and the shriek map -/

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- Charts of `T*M` with values in `E × E*`, through which `T*M` and its open subsets carry
-- homological orientations modelled on the normed space `E × E*`.
attribute [local instance] chartedSpaceTotalSpaceProd

section Orientation

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- *The symplectic orientation of the open unit codisc bundle*: the homological orientation of
$`\{\|p\| < 1\}` restricted from the orientation of $`T\cdot M` by its canonical symplectic form
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`), for $`\dim T\cdot M = d + 1`. -/
def openCodiscOrientation {d : ℕ} (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1) :
    HomologicalOrientation (openCodiscBundle 𝓘(ℝ, E) M) (E × (E →L[ℝ] ℝ)) (d + 1) :=
  (((isSymplectic_symplecticForm (I := 𝓘(ℝ, E)) (M := M)).isNondegenerate.orientation
    hd).toHomologicalOrientation hd).comap (openCodiscBundle 𝓘(ℝ, E) M).isOpenEmbedding'

/-- The symplectic orientation of the open unit codisc bundle is the orientation of $`T\cdot M` by
its canonical symplectic form, restricted along the inclusion of $`\{\|p\| < 1\}`. -/
theorem openCodiscOrientation_eq_comap {d : ℕ} (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1) :
    openCodiscOrientation (M := M) hd =
      (((isSymplectic_symplecticForm (I := 𝓘(ℝ, E)) (M := M)).isNondegenerate.orientation
        hd).toHomologicalOrientation hd).comap (openCodiscBundle 𝓘(ℝ, E) M).isOpenEmbedding' :=
  (rfl)

end Orientation

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- *The shriek map of the unit codisc bundle is an isomorphism.* For a compact Riemannian manifold
{lean}`M` without boundary of dimension {lean}`n`, with a homological orientation, the shriek map of
the projection $`\pi : D\cdot M \to M`,
$`\pi_! = D_{D\cdot M} \circ \pi^* \circ D_M^{-1} : H_q(M; L) \to H_{q'}(D\cdot M, S\cdot M; L)` for
$`p + q = n` and $`p + q' = \dim T\cdot M`, is bijective, for every abelian group {lean}`L` and
every homological orientation {lean}`o` of the interior of $`D\cdot M`, such as its orientation by
the canonical symplectic form ({name}`TauCeti.CotangentBundle.openCodiscOrientation`). Here the
boundary $`S\cdot M` of $`D\cdot M` is collared
({name}`TauCeti.CotangentBundle.isCollared_inclusion_cosphereBundle`). This is the Thom isomorphism
through which Barraud, Damian, Humilière and Oancea read the shriek maps of domains of $`T\cdot M`
in their cotangent criterion. -/
theorem bijective_shriekIntoRel_codiscBundle [CompactSpace M] {n d : ℕ}
    (oM : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1)
    (o : HomologicalOrientation (openCodiscBundle 𝓘(ℝ, E) M) (E × (E →L[ℝ] ℝ)) (d + 1))
    (L : ModuleCat.{0} ℤ) {p q q' : ℕ} (hq : p + q = n) (hq' : p + q' = d + 1) :
    Function.Bijective (o.shriekIntoRel hd
      isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
      isCollared_inclusion_cosphereBundle oM hn L (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun
      hq hq') := by
  -- `S*M` is a manifold of dimension `d`, one less than `T*M`; its manifold structure
  -- (`TauCeti.CotangentBundle.instIsManifoldCosphereBundle`) needs a smooth metric.
  refine o.bijective_shriekIntoRel hd
    isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
    isCollared_inclusion_cosphereBundle oM hn L
    (G := Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
    (by rw [finrank_fin_fun, hd, Nat.add_sub_cancel])
    _ hq hq' ?_
  have := (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).isIso_singularCohomologyMap
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p
  exact ConcreteCategory.bijective_of_isIso _

/-! ### The shriek map of a codisc bundle centred at a one-form -/

section Centered

variable {σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ}
  (hσ : Continuous fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (σ x) : CotangentBundle 𝓘(ℝ, E) M))
  {c : ℝ} (hc : 0 < c) (hσc : ∀ x, ‖σ x‖ + c ≤ 1)

/-- *The shriek map $`\pi_{U!}` of a codisc bundle centred at a one-form is an isomorphism.* Let
{lean}`M` be a compact oriented Riemannian manifold without boundary of dimension {lean}`n`,
{lean}`σ` a continuous one-form and $`0 < c` with $`\|\sigma\| + c \le 1`, and let
$`\bar{U} = \{\|p - \sigma\| \le c\} \subseteq D\cdot M` be the codisc bundle of radius {lean}`c`
centred at {lean}`σ`, embedded by {name}`TauCeti.CotangentBundle.centeredCodiscMap`. For any
orientation {lean}`o` of the interior of $`D\cdot M`, such as
{name}`TauCeti.CotangentBundle.openCodiscOrientation`, the Thom isomorphism
$`\pi_! : H_q(M; L) \to H_{q'}(D\cdot M, S\cdot M; L)` followed by the codimension-zero shriek map
$`j_{U!} : H_{q'}(D\cdot M, S\cdot M; L) \to H_{q'}(\bar{U}, \partial U; L)`
({name}`TauCeti.subdomainShriek`) is bijective, for every abelian group {lean}`L`: it is the shriek
map of the projection {forward_lean}`Ū → M`, a homotopy equivalence. So its kernel vanishes, also
when {forward_lean}`Ū` misses the zero section
({name}`TauCeti.CotangentBundle.snd_centeredCodiscMap_ne_zero`); compare Barraud, Damian, Humilière
and Oancea, Proposition 5.13. -/
theorem bijective_subdomainShriek_shriekIntoRel_centeredCodiscMap [CompactSpace M] {n d : ℕ}
    (oM : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1)
    (o : HomologicalOrientation (openCodiscBundle 𝓘(ℝ, E) M) (E × (E →L[ℝ] ℝ)) (d + 1))
    (L : ModuleCat.{0} ℤ) {p q q' : ℕ} (hq : p + q = n) (hq' : p + q' = d + 1) :
    Function.Bijective fun y ↦
      subdomainShriek L ((centeredCodiscMap hσ hc hσc).continuous.isClosedEmbedding
          (injective_centeredCodiscMap hσ hc hσc))
        isOpenEmbedding_inclusion_openCodiscBundle isCollared_inclusion_cosphereBundle
        range_inclusion_openCodiscBundle
        (isOpenEmbedding_centeredCodiscMap_comp_inclusion hσ hc hσc)
        (range_centeredCodiscMap_comp_inclusion_subset hσ hc hσc) q'
        (o.shriekIntoRel hd isOpenEmbedding_inclusion_openCodiscBundle
          range_inclusion_openCodiscBundle isCollared_inclusion_cosphereBundle oM hn L
          (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun hq hq' y) := by
  -- `j_{U!} ∘ π_!` is the shriek map of `π ∘ g`, and `π ∘ g` is the projection of `D*M`.
  have hcomp : (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun.comp (centeredCodiscMap hσ hc hσc) =
      (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun := by
    ext z
    rw [ContinuousMap.comp_apply]
    exact (codiscBundleProjHomotopyEquiv_apply _).trans
      ((proj_centeredCodiscMap hσ hc hσc z).trans (codiscBundleProjHomotopyEquiv_apply z).symm)
  -- The interior of `Ū` is named as an open subset, whose charts come from those of `T*M`.
  simp_rw [o.subdomainShriek_shriekIntoRel
    (V := openCodiscBundle 𝓘(ℝ, E) M) hd
    isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
    isCollared_inclusion_cosphereBundle (injective_centeredCodiscMap hσ hc hσc)
    isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
    isCollared_inclusion_cosphereBundle (isOpenEmbedding_centeredOpenCodiscMap hσ hc hσc)
    (inclusion_comp_centeredOpenCodiscMap hσ hc hσc) L oM hn _ hq hq', hcomp]
  exact bijective_shriekIntoRel_codiscBundle oM hn hd
    (o.comap (isOpenEmbedding_centeredOpenCodiscMap hσ hc hσc)) L hq hq'

end Centered

/-! ### The shriek map of a regular sublevel -/

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- *The kernel of $`\pi_{U!}` for a domain bounded by a regular level is {lean}`k`-torsion*
(Barraud–Damian–Humilière–Oancea, Proposition 5.13). Let {lean}`M` be a closed oriented manifold of
dimension {lean}`n` and $`F : T\cdot M \to \mathbb{R}` smooth, with regular value {lean}`c` and
compact sublevel $`\bar{U} = \{F \le c\}`, the closure of the domain $`U = \{F < c\}` bounded by the
hypersurface $`F^{-1}(c)`. Orient {lean}`U` by the canonical symplectic form of $`T\cdot M`. Let
$`\varphi : S \to T\cdot M` be a continuous map from a closed oriented {lean}`n`-manifold with
$`F \le c` on $`\varphi(S)` and $`(\pi \circ \varphi)_*[S] = k \cdot [M]`, for the projection
$`\pi : T\cdot M \to M`. Then every class $`y \in H_q(M; L)` killed by the shriek map
$`\pi_{U!} : H_q(M; L) \to H_{q'}(\bar{U}, F^{-1}(c); L)` of the projection {forward_lean}`Ū → M`
satisfies $`k \cdot y = 0`. -/
theorem zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero [CompactSpace M] {n d : ℕ}
    (oM : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1) {F : CotangentBundle 𝓘(ℝ, E) M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F) {c : ℝ}
    [CompactSpace {z | F z ≤ c}] (hc : IsRegularValue (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) F c)
    {U : TopologicalSpace.Opens (CotangentBundle 𝓘(ℝ, E) M)} (hU : ∀ z, z ∈ U ↔ F z < c)
    {S H : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [ChartedSpace H S]
    (oS : HomologicalOrientation S H n) (hl : finrank ℝ H = n) (L : ModuleCat.{0} ℤ)
    {p q q' : ℕ} (φ : C(S, CotangentBundle 𝓘(ℝ, E) M)) (hφ : ∀ s, F (φ s) ≤ c)
    (hq : p + q = n) (hq' : p + q' = d + 1) {k : ℤ}
    (hk : oS.mapFundamentalClass hl
        ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle 𝓘(ℝ, E) M, M)).comp φ) = k • oM.fundamentalClass hn)
    {y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj
      (TopCat.of M)}
    (hy : ((((isSymplectic_symplecticForm (I := 𝓘(ℝ, E)) (M := M)).isNondegenerate.orientation
        hd).toHomologicalOrientation hd).comap U.isOpenEmbedding').shriekIntoRel hd
      (.inclusion (fun z hz ↦ ((hU z).1 hz).le) (U.isOpen.preimage continuous_subtypeVal))
      (range_inclusion_eq_compl_range_levelInclusion hU _)
      (isCollared_levelInclusion_of_compactSpace hF hc) oM hn L
      ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
        C(CotangentBundle 𝓘(ℝ, E) M, M)).restrict {z | F z ≤ c}) hq hq' y = 0) :
    k • y = 0 :=
  HomologicalOrientation.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero hF hc hU _ hd hd oM hn
    oS hl L _ φ hφ hq hq' hk hy

end CotangentBundle

end TauCeti
