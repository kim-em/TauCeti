/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Naturality
import TauCeti.Topology.VectorBundle.Thom.Attachment.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Disc-sphere pairs, bundle isomorphisms and orientation-twisted homology

Let $`E \to B` be a real vector bundle of rank $`r` and $`\rho` a fibre gauge on it
({name}`TauCeti.IsFiberGauge`), with disc-sphere pair $`(D_{\rho}(E), S_{\rho}(E))`
({name}`TauCeti.gaugeDiscSpherePair`). This file identifies their homology, and the homology of the
spaces obtained by attaching $`D_{\rho}(E)` along $`S_{\rho}(E)`, with the homology of the base
twisted by the orientation local system $`o(E)`
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`), naturally in the bundle.

A family of continuous linear equivalences $`\varphi b' : E'_{b'} \simeq E_{g b'}` over a continuous
map $`g : B' \to B` with continuous total-space map, which carries a fibre gauge $`\rho'` of $`E'`
to a fibre gauge $`\rho` of $`E` ($`\rho(\varphi(v)) = \rho'(v)`), maps $`D_{\rho'}(E')` into
$`D_{\rho}(E)` and $`S_{\rho'}(E')` into $`S_{\rho}(E)`. This is a map of pairs
$`(D_{\rho'}(E'), S_{\rho'}(E')) \longrightarrow (D_{\rho}(E), S_{\rho}(E))`
({name}`TauCeti.gaugeDiscSpherePairMapOfFiberwise`, in
{module}`TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv`). Followed by the inclusion of
$`(D_{\rho}(E), S_{\rho}(E))` into the Thom pair $`(E, E_0)`
({name}`TauCeti.gaugeDiscSpherePairMap`), it is the map of Thom pairs of $`\varphi`
({name}`TauCeti.thomPairMapOfFiberwise`) composed after the inclusion for $`E'`
({name}`TauCeti.gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap`).

The inclusion $`(D_{\rho}(E), S_{\rho}(E)) \longrightarrow (E, E_0)` is an isomorphism on homology
({name}`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`), and for every commutative ring
$`k`, $`\mathbb{Z}` included, the Thom isomorphism of the Thom class with coefficients in the
orientation system ({name}`TauCeti.twistedThomClass`) identifies $`H_{p+r}(E, E_0; k)` with
$`H_p(B; o(E) \otimes k)`
({name}`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomologyOfClass`).
Together they give

$`H_{p+r}(D_{\rho}(E), S_{\rho}(E); k) \cong H_p(B; o(E) \otimes k)`

({forward}`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`),
with no orientation of $`E`. Over the identity of $`B`, the square

```
Hₚ₊ᵣ(D_{ρ'}(E'), S_{ρ'}(E'); k) ──φ_*──▶ Hₚ₊ᵣ(D_ρ(E), S_ρ(E); k)
            │                                     │
            ▼                                     ▼
     Hₚ(B; o(E') ⊗ k) ────────────────────▶ Hₚ(B; o(E) ⊗ k)
```

commutes, the bottom map being the change of coefficients along the isomorphism $`o(E') \cong o(E)`
induced by $`\varphi` ({name}`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`)
({forward (full := TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality)}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality`).
It is the naturality of the twisted Thom isomorphism along $`\varphi`
({name (full := TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise)}`thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise`)
transported to the disc-sphere pairs. Since the vertical maps and the bottom map are isomorphisms,
and both disc-sphere pairs have zero homology below the rank, $`\varphi_*` is an isomorphism on
$`H_n(-; k)` in every degree $`n`
({forward (full := TauCeti.VectorBundleOrientationCover.isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise)}`isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise`),
with no continuity assumption on the inverses $`(\varphi b)^{-1}`.

A bundle isomorphism need not preserve the chosen gauges, and then it does not map one disc-sphere
pair to the other. It still acts on their homology through the Thom pairs, by
$`\iota'_* \gg \varphi_* \gg \iota_*^{-1}`, where
$`\iota : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (E, E_0)` and $`\iota'` are the inclusions,
which are isomorphisms on homology, and $`\varphi_*` is the map of Thom pairs of $`\varphi`
({name}`TauCeti.thomPairMapOfFiberwise`). On twisted homology this composite is again the change of
coefficients along $`o(E') \cong o(E)`
({forward (full := TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair)}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair`).
The square above is the case of a gauge-preserving $`\varphi`, whose map of disc-sphere pairs acts
on homology by this composite
({name}`TauCeti.singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise`).

A map of pairs $`\psi : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (X, A)` which is an isomorphism
on homology, such as the characteristic map of the disc bundle attached along $`S_{\rho}(E)` to a
closed subspace $`A`, then gives $`H_{p+r}(X, A; k) \cong H_p(B; o(E) \otimes k)`
({forward}`TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair`).
If $`\psi' : (D_{\rho'}(E'), S_{\rho'}(E')) \longrightarrow (X', A')` is another one and a map of
pairs $`\tau : (X', A') \longrightarrow (X, A)` satisfies $`\psi' \gg \tau = \varphi_* \gg \psi` for
a bundle isomorphism $`\varphi` as above, then $`\tau` corresponds to the change of coefficients
along $`o(E') \cong o(E)`
({forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality)}`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality`).
This is the form in which a bundle isomorphism, such as the one the differential of a diffeomorphism
induces between the negative normal bundles of corresponding Morse–Bott critical submanifolds, acts
on the twisted description of the homology across a critical level. The same conclusion holds when
$`\tau` is only known on homology through the Thom pairs,
$`\psi'_* \gg \tau_* = \iota'_* \gg \varphi_* \gg \iota_*^{-1} \gg \psi_*`, for any fibre gauges
({forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality_thomPair)}`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality_thomPair`).
This is the form in which a Morse–Bott normal form composed with a fibrewise linear map attaches the
negative disc bundle: on homology its attaching map differs from that of the normal form by the
negative block of the linear map acting on the Thom pair of the negative normal bundle
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.LinearMap")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`,
in the namespace
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Basic")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`).

The same holds for finitely many bundles $`E j \to B j` of ranks $`r j` attached at once, as the
negative disc bundles of all the critical submanifolds on one level of a Morse–Bott function are.
Below its rank the homology of a disc-sphere pair vanishes
({name}`TauCeti.isZero_singularHomology_gaugeDiscSpherePair`, in
{module}`TauCeti.Topology.VectorBundle.Thom.Attachment.Finrank`). So if maps of pairs
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` together induce an isomorphism
from the direct sum of the homologies of the disc-sphere pairs, then

$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)`

({forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`,
in the namespace {name}`TauCeti.VectorBundleOrientationCover`). It is natural along every map of
pairs $`\tau : (X', A') \longrightarrow (X, A)` with $`\psi' j \gg \tau = \varphi_j^* \gg \psi j`
for bundle isomorphisms $`\varphi j`, the change of coefficients being the direct sum of the changes
along the isomorphisms $`o(E' j) \cong o(E j)`
({forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality`),
and more generally along every $`\tau` with
$`\psi' j_* \gg \tau_* = \iota' j_* \gg \varphi_j^* \gg (\iota j)_*^{-1} \gg \psi j_*` on homology
({forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_thomPair)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_thomPair`).
The identifications can also be compared summand by summand: whenever the twisted readings of the
pieces, followed by $`\psi' j \gg \tau` and by $`\psi j`, differ by the changes of coefficients
along some fibrewise isomorphisms $`\varphi j`, so do the identifications of $`H_n(X', A'; k)` and
$`H_n(X, A; k)`
({forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_inv_comp)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_inv_comp`).

On the summand of $`E j`, the inverse of this identification is the inverse of the twisted Thom
isomorphism of $`E j`, which does not see the gauge, followed by the inverse of the isomorphism
induced on homology by the inclusion $`\iota_{\rho j}` of the disc-sphere pair into the Thom pair
$`(E j, (E j)_0)`, and then by $`(\psi j)_*`. So consider two attachments $`\psi` and $`\psi'` of
the same bundles along gauges $`\rho` and $`\rho'`, into pairs $`(X, A)` and $`(X', A')`, with maps
$`x` and $`x'` from their homologies into a common target, for instance induced by inclusions into a
common pair. If the summand-wise readings $`(\iota_{\rho j})_*^{-1} \gg (\psi j)_* \gg x` and
$`(\iota_{\rho' j})_*^{-1} \gg (\psi' j)_* \gg x'` agree, then the inverses of the two
identifications agree after $`x` and $`x'`
({forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp`).
This is the form in which the description of the homology across a critical level of a Morse–Bott
function is compared for negative disc bundles of different sizes.

## Main definitions

* {forward}`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`:
  $`H_{p+r}(D_{\rho}(E), S_{\rho}(E); k) \cong H_p(B; o(E) \otimes k)`.
* {forward}`TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair`:
  $`H_{p+r}(X, A; k) \cong H_p(B; o(E) \otimes k)` for a map of pairs
  $`(D_{\rho}(E), S_{\rho}(E)) \longrightarrow (X, A)` which is an isomorphism on homology.
* {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`:
  $`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` for finitely many
  maps of pairs $`(D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` which together are an
  isomorphism on homology.

## Main results

* {forward (full := TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality)}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality`,
  {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality)}`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality`
  and
  {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`: naturality of these identifications
  along bundle isomorphisms.
* {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_inv_comp)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_inv_comp`,
  in the same namespace: the identifications for finitely many disc-bundle attachments differ by the
  direct sum of changes of coefficients whenever the readings of the pieces do.
* {forward (full := TauCeti.VectorBundleOrientationCover.isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise)}`isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`: bundle isomorphisms induce
  isomorphisms on the homology of disc-sphere pairs.
* {forward (full := TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair)}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair`,
  {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality_thomPair)}`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality_thomPair`
  and
  {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_thomPair)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_thomPair`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`: the same along bundle isomorphisms
  acting through the Thom pairs, with no compatibility with the fibre gauges.
* {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`: the inverses of the identifications
  for two families of attachments agree after maps into a common target whenever their readings on
  the Thom pairs do.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism and bundle maps) and §12 (twisted coefficients).
* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module TauCeti.LocalCoefficientSystem

namespace TauCeti

universe w

namespace VectorBundleOrientationCover

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E E' : B → Type w}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [TopologicalSpace (TotalSpace F E')] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) (k : Type w) [CommRing k]
  (ω : Orientation ℝ F ι) {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ)
  {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
  {ρ' : TotalSpace F E' → ℝ} (hρ' : IsFiberGauge ρ')
  (hρρ' : ∀ v : TotalSpace F E', ρ (TotalSpace.mk' F v.proj (φ v.proj v.snd)) = ρ' v)

section DiscSpherePair

/-- *The homology of a disc-sphere pair with orientation-twisted coefficients.* Let $`E \to B` be a
real vector bundle of rank $`r` with a fibre gauge {lean}`ρ`, and {lean}`k` a commutative ring, for
instance $`\mathbb{Z}`. Then $`H_{p+r}(D_{\rho}(E), S_{\rho}(E); k) \cong H_p(B; o(E) \otimes k)`,
where $`o(E)` is the orientation local system: the inclusion into the Thom pair $`(E, E_0)` followed
by the Thom isomorphism of the Thom class with coefficients in $`o(E)` for the orientation {lean}`ω`
of the model fibre. No orientation of {lean}`E` is assumed. -/
def gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (p : ℕ) :
    (gaugeDiscSpherePair ρ).singularHomology (ModuleCat.of k k) (p + finrank ℝ F) ≅
      twistedHomology (signLocalSystem F E k hι) p :=
  haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of k k) (p + finrank ℝ F)
  asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of k k)
      (p + finrank ℝ F)) ≪≫
    thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
      (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p

/-- {name}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology` is the map induced by the
inclusion of the disc-sphere pair into the Thom pair, followed by the Thom isomorphism of the Thom
class with coefficients in the orientation system. -/
theorem gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom (p : ℕ) :
    (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of k k)
          (p + finrank ℝ F) ≫
        (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
          (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom :=
  (rfl)

/-- *Naturality of the twisted homology of disc-sphere pairs along bundle isomorphisms, through the
Thom pairs.* Let $`\varphi b : E'_b \simeq E_b` be a fibrewise isomorphism of real vector bundles
over {lean}`B` with continuous total-space map, and let {lean}`ρ`, {lean}`ρ'` be fibre gauges of
{lean}`E`, {lean}`E'`, which {lean}`φ` need not relate. Let
$`\iota : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (E, E_0)` and $`\iota'` be the inclusions of
the disc-sphere pairs into the Thom pairs, isomorphisms on homology, and $`\varphi_*` the map of
Thom pairs of {lean}`φ`. Then $`\iota'_* \gg \varphi_* \gg \iota_*^{-1}`, followed by
$`H_{p+r}(D_{\rho}(E), S_{\rho}(E); k) \cong H_p(B; o(E) \otimes k)`, is
$`H_{p+r}(D_{\rho'}(E'), S_{\rho'}(E'); k) \cong H_p(B; o(E') \otimes k)` followed by the change of
coefficients along the isomorphism $`o(E') \cong o(E)` induced by {lean}`φ`, over every commutative
ring {lean}`k`. -/
@[reassoc]
theorem gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair (p : ℕ) :
    haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of k k)
      (p + finrank ℝ F)
    TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ') (ModuleCat.of k k) (p + finrank ℝ F) ≫
        TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (ModuleCat.of k k) (p + finrank ℝ F) ≫
        inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of k k)
          (p + finrank ℝ F)) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom =
      (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ' p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  simp only [gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom, IsIso.inv_hom_id_assoc,
    thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise,
    Category.assoc]

/-- *Naturality of the twisted homology of disc-sphere pairs along bundle isomorphisms.* Let
$`\varphi b : E'_b \simeq E_b` be a fibrewise isomorphism of real vector bundles over {lean}`B` with
continuous total-space map, carrying a fibre gauge {lean}`ρ'` of {lean}`E'` to a fibre gauge
{lean}`ρ` of {lean}`E`. Then the map of disc-sphere pairs of {lean}`φ`, followed by
$`H_{p+r}(D_{\rho}(E), S_{\rho}(E); k) \cong H_p(B; o(E) \otimes k)`, is
$`H_{p+r}(D_{\rho'}(E'), S_{\rho'}(E'); k) \cong H_p(B; o(E') \otimes k)` followed by the change of
coefficients along the isomorphism $`o(E') \cong o(E)` induced by {lean}`φ`, over every commutative
ring {lean}`k`. -/
@[reassoc]
theorem gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality (p : ℕ) :
    TopPair.singularHomologyMap
        (gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρρ')
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom =
      (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ' p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  rw [singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρρ' hρ
    hρ', Category.assoc, Category.assoc,
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair]

include hρ hρ' in
/-- *Bundle isomorphisms induce isomorphisms on the homology of disc-sphere pairs.* Let
$`\varphi b : E'_b \simeq E_b` be a fibrewise isomorphism of real vector bundles over {lean}`B` with
continuous total-space map, carrying a fibre gauge {lean}`ρ'` of {lean}`E'` to a fibre gauge
{lean}`ρ` of {lean}`E`. Then the map of disc-sphere pairs of {lean}`φ` induces an isomorphism on
$`H_n(-; k)` in every degree {lean}`n`, over every commutative ring {lean}`k`. The inverses
$`(\varphi b)^{-1}` need not have a continuous total-space map: from the rank on, the twisted Thom
isomorphisms turn the map into the change of coefficients along the isomorphism $`o(E') \cong o(E)`
induced by {lean}`φ`, and below the rank both groups vanish. -/
theorem isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρρ') (ModuleCat.of k k)
        n) := by
  rcases lt_or_ge n (finrank ℝ F) with hn | hn
  · exact isIso_of_source_target_iso_zero _
      (isZero_singularHomology_gaugeDiscSpherePair hρ' _ hn).isoZero
      (isZero_singularHomology_gaugeDiscSpherePair hρ _ hn).isoZero
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + finrank ℝ F := ⟨n - finrank ℝ F, by omega⟩
    have hnat := gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality
      (Fintype.card_fin _) k (Module.finBasis ℝ F).orientation hρ hφ hρ' hρρ' p
    rw [← Iso.eq_comp_inv, ← twistedHomologyCoefficientIso_inv] at hnat
    rw [hnat]
    infer_instance

end DiscSpherePair

section Attachment

variable {P P' : TopPair.{w}} (ψ : gaugeDiscSpherePair ρ ⟶ P) (ψ' : gaugeDiscSpherePair ρ' ⟶ P')

/-- *The homology of a disc-bundle attachment with orientation-twisted coefficients.* Let $`E \to B`
be a real vector bundle of rank $`r` with a fibre gauge {lean}`ρ`, {lean}`k` a commutative ring and
$`\psi : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (X, A)` a map of pairs which is an isomorphism
on $`H_{p+r}(-; k)`, such as the characteristic map of $`D_{\rho}(E)` attached along $`S_{\rho}(E)`
to a closed subspace $`A`. Then $`H_{p+r}(X, A; k) \cong H_p(B; o(E) \otimes k)`: the inverse of
$`\psi_*` followed by {name}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`. -/
def singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair (p : ℕ)
    [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))] :
    P.singularHomology (ModuleCat.of k k) (p + finrank ℝ F) ≅
      twistedHomology (signLocalSystem F E k hι) p :=
  (asIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))).symm ≪≫
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p

/-- {name}`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair` of {lean}`ψ` is the inverse of
$`\psi_*` followed by the twisted homology of the disc-sphere pair. -/
theorem singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom (p : ℕ)
    [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))] :
    (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ ψ p).hom =
      inv (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F)) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom :=
  (rfl)

/-- $`\psi_*` followed by {name}`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair` of
{lean}`ψ` is the twisted homology of the disc-sphere pair. -/
@[reassoc (attr := simp)]
theorem singularHomologyMap_comp_singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom
    (p : ℕ) [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))] :
    TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ ψ p).hom =
      (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom := by
  rw [singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom, IsIso.hom_inv_id_assoc]

/-- *Naturality of the twisted homology of disc-bundle attachments along bundle isomorphisms,
through the Thom pairs.* Let $`\varphi b : E'_b \simeq E_b` be a fibrewise isomorphism of real
vector bundles over {lean}`B` with continuous total-space map, let {lean}`ρ`, {lean}`ρ'` be fibre
gauges of {lean}`E`, {lean}`E'`, which {lean}`φ` need not relate, and let
$`\psi : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (X, A)` and
$`\psi' : (D_{\rho'}(E'), S_{\rho'}(E')) \longrightarrow (X', A')` be maps of pairs which are
isomorphisms on $`H_{p+r}(-; k)`. Let {lean}`ι` and $`\iota'` be the inclusions of the disc-sphere
pairs into the Thom pairs and $`\varphi_*` the map of Thom pairs of {lean}`φ`. If a map of pairs
$`\tau : (X', A') \longrightarrow (X, A)` satisfies
$`\psi'_* \gg \tau_* = \iota'_* \gg \varphi_* \gg \iota_*^{-1} \gg \psi_*` on $`H_{p+r}(-; k)`, then
$`\tau_*` followed by $`H_{p+r}(X, A; k) \cong H_p(B; o(E) \otimes k)` is
$`H_{p+r}(X', A'; k) \cong H_p(B; o(E') \otimes k)` followed by the change of coefficients along the
isomorphism $`o(E') \cong o(E)` induced by {lean}`φ`, over every commutative ring {lean}`k`.

With {lean}`τ` the identity, this compares the twisted descriptions of $`H_{p+r}(X, A; k)` read
through two attaching maps whose effects on homology differ by a bundle isomorphism acting on the
Thom pairs, as for two Morse–Bott normal forms of one critical submanifold. -/
@[reassoc]
theorem singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality_thomPair
    (τ : P' ⟶ P) (p : ℕ)
    [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))]
    [IsIso (TopPair.singularHomologyMap ψ' (ModuleCat.of k k) (p + finrank ℝ F))]
    (hτ :
      haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of k k)
        (p + finrank ℝ F)
      TopPair.singularHomologyMap ψ' (ModuleCat.of k k) (p + finrank ℝ F) ≫
          TopPair.singularHomologyMap τ (ModuleCat.of k k) (p + finrank ℝ F) =
        TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ') (ModuleCat.of k k)
            (p + finrank ℝ F) ≫
          TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            (ModuleCat.of k k) (p + finrank ℝ F) ≫
          inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of k k)
            (p + finrank ℝ F)) ≫
          TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F)) :
    TopPair.singularHomologyMap τ (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ ψ p).hom =
      (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ' ψ' p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  rw [← cancel_epi (TopPair.singularHomologyMap ψ' (ModuleCat.of k k) (p + finrank ℝ F)),
    reassoc_of% hτ,
    singularHomologyMap_comp_singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom,
    singularHomologyMap_comp_singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_assoc,
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair]

/-- *Naturality of the twisted homology of disc-bundle attachments along bundle isomorphisms.* Let
$`\varphi b : E'_b \simeq E_b` be a fibrewise isomorphism of real vector bundles over {lean}`B` with
continuous total-space map, carrying a fibre gauge {lean}`ρ'` of {lean}`E'` to a fibre gauge
{lean}`ρ` of {lean}`E`, and let $`\psi : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (X, A)` and
$`\psi' : (D_{\rho'}(E'), S_{\rho'}(E')) \longrightarrow (X', A')` be maps of pairs which are
isomorphisms on $`H_{p+r}(-; k)`. If a map of pairs $`\tau : (X', A') \longrightarrow (X, A)`
satisfies $`\psi' \gg \tau = \varphi_* \gg \psi`, then $`\tau_*` followed by
$`H_{p+r}(X, A; k) \cong H_p(B; o(E) \otimes k)` is
$`H_{p+r}(X', A'; k) \cong H_p(B; o(E') \otimes k)` followed by the change of coefficients along the
isomorphism $`o(E') \cong o(E)` induced by {lean}`φ`, over every commutative ring {lean}`k`. -/
@[reassoc]
theorem singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality (τ : P' ⟶ P)
    (hτ : ψ' ≫ τ = gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρρ' ≫ ψ)
    (p : ℕ) [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))]
    [IsIso (TopPair.singularHomologyMap ψ' (ModuleCat.of k k) (p + finrank ℝ F))] :
    TopPair.singularHomologyMap τ (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ ψ p).hom =
      (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ' ψ' p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  apply singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality_thomPair
  rw [← TopPair.singularHomologyMap_comp, hτ, TopPair.singularHomologyMap_comp,
    singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρρ' hρ hρ']
  simp only [Category.assoc]

end Attachment

end VectorBundleOrientationCover

namespace VectorBundleOrientationCover

section Family

variable {ι : Type*} [Finite ι] {B : ι → Type w} [∀ j, TopologicalSpace (B j)] {F : ι → Type w}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  {E E' : ∀ j, B j → Type w}
  [∀ j b, AddCommGroup (E j b)] [∀ j b, Module ℝ (E j b)] [∀ j b, TopologicalSpace (E j b)]
  [∀ j, TopologicalSpace (TotalSpace (F j) (E j))] [∀ j, FiberBundle (F j) (E j)]
  [∀ j, VectorBundle ℝ (F j) (E j)]
  [∀ j b, AddCommGroup (E' j b)] [∀ j b, Module ℝ (E' j b)] [∀ j b, TopologicalSpace (E' j b)]
  [∀ j, TopologicalSpace (TotalSpace (F j) (E' j))] [∀ j, FiberBundle (F j) (E' j)]
  [∀ j, VectorBundle ℝ (F j) (E' j)]
  {κ : ι → Type} [∀ j, Fintype (κ j)] (hκ : ∀ j, Fintype.card (κ j) = finrank ℝ (F j))
  (k : Type w) [CommRing k] (ω : ∀ j, Orientation ℝ (F j) (κ j))
  {ρ : ∀ j, TotalSpace (F j) (E j) → ℝ} (hρ : ∀ j, IsFiberGauge (ρ j))
  {r : ι → ℕ} (hr : ∀ j, finrank ℝ (F j) = r j)
  {P P' : TopPair.{w}} (ψ : ∀ j, gaugeDiscSpherePair (ρ j) ⟶ P)

/-- *The homology of finitely many disc-bundle attachments with orientation-twisted coefficients.*
Let $`E j \to B j` be finitely many real vector bundles of ranks $`r j` with fibre gauges $`\rho j`,
and {lean}`k` a commutative ring, for instance $`\mathbb{Z}`. Let
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` be maps of pairs which
together induce an isomorphism
$`\bigoplus_j H_n(D_{\rho j}(E j), S_{\rho j}(E j); k) \cong H_n(X, A; k)`, such as the
characteristic maps of finitely many disc bundles attached along their sphere bundles to a closed
subspace $`A`. Then

$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)`,

where $`o(E j)` is the orientation local system of $`E j`: the inverse of that isomorphism, followed
on the summand of $`E j` by {name}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology` when
$`r j \le n`. The summands with $`n < r j` are zero
({name}`TauCeti.isZero_singularHomology_gaugeDiscSpherePair`). No orientation of the bundles is
assumed. -/
def singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs (n : ℕ)
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)] :
    P.singularHomology (ModuleCat.of k k) n ≅
      ⨁ fun j : {j // r j ≤ n} ↦ twistedHomology (signLocalSystem (F j) (E j) k (hκ j)) (n - r j) :=
  (asIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)).symm ≪≫
    (biproductSubtypeIsoOfIsZero _ (fun j ↦ r j ≤ n) fun j hj ↦
      isZero_singularHomology_gaugeDiscSpherePair (hρ j) _ (by rw [hr j]; omega)).symm ≪≫
    biproduct.mapIso fun j ↦
      TopPair.singularHomologyCongrDegreeIso _ _ (by rw [hr j, Nat.sub_add_cancel j.property]) ≪≫
        gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hκ j) k (ω j) (hρ j) (n - r j)

/-- {name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs` of {lean}`ψ` is the
inverse of the {name}`biproduct.desc` of the induced maps $`(\psi_j)_*`
({name}`TopPair.singularHomologyMap`), followed by the restriction to the summands with
$`r j \le n` and, on each of them, by the twisted homology of the disc-sphere pair in degree
$`n = (n - r j) + r j`. -/
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom (n : ℕ)
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)] :
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ hr ψ n).hom =
      inv (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n) ≫
        biproduct.toSubtype _ (fun j ↦ r j ≤ n) ≫
        biproduct.map fun j : {j // r j ≤ n} ↦
          (TopPair.singularHomologyCongrDegreeIso _ _
              (by rw [hr j, Nat.sub_add_cancel j.property])).hom ≫
            (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hκ j) k (ω j) (hρ j)
              (n - r j)).hom := by
  simp only [singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs, Iso.trans_hom,
    Iso.symm_hom, asIso_inv, biproductSubtypeIsoOfIsZero_inv, biproduct.mapIso_hom]

/-- On the summand of a bundle {lean}`E j` of rank {lean}`r j ≤ n`, {lean}`ψ j` followed by
$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` is the twisted
homology of the disc-sphere pair of {lean}`E j`
({name}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`), included as the summand of
{lean}`E j`. -/
@[reassoc (attr := simp)]
theorem
    singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom
    (n : ℕ) [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    (j : ι) (hj : r j ≤ n) :
    TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ hr ψ n).hom =
      eqToHom (by rw [hr j, Nat.sub_add_cancel hj]) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hκ j) k (ω j) (hρ j)
          (n - r j)).hom ≫
        biproduct.ι (fun j : {j // r j ≤ n} ↦
          twistedHomology (signLocalSystem (F j) (E j) k (hκ j)) (n - r j)) ⟨j, hj⟩ := by
  rw [← biproduct.ι_desc (fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n) j]
  rw [singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom, Category.assoc,
    IsIso.hom_inv_id_assoc, biproduct.ι_toSubtype_subtype_assoc _ (fun j ↦ r j ≤ n) ⟨j, hj⟩,
    biproduct.ι_map]
  simp

/-- On the summand of a bundle {lean}`E j` of rank {lean}`r j ≤ n`, the inverse of
$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` is the inverse of the
twisted homology of the disc-sphere pair of {lean}`E j`
({name}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`) followed by {lean}`ψ j`. -/
@[reassoc (attr := simp)]
theorem ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv
    (n : ℕ) [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    (j : ι) (hj : r j ≤ n) :
    biproduct.ι (fun j : {j // r j ≤ n} ↦
          twistedHomology (signLocalSystem (F j) (E j) k (hκ j)) (n - r j)) ⟨j, hj⟩ ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ hr ψ n).inv =
      (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hκ j) k (ω j) (hρ j)
          (n - r j)).inv ≫
        eqToHom (by rw [hr j, Nat.sub_add_cancel hj]) ≫
        TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n := by
  simp [Iso.comp_inv_eq, hj]

/-- *Comparing the twisted homology of finitely many disc-bundle attachments piece by piece.* Let
$`E j \to B j` and $`E' j \to B j` be finitely many real vector bundles of ranks $`r j` with fibre
gauges $`\rho j` and $`\rho' j`, and $`\varphi j b : E'_j b \simeq E_j b` fibrewise isomorphisms
with continuous total-space maps. Let
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` and
$`\psi' j : (D_{\rho' j}(E' j), S_{\rho' j}(E' j)) \longrightarrow (X', A')` be maps of pairs which
together induce isomorphisms on $`H_n(-; k)` from the direct sums, and
$`\tau : (X', A') \longrightarrow (X, A)` a map of pairs. Suppose that for every $`j` with
$`r j \le n` the inverse of the twisted homology of the disc-sphere pair of $`E' j` followed by
$`(\psi' j \gg \tau)_*` is the change of coefficients along the isomorphism $`o(E' j) \cong o(E j)`
induced by $`\varphi j`, followed by the inverse of the twisted homology of the disc-sphere pair of
$`E j` and $`(\psi j)_*`, in degree $`n = (n - r j) + r j`. Then $`\tau_*` followed by
$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` is
$`H_n(X', A'; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E' j) \otimes k)` followed by the
direct sum of these changes of coefficients. The $`\varphi j` need not carry $`\rho' j` to
$`\rho j`, and $`\psi' j \gg \tau` need not factor through $`\psi j`. -/
@[reassoc]
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_inv_comp
    {ρ' : ∀ j, TotalSpace (F j) (E' j) → ℝ} (hρ' : ∀ j, IsFiberGauge (ρ' j))
    (ψ' : ∀ j, gaugeDiscSpherePair (ρ' j) ⟶ P') {φ : ∀ j b, E' j b ≃L[ℝ] E j b}
    (hφ : ∀ j, Continuous fun v : TotalSpace (F j) (E' j) ↦
      TotalSpace.mk' (F j) v.proj (φ j v.proj v.snd))
    (τ : P' ⟶ P) (n : ℕ)
    (hτ : ∀ j, r j ≤ n →
      (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hκ j) k (ω j) (hρ' j)
          (n - r j)).inv ≫
        TopPair.singularHomologyMap (ψ' j ≫ τ) (ModuleCat.of k k) (n - r j + finrank ℝ (F j)) =
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k (hκ j) (hκ j) (hφ j)).inv
          (n - r j) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hκ j) k (ω j) (hρ j)
          (n - r j)).inv ≫
        TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) (n - r j + finrank ℝ (F j)))
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)] :
    TopPair.singularHomologyMap τ (ModuleCat.of k k) n ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ hr ψ n).hom =
      (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ' hr ψ' n).hom ≫
        biproduct.map fun j : {j // r j ≤ n} ↦ twistedHomologyCoefficientMap
          (signLocalSystemIsoOfFiberwise k (hκ j) (hκ j) (hφ j)).inv (n - r j) := by
  -- Compare the inverses summand by summand: on the summand of `j` both are the twisted reading of
  -- the piece followed by its map of pairs, in degree `(n - r j) + r j`, which is `n` only
  -- propositionally; `eqToHom_naturality` moves each `eqToHom` past the maps of pairs, leaving the
  -- comparison of one piece.
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine biproduct.hom_ext' _ _ fun ⟨j, hj⟩ ↦ ?_
  have hn : n - r j + finrank ℝ (F j) = n := by rw [hr j, Nat.sub_add_cancel hj]
  rw [ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_assoc hκ k ω hρ' hr
      ψ' n j hj, biproduct.ι_map_assoc,
    ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv hκ k ω hρ hr ψ n j hj,
    ← TopPair.singularHomologyMap_comp,
    ← eqToHom_naturality (fun m ↦ TopPair.singularHomologyMap _ (ModuleCat.of k k) m) hn,
    ← eqToHom_naturality (fun m ↦ TopPair.singularHomologyMap _ (ModuleCat.of k k) m) hn,
    reassoc_of% (hτ j hj)]

/-- *Naturality of the twisted homology of finitely many disc-bundle attachments along bundle
isomorphisms, through the Thom pairs.* Let $`\varphi j b : E'_j b \simeq E_j b` be fibrewise
isomorphisms of real vector bundles with continuous total-space maps, let $`\rho' j` be fibre gauges
of $`E' j`, which $`\varphi j` need not carry to the $`\rho j`, and let
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` and
$`\psi' j : (D_{\rho' j}(E' j), S_{\rho' j}(E' j)) \longrightarrow (X', A')` be maps of pairs which
together induce isomorphisms on $`H_n(-; k)` from the direct sums. Let $`\iota j` and $`\iota' j` be
the inclusions of the disc-sphere pairs into the Thom pairs and $`\varphi_j^*` the map of Thom pairs
of $`\varphi j`. If a map of pairs $`\tau : (X', A') \longrightarrow (X, A)` satisfies
$`\psi' j_* \gg \tau_* = \iota' j_* \gg \varphi_j^* \gg (\iota j)_*^{-1} \gg \psi j_*` on
$`H_n(-; k)` for every $`j`, then $`\tau_*` followed by
$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` is
$`H_n(X', A'; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E' j) \otimes k)` followed by the
direct sum of the changes of coefficients along the isomorphisms $`o(E' j) \cong o(E j)` induced by
the $`\varphi j`, over every commutative ring {lean}`k`. -/
@[reassoc]
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_thomPair
    {ρ' : ∀ j, TotalSpace (F j) (E' j) → ℝ} (hρ' : ∀ j, IsFiberGauge (ρ' j))
    (ψ' : ∀ j, gaugeDiscSpherePair (ρ' j) ⟶ P') {φ : ∀ j b, E' j b ≃L[ℝ] E j b}
    (hφ : ∀ j, Continuous fun v : TotalSpace (F j) (E' j) ↦
      TotalSpace.mk' (F j) v.proj (φ j v.proj v.snd))
    (τ : P' ⟶ P) (n : ℕ)
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)]
    (hτ : ∀ j,
      haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ j) (ModuleCat.of k k) n
      TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n ≫
          TopPair.singularHomologyMap τ (ModuleCat.of k k) n =
        TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ' j)) (ModuleCat.of k k) n ≫
          TopPair.singularHomologyMap
            (thomPairMapOfFiberwise (g := ContinuousMap.id (B j)) (hφ j)) (ModuleCat.of k k) n ≫
          inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ j)) (ModuleCat.of k k) n) ≫
          TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n) :
    TopPair.singularHomologyMap τ (ModuleCat.of k k) n ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ hr ψ n).hom =
      (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ' hr ψ' n).hom ≫
        biproduct.map fun j : {j // r j ≤ n} ↦ twistedHomologyCoefficientMap
          (signLocalSystemIsoOfFiberwise k (hκ j) (hκ j) (hφ j)).inv (n - r j) := by
  rw [← cancel_epi (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)]
  refine biproduct.hom_ext' _ _ fun j ↦ ?_
  rw [biproduct.ι_desc_assoc, biproduct.ι_desc_assoc]
  by_cases hj : r j ≤ n
  · -- On a summand of rank at most `n`, `τ` acts through the Thom pairs by `hτ`, and the square is
    -- that of one disc-sphere pair, read in degree `n = (n - r j) + r j`.
    have hn : n = n - r j + finrank ℝ (F j) := by rw [hr j, Nat.sub_add_cancel hj]
    have hdeg := eqToHom_naturality (fun m ↦
      haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ j) (ModuleCat.of k k) m
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ' j)) (ModuleCat.of k k) m ≫
        TopPair.singularHomologyMap
          (thomPairMapOfFiberwise (g := ContinuousMap.id (B j)) (hφ j)) (ModuleCat.of k k) m ≫
        inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ j)) (ModuleCat.of k k) m)) hn
    simp only [Category.assoc] at hdeg
    have h :=
      singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom
        hκ k ω hρ hr ψ n j hj
    have h' :=
      singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom
        hκ k ω hρ' hr ψ' n j hj
    rw [reassoc_of% (hτ j), h, reassoc_of% h', biproduct.ι_map,
      ← gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair_assoc,
      reassoc_of% hdeg]
  · exact (isZero_singularHomology_gaugeDiscSpherePair (hρ' j) _ (by rw [hr j]; omega)).eq_of_src
      _ _

/-- *Naturality of the twisted homology of finitely many disc-bundle attachments along bundle
isomorphisms.* Let $`\varphi j b : E'_j b \simeq E_j b` be fibrewise isomorphisms of real vector
bundles with continuous total-space maps, carrying fibre gauges $`\rho' j` of $`E' j` to the fibre
gauges $`\rho j` of $`E j`, and let
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` and
$`\psi' j : (D_{\rho' j}(E' j), S_{\rho' j}(E' j)) \longrightarrow (X', A')` be maps of pairs which
together induce isomorphisms on $`H_n(-; k)` from the direct sums. If a map of pairs
$`\tau : (X', A') \longrightarrow (X, A)` satisfies $`\psi' j \gg \tau = \varphi_j^* \gg \psi j` for
every $`j`, then $`\tau_*` followed by
$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` is
$`H_n(X', A'; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E' j) \otimes k)` followed by the
direct sum of the changes of coefficients along the isomorphisms $`o(E' j) \cong o(E j)` induced by
the $`\varphi j`, over every commutative ring {lean}`k`. -/
@[reassoc]
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality
    {ρ' : ∀ j, TotalSpace (F j) (E' j) → ℝ} (hρ' : ∀ j, IsFiberGauge (ρ' j))
    (ψ' : ∀ j, gaugeDiscSpherePair (ρ' j) ⟶ P') {φ : ∀ j b, E' j b ≃L[ℝ] E j b}
    (hφ : ∀ j, Continuous fun v : TotalSpace (F j) (E' j) ↦
      TotalSpace.mk' (F j) v.proj (φ j v.proj v.snd))
    (hρρ' : ∀ j (v : TotalSpace (F j) (E' j)),
      ρ j (TotalSpace.mk' (F j) v.proj (φ j v.proj v.snd)) = ρ' j v)
    (τ : P' ⟶ P) (hτ : ∀ j, ψ' j ≫ τ =
      gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id (B j)) (hφ j) (hρρ' j) ≫ ψ j)
    (n : ℕ) [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)] :
    TopPair.singularHomologyMap τ (ModuleCat.of k k) n ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ hr ψ n).hom =
      (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ' hr ψ' n).hom ≫
        biproduct.map fun j : {j // r j ≤ n} ↦ twistedHomologyCoefficientMap
          (signLocalSystemIsoOfFiberwise k (hκ j) (hκ j) (hφ j)).inv (n - r j) := by
  refine singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_thomPair
    hκ k ω hρ hr ψ hρ' ψ' hφ τ n fun j ↦ ?_
  rw [← TopPair.singularHomologyMap_comp, hτ, TopPair.singularHomologyMap_comp,
    singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id (B j)) (hφ j)
      (hρρ' j) (hρ j) (hρ' j)]
  simp only [Category.assoc]

/-- *The twisted homology of finitely many disc-bundle attachments depends only on their readings on
the Thom pairs.* Let $`\rho j` and $`\rho' j` be two fibre gauges on each of finitely many real
vector bundles $`E j \to B j` of ranks $`r j`, and let
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` and
$`\psi' j : (D_{\rho' j}(E j), S_{\rho' j}(E j)) \longrightarrow (X', A')` be maps of pairs which
together induce isomorphisms on $`H_n(-; k)` from the direct sums. Let {lean}`x` and {lean}`x'` be
maps from $`H_n(X, A; k)` and $`H_n(X', A'; k)` to a common target, such as the maps induced by
inclusions into a common pair. Through the inclusions
$`\iota_{\rho j} : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (E j, (E j)_0)` into the Thom
pairs, which are isomorphisms on homology, suppose that
$`(\iota_{\rho j})_*^{-1} \gg (\psi j)_* \gg x = (\iota_{\rho' j})_*^{-1} \gg (\psi' j)_* \gg x'`
for every bundle of rank $`r j \le n`. Then the inverses of
$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` and
$`H_n(X', A'; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)`
({name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`), followed by {lean}`x`
and {lean}`x'`, agree, over every commutative ring {lean}`k`. -/
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp
    (n : ℕ) {ρ' : ∀ j, TotalSpace (F j) (E j) → ℝ} (hρ' : ∀ j, IsFiberGauge (ρ' j))
    (ψ' : ∀ j, gaugeDiscSpherePair (ρ' j) ⟶ P')
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)]
    {Z : ModuleCat.{w} k} (x : P.singularHomology (ModuleCat.of k k) n ⟶ Z)
    (x' : P'.singularHomology (ModuleCat.of k k) n ⟶ Z)
    (hx : ∀ j, r j ≤ n →
      haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ j) (ModuleCat.of k k) n
      haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ' j) (ModuleCat.of k k) n
      inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ j)) (ModuleCat.of k k) n) ≫
          TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n ≫ x =
        inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ' j)) (ModuleCat.of k k) n) ≫
          TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n ≫ x') :
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ hr ψ n).inv ≫ x =
      (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs hκ k ω hρ' hr ψ' n).inv ≫
        x' := by
  refine biproduct.hom_ext' _ _ fun ⟨j, hj⟩ ↦ ?_
  rw [ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_assoc,
    ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_assoc]
  -- On the summand of `E j` both sides start with the inverse of the twisted Thom isomorphism of
  -- `E j`, which does not see the gauge.
  simp only [gaugeDiscSpherePairSingularHomologyIsoTwistedHomology, Iso.trans_inv, asIso_inv,
    Category.assoc]
  congr 1
  -- Move the degree identification `(n - r j) + r j = n` past the inclusions into the Thom pair.
  have key : ∀ m (hm : m = n),
      haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ j) (ModuleCat.of k k) m
      haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ' j) (ModuleCat.of k k) m
      inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ j)) (ModuleCat.of k k) m) ≫
          eqToHom (by rw [hm]) ≫ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n ≫ x =
        inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ' j)) (ModuleCat.of k k) m) ≫
          eqToHom (by rw [hm]) ≫ TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n ≫ x' := by
    rintro m rfl
    simpa using hx j hj
  exact key _ (by rw [hr j, Nat.sub_add_cancel hj])

end Family

end VectorBundleOrientationCover

end TauCeti
