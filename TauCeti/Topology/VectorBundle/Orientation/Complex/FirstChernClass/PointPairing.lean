/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Conjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Point pairings of conjugate universal lines

Let $`D` be a complex vector bundle over $`X \times Y`, such as a universal line over $`X` times a
moduli space $`Y`. The slant product $`\mu = c_1(D) / x \in H^q(Y; \mathbb{Z})` of its first Chern
class by a homology class $`x \in H_p(X)`, $`p + q = 2`, is the point class of $`Y` for $`x` the
class of a point ($`q = 2`) and a loop class for $`x` a loop ($`q = 1`). Read in the integral
cohomology ring of $`Y` (unit chain coefficients and values, through the coefficient isomorphism
{name}`TauCeti.integralCoeffIso` of {lean}`ULift ℤ` with $`\mathbb{Z}`), it has cup powers
$`\mu^d \in H^{d q}(Y; \mathbb{Z})` ({name}`TopCat.singularCohomologyPow`). When $`Y` is a compact
oriented manifold of dimension $`n = d q`, the integer $`\langle\mu^d, [Y]\rangle` is the point
pairing of $`Y`: for the charge-one universal line over a Seiberg–Witten moduli space $`Y` of
dimension $`2 d` and $`x` the class of a point, it is the point-insertion invariant
$`\langle\mu^d, [Y]\rangle`.

Suppose that a map $`g : Y \to Y'` is covered by fibrewise conjugate-linear isomorphisms
$`D_{x, y} \simeq D'_{x, g y}` of universal lines, as charge conjugation
$`(A, \psi) \mapsto (\bar{A}, j \psi)` covers the map from the configurations of a
$`\mathrm{Spin}^c` structure to those of its conjugate. Then $`g` pulls $`\mu'` back to $`-\mu`
({name}`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise`),
so it pulls the cup power $`\mu'^d` back to $`(-1)^d \mu^d`
({forward}`TauCeti.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise`),
and for every homology class $`z` of $`Y` of degree $`d q`,

$`\langle\mu'^d, g_* z\rangle = (-1)^d \langle\mu^d, z\rangle`

({forward}`TauCeti.singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul_of_conjugateFiberwise`).
For compact oriented manifolds $`Y = M`, $`Y' = M'` of dimension $`n = d q` with $`M'` preconnected,
$`g` carries $`[M]` to $`\deg g \cdot [M']`, so the point pairings of the two universal lines
satisfy

$`\deg g \cdot \langle\mu'^d, [M']\rangle = (-1)^d \langle\mu^d, [M]\rangle`

({forward}`TauCeti.degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise`). When
$`g` has nonzero degree, for instance when it is a homeomorphism, one point pairing vanishes exactly
when the other does
({forward}`TauCeti.singularKronecker_singularCohomologyPow_ne_zero_iff_of_conjugateFiberwise`). For
charge conjugation, a homeomorphism of the moduli spaces, the degree of $`g` is the sign
$`\varepsilon_{\det}` of its action on their orientations, and the total sign
$`\varepsilon_{\det} (-1)^d` is the topological sign of
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign")}`TauCeti.SeibergWitten.neg_one_pow_mul_neg_one_pow_eq_negOnePow`;
this file does not construct the moduli spaces or that orientation map.

## Main results

* {forward}`TauCeti.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise`:
  $`g^* (\mu'^d) = (-1)^d \mu^d`.
* {forward}`TauCeti.singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul_of_conjugateFiberwise`:
  $`\langle\mu'^d, g_* z\rangle = (-1)^d \langle\mu^d, z\rangle`.
* {forward}`TauCeti.degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise`:
  $`\deg g \cdot \langle\mu'^d, [M']\rangle = (-1)^d \langle\mu^d, [M]\rangle`.
* {forward}`TauCeti.singularKronecker_singularCohomologyPow_ne_zero_iff_of_conjugateFiberwise`: for
  $`\deg g \ne 0`, $`\langle\mu'^d, [M']\rangle \ne 0` if and only if
  $`\langle\mu^d, [M]\rangle \ne 0`.

## References

* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238
  (charge conjugation and the nonvanishing of the invariants of $`E` and $`K \otimes E^{-1}`).
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609 (the universal line bundles of Seiberg–Witten moduli spaces).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {X : Type} [TopologicalSpace X] {R : ModuleCat.{0} ℤ}

/- Slant products and cup powers are stated over an arbitrary commutative ring, so for `ℤ` they
carry the `ℤ`-linear structure `ModuleCat.instLinear` of a category of modules, as in
`TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Conjugate`. -/
attribute [local instance 1100] ModuleCat.instLinear

section Pullback

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {D' : X × Y' → Type} [∀ p, AddCommGroup (D' p)] [∀ p, Module ℂ (D' p)]
  [∀ p, TopologicalSpace (D' p)] [TopologicalSpace (TotalSpace F' D')] [FiberBundle F' D']
  [VectorBundle ℂ F' D']

/-- *A conjugate-linear map of universal lines pulls the cup powers of their slant classes back to
$`(-1)^d` times those of the source.* Let $`g : Y \to Y'` be covered by fibrewise conjugate-linear
isomorphisms $`\varphi p : D_{x, y} \simeq D'_{x, g y}`, continuous on total spaces, and read the
slant products $`\mu = c_1(D) / x` and $`\mu' = c_1(D') / x` by $`x \in H_p(X; R)`, $`p + q = 2`, in
integral cohomology. Then $`g^* (\mu'^d) = (-1)^d \cdot \mu^d` in $`H^n(Y; \mathbb{Z})`, $`n = d q`.
For {lean}`x` the class of a point these are the powers of the point classes. -/
theorem singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise
    {g : C(Y, Y')} {φ : ∀ p : X × Y, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) (d : ℕ)
    {n : ℕ} (hn : d * q = n) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) n
        (TopCat.singularCohomologyPow ((TopCat.of Y').singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) d hn) =
      (-1 : ℤ) ^ d • TopCat.singularCohomologyPow ((TopCat.of Y).singularCohomologyValueMap ℤ
        integralCoeffIso.hom q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q
          2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D)))) d hn := by
  rw [TopCat.singularCohomologyMap_singularCohomologyPow,
    ← TopCat.singularCohomologyValueMap_singularCohomologyMap_apply,
    singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise hφ, map_neg,
    TopCat.singularCohomologyPow_neg]
  -- `singularCohomologyPow_neg` multiplies by `(-1) ^ d` through the `ℤ`-module structure of the
  -- cohomology module, the statement through `zsmul`.
  exact int_smul_eq_zsmul _ _ _

/-- *The pairings of the cup powers of conjugate slant classes differ by $`(-1)^d`.* In the
situation of
{name}`TauCeti.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise`,
for every homology class $`z \in H_n(Y; \mathbb{Z})`, $`n = d q`,
$`\langle\mu'^d, g_* z\rangle = (-1)^d \cdot \langle\mu^d, z\rangle`. -/
theorem singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul_of_conjugateFiberwise
    {g : C(Y, Y')} {φ : ∀ p : X × Y, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) (d : ℕ)
    {n : ℕ} (hn : d * q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of Y)) :
    ((TopCat.of Y').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of Y').singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) d hn)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom z) =
      (-1 : ℤ) ^ d • ((TopCat.of Y).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of Y).singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F D)))) d hn)).hom z := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← TopCat.singularKronecker_naturality,
    singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise
      hφ, map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply]

end Pullback

section Degree

variable {M M' E E' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [PreconnectedSpace M']
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M']
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation M' E' n)
  (hE : finrank ℝ E = n) (hE' : finrank ℝ E' = n)
  {D : X × M → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {D' : X × M' → Type} [∀ p, AddCommGroup (D' p)] [∀ p, Module ℂ (D' p)]
  [∀ p, TopologicalSpace (D' p)] [TopologicalSpace (TotalSpace F' D')] [FiberBundle F' D']
  [VectorBundle ℂ F' D']

/-- *Point pairings of conjugate universal lines.* Let {lean}`M` and {lean}`M'` be compact oriented
{lean}`n`-manifolds with {lean}`M'` preconnected, and let $`g : M \to M'` be covered by fibrewise
conjugate-linear isomorphisms $`\varphi p : D_{x, y} \simeq D'_{x, g y}` of complex vector bundles
over $`X \times M` and $`X \times M'`, continuous on total spaces. For the slant products
$`\mu = c_1(D) / x` and $`\mu' = c_1(D') / x` by $`x \in H_p(X; R)`, $`p + q = 2`, read in integral
cohomology, and $`n = d q`,

$`\deg g \cdot \langle\mu'^d, [M']\rangle = (-1)^d \cdot \langle\mu^d, [M]\rangle`.

For universal lines over moduli spaces and {lean}`x` the class of a point, these are the point
pairings of the two moduli spaces. -/
theorem degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise
    {g : C(M, M')} {φ : ∀ p : X × M, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) (d : ℕ)
    (hn : d * q = n) :
    o.degree o' hE g • ((TopCat.of M').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of M').singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of M') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of M') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) d hn)).hom (o'.fundamentalClassOver hE' ℤ) =
      (-1 : ℤ) ^ d • ((TopCat.of M).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of M).singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of M) u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of M) 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F D)))) d hn)).hom (o.fundamentalClassOver hE ℤ) := by
  rw [← o.singularKronecker_singularCohomologyMap_fundamentalClassOver_eq_degree_smul o' hE ℤ hE',
    singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise
      hφ, map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply]

/-- *Nonvanishing of point pairings under charge conjugation.* In the situation of
{name}`TauCeti.degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise`, if
{lean}`g` has nonzero degree (for instance degree $`\pm1`, as a homeomorphism of connected oriented
manifolds does), then $`\langle\mu'^d, [M']\rangle \ne 0` if and only if
$`\langle\mu^d, [M]\rangle \ne 0`. -/
theorem singularKronecker_singularCohomologyPow_ne_zero_iff_of_conjugateFiberwise
    {g : C(M, M')} {φ : ∀ p : X × M, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (hg : o.degree o' hE g ≠ 0)
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) (d : ℕ)
    (hn : d * q = n) :
    ((TopCat.of M').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of M').singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of M') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of M') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) d hn)).hom (o'.fundamentalClassOver hE' ℤ) ≠ 0 ↔
      ((TopCat.of M).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of M).singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of M) u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of M) 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F D)))) d hn)).hom (o.fundamentalClassOver hE ℤ) ≠ 0 := by
  -- Both sides of the degree formula are nonzero integer multiples of one of the two pairings.
  rw [← smul_ne_zero_iff_right hg,
    degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise o o' hE hE' hφ u h x
      d hn, smul_ne_zero_iff_right (pow_ne_zero d (neg_ne_zero.2 one_ne_zero))]

end Degree

end TauCeti
