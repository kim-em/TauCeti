/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic
public import TauCeti.Geometry.Manifold.DeRham.IntegralLattice
public import TauCeti.Geometry.Manifold.Riemannian.CoulombGauge
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The decomposition of the group of smooth circle-valued maps

Let $`M` be a path-connected σ-compact manifold whose first integral singular homology group
$`H_1(M; \mathbb{Z})` is finitely generated, for instance a compact connected boundaryless manifold
({name}`TauCeti.addGroup_fg_singularHomology_of_isManifold`), and fix a base point $`x_0 \in M`. The
group $`C^{\infty}(M, U(1))` of smooth circle-valued maps is the gauge group of a Hermitian line
bundle on $`M`. This file proves that it splits as

$`C^{\infty}(M, U(1)) \simeq U(1) \times \mathbb{Z}^b \times E_0`,
$`u = c \cdot \prod_j u_j^{n_j} \cdot \exp(i f)`,

where $`b = \dim H^1_{dR}(M)`, $`E_0` is the group of smooth real functions vanishing at $`x_0` (the
vanishing ideal {name}`TauCeti.smoothVanishingIdeal`), and the $`u_j` are smooth circle-valued maps
with $`u_j(x_0) = 1` whose periods form the basis of
$`\operatorname{Hom}(H_1(M; \mathbb{Z}), \mathbb{Z})` dual to the integral homology classes
$`c_1, \ldots, c_b` of {name}`TauCeti.deRhamCohomology.integralHomologyClass`
({forward}`TauCeti.circleMapEquiv`). The three components of $`u` are its value $`c = u(x_0)`, its
periods $`n_j = (2\pi i)^{-1} \int_{c_j} \operatorname{dlog} u`, and a based exponent $`f`. The
proof combines the two halves of the period theory of
{module}`TauCeti.Geometry.Manifold.DeRham.LogDeriv` and
{module}`TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods`: a map with vanishing periods is
$`\exp(i(g))` for a smooth real $`g` ({name}`TauCeti.circlePeriodHom_eq_one_iff`), and every
integral homomorphism of $`H_1(M; \mathbb{Z})` is the period homomorphism of a map
({name}`TauCeti.circlePeriodHom_surjective`). The generators $`u_j` are not unique: the
decomposition holds for any family of based maps with these periods, and
{forward}`TauCeti.basedCircleGenerator` is one such family. On a closed connected oriented
Riemannian manifold they can be chosen with harmonic logarithmic derivatives, by the global Coulomb
gauge
({forward}`TauCeti.exists_circlePeriodHom_eq_and_apply_eq_one_and_codifferential_circleLogDeriv_eq_zero`).

In abelian gauge theory a map $`u` acts on a connection $`A_0 + i b` of the line bundle through its
real logarithmic derivative $`-i \operatorname{dlog} u` ({name}`ContMDiffMap.circleLogDeriv`),
changing the closed part of $`b` by a multiple of it. The de Rham class of
$`-i \operatorname{dlog} u` ({name}`ContMDiffMap.circleLogDerivClass`) vanishes on the identity
component, the maps $`\exp(i(f))` ({name}`ContMDiffMap.circleLogDerivClass_circleExp`), and is
$`2\pi` times the integral class with the periods of $`u`
({name}`TauCeti.deRhamCohomology.homologyPeriod_circleLogDerivClass`): the large gauge
transformations translate the harmonic part of a connection by the lattice
$`2\pi H^1(M; \mathbb{Z})` ({name}`TauCeti.range_circleLogDerivClassHom`). The generators $`u_j`
translate it by $`2\pi \theta_j` for the integral basis $`\theta_j`
({forward}`TauCeti.circleLogDerivClass_eq_of_circlePeriodHom_eq`). Consequently every class of
$`H^1_{dR}(M)` is carried by a product of the generators into the half-open parallelotope
$`2\pi [0, 1)^b` of this basis
({forward}`TauCeti.exists_integralBasis_repr_sub_circleLogDerivClass_mem_Ico`), a fundamental domain
of the lattice. Its closure $`2\pi [0, 1]^b` is the compact parallelotope on which sequences of
connections are compared modulo gauge.

The integral period basis ({name}`TauCeti.deRhamCohomology.integralPeriodBasis`), the based maps
with prescribed periods ({name}`TauCeti.exists_circlePeriodHom_eq_and_apply_eq_one`) and the class
of $`-i \operatorname{dlog} u` with its basic properties live with the period theory they belong to,
in {module}`TauCeti.Geometry.Manifold.DeRham.IntegralLattice`,
{module}`TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods` and
{module}`TauCeti.Geometry.Manifold.DeRham.LogDeriv`.

## Main definitions

* {forward}`TauCeti.basedCircleGenerator`: smooth circle-valued maps with value $`1` at the base
  point whose periods are the vectors of the integral period basis.
* {forward}`TauCeti.circleMapEquiv`: the decomposition
  $`U(1) \times \mathbb{Z}^b \times E_0 \simeq C^{\infty}(M, U(1))`.

## Main results

* {forward}`TauCeti.exists_circlePeriodHom_eq_and_apply_eq_one_and_codifferential_circleLogDeriv_eq_zero`:
  on a closed connected oriented Riemannian manifold, a based map with prescribed periods whose
  $`-i \operatorname{dlog} u` is harmonic.
* {forward}`TauCeti.circleMapEquiv_apply`, {forward}`TauCeti.circleMapEquiv_symm_apply_fst`,
  {forward}`TauCeti.toAdd_circleMapEquiv_symm_apply_snd_fst`,
  {forward}`TauCeti.circleExp_circleMapEquiv_symm_apply_snd_snd`: the decomposition and its
  components.
* {forward}`TauCeti.circleLogDerivClass_eq_of_circlePeriodHom_eq`: a generator translates the
  harmonic part of a connection by $`2\pi` times the corresponding vector of the integral basis.
* {forward}`TauCeti.exists_integralBasis_repr_sub_circleLogDerivClass_mem_Ico`: every class of
  $`H^1_{dR}(M)` is congruent, modulo the classes of products of generators, to one in the
  half-open parallelotope $`2\pi [0, 1)^b`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b⁺ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003: proof of Lemma 5, p. 6 (the
  components of the gauge group), and §4.1, p. 10 (the translation of the harmonic part of a
  connection by the integral lattice).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (the gauge group of
  circle-valued maps).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold Real

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open deRhamCohomology

/-! ### Based generators -/

section Based

variable [SigmaCompactSpace M] [PathConnectedSpace M]
  [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

variable (I) in
/-- The *based generators* $`u_1, \ldots, u_b` of the components of $`C^{\infty}(M, U(1))`: smooth
circle-valued maps with value $`1` at {lean}`x₀`
({forward}`TauCeti.basedCircleGenerator_apply_self`) whose periods are the vectors of the integral
period basis ({forward}`TauCeti.circlePeriodHom_basedCircleGenerator`). They are a choice; any
family with these two properties serves in {forward}`TauCeti.circleMapEquiv`. -/
def basedCircleGenerator (x₀ : M) (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    C^∞⟮I, M; 𝓡 1, Circle⟯ :=
  (exists_circlePeriodHom_eq_and_apply_eq_one (I := I) x₀
    (.ofAdd (integralPeriodBasis I M j))).choose

/-- The based generators take the value $`1` at the base point. -/
@[simp]
theorem basedCircleGenerator_apply_self (x₀ : M) (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    basedCircleGenerator I x₀ j x₀ = 1 :=
  (exists_circlePeriodHom_eq_and_apply_eq_one (I := I) x₀
    (.ofAdd (integralPeriodBasis I M j))).choose_spec.2

/-- The periods of the based generator $`u_j` are the {lean}`j`-th vector of the integral period
basis. -/
@[simp]
theorem circlePeriodHom_basedCircleGenerator (x₀ : M)
    (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    circlePeriodHom I M (basedCircleGenerator I x₀ j) = .ofAdd (integralPeriodBasis I M j) :=
  (exists_circlePeriodHom_eq_and_apply_eq_one (I := I) x₀
    (.ofAdd (integralPeriodBasis I M j))).choose_spec.1

end Based

section Harmonic

variable [PathConnectedSpace M]

/-- *Based maps with prescribed periods and harmonic logarithmic derivative.* On a closed connected
oriented Riemannian manifold of positive dimension, every homomorphism
$`p : H_1(M; \mathbb{Z}) \to \mathbb{Z}` is the period homomorphism of a smooth circle-valued map
$`u` with value $`1` at a given point whose real logarithmic derivative $`-i \operatorname{dlog} u`
is coclosed, hence harmonic, being closed. Such maps are harmonic choices of the generators of
{forward}`TauCeti.circleMapEquiv`. -/
theorem exists_circlePeriodHom_eq_and_apply_eq_one_and_codifferential_circleLogDeriv_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {m l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 1 + l = m) (x₀ : M)
    (p : Multiplicative (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ)) :
    ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, circlePeriodHom I M u = p ∧ u x₀ = 1 ∧
      SmoothForm.codifferential o hkl u.circleLogDeriv = 0 := by
  obtain ⟨u, hu, -⟩ := exists_circlePeriodHom_eq_and_apply_eq_one (I := I) x₀ p
  -- The global Coulomb gauge `d*(-i dlog u - df) = 0`; dividing `u` by `exp (i f)` removes `df`.
  obtain ⟨f, -, hf⟩ :=
    SmoothForm.exists_codifferential_sub_mextDerivₗ_eq_zero o hkl u.circleLogDeriv
  set g : C^∞⟮I, M; ℝ⟯ := ⟨_, SmoothForm.contMDiff_apply_zero f⟩
  set v := u * g.circleExp⁻¹
  refine ⟨v * ContMDiffMap.const (v x₀)⁻¹, by simp [v, hu], by simp, ?_⟩
  rw [ContMDiffMap.circleLogDeriv_mul, ContMDiffMap.circleLogDeriv_const, add_zero,
    ContMDiffMap.circleLogDeriv_mul, ContMDiffMap.circleLogDeriv_inv,
    ContMDiffMap.circleLogDeriv_circleExp,
    ← SmoothForm.eq_ofFunction, ← sub_eq_add_neg]
  exact hf

end Harmonic

/-! ### The decomposition -/

section Decomposition

variable {x₀ : M} {u : Fin (finrank ℝ (deRhamCohomology I M 1)) → C^∞⟮I, M; 𝓡 1, Circle⟯}

/-- The homomorphism $`(c, n, f) \mapsto c \cdot \prod_j u_j^{n_j} \cdot \exp(i f)` behind
{forward}`TauCeti.circleMapEquiv`. -/
private def circleMapHom (u : Fin (finrank ℝ (deRhamCohomology I M 1)) → C^∞⟮I, M; 𝓡 1, Circle⟯)
    (x₀ : M) :
    Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
        Multiplicative (smoothVanishingIdeal I x₀) →*
      C^∞⟮I, M; 𝓡 1, Circle⟯ where
  toFun p := ContMDiffMap.const p.1 * (∏ j, u j ^ p.2.1.toAdd j) *
    (p.2.2.toAdd : C^∞⟮I, M; ℝ⟯).circleExp
  map_one' := ContMDiffMap.ext fun x ↦ by simp [ContMDiffMap.const_apply]
  map_mul' p q := by
    have hc : (ContMDiffMap.const (p.1 * q.1) : C^∞⟮I, M; 𝓡 1, Circle⟯) =
        ContMDiffMap.const p.1 * ContMDiffMap.const q.1 := by
      ext x
      simp
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib, AddMemClass.coe_add, ContMDiffMap.circleExp_add, hc]
    ac_rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem circleMapHom_apply (p : Circle ×
    Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
      Multiplicative (smoothVanishingIdeal I x₀)) :
    circleMapHom u x₀ p = ContMDiffMap.const p.1 * (∏ j, u j ^ p.2.1.toAdd j) *
      (p.2.2.toAdd : C^∞⟮I, M; ℝ⟯).circleExp :=
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem circleMapHom_apply_apply (p : Circle ×
    Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
      Multiplicative (smoothVanishingIdeal I x₀))
    (x : M) :
    circleMapHom u x₀ p x =
      p.1 * (∏ j, u j x ^ p.2.1.toAdd j) * Circle.exp ((p.2.2.toAdd : C^∞⟮I, M; ℝ⟯) x) := by
  simp only [circleMapHom_apply, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_prod,
    Finset.prod_apply, ContMDiffMap.coe_zpow, Pi.pow_apply, ContMDiffMap.const_apply,
    ContMDiffMap.circleExp_apply]

variable [SigmaCompactSpace M] [PathConnectedSpace M]
  [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

/-- The periods of a product $`\prod_j u_j^{n_j}` of maps whose periods are the integral period
basis are the homomorphism with coordinates $`n_j`. -/
theorem circlePeriodHom_prod_zpow
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j))
    (n : Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) :
    circlePeriodHom I M (∏ j, u j ^ n j) = .ofAdd ((integralPeriodBasis I M).equivFun.symm n) := by
  simp only [map_prod, map_zpow, hu, Basis.equivFun_symm_apply, ofAdd_sum, ofAdd_zsmul]

private theorem circleMapHom_injective (hu₀ : ∀ j, u j x₀ = 1)
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j)) :
    Function.Injective (circleMapHom u x₀) := by
  refine (injective_iff_map_eq_one _).mpr fun ⟨c, n, f⟩ h ↦ ?_
  -- The periods of the product are those of `∏ⱼ uⱼ^(nⱼ)`, which vanish only for `n = 0`.
  have hn : n = 1 := by
    have hp := congrArg (circlePeriodHom I M) h
    simp only [circleMapHom_apply, map_mul, circlePeriodHom_const, circlePeriodHom_circleExp,
      one_mul, mul_one, map_one, circlePeriodHom_prod_zpow hu] at hp
    exact toAdd_eq_zero.mp ((integralPeriodBasis I M).equivFun.symm.map_eq_zero_iff.mp
      (ofAdd_eq_one.mp hp))
  subst hn
  have hf₀ : (f.toAdd : C^∞⟮I, M; ℝ⟯) x₀ = 0 := mem_smoothVanishingIdeal_iff.mp f.toAdd.property
  -- Evaluating at the base point gives `c = 1`, and then `exp (i f) = 1` forces `f = 0`.
  have hc : c = 1 := by
    have h₀ := congrArg (fun v : C^∞⟮I, M; 𝓡 1, Circle⟯ ↦ v x₀) h
    simp only [circleMapHom_apply_apply] at h₀
    simpa [hu₀, hf₀] using h₀
  subst hc
  have hf : (f.toAdd : C^∞⟮I, M; ℝ⟯).circleExp = 1 := by
    refine ContMDiffMap.ext fun x ↦ ?_
    have hx := congrArg (fun v : C^∞⟮I, M; 𝓡 1, Circle⟯ ↦ v x) h
    simp only [circleMapHom_apply_apply] at hx
    simpa using hx
  have hf' := ContMDiffMap.eq_zero_of_circleExp_eq_one hf hf₀
  simp only [Prod.mk_eq_one, true_and]
  exact toAdd_eq_zero.mp (Subtype.ext hf')

private theorem circleMapHom_surjective
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j)) :
    Function.Surjective (circleMapHom u x₀) := by
  intro v
  -- Dividing by `∏ⱼ uⱼ^(nⱼ)`, with `nⱼ` the periods of `v`, leaves a map with trivial periods.
  set n : Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ :=
    fun j ↦ (circlePeriodHom I M v).toAdd (integralHomologyClass I M j)
  have hper : circlePeriodHom I M (v * (∏ j, u j ^ n j)⁻¹) = 1 := by
    rw [map_mul, map_inv, circlePeriodHom_prod_zpow hu, mul_inv_eq_one]
    refine Multiplicative.toAdd.injective ((integralPeriodBasis I M).equivFun.injective ?_)
    ext j
    simp [n, Finsupp.single_apply]
  obtain ⟨g, hg, hvg⟩ := circlePeriodHom_eq_one_iff.mp hper
  -- The exponent, normalized to vanish at `x₀`, and the constant `exp (i g(x₀))`.
  let g' : C^∞⟮I, M; ℝ⟯ := ⟨g, hg⟩
  let f : smoothVanishingIdeal I x₀ :=
    ⟨g' - ContMDiffMap.const (g x₀), by
      rw [mem_smoothVanishingIdeal_iff, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coeFn_mk,
        ContMDiffMap.const_apply, sub_self]⟩
  refine ⟨(Circle.exp (g x₀), .ofAdd n, .ofAdd f), ContMDiffMap.ext fun x ↦ ?_⟩
  have hx := hvg x
  simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_inv, Pi.mul_apply, Pi.inv_apply,
    ContMDiffMap.coe_prod, Finset.prod_apply, ContMDiffMap.coe_zpow, Pi.pow_apply,
    mul_inv_eq_iff_eq_mul] at hx
  rw [circleMapHom_apply_apply, hx]
  have hfx : ((Multiplicative.ofAdd f).toAdd : C^∞⟮I, M; ℝ⟯) x = g x - g x₀ := by
    simp only [f, toAdd_ofAdd]
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coeFn_mk, ContMDiffMap.const_apply]
  rw [hfx, Circle.exp_sub, div_eq_mul_inv]
  calc Circle.exp (g x₀) * (∏ j, u j x ^ n j) * (Circle.exp (g x) * (Circle.exp (g x₀))⁻¹)
      = Circle.exp (g x₀) * (Circle.exp (g x₀))⁻¹ * (Circle.exp (g x) * ∏ j, u j x ^ n j) := by
        ac_rfl
    _ = Circle.exp (g x) * ∏ j, u j x ^ n j := by rw [mul_inv_cancel, one_mul]

variable (u x₀) in
/-- *The decomposition of the gauge group of a line bundle.* On a path-connected σ-compact manifold
{lean}`M` with finitely generated $`H_1(M; \mathbb{Z})`, a base point {lean}`x₀` and smooth
circle-valued maps $`u_j` with $`u_j(x_0) = 1` whose periods are the integral period basis, every
smooth circle-valued map is uniquely $`c \cdot \prod_j u_j^{n_j} \cdot \exp(i f)` with
$`c \in U(1)`, $`n \in \mathbb{Z}^b` and $`f` a smooth real function vanishing at {lean}`x₀`
({forward}`TauCeti.circleMapEquiv_apply`): the gauge group is
$`U(1) \times \mathbb{Z}^b \times E_0`. The components of $`v` are $`v(x_0)`
({forward}`TauCeti.circleMapEquiv_symm_apply_fst`) and its periods on the integral homology classes
({forward}`TauCeti.toAdd_circleMapEquiv_symm_apply_snd_fst`). The based generators
{name}`TauCeti.basedCircleGenerator` are such a family. -/
def circleMapEquiv (hu₀ : ∀ j, u j x₀ = 1)
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j)) :
    Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
        Multiplicative (smoothVanishingIdeal I x₀) ≃*
      C^∞⟮I, M; 𝓡 1, Circle⟯ :=
  MulEquiv.ofBijective (circleMapHom u x₀)
    ⟨circleMapHom_injective hu₀ hu, circleMapHom_surjective hu⟩

variable (hu₀ : ∀ j, u j x₀ = 1)
  (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j))

/-- The value of the decomposition: $`(c, n, f) \mapsto c \cdot \prod_j u_j^{n_j} \cdot \exp(i f)`.
-/
@[simp]
theorem circleMapEquiv_apply (p : Circle ×
    Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
      Multiplicative (smoothVanishingIdeal I x₀))
    (x : M) :
    circleMapEquiv x₀ u hu₀ hu p x =
      p.1 * (∏ j, u j x ^ p.2.1.toAdd j) * Circle.exp ((p.2.2.toAdd : C^∞⟮I, M; ℝ⟯) x) :=
  circleMapHom_apply_apply p x

/-- The constant component of a map in the decomposition is its value at the base point. -/
@[simp]
theorem circleMapEquiv_symm_apply_fst (v : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    ((circleMapEquiv x₀ u hu₀ hu).symm v).1 = v x₀ := by
  have hf₀ :=
    mem_smoothVanishingIdeal_iff.mp ((circleMapEquiv x₀ u hu₀ hu).symm v).2.2.toAdd.property
  conv_rhs => rw [← (circleMapEquiv x₀ u hu₀ hu).apply_symm_apply v]
  rw [circleMapEquiv_apply]
  simp [hu₀, hf₀]

/-- The lattice component of a map in the decomposition consists of its periods on the integral
homology classes. -/
@[simp]
theorem toAdd_circleMapEquiv_symm_apply_snd_fst (v : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    ((circleMapEquiv x₀ u hu₀ hu).symm v).2.1.toAdd j =
      (circlePeriodHom I M v).toAdd (integralHomologyClass I M j) := by
  set p := (circleMapEquiv x₀ u hu₀ hu).symm v
  have hv : circleMapHom u x₀ p = v := (circleMapEquiv x₀ u hu₀ hu).apply_symm_apply v
  rw [← hv, circleMapHom_apply]
  simp [circlePeriodHom_prod_zpow hu]

/-- The exponent component of a map {lean}`v` in the decomposition: $`\exp(i(f))` is {lean}`v`
divided by its value at the base point and by the product $`\prod_j u_j^{n_j}` of the generators to
its periods $`n_j` on the integral homology classes. -/
@[simp]
theorem circleExp_circleMapEquiv_symm_apply_snd_snd (v : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    ((((circleMapEquiv x₀ u hu₀ hu).symm v).2.2.toAdd : C^∞⟮I, M; ℝ⟯)).circleExp =
      v * ContMDiffMap.const (v x₀)⁻¹ *
        (∏ j, u j ^ (circlePeriodHom I M v).toAdd (integralHomologyClass I M j))⁻¹ := by
  set p := (circleMapEquiv x₀ u hu₀ hu).symm v
  have hv : circleMapEquiv x₀ u hu₀ hu p = v := (circleMapEquiv x₀ u hu₀ hu).apply_symm_apply v
  rw [← circleMapEquiv_symm_apply_fst hu₀ hu v]
  simp_rw [← toAdd_circleMapEquiv_symm_apply_snd_fst hu₀ hu v]
  refine ContMDiffMap.ext fun x ↦ ?_
  conv_rhs => rw [← hv]
  simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_inv, Pi.mul_apply, Pi.inv_apply,
    ContMDiffMap.coe_prod, Finset.prod_apply, ContMDiffMap.coe_zpow, Pi.pow_apply,
    ContMDiffMap.const_apply, ContMDiffMap.circleExp_apply, circleMapEquiv_apply,
    MulEquiv.symm_apply_apply]
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  ac_rfl

end Decomposition

/-! ### The classes of the generators and the fundamental parallelotope -/

section Parallelotope

variable [SigmaCompactSpace M] [PathConnectedSpace M]
  [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

/-- *The generators translate by the integral basis.* A map whose periods are the {lean}`j`-th
vector of the integral period basis has class $`[-i \operatorname{dlog} v] = 2\pi \theta_j`. -/
theorem circleLogDerivClass_eq_of_circlePeriodHom_eq {v : C^∞⟮I, M; 𝓡 1, Circle⟯}
    {j : Fin (finrank ℝ (deRhamCohomology I M 1))}
    (hv : circlePeriodHom I M v = .ofAdd (integralPeriodBasis I M j)) :
    v.circleLogDerivClass = (2 * π) • integralBasis I M j := by
  refine homologyPeriod_injective (AddMonoidHom.ext fun c ↦ ?_)
  rw [homologyPeriod_circleLogDerivClass, hv, toAdd_ofAdd, map_smul, AddMonoidHom.smul_apply,
    homologyPeriod_integralBasis, smul_eq_mul, mul_comm]

/-- The class of $`-i \operatorname{dlog} u_j` for the based generator $`u_j` is $`2\pi \theta_j`.
-/
@[simp]
theorem circleLogDerivClass_basedCircleGenerator (x₀ : M)
    (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    (basedCircleGenerator I x₀ j).circleLogDerivClass = (2 * π) • integralBasis I M j :=
  circleLogDerivClass_eq_of_circlePeriodHom_eq (circlePeriodHom_basedCircleGenerator x₀ j)

/-- *The fundamental parallelotope.* For any maps $`u_j` whose periods are the integral period
basis, such as the based generators {name}`TauCeti.basedCircleGenerator` or the harmonic ones of
{name}`TauCeti.exists_circlePeriodHom_eq_and_apply_eq_one_and_codifferential_circleLogDeriv_eq_zero`,
every class $`x \in H^1_{dR}(M)` is carried by a product $`\prod_j u_j^{n_j}` into the half-open
parallelotope $`2\pi [0, 1)^b` of the integral basis: the coordinates of
$`x - [-i \operatorname{dlog} \prod_j u_j^{n_j}]` in the integral basis lie in $`[0, 2\pi)`. -/
theorem exists_integralBasis_repr_sub_circleLogDerivClass_mem_Ico
    {u : Fin (finrank ℝ (deRhamCohomology I M 1)) → C^∞⟮I, M; 𝓡 1, Circle⟯}
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j))
    (x : deRhamCohomology I M 1) :
    ∃ n : Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ, ∀ j,
      (integralBasis I M).repr (x - (∏ i, u i ^ n i).circleLogDerivClass) j ∈
        Ico 0 (2 * π) := by
  refine ⟨fun j ↦ ⌊(integralBasis I M).repr x j / (2 * π)⌋, fun j ↦ ?_⟩
  simp only [ContMDiffMap.circleLogDerivClass_prod, ContMDiffMap.circleLogDerivClass_zpow,
    circleLogDerivClass_eq_of_circlePeriodHom_eq (hu _), map_sub, map_sum, map_zsmul, map_smul,
    Basis.repr_self, sub_apply, sum_apply, smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, zsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact ⟨Int.sub_floor_div_mul_nonneg _ Real.two_pi_pos,
    Int.sub_floor_div_mul_lt _ Real.two_pi_pos⟩

end Parallelotope

end TauCeti
