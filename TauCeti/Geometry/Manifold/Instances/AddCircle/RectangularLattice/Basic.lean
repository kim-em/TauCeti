/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The torus $`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` as the quotient of
$`\mathbb{C}` by a rectangular lattice

For positive periods $`p` and $`q`, the rectangular lattice $`\Lambda = p\mathbb{Z} + q i\mathbb{Z}`
of $`\mathbb{C}` ({forward}`TauCeti.rectangularLattice` applied to $`p` and $`q`) is the period
lattice of the period pair $`(p, q i)`. The map
$`z \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])` induces an additive isomorphism
$`\mathbb{C} / \Lambda \simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`
({forward}`TauCeti.rectangularLatticeQuotientAddEquiv`), which is a $`C^n` diffeomorphism for every
$`n`, analytic included ({forward}`TauCeti.rectangularLatticeQuotientDiffeomorph`), for the quotient
manifold structure of $`\mathbb{C} / \Lambda`, modelled on $`\mathbb{C}` as a real space, and the
product of the circle manifolds. Both directions are read through the covering maps
$`\mathbb{C} \to \mathbb{C} / \Lambda` and
$`\mathbb{R} \times \mathbb{R} \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`, which
are local diffeomorphisms; along them the isomorphism is the real-linear identification
$`\mathbb{C} \simeq \mathbb{R} \times \mathbb{R}`,
$`z \mapsto (\operatorname{Re} z, \operatorname{Im} z)`.

## Main definitions

* {forward}`TauCeti.rectangularPeriodPair` applied to $`p` and $`q`: the period pair $`(p, q i)`.
* {forward}`TauCeti.rectangularLattice` applied to $`p` and $`q`: the lattice
  $`p\mathbb{Z} + q i\mathbb{Z}` of $`\mathbb{C}`, the period lattice of
  {forward}`TauCeti.rectangularPeriodPair` applied to $`p` and $`q`
  ({forward}`TauCeti.rectangularLattice_eq`).
* {forward}`TauCeti.rectangularLatticeQuotientAddEquiv` applied to $`p` and $`q`: the isomorphism
  $`\mathbb{C} / \Lambda \simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`,
  $`[z] \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])`.
* {forward}`TauCeti.rectangularLatticeQuotientDiffeomorph` applied to $`p`, $`q` and $`n`: the same
  map as a $`C^n` diffeomorphism.

## Main results

* {forward}`TauCeti.mem_rectangularLattice_iff`: $`z \in \Lambda` exactly when
  $`[\operatorname{Re} z] = 0` and $`[\operatorname{Im} z] = 0`;
  {forward}`TauCeti.mem_rectangularLattice_iff_exists_int`: $`z \in \Lambda` exactly when
  $`z = m p + n q i` for integers $`m` and $`n`.
* {forward}`TauCeti.ofReal_mem_rectangularLattice`,
  {forward}`TauCeti.ofReal_mul_I_mem_rectangularLattice`: the generators $`p` and $`q i` lie in
  $`\Lambda`.
* {forward}`TauCeti.rectangularLatticeQuotientAddEquiv_mk`,
  {forward}`TauCeti.rectangularLatticeQuotientAddEquiv_symm_mk`: the isomorphism and its inverse on
  representatives.
* {forward}`TauCeti.hasMFDerivAt_rectangularLatticeQuotientAddEquiv`: its derivative at every point
  is $`z \mapsto (\operatorname{Re} z, \operatorname{Im} z)`.
* {forward}`TauCeti.mfderiv_rectangularLatticeQuotientAddEquiv`: the same, stated for
  {name}`mfderiv`.

## References

* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (tori $`\mathbb{C} / \Lambda` as Riemann surfaces).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

variable (p q : ℝ)

/-- The additive map $`z \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])` from $`\mathbb{C}`
onto $`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`. -/
private def addCircleProdMk : ℂ →+ AddCircle p × AddCircle q :=
  ((QuotientAddGroup.mk' _).comp Complex.reAddGroupHom).prod
    ((QuotientAddGroup.mk' _).comp Complex.imAddGroupHom)

private theorem addCircleProdMk_apply (z : ℂ) :
    addCircleProdMk p q z = ((z.re : AddCircle p), (z.im : AddCircle q)) :=
  (rfl)

private theorem addCircleProdMk_surjective : Surjective (addCircleProdMk p q) := by
  rintro ⟨a, b⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨⟨s, t⟩, rfl⟩

variable [hp : Fact (0 < p)] [hq : Fact (0 < q)]

/-- The period pair $`(p, q i)`, whose period lattice is {lean}`TauCeti.rectangularLattice p q`. -/
def rectangularPeriodPair : PeriodPair where
  ω₁ := p
  ω₂ := q * Complex.I
  indep := LinearIndependent.pair_iff.2 fun s t h ↦ by
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
      Complex.zero_re, Complex.zero_im] at hre him
    exact ⟨(mul_eq_zero.1 (by linarith)).resolve_right hp.out.ne',
      (mul_eq_zero.1 (by linarith)).resolve_right hq.out.ne'⟩

@[simp]
theorem rectangularPeriodPair_ω₁ : (rectangularPeriodPair p q).ω₁ = p :=
  (rfl)

@[simp]
theorem rectangularPeriodPair_ω₂ : (rectangularPeriodPair p q).ω₂ = q * Complex.I :=
  (rfl)

/-- The rectangular lattice $`p\mathbb{Z} + q i\mathbb{Z}` of $`\mathbb{C}`, the period lattice of
the period pair $`(p, q i)`. The quotient $`\mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z})` is the torus
$`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`
({forward}`TauCeti.rectangularLatticeQuotientAddEquiv`). -/
def rectangularLattice : AddSubgroup ℂ :=
  (rectangularPeriodPair p q).lattice.toAddSubgroup

/-- The rectangular lattice is the period lattice of {lean}`TauCeti.rectangularPeriodPair p q`, so
the {name}`PeriodPair` API (Weierstrass functions, lattice bases) applies to it. -/
theorem rectangularLattice_eq :
    rectangularLattice p q = (rectangularPeriodPair p q).lattice.toAddSubgroup :=
  (rfl)

/-- A complex number lies in the lattice $`p\mathbb{Z} + q i\mathbb{Z}` exactly when it is
$`m p + n q i` for integers $`m` and $`n`. -/
theorem mem_rectangularLattice_iff_exists_int {z : ℂ} :
    z ∈ rectangularLattice p q ↔ ∃ m n : ℤ, m * p + n * (q * Complex.I) = z :=
  PeriodPair.mem_lattice

/-- The period {lean}`p` lies in the lattice $`p\mathbb{Z} + q i\mathbb{Z}`. -/
theorem ofReal_mem_rectangularLattice : (p : ℂ) ∈ rectangularLattice p q :=
  (rectangularPeriodPair p q).ω₁_mem_lattice

/-- The period $`q i` lies in the lattice $`p\mathbb{Z} + q i\mathbb{Z}`. -/
theorem ofReal_mul_I_mem_rectangularLattice : (q : ℂ) * Complex.I ∈ rectangularLattice p q :=
  (rectangularPeriodPair p q).ω₂_mem_lattice

instance : DiscreteTopology (rectangularLattice p q) :=
  inferInstanceAs (DiscreteTopology (rectangularPeriodPair p q).lattice)

instance : IsZLattice ℝ (rectangularLattice p q).toIntSubmodule :=
  inferInstanceAs (IsZLattice ℝ (rectangularPeriodPair p q).lattice)

/-- A complex number lies in the lattice $`p\mathbb{Z} + q i\mathbb{Z}` exactly when its real part
vanishes in $`\mathbb{R} / p\mathbb{Z}` and its imaginary part in $`\mathbb{R} / q\mathbb{Z}`, that
is, when they are integer multiples of {lean}`p` and {lean}`q`. -/
theorem mem_rectangularLattice_iff {z : ℂ} :
    z ∈ rectangularLattice p q ↔ (z.re : AddCircle p) = 0 ∧ (z.im : AddCircle q) = 0 := by
  rw [rectangularLattice, Submodule.mem_toAddSubgroup, PeriodPair.mem_lattice]
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp [rectangularPeriodPair]⟩, ⟨n, by simp [rectangularPeriodPair]⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, Complex.ext (by simp [rectangularPeriodPair, hm])
      (by simp [rectangularPeriodPair, hn])⟩

/-- The lattice $`p\mathbb{Z} + q i\mathbb{Z}` is the kernel of
$`z \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])`. -/
private theorem rectangularLattice_eq_ker :
    rectangularLattice p q = (addCircleProdMk p q).ker := by
  ext z
  rw [mem_rectangularLattice_iff, AddMonoidHom.mem_ker, addCircleProdMk_apply, Prod.mk_eq_zero]

/-- *The torus $`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` is the complex torus
$`\mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z})`.* The map
$`[z] \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])` is an additive isomorphism
({forward}`TauCeti.rectangularLatticeQuotientAddEquiv_mk`,
{forward}`TauCeti.rectangularLatticeQuotientAddEquiv_symm_mk`); it is a diffeomorphism
({forward}`TauCeti.rectangularLatticeQuotientDiffeomorph`). -/
def rectangularLatticeQuotientAddEquiv : ℂ ⧸ rectangularLattice p q ≃+ AddCircle p × AddCircle q :=
  (QuotientAddGroup.quotientAddEquivOfEq (rectangularLattice_eq_ker p q)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (addCircleProdMk_surjective p q))

@[simp]
theorem rectangularLatticeQuotientAddEquiv_mk (z : ℂ) :
    rectangularLatticeQuotientAddEquiv p q z = ((z.re : AddCircle p), (z.im : AddCircle q)) :=
  (rfl)

@[simp]
theorem rectangularLatticeQuotientAddEquiv_symm_mk (s t : ℝ) :
    (rectangularLatticeQuotientAddEquiv p q).symm ((s : AddCircle p), (t : AddCircle q)) =
      ((⟨s, t⟩ : ℂ) : ℂ ⧸ rectangularLattice p q) :=
  (AddEquiv.symm_apply_eq _).2 (rectangularLatticeQuotientAddEquiv_mk p q ⟨s, t⟩).symm

/-- Along the covering maps $`\mathbb{C} \to \mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z})` and
$`\mathbb{R} \times \mathbb{R} \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`, the
isomorphism {name}`TauCeti.rectangularLatticeQuotientAddEquiv` is the identification
$`z \mapsto (\operatorname{Re} z, \operatorname{Im} z)` of $`\mathbb{C}` with
$`\mathbb{R} \times \mathbb{R}`. -/
theorem rectangularLatticeQuotientAddEquiv_comp_mk :
    rectangularLatticeQuotientAddEquiv p q ∘
        ((↑) : ℂ → ℂ ⧸ rectangularLattice p q) =
      Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) ∘ Complex.equivRealProdCLM :=
  funext fun z ↦ rectangularLatticeQuotientAddEquiv_mk p q z

/-- Along the covering maps
$`\mathbb{R} \times \mathbb{R} \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` and
$`\mathbb{C} \to \mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z})`, the inverse of
{name}`TauCeti.rectangularLatticeQuotientAddEquiv` is the identification $`(a, b) \mapsto a + b i`
of $`\mathbb{R} \times \mathbb{R}` with $`\mathbb{C}`. -/
theorem rectangularLatticeQuotientAddEquiv_symm_comp_prodMap :
    (rectangularLatticeQuotientAddEquiv p q).symm ∘
        Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) =
      ((↑) : ℂ → ℂ ⧸ rectangularLattice p q) ∘ Complex.equivRealProdCLM.symm :=
  funext fun z ↦ rectangularLatticeQuotientAddEquiv_symm_mk p q z.1 z.2

/-- The isomorphism
$`\mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z}) \simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`,
$`[z] \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])`, as a $`C^n` diffeomorphism, for the
quotient manifold structure of $`\mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z})`, modelled on
$`\mathbb{C}` as a real space, and the product of the circle manifolds. It is analytic for
$`n = \omega`. -/
def rectangularLatticeQuotientDiffeomorph (n : ℕ∞ω) :
    Diffeomorph 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (ℂ ⧸ rectangularLattice p q)
      (AddCircle p × AddCircle q) n where
  toEquiv := (rectangularLatticeQuotientAddEquiv p q).toEquiv
  contMDiff_toFun := by
    -- Read along the covering map of `ℂ ⧸ Λ`, the map is the composite of `z ↦ (Re z, Im z)` with
    -- the covering map of the torus.
    rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      ← ((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := n)
        ).contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl,
      rectangularLatticeQuotientAddEquiv_comp_mk]
    exact (AddCircle.isLocalDiffeomorph_prodMap_coe p q n).contMDiff.comp
      Complex.equivRealProdCLM.contDiff.contMDiff
  contMDiff_invFun := by
    rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv_symm,
      ← (AddCircle.isLocalDiffeomorph_prodMap_coe p q n).contMDiff_comp_iff
        (AddCircle.prodMap_coe_surjective p q) le_rfl,
      rectangularLatticeQuotientAddEquiv_symm_comp_prodMap]
    exact ((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := n)
      ).contMDiff.comp
      Complex.equivRealProdCLM.symm.contDiff.contMDiff

@[simp]
theorem coe_rectangularLatticeQuotientDiffeomorph (n : ℕ∞ω) :
    ⇑(rectangularLatticeQuotientDiffeomorph p q n) = rectangularLatticeQuotientAddEquiv p q :=
  (rfl)

@[simp]
theorem coe_rectangularLatticeQuotientDiffeomorph_symm (n : ℕ∞ω) :
    ⇑(rectangularLatticeQuotientDiffeomorph p q n).symm =
      (rectangularLatticeQuotientAddEquiv p q).symm :=
  (rfl)

/-- *The derivative of $`\mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z})`
$`\simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`.*
Read in the charts of the quotient and of the product of circles, whose tangent spaces are
$`\mathbb{C}` and $`\mathbb{R} \times \mathbb{R}`, the isomorphism
$`[z] \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])` has derivative the identification
$`z \mapsto (\operatorname{Re} z, \operatorname{Im} z)` at every point. -/
theorem hasMFDerivAt_rectangularLatticeQuotientAddEquiv (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (rectangularLatticeQuotientAddEquiv p q)
      (z : ℂ ⧸ rectangularLattice p q) (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have hΦ := ((rectangularLatticeQuotientDiffeomorph p q 1).mdifferentiable one_ne_zero
    (z : ℂ ⧸ rectangularLattice p q)).hasMFDerivAt
  rw [coe_rectangularLatticeQuotientDiffeomorph] at hΦ
  -- Along the covering map `ℂ → ℂ ⧸ Λ`, whose derivative is the identity, the isomorphism is the
  -- composite of `z ↦ (Re z, Im z)` with the covering map of the torus, whose derivative is the
  -- identity as well.
  have h₁ := hΦ.comp z ((rectangularLattice p q).hasMFDerivAt_quotientMk (𝕜 := ℝ) z)
  rw [rectangularLatticeQuotientAddEquiv_comp_mk] at h₁
  have h₂ := (AddCircle.hasMFDerivAt_prodMap_coe p q (Complex.equivRealProdCLM z)).comp z
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasMFDerivAt
  have hd : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (rectangularLatticeQuotientAddEquiv p q)
      (z : ℂ ⧸ rectangularLattice p q) = (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
    ext v
    exact congr($(h₁.mfderiv.symm.trans h₂.mfderiv) v)
  rwa [hd] at hΦ

/-- The isomorphism
$`\mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z}) \simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`
is continuous. -/
@[fun_prop]
theorem continuous_rectangularLatticeQuotientAddEquiv :
    Continuous (rectangularLatticeQuotientAddEquiv p q) := by
  rw [← coe_rectangularLatticeQuotientDiffeomorph p q 0]
  exact Diffeomorph.continuous _

/-- The differential of
$`\mathbb{C} / (p\mathbb{Z} + q i\mathbb{Z}) \simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`
at every point is the real-linear identification
$`z \mapsto (\operatorname{Re} z, \operatorname{Im} z)` of the model $`\mathbb{C}` with
$`\mathbb{R} \times \mathbb{R}`, the tangent spaces of both sides being read in their quotient
charts. -/
@[simp]
theorem mfderiv_rectangularLatticeQuotientAddEquiv (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (rectangularLatticeQuotientAddEquiv p q)
        (z : ℂ ⧸ rectangularLattice p q) =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
  (hasMFDerivAt_rectangularLatticeQuotientAddEquiv p q z).mfderiv

end TauCeti
