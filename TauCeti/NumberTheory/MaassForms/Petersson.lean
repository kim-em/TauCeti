/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.DirichletDomain
public import TauCeti.NumberTheory.MaassForms.Automorphic
public import TauCeti.NumberTheory.MaassForms.CuspIntegral
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Square-integrability and the Petersson inner product at weight $`0`

A Maass form of level $`N` and nebentypus $`\chi` is square-integrable on
$`\Gamma_0(N) \backslash \mathbb{H}`, and the Hilbert-space structure on such forms is the Petersson
inner product $`\langle f, g\rangle = \int_F f \cdot \operatorname{conj}(g) \, d\mu` over a
fundamental domain $`F`, with $`d\mu = dx\, dy / y^2`. This file sets up both at weight $`0`.

The group whose fundamental domains are used is the _effective_ image $`P\Gamma_0(N)` =
{forward_lean (ns := TauCeti.MaassForms)}`gamma0PSL N` of $`\Gamma_0(N)` in
$`\operatorname{PSL}(2, \mathbb{R})`, not $`\Gamma_0(N)` itself: $`-I \in \Gamma_0(N)` acts
trivially on $`\mathbb{H}`, so no subset of $`\mathbb{H}` is a fundamental domain for
$`\Gamma_0(N)`. Both groups have the same orbits, and each of its fundamental domains has area
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3`
({name}`CongruenceSubgroup.quotientVolume_Gamma0_univ`,
{name}`TauCeti.CongruenceSubgroup.volume_dirichletDomain_gamma0PSL`).

For a function $`f` automorphic with nebentypus $`\chi`, the norm $`\|f\|` is invariant under
$`P\Gamma_0(N)`, since $`|\chi(d)| = 1` at every unit $`d`; hence square-integrability on one
fundamental domain is square-integrability on every other
({forward (full := TauCeti.MaassForms.IsAutomorphic.isSquareIntegrable_iff)}`IsAutomorphic.isSquareIntegrable_iff`),
and for $`f`, $`g` automorphic with the same nebentypus the integral of
$`f \cdot \operatorname{conj}(g)` is the same over every fundamental domain
({forward (full := TauCeti.MaassForms.IsAutomorphic.petersson_eq_setIntegral)}`IsAutomorphic.petersson_eq_setIntegral`).
To have a definite value for every pair of functions,
{forward_lean (ns := TauCeti.MaassForms.IsAutomorphic)}`petersson N f g` integrates over one fixed
fundamental domain, the Dirichlet domain of $`P\Gamma_0(N)` centred at $`2i`. This is a fundamental
domain because $`2i` lies in the interior of the standard fundamental domain
({forward (full := TauCeti.MaassForms.pt_zero_two_mem_fdo)}`pt_zero_two_mem_fdo`), so the same
centre works at every level
({name}`TauCeti.CongruenceSubgroup.isFundamentalDomain_dirichletDomain_gamma0PSL`).

The product is homogeneous in the first slot and conjugate-homogeneous in the second, additive in
each slot when the integrands $`f \cdot \operatorname{conj}(g)` are integrable on the domain (as
they are for a.e.-strongly measurable square-integrable automorphic functions), conjugate-symmetric,
and positive definite on continuous square-integrable automorphic functions; it is invariant under
every element of $`\operatorname{PSL}(2, \mathbb{R})` normalizing $`P\Gamma_0(N)`, such as the image
of the scaled Fricke matrix $`\begin{pmatrix} 0 & -1/\sqrt{N} \\ \sqrt{N} & 0 \end{pmatrix}`.

## Main definitions

* {forward_lean}`TauCeti.MaassForms.IsSquareIntegrable N f`: $`|f|^2` is integrable over some
  measurable fundamental domain of $`P\Gamma_0(N)`.
* {forward_lean}`TauCeti.MaassForms.petersson N f g`: the integral of
  $`f \cdot \operatorname{conj}(g)` over the Dirichlet domain of $`P\Gamma_0(N)` centred at $`2i`,
  that is, the weight-$`0` pairing {lean}`UpperHalfPlane.peterssonInner 0` of $`g` and $`f` over
  that domain.

## Main results

* {forward}`TauCeti.MaassForms.pt_zero_two_mem_fdo`: the centre $`2i` lies in the open standard
  fundamental domain, so the Dirichlet domain of $`P\Gamma_0(N)` centred there is a measurable
  fundamental domain of area $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3`.
* {forward}`TauCeti.MaassForms.IsAutomorphic.isSquareIntegrable_iff`: for an automorphic function,
  square-integrability over any one fundamental domain is square-integrability.
* {forward}`TauCeti.MaassForms.IsSquareIntegrable.of_dvd`: square-integrability of an automorphic
  function persists under raising the level.
* {forward}`TauCeti.MaassForms.IsSquareIntegrable.memLp`,
  {forward}`TauCeti.MaassForms.IsSquareIntegrable.integrableOn_mul_conj`: a measurable
  square-integrable automorphic function is in $`L^2` of every fundamental domain, so the Petersson
  integrand of two of them is integrable.
* {forward}`TauCeti.MaassForms.IsAutomorphic.petersson_eq_setIntegral`: the Petersson product of two
  automorphic functions with the same nebentypus may be computed on any fundamental domain.
* {forward}`TauCeti.MaassForms.petersson_const_const`: the Petersson product of constants $`c` and
  $`d` is $`c` times the conjugate of $`d`, times the covolume
  $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3`; at level $`1` the constant $`1`
  has squared norm $`\pi / 3`.
* {forward}`TauCeti.MaassForms.IsAutomorphic.petersson_self_eq_zero_iff`: positive definiteness on
  continuous square-integrable automorphic functions.
* {forward}`TauCeti.MaassForms.IsAutomorphic.petersson_comp_smul`: invariance under the normalizer
  of $`P\Gamma_0(N)` in $`\operatorname{PSL}(2, \mathbb{R})`.

## References

* H. Iwaniec, _Spectral Methods of Automorphic Forms_, 2nd ed., Graduate Studies in Mathematics
  *53*, AMS, 2002, §§2.1–2.2 and 3.1 (fundamental domains, the invariant measure, and the inner
  product on automorphic functions).
* A. R. Booker, M. Lee and A. Strömbergsson, *Twist-minimal trace formulas and the Selberg
  eigenvalue conjecture*, J. London Math. Soc. *102* (2020), arXiv:1803.06016, §1.1.
-/

public section

open Complex MeasureTheory MulAction Set UpperHalfPlane CongruenceSubgroup
  TauCeti.CongruenceSubgroup
open scoped MatrixGroups ComplexConjugate Pointwise ENNReal

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f g h : ℍ → ℂ}

/-! ### The centre $`2i` of the Dirichlet domain -/

/-- The point $`2i` lies in the open standard fundamental domain, so it is a valid centre for the
Dirichlet domains of $`P\Gamma_0(N)` at every level
({name}`TauCeti.CongruenceSubgroup.isFundamentalDomain_dirichletDomain_gamma0PSL`). -/
theorem pt_zero_two_mem_fdo : pt 0 2 ∈ ModularGroup.fdo := by
  refine ⟨?_, ?_⟩
  · rw [coe_pt 0 two_pos]
    norm_num [Complex.normSq_apply]
  · rw [re_pt 0 two_pos, abs_zero]
    norm_num

/-! ### Invariance of $`|f|` and of $`f \cdot \operatorname{conj}(g)` -/

/-- *The absolute value of an automorphic function is $`P\Gamma_0(N)`-invariant*, since the
nebentypus has absolute value $`1` on units. -/
theorem IsAutomorphic.norm_apply_smul (hf : IsAutomorphic N χ f) {g : PSL(2, ℝ)}
    (hg : g ∈ gamma0PSL N) (z : ℍ) : ‖f (g • z)‖ = ‖f z‖ := by
  obtain ⟨γ, hγ, rfl⟩ := mem_gamma0PSL.mp hg
  rw [sl2zToPSL2R_smul, hf.apply_smul hγ, norm_mul, χ.norm_apply_one_one_of_mem_Gamma0 hγ, one_mul]

/-- *The support of an automorphic function is $`P\Gamma_0(N)`-invariant*, since its absolute value
is ({name}`IsAutomorphic.norm_apply_smul`). -/
theorem IsAutomorphic.smul_setOf_ne_zero (hf : IsAutomorphic N χ f) {σ : PSL(2, ℝ)}
    (hσ : σ ∈ gamma0PSL N) : σ • {z | f z ≠ 0} = {z | f z ≠ 0} := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq, ← norm_ne_zero_iff,
    hf.norm_apply_smul (inv_mem hσ), norm_ne_zero_iff]

/-- *For automorphic {lean}`f` and {lean}`g` with the same nebentypus, {lean}`f * conj g` is
$`P\Gamma_0(N)`-invariant*: the factors $`\chi(d)` and $`\operatorname{conj}(\chi(d))` multiply to
$`|\chi(d)|^2 = 1`. -/
theorem IsAutomorphic.mul_conj_apply_smul (hf : IsAutomorphic N χ f) (hg : IsAutomorphic N χ g)
    {σ : PSL(2, ℝ)} (hσ : σ ∈ gamma0PSL N) (z : ℍ) :
    f (σ • z) * conj (g (σ • z)) = f z * conj (g z) := by
  obtain ⟨γ, hγ, rfl⟩ := mem_gamma0PSL.mp hσ
  rw [sl2zToPSL2R_smul, hf.apply_smul hγ, hg.apply_smul hγ, map_mul,
    mul_mul_mul_comm, RCLike.mul_conj, χ.norm_apply_one_one_of_mem_Gamma0 hγ]
  simp

/-! ### Square-integrability -/

variable (N) in
/-- *Square-integrability on $`\Gamma_0(N) \backslash \mathbb{H}`*: $`|f|^2` is integrable, for the
invariant measure $`dx dy / y^2`, over some measurable fundamental domain of the effective group
$`P\Gamma_0(N)`. For an automorphic {lean}`f` the choice of fundamental domain does not matter
({forward}`IsAutomorphic.isSquareIntegrable_iff`). -/
def IsSquareIntegrable (f : ℍ → ℂ) : Prop :=
  ∃ F : Set ℍ, IsFundamentalDomain (gamma0PSL N) F ∧ IntegrableOn (fun z ↦ ‖f z‖ ^ 2) F

theorem isSquareIntegrable_iff :
    IsSquareIntegrable N f ↔
      ∃ F : Set ℍ, IsFundamentalDomain (gamma0PSL N) F ∧ IntegrableOn (fun z ↦ ‖f z‖ ^ 2) F :=
  Iff.rfl

/-- *Square-integrability of an automorphic function on a given fundamental domain*: for {lean}`f`
automorphic with any nebentypus and any measurable fundamental domain {lean}`F` of $`P\Gamma_0(N)`,
{lean}`f` is square-integrable exactly when $`|f|^2` is integrable over {lean}`F`. -/
theorem IsAutomorphic.isSquareIntegrable_iff (hf : IsAutomorphic N χ f) {F : Set ℍ}
    (hF : IsFundamentalDomain (gamma0PSL N) F) :
    IsSquareIntegrable N f ↔ IntegrableOn (fun z ↦ ‖f z‖ ^ 2) F := by
  have hinv (g : gamma0PSL N) (z : ℍ) : ‖f (g • z)‖ ^ 2 = ‖f z‖ ^ 2 := by
    rw [Subgroup.smul_def, hf.norm_apply_smul g.property]
  exact ⟨fun ⟨F', hF', h⟩ ↦ (hF'.integrableOn_iff hF hinv).mp h, fun h ↦ ⟨F, hF, h⟩⟩

@[simp]
theorem isSquareIntegrable_zero : IsSquareIntegrable N 0 :=
  ⟨_, isFundamentalDomain_dirichletDomain_gamma0PSL pt_zero_two_mem_fdo, by simp⟩

/-- At positive level every constant is square-integrable: $`\Gamma_0(N) \backslash \mathbb{H}` has
finite area. -/
theorem isSquareIntegrable_const [NeZero N] (c : ℂ) : IsSquareIntegrable N fun _ ↦ c := by
  refine ⟨_, isFundamentalDomain_dirichletDomain_gamma0PSL pt_zero_two_mem_fdo,
    integrableOn_const ?_⟩
  rw [volume_dirichletDomain_gamma0PSL pt_zero_two_mem_fdo]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top

theorem IsSquareIntegrable.const_smul (hf : IsSquareIntegrable N f) (c : ℂ) :
    IsSquareIntegrable N (c • f) := by
  obtain ⟨F, hF, h⟩ := hf
  refine ⟨F, hF, ?_⟩
  simpa [norm_mul, mul_pow, IntegrableOn] using h.const_mul (‖c‖ ^ 2)

/-- *A square-integrable automorphic function lies in $`L^2` of every fundamental domain*, when it
is almost everywhere strongly measurable. -/
theorem IsSquareIntegrable.memLp (hf : IsSquareIntegrable N f) (hfa : IsAutomorphic N χ f)
    (hfm : AEStronglyMeasurable f) {F : Set ℍ} (hF : IsFundamentalDomain (gamma0PSL N) F) :
    MemLp f 2 (volume.restrict F) :=
  (memLp_two_iff_integrable_sq_norm hfm.restrict).mpr ((hfa.isSquareIntegrable_iff hF).mp hf)

/-- *Sums of square-integrable functions are square-integrable*, for almost everywhere strongly
measurable {lean}`f` and {lean}`g`, with {lean}`f` automorphic so that both can be integrated over a
common fundamental domain. -/
theorem IsSquareIntegrable.add (hf : IsSquareIntegrable N f) (hg : IsSquareIntegrable N g)
    (hfa : IsAutomorphic N χ f) (hfm : AEStronglyMeasurable f) (hgm : AEStronglyMeasurable g) :
    IsSquareIntegrable N (f + g) := by
  obtain ⟨F, hF, hg2⟩ := hg
  refine ⟨F, hF, (memLp_two_iff_integrable_sq_norm (hfm.add hgm).restrict).mp ?_⟩
  exact (hf.memLp hfa hfm hF).add ((memLp_two_iff_integrable_sq_norm hgm.restrict).mpr hg2)

/-- *{lean}`f * conj g` is integrable on every fundamental domain* for square-integrable, almost
everywhere strongly measurable automorphic {lean}`f` and {lean}`g`, whose nebentypes may differ: on
a fundamental domain both lie in $`L^2`, and the product of two $`L^2` functions is integrable. -/
theorem IsSquareIntegrable.integrableOn_mul_conj {χ' : DirichletCharacter ℂ N}
    (hf : IsSquareIntegrable N f) (hg : IsSquareIntegrable N g) (hfa : IsAutomorphic N χ f)
    (hga : IsAutomorphic N χ' g) (hfm : AEStronglyMeasurable f) (hgm : AEStronglyMeasurable g)
    {F : Set ℍ} (hF : IsFundamentalDomain (gamma0PSL N) F) :
    IntegrableOn (fun z ↦ f z * conj (g z)) F := by
  simpa [IntegrableOn, Pi.mul_def, Pi.star_def, Complex.star_def] using
    (hf.memLp hfa hfm hF).integrable_mul (hg.memLp hga hgm hF).star

/-- *Square-integrability persists under raising the level*: if {lean}`f` is automorphic of level
{lean}`M` and square-integrable at level {lean}`M`, then it is square-integrable at every positive
multiple {lean}`N` of {lean}`M`. A fundamental domain of $`P\Gamma_0(N)` is tiled by the finitely
many translates $`g \cdot F`, over coset representatives $`g` of $`P\Gamma_0(N)` in $`P\Gamma_0(M)`,
of one $`F` of $`P\Gamma_0(M)`, and $`|f|^2` is $`P\Gamma_0(M)`-invariant. -/
theorem IsSquareIntegrable.of_dvd [NeZero N] {M : ℕ} {χ' : DirichletCharacter ℂ M}
    (hf : IsSquareIntegrable M f) (hfa : IsAutomorphic M χ' f) (h : M ∣ N) :
    IsSquareIntegrable N f := by
  obtain ⟨F, hF, hint⟩ := hf
  let G := gamma0PSL M
  let H := (gamma0PSL N).subgroupOf G
  have hU := isFundamentalDomain_subgroupOf_iff.1
    ((hF : IsFundamentalDomain G F).subgroup_iUnion_out_inv_smul H)
  rw [inf_eq_left.mpr (gamma0PSL_le_of_dvd h)] at hU
  refine ⟨_, hU, integrableOn_finite_iUnion.mpr fun q ↦ ?_⟩
  -- each tile is the image of `F` under an element `g` of `PΓ₀(M)`, which preserves `|f|²`
  let g : G := (q.out : G)⁻¹
  have hg : (q.out : G)⁻¹ • F = ((g : PSL(2, ℝ)) • ·) '' F := by
    ext z
    simp [g, Set.mem_smul_set, Subgroup.smul_def]
  rw [hg, (measurePreserving_smul (g : PSL(2, ℝ)) volume).integrableOn_image
    (measurableEmbedding_const_smul _)]
  have hinv : (fun z ↦ ‖f z‖ ^ 2) ∘ ((g : PSL(2, ℝ)) • ·) = fun z ↦ ‖f z‖ ^ 2 :=
    funext fun z ↦ by simp only [Function.comp_apply, hfa.norm_apply_smul g.property]
  rwa [hinv]

/-! ### The Petersson inner product -/

variable (N) in
/-- *The Petersson inner product at weight $`0`*,
$`\langle f, g\rangle = \int_F f \cdot \operatorname{conj}(g) \, d\mu` over the Dirichlet domain
$`F` of $`P\Gamma_0(N)` centred at $`2i`, for the invariant measure $`d\mu = dx\, dy / y^2` and with
no normalization by the covolume ({forward}`petersson_eq_integral`). It is homogeneous in {lean}`f`
and conjugate-homogeneous in {lean}`g` ({forward}`petersson_smul_left`,
{forward}`petersson_smul_right`), and additive in each slot when the integrands are integrable on
$`F` ({forward}`petersson_add_left`, {forward}`petersson_add_right`), as they are for a.e.-strongly
measurable square-integrable automorphic functions; so it is the weight-$`0` pairing
{forward_lean}`UpperHalfPlane.peterssonInner 0 F` with its arguments swapped, since that pairing is
conjugate-homogeneous in its first argument. For automorphic {lean}`f` and {lean}`g` with the same
nebentypus the integral is the same over every measurable fundamental domain of $`P\Gamma_0(N)`
({forward}`IsAutomorphic.petersson_eq_setIntegral`). -/
noncomputable def petersson (f g : ℍ → ℂ) : ℂ :=
  peterssonInner 0 (dirichletDomain (gamma0PSL N) (pt 0 2)) g f

variable (N) in
theorem petersson_def (f g : ℍ → ℂ) :
    petersson N f g = peterssonInner 0 (dirichletDomain (gamma0PSL N) (pt 0 2)) g f := (rfl)

variable (N) in
/-- *The Petersson product as an integral*:
$`\langle f, g\rangle = \int_F f \cdot \operatorname{conj}(g) \, d\mu` over the Dirichlet domain
$`F` of $`P\Gamma_0(N)` centred at $`2i`. -/
theorem petersson_eq_integral (f g : ℍ → ℂ) :
    petersson N f g = ∫ z in dirichletDomain (gamma0PSL N) (pt 0 2), f z * conj (g z) := by
  rw [petersson_def, peterssonInner_def, petersson_zero_weight]

/-- *Independence of the fundamental domain.* For {lean}`f` and {lean}`g` automorphic with the same
nebentypus, the Petersson product is the integral of {lean}`f * conj g` over any measurable
fundamental domain of $`P\Gamma_0(N)`. -/
theorem IsAutomorphic.petersson_eq_setIntegral (hf : IsAutomorphic N χ f)
    (hg : IsAutomorphic N χ g) {F : Set ℍ} (hF : IsFundamentalDomain (gamma0PSL N) F) :
    petersson N f g = ∫ z in F, f z * conj (g z) := by
  rw [petersson_eq_integral]
  exact (isFundamentalDomain_dirichletDomain_gamma0PSL pt_zero_two_mem_fdo).setIntegral_eq hF
    fun σ z ↦ by
    rw [Subgroup.smul_def, hf.mul_conj_apply_smul hg σ.property]

/-- *Conjugate symmetry*: $`\operatorname{conj}\langle f, g\rangle = \langle g, f\rangle`. -/
@[simp]
theorem petersson_conj_symm (f g : ℍ → ℂ) : conj (petersson N f g) = petersson N g f :=
  peterssonInner_conj_symm 0 _ f g

@[simp]
theorem petersson_zero_left (g : ℍ → ℂ) : petersson N 0 g = 0 :=
  peterssonInner_zero_right 0 _ g

@[simp]
theorem petersson_zero_right (f : ℍ → ℂ) : petersson N f 0 = 0 :=
  peterssonInner_zero_left 0 _ f

@[simp]
theorem petersson_smul_left (c : ℂ) (f g : ℍ → ℂ) :
    petersson N (c • f) g = c * petersson N f g :=
  peterssonInner_smul_right 0 _ c g f

@[simp]
theorem petersson_smul_right (c : ℂ) (f g : ℍ → ℂ) :
    petersson N f (c • g) = conj c * petersson N f g :=
  peterssonInner_smul_left 0 _ c g f

/-- *Additivity in the first slot*, when {lean}`f₁ * conj g` and {lean}`f₂ * conj g` are integrable
on the Dirichlet domain, as they are for a.e.-strongly measurable square-integrable automorphic
functions ({name}`IsSquareIntegrable.integrableOn_mul_conj`). -/
theorem petersson_add_left {f₁ f₂ : ℍ → ℂ}
    (h₁ : IntegrableOn (fun z ↦ f₁ z * conj (g z)) (dirichletDomain (gamma0PSL N) (pt 0 2)))
    (h₂ : IntegrableOn (fun z ↦ f₂ z * conj (g z)) (dirichletDomain (gamma0PSL N) (pt 0 2))) :
    petersson N (f₁ + f₂) g = petersson N f₁ g + petersson N f₂ g := by
  rw [← petersson_zero_weight] at h₁ h₂
  exact peterssonInner_add_right 0 _ g f₁ f₂ h₁ h₂

/-- *Additivity in the second slot*, when {lean}`f * conj g₁` and {lean}`f * conj g₂` are integrable
on the Dirichlet domain. -/
theorem petersson_add_right {g₁ g₂ : ℍ → ℂ}
    (h₁ : IntegrableOn (fun z ↦ f z * conj (g₁ z)) (dirichletDomain (gamma0PSL N) (pt 0 2)))
    (h₂ : IntegrableOn (fun z ↦ f z * conj (g₂ z)) (dirichletDomain (gamma0PSL N) (pt 0 2))) :
    petersson N f (g₁ + g₂) = petersson N f g₁ + petersson N f g₂ := by
  rw [← petersson_zero_weight] at h₁ h₂
  exact peterssonInner_add_left 0 _ g₁ g₂ f h₁ h₂

/-- *The Petersson norm*: $`\langle f, f\rangle` is the real number $`\int_F |f|^2 \, d\mu`. -/
theorem petersson_self (f : ℍ → ℂ) :
    petersson N f f = ((∫ z in dirichletDomain (gamma0PSL N) (pt 0 2), ‖f z‖ ^ 2 : ℝ) : ℂ) := by
  simp [petersson_def, peterssonInner_self_eq_ofReal, normSq_eq_norm_sq]

theorem re_petersson_self_nonneg (f : ℍ → ℂ) : 0 ≤ (petersson N f f).re :=
  peterssonInner_self_re_nonneg 0 _ f

/-- *The Petersson product of two constants* {lean}`c` and {lean}`d` is {lean}`c` times the
conjugate of {lean}`d`, times the covolume
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3`. In particular the constant $`1`
has squared norm $`\pi / 3` at level $`1` ({forward}`petersson_one_one_level_one`). -/
theorem petersson_const_const [NeZero N] (c d : ℂ) :
    petersson N (fun _ ↦ c) (fun _ ↦ d) = c * conj d * ((Gamma0 N).index * Real.pi / 3 : ℝ) := by
  simp [petersson_eq_integral, Measure.real, volume_dirichletDomain_gamma0PSL pt_zero_two_mem_fdo,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi / 3)]
  ring

/-- *The area of the level-one quotient as a Petersson norm*: at level $`1` the constant $`1` has
squared norm $`\pi / 3`. -/
theorem petersson_one_one_level_one :
    petersson 1 (fun _ ↦ 1) (fun _ ↦ 1) = (Real.pi / 3 : ℝ) := by
  rw [petersson_const_const, Gamma0_one_top, Subgroup.index_top]
  simp [div_eq_mul_inv]

/-- *Positive definiteness*: a continuous square-integrable automorphic function has Petersson
norm $`0` only if it vanishes identically. -/
theorem IsAutomorphic.petersson_self_eq_zero_iff (hf : IsAutomorphic N χ f) (hfc : Continuous f)
    (hf2 : IsSquareIntegrable N f) : petersson N f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ petersson_zero_left 0⟩
  have hF := isFundamentalDomain_dirichletDomain_gamma0PSL pt_zero_two_mem_fdo (N := N)
  have hint := (hf.isSquareIntegrable_iff hF).mp hf2
  rw [petersson_self, ofReal_eq_zero, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ ↦ by positivity) hint] at h
  -- the set where `f` does not vanish is `PΓ₀(N)`-invariant and null on a fundamental domain
  have hnull : volume {z | f z ≠ 0} = 0 := by
    refine hF.measure_zero_of_invariant _ (fun σ ↦ hf.smul_setOf_ne_zero σ.property) ?_
    rw [← Measure.restrict_apply (isOpen_ne_fun hfc continuous_const).measurableSet]
    exact measure_mono_null (fun z hz ↦ by simpa using hz) (ae_iff.mp h)
  exact (hfc.ae_eq_iff_eq volume continuous_zero).mp (ae_iff.mpr (by simpa using hnull))

/-- *Invariance under the normalizer.* If $`\sigma \in \operatorname{PSL}(2, \mathbb{R})` normalizes
$`P\Gamma_0(N)`, the Petersson product of two automorphic functions with the same nebentypus is
unchanged by composing both with {name}`σ`. -/
theorem IsAutomorphic.petersson_comp_smul (hf : IsAutomorphic N χ f) (hg : IsAutomorphic N χ g)
    {σ : PSL(2, ℝ)} (hσ : ConjAct.toConjAct σ • gamma0PSL N = gamma0PSL N) :
    petersson N (fun z ↦ f (σ • z)) (fun z ↦ g (σ • z)) = petersson N f g := by
  have hF := isFundamentalDomain_dirichletDomain_gamma0PSL pt_zero_two_mem_fdo (N := N)
  have hσF : IsFundamentalDomain (gamma0PSL N) (σ • dirichletDomain (gamma0PSL N) (pt 0 2)) :=
    hF.smul_of_eq_conjAct_pointwise_smul
      (measurePreserving_smul σ⁻¹ volume).quasiMeasurePreserving hσ.symm
  rw [hf.petersson_eq_setIntegral hg hσF, petersson_eq_integral, ← image_smul,
    (measurePreserving_smul σ volume).setIntegral_image_emb (measurableEmbedding_const_smul σ)]

end TauCeti.MaassForms
