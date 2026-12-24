/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.RegularValue
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic form on the levels of a moment map

Let $`\mu : M \to \mathfrak{g}^*` be a moment map of an infinitesimal action $`Z \mapsto Z_M` of a
Lie algebra $`\mathfrak{g}` on a manifold $`M` with a two-form $`\sigma`, in the convention
$`\iota_{Z_M} \sigma = d\langle\mu, Z\rangle` ({name}`TauCeti.SmoothTwoForm.IsMomentMap`). Let
$`x \in M` be a point at which $`\mu` is infinitesimally equivariant, that is, its cocycle
$`\sigma(Z_M, Z'_M) - \mu_{[Z, Z']}` vanishes at $`x`; this holds at every point for a
coadjoint-equivariant moment map of a Lie group action
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_eq_zero`).
Write $`c = \mu(x)` and $`\mathfrak{g}_c = \{Z \mid [Z, c] = 0\}` for its coadjoint stabilizer
($`\operatorname{lieAnnihilator}(\mathbb{R}, \mathfrak{g}, c)`).

The kernel $`\ker d\mu_x` is the tangent space at $`x` of the level $`\mu^{-1}(c)` when $`c` is a
regular value. This file describes the restriction of $`\sigma_x` to it. These are pointwise
linear-algebra ingredients of Marsden–Weinstein–Meyer reduction, where the null directions of
$`\sigma` on the level are exactly the directions of the orbits of the stabilizer. No quotient is
constructed here: that the reduced space $`\mu^{-1}(c) / G_c` is a symplectic manifold additionally
needs $`\sigma` closed, $`c` a regular value, and the stabilizer $`G_c` acting freely and properly
on the level.

* Since $`d\mu_x(Z_M(x)) = [Z, c]`, the orbit directions tangent to the level are those of the
  stabilizer: $`\mathfrak{g} \cdot x \cap \ker d\mu_x = \mathfrak{g}_c \cdot x`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.orbitTangent_inf_ker_differential`).
* Where $`\sigma_x` is nondegenerate, $`\ker d\mu_x = (\mathfrak{g} \cdot x)^\sigma`, so the
  symplectic complement of the level tangent space is the orbit tangent space
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.orthogonal_ker_differential`), and the *null
  directions* $`\ker d\mu_x \cap (\ker d\mu_x)^\sigma` of $`\sigma` on the level are
  $`\mathfrak{g}_c \cdot x`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_inf_orthogonal`).
* The level is coisotropic at $`x`, equivalently the orbit tangent space is isotropic, exactly when
  $`c` is fixed by the coadjoint action, $`\mathfrak{g}_c = \mathfrak{g}`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isCoisotropic_ker_differential_iff` and
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.isIsotropic_orbitTangent_iff`). A level over a value
  that is not coadjoint-fixed is not coisotropic. For an abelian Lie algebra every value is fixed,
  so the orbits are isotropic, and a locally free action of an abelian $`\mathfrak{g}` has
  $`2 \dim \mathfrak{g} \le \dim M`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.two_mul_finrank_le`). In general an isotropic orbit
  tangent space has $`2 \dim (\mathfrak{g} \cdot x) \le \dim M`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.two_mul_finrank_orbitTangent_le`).
* At a point where the action is locally free, $`\dim \ker d\mu_x = \dim M - \dim \mathfrak{g}` and
  the null directions have dimension $`\dim \mathfrak{g}_c`, so the linear quotient of the level
  tangent space by them has dimension $`\dim M - \dim \mathfrak{g} - \dim \mathfrak{g}_c`; under the
  hypotheses of the reduction theorem this is the dimension of the reduced space
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_ker_differential_sub_finrank_inf_orthogonal`).
  If moreover $`c` is coadjoint-fixed, then $`\ker d\mu_x` is Lagrangian exactly when
  $`2 \dim \mathfrak{g} = \dim M`, in which case it is the orbit tangent space
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isLagrangian_ker_differential_iff` and
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_eq_orbitTangent`).
* A map $`g : N \to M` into a level has tangent images in the kernels of $`d\mu`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.differential_mfderiv_eq_zero`).
* For a smooth map $`g : N \to M` whose tangent images are the kernels of $`d\mu`, such as the
  inclusion of a regular level, the kernel of the pulled-back form $`g^* \sigma` at $`p` is the
  preimage under $`dg_p` of $`\mathfrak{g}_c \cdot g(p)`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback`). This is the kernel
  condition for $`g^* \sigma` to descend along the quotient by the stabilizer.

## References

* J. Marsden, A. Weinstein, _Reduction of symplectic manifolds with symmetry_, Reports on
  Mathematical Physics 5 (1974), 121–130.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the proof of the Marsden–Weinstein–Meyer theorem).
* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}
  (h : σ.IsMomentMap a μ) {x : M}

include h

/-! ### Orbit directions tangent to a level -/

/-- *The orbit directions tangent to a level are those of the stabilizer.* Where the cocycle of
a moment map vanishes, $`\mathfrak{g} \cdot x \cap \ker d\mu_x = \mathfrak{g}_{\mu(x)} \cdot x`. -/
theorem orbitTangent_inf_ker_differential (hc : σ.momentCocycle a μ x = 0) :
    a.orbitTangent x ⊓ LinearMap.ker (h.differential x) =
      (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule.map (a.eval x) := by
  ext v
  simp only [Submodule.mem_inf, InfinitesimalAction.mem_orbitTangent_iff, LinearMap.mem_ker,
    Submodule.mem_map, LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator,
    InfinitesimalAction.eval_apply]
  constructor
  · rintro ⟨⟨Z, rfl⟩, hZ⟩
    exact ⟨Z, by rwa [← h.differential_apply_of_momentCocycle_eq_zero hc], rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact ⟨⟨Z, rfl⟩, by rwa [h.differential_apply_of_momentCocycle_eq_zero hc]⟩

/-- Where the cocycle of a moment map vanishes, the orbit tangent space lies in $`\ker d\mu_x`
exactly when $`\mu(x)` is fixed by the coadjoint action of {lean}`𝔤`. -/
theorem orbitTangent_le_ker_differential_iff (hc : σ.momentCocycle a μ x = 0) :
    a.orbitTangent x ≤ LinearMap.ker (h.differential x) ↔ lieAnnihilator ℝ 𝔤 (μ x) = ⊤ := by
  constructor
  · intro hle
    refine eq_top_iff.2 fun Z _ ↦ (mem_lieAnnihilator ℝ 𝔤).2 ?_
    rw [← h.differential_apply_of_momentCocycle_eq_zero hc]
    exact hle (a.mem_orbitTangent x Z)
  · intro htop v hv
    obtain ⟨Z, rfl⟩ := (a.mem_orbitTangent_iff x).1 hv
    rw [LinearMap.mem_ker, h.differential_apply_of_momentCocycle_eq_zero hc]
    exact (mem_lieAnnihilator ℝ 𝔤).1 (htop ▸ LieSubalgebra.mem_top Z)

/-! ### Null directions of the form on a level -/

/-- *The symplectic complement of a level is the orbit.* Where the form is nondegenerate, the
$`\sigma_x`-orthogonal of $`\ker d\mu_x` is the orbit tangent space $`\mathfrak{g} \cdot x`. -/
theorem orthogonal_ker_differential [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) :
    (σ.bilinFormAt x).orthogonal (LinearMap.ker (h.differential x)) = a.orbitTangent x := by
  rw [h.ker_differential, LinearMap.BilinForm.orthogonal_orthogonal hσx
    (SmoothForm.isAlt_bilinFormAt σ x).isRefl]

/-- *The null directions of the form on a level are the stabilizer directions.* Where the form
is nondegenerate and the cocycle of a moment map vanishes, the kernel of $`\sigma_x` restricted to
$`\ker d\mu_x` is $`\mathfrak{g}_{\mu(x)} \cdot x`. -/
theorem ker_differential_inf_orthogonal [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0) :
    LinearMap.ker (h.differential x) ⊓
        (σ.bilinFormAt x).orthogonal (LinearMap.ker (h.differential x)) =
      (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule.map (a.eval x) := by
  rw [h.orthogonal_ker_differential hσx, inf_comm, h.orbitTangent_inf_ker_differential hc]

variable (hσ : σ.IsNondegenerate)

/-- For a nondegenerate form, the symplectic complement of $`\ker d\mu_x` with respect to the
symplectic form $`\sigma_x` is the orbit tangent space $`\mathfrak{g} \cdot x`. -/
theorem symplecticFormAt_orthogonal_ker_differential [FiniteDimensional ℝ E] :
    (hσ.symplecticFormAt x).orthogonal (LinearMap.ker (h.differential x)) = a.orbitTangent x := by
  rw [SymplecticForm.orthogonal_def, hσ.toBilinForm_symplecticFormAt,
    h.orthogonal_ker_differential (hσ.nondegenerate_bilinFormAt x)]

/-- For a nondegenerate form, the symplectic complement of the orbit tangent space
$`\mathfrak{g} \cdot x` with respect to the symplectic form $`\sigma_x` is $`\ker d\mu_x`. -/
theorem symplecticFormAt_orthogonal_orbitTangent :
    (hσ.symplecticFormAt x).orthogonal (a.orbitTangent x) = LinearMap.ker (h.differential x) := by
  rw [SymplecticForm.orthogonal_def, hσ.toBilinForm_symplecticFormAt, ← h.ker_differential]

/-- *Levels over coadjoint-fixed values are coisotropic, and only those.* For a nondegenerate form,
where the cocycle of a moment map vanishes, $`\ker d\mu_x` is coisotropic exactly when $`\mu(x)` is
fixed by the coadjoint action of {lean}`𝔤`. -/
theorem isCoisotropic_ker_differential_iff [FiniteDimensional ℝ E]
    (hc : σ.momentCocycle a μ x = 0) :
    (hσ.symplecticFormAt x).IsCoisotropic (LinearMap.ker (h.differential x)) ↔
      lieAnnihilator ℝ 𝔤 (μ x) = ⊤ := by
  rw [SymplecticForm.isCoisotropic_iff_le, h.symplecticFormAt_orthogonal_ker_differential hσ,
    h.orbitTangent_le_ker_differential_iff hc]

/-- *Orbits in levels over coadjoint-fixed values are isotropic, and only those.* For a
nondegenerate form, where the cocycle of a moment map vanishes, the orbit tangent space
$`\mathfrak{g} \cdot x` is isotropic exactly when $`\mu(x)` is fixed by the coadjoint action of
{lean}`𝔤`. -/
theorem isIsotropic_orbitTangent_iff (hc : σ.momentCocycle a μ x = 0) :
    (hσ.symplecticFormAt x).IsIsotropic (a.orbitTangent x) ↔ lieAnnihilator ℝ 𝔤 (μ x) = ⊤ := by
  rw [SymplecticForm.isIsotropic_iff_le, h.symplecticFormAt_orthogonal_orbitTangent hσ,
    h.orbitTangent_le_ker_differential_iff hc]

/-- *The orbits of an abelian Lie algebra are isotropic.* For a nondegenerate form, where the
cocycle of a moment map of an action of an abelian Lie algebra vanishes, the orbit tangent space
is isotropic. -/
theorem isIsotropic_orbitTangent [IsLieAbelian 𝔤] (hc : σ.momentCocycle a μ x = 0) :
    (hσ.symplecticFormAt x).IsIsotropic (a.orbitTangent x) :=
  (h.isIsotropic_orbitTangent_iff hσ hc).2 (lieAnnihilator_eq_top ℝ 𝔤 _)

/-- *The dimension bound for isotropic orbits.* At a point where the form is nondegenerate, the
cocycle of a moment map vanishes and $`\mu(x)` is coadjoint-fixed, the orbit tangent space has at
most half the dimension of {lean}`M`. -/
theorem two_mul_finrank_orbitTangent_le [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0)
    (hμ : lieAnnihilator ℝ 𝔤 (μ x) = ⊤) : 2 * finrank ℝ (a.orbitTangent x) ≤ finrank ℝ E := by
  have hle := Submodule.finrank_mono ((h.orbitTangent_le_ker_differential_iff hc).2 hμ)
  have hsum := h.finrank_ker_differential_add_finrank_orbitTangent hσx
  rw [finrank_tangentSpace] at hsum
  omega

/-- *The dimension bound for abelian actions.* If an abelian Lie algebra acts locally freely at
{lean}`x` with a moment map whose cocycle vanishes there, and the form is nondegenerate at
{lean}`x`, then $`2 \dim \mathfrak{g} \le \dim M`. -/
theorem two_mul_finrank_le [FiniteDimensional ℝ E] [IsLieAbelian 𝔤]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0)
    (hfree : a.isotropy x = ⊥) :
    2 * finrank ℝ 𝔤 ≤ finrank ℝ E := by
  rw [← a.finrank_orbitTangent_of_isotropy_eq_bot x hfree]
  exact h.two_mul_finrank_orbitTangent_le hσx hc (lieAnnihilator_eq_top ℝ 𝔤 _)

/-! ### Dimensions at a locally free point -/

/-- Where the form is nondegenerate and the action is locally free, the level tangent space
$`\ker d\mu_x` has codimension $`\dim \mathfrak{g}`. -/
theorem finrank_ker_differential_add_finrank [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hfree : a.isotropy x = ⊥) :
    finrank ℝ (LinearMap.ker (h.differential x)) + finrank ℝ 𝔤 = finrank ℝ E := by
  have := h.finrank_ker_differential_add_finrank_orbitTangent hσx
  rwa [a.finrank_orbitTangent_of_isotropy_eq_bot x hfree, finrank_tangentSpace] at this

/-- Where the form is nondegenerate, the cocycle of a moment map vanishes and the action is
locally free, the null directions of the form on a level have the dimension of the stabilizer
$`\mathfrak{g}_{\mu(x)}`. -/
theorem finrank_ker_differential_inf_orthogonal [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0)
    (hfree : a.isotropy x = ⊥) :
    finrank ℝ ↥(LinearMap.ker (h.differential x) ⊓
        (σ.bilinFormAt x).orthogonal (LinearMap.ker (h.differential x))) =
      finrank ℝ (lieAnnihilator ℝ 𝔤 (μ x)) := by
  rw [h.ker_differential_inf_orthogonal hσx hc]
  exact (Submodule.equivMapOfInjective _ ((a.isotropy_eq_bot_iff x).1 hfree) _).finrank_eq.symm

/-- *The dimension of the linear quotient by the null directions.* Where the form is nondegenerate,
the cocycle of a moment map vanishes and the action is locally free, the quotient of the level
tangent space $`\ker d\mu_x` by the null directions of the form has dimension
$`\dim M - \dim \mathfrak{g} - \dim \mathfrak{g}_{\mu(x)}`. -/
theorem finrank_ker_differential_sub_finrank_inf_orthogonal [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0)
    (hfree : a.isotropy x = ⊥) :
    finrank ℝ (LinearMap.ker (h.differential x)) -
        finrank ℝ ↥(LinearMap.ker (h.differential x) ⊓
          (σ.bilinFormAt x).orthogonal (LinearMap.ker (h.differential x))) =
      finrank ℝ E - finrank ℝ 𝔤 - finrank ℝ (lieAnnihilator ℝ 𝔤 (μ x)) := by
  have h₁ := h.finrank_ker_differential_add_finrank hσx hfree
  rw [h.finrank_ker_differential_inf_orthogonal hσx hc hfree]
  omega

/-! ### Isotropic orbits and Lagrangian levels -/

/-- *The Lagrangian criterion for $`\ker d\mu_x`.* For a nondegenerate form, if the action is
locally free at a point where the cocycle of a moment map vanishes and $`\mu(x)` is coadjoint-fixed,
then $`\ker d\mu_x` is Lagrangian exactly when {lean}`𝔤` has half the dimension of {lean}`M`. -/
theorem isLagrangian_ker_differential_iff [FiniteDimensional ℝ E]
    (hc : σ.momentCocycle a μ x = 0) (hμ : lieAnnihilator ℝ 𝔤 (μ x) = ⊤)
    (hfree : a.isotropy x = ⊥) :
    (hσ.symplecticFormAt x).IsLagrangian (LinearMap.ker (h.differential x)) ↔
      2 * finrank ℝ 𝔤 = finrank ℝ E := by
  have hker := h.finrank_ker_differential_add_finrank (hσ.nondegenerate_bilinFormAt x) hfree
  refine ⟨fun hL ↦ ?_, fun hdim ↦
    ((h.isCoisotropic_ker_differential_iff hσ hc).2 hμ).isLagrangian_of_finrank ?_⟩
  · have := hL.two_mul_finrank
    rw [finrank_tangentSpace] at this
    omega
  · rw [finrank_tangentSpace]
    omega

/-- *The Lagrangian kernel is the orbit tangent space.* At a point where the form is nondegenerate,
the cocycle of a moment map vanishes, $`\mu(x)` is coadjoint-fixed, and the orbit tangent space
$`\mathfrak{g} \cdot x` has half the dimension of {lean}`M`, we have
$`\ker d\mu_x = \mathfrak{g} \cdot x`. At a locally free point the dimension condition reads
$`2 \dim \mathfrak{g} = \dim M`. -/
theorem ker_differential_eq_orbitTangent [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0)
    (hμ : lieAnnihilator ℝ 𝔤 (μ x) = ⊤)
    (hdim : 2 * finrank ℝ (a.orbitTangent x) = finrank ℝ E) :
    LinearMap.ker (h.differential x) = a.orbitTangent x := by
  have hsum := h.finrank_ker_differential_add_finrank_orbitTangent hσx
  rw [finrank_tangentSpace] at hsum
  exact (Submodule.eq_of_le_of_finrank_eq ((h.orbitTangent_le_ker_differential_iff hc).2 hμ)
    (by omega)).symm

/-! ### The pulled-back form on a parametrized level -/

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [IsManifold J ∞ N] in
/-- *A map into a level is tangent to the kernel of $`d\mu`.* If a map $`g : N \to M` takes values
in the level $`\mu^{-1}(c)`, then $`d\mu` vanishes on its tangent images. -/
theorem differential_mfderiv_eq_zero {g : N → M} {c : Module.Dual ℝ 𝔤}
    (hgc : ∀ p, μ (g p) = c) (p : N) (v : TangentSpace J p) :
    h.differential (g p) (mfderiv J I g p v) = 0 := by
  ext Z
  rw [differential_apply, LinearMap.zero_apply]
  exact range_mfderiv_le_ker_mfderiv_of_eventually_eq (f := fun y ↦ μ y Z) (g := g) (y := c Z)
    (.of_forall fun q ↦ by simp [hgc q]) ⟨v, rfl⟩

/-- *The kernel of the form pulled back to a level.* Let $`g : N \to M` be a smooth map whose
tangent image at {lean}`p` is the kernel of $`d\mu` at {lean}`g p`, such as the inclusion of a
regular level of {lean}`μ`. Where the form is nondegenerate at {lean}`g p` and the cocycle of the
moment map vanishes there, the kernel of $`g^* \sigma` at {lean}`p` consists of the tangent vectors
that $`dg_p` sends into $`\mathfrak{g}_{\mu(g p)} \cdot g p`. -/
theorem ker_bilinFormAt_mpullback [FiniteDimensional ℝ E] {g : N → M} (hg : ContMDiff J I ∞ g)
    {p : N} (hσx : (σ.bilinFormAt (g p)).Nondegenerate) (hc : σ.momentCocycle a μ (g p) = 0)
    (hrange : LinearMap.range (mfderiv J I g p).toLinearMap =
      LinearMap.ker (h.differential (g p))) :
    LinearMap.ker ((SmoothForm.mpullback g hg σ).bilinFormAt p) =
      ((lieAnnihilator ℝ 𝔤 (μ (g p))).toSubmodule.map (a.eval (g p))).comap
        (mfderiv J I g p).toLinearMap := by
  rw [← h.ker_differential_inf_orthogonal hσx hc, ← hrange]
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_range,
    exists_apply_eq_apply, true_and, LinearMap.BilinForm.mem_orthogonal_iff, forall_exists_index,
    forall_apply_eq_imp_iff, ContinuousLinearMap.coe_coe, LinearMap.ext_iff,
    SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback, LinearMap.zero_apply]
  refine forall_congr' fun w ↦ ?_
  rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply,
    (SmoothForm.isAlt_bilinFormAt σ (g p)).eq_iff]

end IsMomentMap

end SmoothTwoForm

end TauCeti
