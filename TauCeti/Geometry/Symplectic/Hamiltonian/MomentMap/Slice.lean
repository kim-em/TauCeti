/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
public import TauCeti.Geometry.Symplectic.LinearReduction
public import TauCeti.Geometry.Symplectic.Manifold.Invariants
import TauCeti.Geometry.Manifold.IsManifold.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic slice at a point of a Hamiltonian action

Let $`Z \mapsto Z_M` be an infinitesimal action of a Lie algebra $`\mathfrak{g}` on a manifold $`M`
with a nondegenerate two-form $`\sigma`, and let $`x \in M`. Write $`W = \mathfrak{g} \cdot x` for
the orbit tangent space ({name}`TauCeti.InfinitesimalAction.orbitTangent`), $`\mathfrak{g}_x` for
the isotropy algebra and $`W^{\sigma}` for the $`\sigma_x`-orthogonal of $`W`. The restriction of
$`\sigma_x` to $`W^{\sigma}` has kernel $`W^{\sigma} \cap (W^{\sigma})^{\sigma}`, so it descends to
a symplectic form on the *symplectic slice*
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice`), the linear symplectic reduction
of $`T_x M` along $`W^{\sigma}` ({name}`TauCeti.SymplecticForm.ReducedSpace`). When $`M` is
finite-dimensional, $`(W^{\sigma})^{\sigma} = W`, so this kernel is $`W \cap W^{\sigma}` and the
slice is

$`V = W^{\sigma} / (W \cap W^{\sigma})`

({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice.mk_eq_mk_iff`). It is the
symplectic normal space of the orbit through $`x`, the linear part of the local normal form of
Hamiltonian actions of Marle and of Guillemin and Sternberg, in which a neighbourhood of the orbit
is modelled on $`G \times_H (\mathfrak{m}^* \times V)` for the stabilizer $`H = G_x`.

The orbit map $`Z \mapsto Z_M(x)` identifies $`\mathfrak{g} / \mathfrak{g}_x` with $`W`
({name}`TauCeti.InfinitesimalAction.quotIsotropyEquivOrbitTangent`). If $`\mu` is a moment map whose
cocycle vanishes at $`x`, as it does for a coadjoint-equivariant moment map of a Lie group action,
then $`W^{\sigma} = \ker d\mu_x` and $`d\mu_x(Z_M(x)) = [Z, \mu(x)]`, so the orbit directions in
$`W^{\sigma}` are those of the coadjoint stabilizer $`\mathfrak{k} = \mathfrak{g}_{\mu(x)}`:

$`W \cap W^{\sigma} = \mathfrak{k} \cdot x \cong \mathfrak{k} / \mathfrak{g}_x`

({forward}`TauCeti.SmoothTwoForm.IsMomentMap.orbitTangent_inf_orthogonal` and
{forward}`TauCeti.SmoothTwoForm.IsMomentMap.quotEquivOrbitTangentInfOrthogonal`). Here
$`\mathfrak{g}_x \le \mathfrak{k}`. Counting dimensions on a finite-dimensional $`M`,
$`\dim V = \dim M - \dim \mathfrak{g} - \dim \mathfrak{k} + 2 \dim \mathfrak{g}_x`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_symplecticSlice_add_finrank_add_finrank`). At a
point where the action is locally free this is the dimension of the reduced space
$`\mu^{-1}(\mu x) / G_{\mu x}`.

For a smooth action of a Lie group $`G` whose stabilizer $`H = G_x` preserves $`\sigma`, the tangent
representation $`h \mapsto dh_x` of $`H` ({name}`TauCeti.tangentRepresentation`) acts on $`T_x M` by
linear symplectic maps of $`\sigma_x` and preserves $`W`, because
$`dh_x(\xi_M(x)) = (\operatorname{Ad}_h \xi)_M(x)`
({name}`TauCeti.tangentRepresentation_mem_orbitTangent_fundamental`). Hence it preserves
$`W^{\sigma}`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.tangentRepresentation_mem_orthogonal_orbitTangent`),
and $`H` acts on the symplectic slice by linear symplectomorphisms
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceRepresentation`). Neither properness
of the action, compactness of $`H`, closedness of $`\sigma` nor a moment map is needed for this
representation.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice` applied to hσ, a and x: the
  symplectic slice $`W^{\sigma} / (W^{\sigma} \cap (W^{\sigma})^{\sigma})`, which is
  $`W^{\sigma} / (W \cap W^{\sigma})` when $`M` is finite-dimensional, with its symplectic form,
  the reduction ({name}`TauCeti.SymplecticForm.reduction`) of
  $`\sigma_x` ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt`) along the
  $`\sigma_x`-orthogonal ({name}`TauCeti.SymplecticForm.orthogonal`) of $`W`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.quotEquivOrbitTangentInfOrthogonal`: the
  identification $`\mathfrak{k} / \mathfrak{g}_x \simeq W \cap W^{\sigma}`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceRepresentation`: the representation
  of the stabilizer of $`x` on the symplectic slice.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice.mk_eq_mk_iff`: when $`M` is
  finite-dimensional, two vectors of $`W^{\sigma}` have the same image in the slice exactly when
  they differ by an orbit direction.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.orbitTangent_inf_orthogonal`:
  $`W \cap W^{\sigma} = \mathfrak{k} \cdot x`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_orbitTangent_inf_orthogonal_add_finrank_isotropy`:
  $`\dim (W \cap W^{\sigma}) + \dim \mathfrak{g}_x = \dim \mathfrak{k}`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_symplecticSlice_add_finrank_add_finrank`:
  $`\dim V + \dim \mathfrak{g} + \dim \mathfrak{k} = \dim M + 2 \dim \mathfrak{g}_x`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.tangentRepresentation_mem_orthogonal_orbitTangent`:
  the stabilizer of $`x` preserves the symplectic complement $`W^{\sigma}` of the orbit tangent
  space.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceRepresentation_mk`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceRepresentation_symm_mk`: the
  stabilizer acts on the slice by $`[u] \mapsto [dh_x u]`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectomorphism_symplecticSliceRepresentation`:
  the stabilizer acts on the slice by linear symplectomorphisms.

## References

* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics* (Jerusalem, 1982), Math. Phys. Stud. 6, Reidel, 1984, 161–175.
* J.-P. Ortega, T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in Mathematics
  222, Birkhäuser, 2004, Section 7.1 (the symplectic slice).
-/

public noncomputable section

open MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {x : M}

/-! ### The symplectic slice -/

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate) (a x)

/-- The *symplectic slice* of an infinitesimal action at {lean}`x`: the linear symplectic reduction
$`W^{\sigma} / (W^{\sigma} \cap (W^{\sigma})^{\sigma})` of $`(T_x M, \sigma_x)` along the symplectic
complement $`W^{\sigma}` of the orbit tangent space $`W = \mathfrak{g} \cdot x`. When {lean}`M` is
finite-dimensional, $`(W^{\sigma})^{\sigma} = W` and the slice is
$`W^{\sigma} / (W \cap W^{\sigma})`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice.mk_eq_mk_iff`). Its symplectic form
is
{lean}`(hσ.symplecticFormAt x).reduction ((hσ.symplecticFormAt x).orthogonal (a.orbitTangent x))`,
$`[u], [v] \mapsto \sigma_x(u, v)`. -/
abbrev SymplecticSlice : Type _ :=
  (hσ.symplecticFormAt x).ReducedSpace ((hσ.symplecticFormAt x).orthogonal (a.orbitTangent x))

variable {hσ a x}

/-- On a finite-dimensional manifold, two vectors of $`W^{\sigma}` have the same image in the
symplectic slice exactly when they differ by an orbit direction: since $`(W^{\sigma})^{\sigma} = W`,
the radical of $`\sigma_x` on $`W^{\sigma}` is $`W \cap W^{\sigma}`. -/
theorem SymplecticSlice.mk_eq_mk_iff [FiniteDimensional ℝ E]
    {u v : (hσ.symplecticFormAt x).orthogonal (a.orbitTangent x)} :
    (Submodule.Quotient.mk u : hσ.SymplecticSlice a x) = Submodule.Quotient.mk v ↔
      (u : TangentSpace I x) - v ∈ a.orbitTangent x := by
  rw [SymplecticForm.ReducedSpace.mk_eq_mk_iff, SymplecticForm.orthogonal_orthogonal]

end IsNondegenerate

/-! ### The radical of the symplectic slice for a moment map -/

namespace IsMomentMap

variable {μ : M → Module.Dual ℝ 𝔤} (h : σ.IsMomentMap a μ)

include h

/-- *The orbit directions orthogonal to the orbit are those of the coadjoint stabilizer.* Where the
cocycle of a moment map vanishes, $`W \cap W^{\sigma} = \mathfrak{g}_{\mu(x)} \cdot x` for the orbit
tangent space $`W = \mathfrak{g} \cdot x`. -/
theorem orbitTangent_inf_orthogonal (hc : σ.momentCocycle a μ x = 0) :
    a.orbitTangent x ⊓ (σ.bilinFormAt x).orthogonal (a.orbitTangent x) =
      (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule.map (a.eval x) := by
  rw [← h.ker_differential, h.orbitTangent_inf_ker_differential hc]

/-- Where the cocycle of a moment map vanishes, the orbit map $`Z \mapsto Z_M(x)` identifies
$`\mathfrak{g}_{\mu(x)} / \mathfrak{g}_x` with $`W \cap W^{\sigma}`, for the orbit tangent space
$`W = \mathfrak{g} \cdot x`. -/
def quotEquivOrbitTangentInfOrthogonal (hc : σ.momentCocycle a μ x = 0) :
    ((lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule ⧸
        (a.isotropy x).toSubmodule.comap (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule.subtype) ≃ₗ[ℝ]
      ↥(a.orbitTangent x ⊓ (σ.bilinFormAt x).orthogonal (a.orbitTangent x)) :=
  (a.quotIsotropyEquivMap x _).trans (LinearEquiv.ofEq _ _ (h.orbitTangent_inf_orthogonal hc).symm)

@[simp]
theorem coe_quotEquivOrbitTangentInfOrthogonal_mk (hc : σ.momentCocycle a μ x = 0)
    (Z : (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule) :
    (h.quotEquivOrbitTangentInfOrthogonal hc (Submodule.Quotient.mk Z) : TangentSpace I x) =
      a Z x := by
  simp [quotEquivOrbitTangentInfOrthogonal]

/-- Where the cocycle of a moment map vanishes,
$`\dim (W \cap W^{\sigma}) + \dim \mathfrak{g}_x = \dim \mathfrak{g}_{\mu(x)}` for the orbit tangent
space $`W = \mathfrak{g} \cdot x`. -/
theorem finrank_orbitTangent_inf_orthogonal_add_finrank_isotropy [FiniteDimensional ℝ 𝔤]
    (hc : σ.momentCocycle a μ x = 0) :
    finrank ℝ ↥(a.orbitTangent x ⊓ (σ.bilinFormAt x).orthogonal (a.orbitTangent x)) +
      finrank ℝ (a.isotropy x) = finrank ℝ (lieAnnihilator ℝ 𝔤 (μ x)) := by
  have hle : (a.isotropy x).toSubmodule ≤ (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule :=
    isotropy_le_lieAnnihilator_of_momentCocycle_eq_zero hc
  have h₁ := Submodule.finrank_quotient_add_finrank
    ((a.isotropy x).toSubmodule.comap (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule.subtype)
  rw [(h.quotEquivOrbitTangentInfOrthogonal hc).finrank_eq,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h₁
  exact h₁

/-- *The dimension of the symplectic slice.* For a nondegenerate form, where the cocycle of a moment
map vanishes,
$`\dim V + \dim \mathfrak{g} + \dim \mathfrak{g}_{\mu(x)} = \dim M + 2 \dim \mathfrak{g}_x` for the
symplectic slice $`V = W^{\sigma} / (W \cap W^{\sigma})`. At a locally free point,
$`\dim V = \dim M - \dim \mathfrak{g} - \dim \mathfrak{g}_{\mu(x)}`. -/
theorem finrank_symplecticSlice_add_finrank_add_finrank [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ 𝔤] (hσ : σ.IsNondegenerate) (hc : σ.momentCocycle a μ x = 0) :
    finrank ℝ (hσ.SymplecticSlice a x) + finrank ℝ 𝔤 + finrank ℝ (lieAnnihilator ℝ 𝔤 (μ x)) =
      finrank ℝ E + 2 * finrank ℝ (a.isotropy x) := by
  have h₁ : finrank ℝ (hσ.SymplecticSlice a x) + finrank ℝ (a.orbitTangent x) +
      finrank ℝ ↥(a.orbitTangent x ⊓ (hσ.symplecticFormAt x).orthogonal (a.orbitTangent x)) =
        finrank ℝ E := by
    rw [← finrank_tangentSpace (I := I) x]
    exact (hσ.symplecticFormAt x).finrank_reducedSpace_orthogonal_add (a.orbitTangent x)
  have h₂ := h.finrank_orbitTangent_inf_orthogonal_add_finrank_isotropy hc
  rw [← hσ.toBilinForm_symplecticFormAt, ← SymplecticForm.orthogonal_def] at h₂
  have h₃ := a.finrank_orbitTangent_add_finrank_isotropy x
  omega

end IsMomentMap

end SmoothTwoForm

/-! ### The stabilizer representation on the symplectic slice -/

section Representation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I' M} {x : M}

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate)
  (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)

include hσG

/-- *The stabilizer preserves the symplectic complement of the orbit.* If the stabilizer of
{lean}`x` preserves a nondegenerate two-form {lean}`σ`, its tangent representation $`g \mapsto dg_x`
maps the $`\sigma_x`-orthogonal $`W^{\sigma}` of the orbit tangent space $`W` into itself. -/
theorem tangentRepresentation_mem_orthogonal_orbitTangent
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    (g : stabilizer G x) {u : TangentSpace I' x}
    (hu : u ∈ (hσ.symplecticFormAt x).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)) :
    tangentRepresentation hd g u ∈ (hσ.symplecticFormAt x).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) := by
  have : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  exact SymplecticForm.apply_mem_orthogonal (ρ := (tangentRepresentation hd).toRepresentation)
    (hσ.symplecticFormAt_tangentRepresentation hσG hd)
    (fun g _ hv ↦ tangentRepresentation_mem_orbitTangent_fundamental hd g hv) g hu

/-- *The stabilizer representation on the symplectic slice.* If the stabilizer $`H = G_x` of a
smooth Lie group action preserves a nondegenerate two-form {lean}`σ`, its tangent representation
$`h \mapsto dh_x` preserves $`W^{\sigma}` and induces a representation of {lean}`H` on the
symplectic slice, $`[u] \mapsto [dh_x u]`, by linear symplectomorphisms
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectomorphism_symplecticSliceRepresentation`).
-/
def symplecticSliceRepresentation :
    stabilizer G x →*
      hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x ≃ₗ[ℝ]
        hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x :=
  haveI : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  (hσ.symplecticFormAt x).reducedSpaceRepresentation
    (tangentAut fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x)
    (hσ.isSymplectomorphism_tangentAut hσG
      fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x) _
      fun g u hu ↦ by
      rw [tangentAut_apply]
      exact hσ.tangentRepresentation_mem_orthogonal_orbitTangent hσG _ g hu

/-- The stabilizer acts on the symplectic slice by $`[u] \mapsto [dh_x u]`. -/
@[simp]
theorem symplecticSliceRepresentation_mk (g : stabilizer G x)
    (u : (hσ.symplecticFormAt x).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)) :
    hσ.symplecticSliceRepresentation hσG g (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk
        ⟨tangentRepresentation
          (fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x) g u,
          hσ.tangentRepresentation_mem_orthogonal_orbitTangent hσG _ g u.property⟩ := by
  rw [symplecticSliceRepresentation, SymplecticForm.reducedSpaceRepresentation_apply_mk]
  simp only [tangentAut_apply]

/-- The inverse of the action of {lean}`g` on the symplectic slice is
$`[u] \mapsto [d(g^{-1})_x u]`. -/
@[simp]
theorem symplecticSliceRepresentation_symm_mk (g : stabilizer G x)
    (u : (hσ.symplecticFormAt x).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)) :
    (hσ.symplecticSliceRepresentation hσG g).symm (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk
        ⟨tangentRepresentation
          (fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x)
          g⁻¹ u, hσ.tangentRepresentation_mem_orthogonal_orbitTangent hσG _ g⁻¹ u.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, symplecticSliceRepresentation_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    ((tangentRepresentation _).toRepresentation.self_inv_apply g (u : TangentSpace I' x)).symm)

/-- The stabilizer of {lean}`x` acts on the symplectic slice by linear symplectomorphisms of its
reduced symplectic form. -/
theorem isSymplectomorphism_symplecticSliceRepresentation (g : stabilizer G x) :
    SymplecticForm.IsSymplectomorphism
      ((hσ.symplecticFormAt x).reduction ((hσ.symplecticFormAt x).orthogonal
        ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)))
      ((hσ.symplecticFormAt x).reduction ((hσ.symplecticFormAt x).orthogonal
        ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)))
      (hσ.symplecticSliceRepresentation hσG g) :=
  SymplecticForm.isSymplectomorphism_reducedSpaceRepresentation _ _ _ _ g

end IsNondegenerate

end SmoothTwoForm

end Representation

end TauCeti
