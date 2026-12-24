/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold

import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
import scripts.DocRoles

set_option doc.verso true

/-!
# Preimages of coadjoint orbits under a moment map are coisotropic

Let $`\mu : M \to \mathfrak{g}^*` be a moment map of an infinitesimal action $`Z \mapsto Z_M` of a
Lie algebra $`\mathfrak{g}` on a manifold $`M` with a two-form $`\sigma`, in the convention
$`\iota_{Z_M} \sigma = d\langle\mu, Z\rangle` ({name}`TauCeti.SmoothTwoForm.IsMomentMap`), and let
$`x \in M` be a point at which the cocycle of $`\mu` vanishes, as it does everywhere for a
coadjoint-equivariant moment map of a Lie group action
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_eq_zero`).
Write $`c = \mu(x)`, $`\mathfrak{g} \cdot c = \{[Z, c]\}` for the tangent space of its coadjoint
orbit $`O` ({name}`Module.Dual.coadjointTangentMap`) and $`\mathfrak{g}_c` for its coadjoint
stabilizer.

A level $`\mu^{-1}(c)` is coisotropic only when $`c` is coadjoint-fixed
({name}`TauCeti.SmoothTwoForm.IsMomentMap.isCoisotropic_ker_differential_iff`). The preimage
$`\mu^{-1}(O)` of the whole coadjoint orbit, on the other hand, is coisotropic wherever $`\sigma` is
nondegenerate and the cocycle of $`\mu` vanishes (for instance everywhere, for a
coadjoint-equivariant moment map of a Lie group action and a symplectic form). This file proves the
pointwise statement, at the level of tangent spaces:

* $`d\mu_x` maps the orbit tangent space $`\mathfrak{g} \cdot x` onto $`\mathfrak{g} \cdot c`, since
  $`d\mu_x(Z_M(x)) = [Z, c]`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.map_differential_orbitTangent`). Hence the tangent
  space $`d\mu_x^{-1}(\mathfrak{g} \cdot c)` of $`\mu^{-1}(O)`, when $`\mu` is transverse to $`O`,
  is $`\ker d\mu_x + \mathfrak{g} \cdot x`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.comap_differential_range_coadjointTangentMap`).
* Where $`\sigma_x` is nondegenerate, the symplectic complement of
  $`\ker d\mu_x + \mathfrak{g} \cdot x` is
  $`(\mathfrak{g} \cdot x)^\sigma \cap (\ker d\mu_x)^\sigma = \ker d\mu_x \cap \mathfrak{g} \cdot x = \mathfrak{g}_c \cdot x`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.orthogonal_ker_differential_sup_orbitTangent`). It
  lies in $`\mathfrak{g} \cdot x`, so $`\ker d\mu_x + \mathfrak{g} \cdot x` is coisotropic
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isCoisotropic_ker_differential_sup_orbitTangent`),
  and its null directions are the stabilizer directions $`\mathfrak{g}_c \cdot x`, as for the level
  itself
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_sup_orbitTangent_inf_orthogonal`).
* Where moreover the action is locally free, $`\ker d\mu_x + \mathfrak{g} \cdot x` has dimension
  $`\dim M - \dim \mathfrak{g}_c`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_ker_differential_sup_orbitTangent_add_finrank`),
  the dimension of $`\mu^{-1}(O)`: the level $`\mu^{-1}(c)` of dimension
  $`\dim M - \dim \mathfrak{g}` thickened by the $`\dim \mathfrak{g} - \dim \mathfrak{g}_c`
  directions of $`O`.

Consequently every map $`g : N \to M` whose tangent images are the subspaces
$`d\mu^{-1}(\mathfrak{g} \cdot \mu(g(p)))`, such as a parametrization of $`\mu^{-1}(O)`, is a
coisotropic map ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isCoisotropicMap_of_range_mfderiv_eq`).
This is the coisotropicness of the orbit-level manifold in the shifting trick, which realizes the
reduced space at $`c` as the reduced space at zero of the shifted moment map
$`(x, o) \mapsto \mu(x) - o` on $`M \times O^-`.

These subspaces are also described through a map $`\iota : N \to \mathfrak{g}^*` whose tangent
images are the orbit tangent spaces $`\mathfrak{g} \cdot \iota(n)`, such as a parametrization of
$`O`: where $`\mu(x) = \iota(n)`, $`d\mu_x(v)` lies in the tangent image of $`\iota` at $`n` exactly
when $`v` lies in $`d\mu_x^{-1}(\mathfrak{g} \cdot \mu(x))`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mfderiv_components_eq_iff`).

## References

* J. Marsden, A. Weinstein, _Reduction of symplectic manifolds with symmetry_, Reports on
  Mathematical Physics 5 (1974), 121–130.
* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26.
* J.-P. Ortega, T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (orbit reduction and the shifting trick).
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

/-! ### The tangent space of the preimage of a coadjoint orbit -/

/-- *A moment map sends orbit directions to coadjoint orbit directions.* Where the cocycle of a
moment map vanishes, $`d\mu_x` maps the orbit tangent space $`\mathfrak{g} \cdot x` onto the tangent
space $`\mathfrak{g} \cdot \mu(x) = \{[Z, \mu(x)]\}` of the coadjoint orbit of $`\mu(x)`. -/
theorem map_differential_orbitTangent (hc : σ.momentCocycle a μ x = 0) :
    (a.orbitTangent x).map (h.differential x) = LinearMap.range (μ x).coadjointTangentMap := by
  ext ν
  simp only [Submodule.mem_map, InfinitesimalAction.mem_orbitTangent_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨Z, rfl⟩, rfl⟩
    exact ⟨Submodule.Quotient.mk Z, by
      rw [Module.Dual.coadjointTangentMap_mk, h.differential_apply_of_momentCocycle_eq_zero hc]⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    exact ⟨a Z x, ⟨Z, rfl⟩, by
      rw [Module.Dual.coadjointTangentMap_mk, h.differential_apply_of_momentCocycle_eq_zero hc]⟩

/-- *The tangent space of the preimage of a coadjoint orbit.* Where the cocycle of a moment map
vanishes, the vectors that $`d\mu_x` sends into the tangent space $`\mathfrak{g} \cdot \mu(x)` of
the coadjoint orbit of $`\mu(x)` are $`\ker d\mu_x + \mathfrak{g} \cdot x`. When {lean}`μ` is
transverse to the orbit, this is the tangent space at {lean}`x` of its preimage. -/
theorem comap_differential_range_coadjointTangentMap (hc : σ.momentCocycle a μ x = 0) :
    (LinearMap.range (μ x).coadjointTangentMap).comap (h.differential x) =
      LinearMap.ker (h.differential x) ⊔ a.orbitTangent x := by
  rw [← h.map_differential_orbitTangent hc, Submodule.comap_map_eq, sup_comm]

/-! ### Coisotropicness -/

/-- *The symplectic complement of the preimage of a coadjoint orbit.* Where the form is
nondegenerate and the cocycle of a moment map vanishes, the $`\sigma_x`-orthogonal of
$`\ker d\mu_x + \mathfrak{g} \cdot x` is the space $`\mathfrak{g}_{\mu(x)} \cdot x` of stabilizer
directions. -/
theorem orthogonal_ker_differential_sup_orbitTangent [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0) :
    (σ.bilinFormAt x).orthogonal (LinearMap.ker (h.differential x) ⊔ a.orbitTangent x) =
      (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule.map (a.eval x) := by
  have hsup : (σ.bilinFormAt x).orthogonal (LinearMap.ker (h.differential x)) ⊓
      (σ.bilinFormAt x).orthogonal (a.orbitTangent x) =
        (σ.bilinFormAt x).orthogonal (LinearMap.ker (h.differential x) ⊔ a.orbitTangent x) :=
    (Submodule.orthogonalBilin_sup (B := σ.bilinFormAt x) _ _).symm
  rw [← hsup, h.orthogonal_ker_differential hσx, ← h.ker_differential,
    h.orbitTangent_inf_ker_differential hc]

/-- The stabilizer directions $`\mathfrak{g}_{\mu(x)} \cdot x` are orbit directions, so they lie in
$`\ker d\mu_x + \mathfrak{g} \cdot x`. -/
private theorem map_lieAnnihilator_le_ker_differential_sup_orbitTangent :
    (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule.map (a.eval x) ≤
      LinearMap.ker (h.differential x) ⊔ a.orbitTangent x :=
  (LinearMap.map_le_range (f := a.eval x)).trans ((a.orbitTangent_eq_range x).ge.trans le_sup_right)

/-- *The null directions on the preimage of a coadjoint orbit are the stabilizer directions.* Where
the form is nondegenerate and the cocycle of a moment map vanishes, the kernel of $`\sigma_x`
restricted to $`\ker d\mu_x + \mathfrak{g} \cdot x` is $`\mathfrak{g}_{\mu(x)} \cdot x`, the same as
on the level $`\ker d\mu_x`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_inf_orthogonal`). -/
theorem ker_differential_sup_orbitTangent_inf_orthogonal [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0) :
    (LinearMap.ker (h.differential x) ⊔ a.orbitTangent x) ⊓
        (σ.bilinFormAt x).orthogonal (LinearMap.ker (h.differential x) ⊔ a.orbitTangent x) =
      (lieAnnihilator ℝ 𝔤 (μ x)).toSubmodule.map (a.eval x) := by
  rw [h.orthogonal_ker_differential_sup_orbitTangent hσx hc]
  exact inf_eq_right.2 h.map_lieAnnihilator_le_ker_differential_sup_orbitTangent

/-- *The preimage of a coadjoint orbit is coisotropic.* For a nondegenerate form, where the cocycle
of a moment map vanishes, $`\ker d\mu_x + \mathfrak{g} \cdot x` is coisotropic, whether or not
$`\mu(x)` is coadjoint-fixed. -/
theorem isCoisotropic_ker_differential_sup_orbitTangent [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (hc : σ.momentCocycle a μ x = 0) :
    (hσ.symplecticFormAt x).IsCoisotropic
      (LinearMap.ker (h.differential x) ⊔ a.orbitTangent x) := by
  rw [SymplecticForm.isCoisotropic_iff_le, SymplecticForm.orthogonal_def,
    hσ.toBilinForm_symplecticFormAt,
    h.orthogonal_ker_differential_sup_orbitTangent (hσ.nondegenerate_bilinFormAt x) hc]
  exact h.map_lieAnnihilator_le_ker_differential_sup_orbitTangent

/-- *The dimension of the preimage of a coadjoint orbit.* Where the form is nondegenerate, the
cocycle of a moment map vanishes and the action is locally free,
$`\ker d\mu_x + \mathfrak{g} \cdot x` has dimension $`\dim M - \dim \mathfrak{g}_{\mu(x)}`. -/
theorem finrank_ker_differential_sup_orbitTangent_add_finrank [FiniteDimensional ℝ E]
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hc : σ.momentCocycle a μ x = 0)
    (hfree : a.isotropy x = ⊥) :
    finrank ℝ ↥(LinearMap.ker (h.differential x) ⊔ a.orbitTangent x) +
        finrank ℝ (lieAnnihilator ℝ 𝔤 (μ x)) = finrank ℝ E := by
  have hinf : finrank ℝ ↥(a.orbitTangent x ⊓ LinearMap.ker (h.differential x)) =
      finrank ℝ (lieAnnihilator ℝ 𝔤 (μ x)) := by
    rw [h.orbitTangent_inf_ker_differential hc]
    exact (Submodule.equivMapOfInjective _ ((a.isotropy_eq_bot_iff x).1 hfree) _).finrank_eq.symm
  have hsum := h.finrank_ker_differential_add_finrank_orbitTangent hσx
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (a.orbitTangent x)
    (LinearMap.ker (h.differential x))
  rw [finrank_tangentSpace] at hsum
  rw [sup_comm, ← hinf]
  omega

/-! ### Parametrizations of the preimage of a coadjoint orbit -/

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- *Parametrizations of the preimage of a coadjoint orbit are coisotropic.* For a nondegenerate
form, let $`g : N \to M` be a map at whose points the cocycle of a moment map vanishes and whose
tangent image at each $`p` is the space $`d\mu^{-1}(\mathfrak{g} \cdot \mu(g(p)))` of vectors that
$`d\mu` sends into the tangent space of the coadjoint orbit of $`\mu(g p)`. Then {lean}`g` is a
coisotropic map. -/
theorem isCoisotropicMap_of_range_mfderiv_eq [FiniteDimensional ℝ E] (hσ : σ.IsNondegenerate)
    {g : N → M} (hc : ∀ p, σ.momentCocycle a μ (g p) = 0)
    (hg : ∀ p, LinearMap.range (mfderiv J I g p).toLinearMap =
      (LinearMap.range (μ (g p)).coadjointTangentMap).comap (h.differential (g p))) :
    hσ.IsCoisotropicMap J g := IsNondegenerate.isCoisotropicMap_iff.2 fun p ↦ by
  rw [hg p, h.comap_differential_range_coadjointTangentMap (hc p)]
  exact h.isCoisotropic_ker_differential_sup_orbitTangent hσ (hc p)

/-- *The vectors that $`d\mu` sends into a coadjoint orbit.* At a point {lean}`x` with
$`\mu(x) = \iota(n)`, if the tangent image of {lean}`ι` at {lean}`n` consists of the coordinates of
the tangent space $`\mathfrak{g} \cdot \iota(n)` of the coadjoint orbit, then $`d\mu_x(v)` lies in
the tangent image of {lean}`ι` at {lean}`n`, both read in a basis of {lean}`𝔤`, exactly when
$`d\mu_x(v)` lies in $`\mathfrak{g} \cdot \mu(x)`. -/
theorem exists_mfderiv_components_eq_iff {κ : Type*} [Fintype κ] (b : Basis κ ℝ 𝔤)
    {ι : N → Module.Dual ℝ 𝔤} {n : N} (hxn : μ x = ι n)
    (hιT : Set.range (mfderiv J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n) =
      Set.range fun Z : 𝔤 ↦ fun i ↦ (⁅Z, ι n⁆ : Module.Dual ℝ 𝔤) (b i))
    (v : TangentSpace I x) :
    (∃ w : TangentSpace J n, mfderiv I 𝓘(ℝ, κ → ℝ) (fun y i ↦ μ y (b i)) x v =
        mfderiv J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n w) ↔
      v ∈ (LinearMap.range (μ x).coadjointTangentMap).comap (h.differential x) := by
  simp only [Submodule.mem_comap, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨Z, hZ⟩ : mfderiv J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n w ∈
        Set.range fun Z : 𝔤 ↦ fun i ↦ (⁅Z, ι n⁆ : Module.Dual ℝ 𝔤) (b i) :=
      hιT ▸ Set.mem_range_self w
    refine ⟨Submodule.Quotient.mk Z, b.ext fun i ↦ ?_⟩
    have hi := (congrFun hw i).trans (congrFun hZ i).symm
    rw [h.mfderiv_components_apply] at hi
    rw [Module.Dual.coadjointTangentMap_mk, hxn, hi]
  · rintro ⟨u, hu⟩
    obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨w, hw⟩ : (fun i ↦ (⁅Z, ι n⁆ : Module.Dual ℝ 𝔤) (b i)) ∈
        Set.range (mfderiv J 𝓘(ℝ, κ → ℝ) (fun m i ↦ ι m (b i)) n) :=
      hιT ▸ Set.mem_range_self Z
    refine ⟨w, funext fun i ↦ ?_⟩
    rw [h.mfderiv_components_apply, ← hu, Module.Dual.coadjointTangentMap_mk, hxn, hw]

end IsMomentMap

end SmoothTwoForm

end TauCeti
