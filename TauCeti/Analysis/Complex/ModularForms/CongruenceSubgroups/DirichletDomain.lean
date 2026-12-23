/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Basic
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.QuotientMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# The effective group $`P\Gamma_0(N)` and its Dirichlet domains

The group $`\Gamma_0(N)` contains $`-I`, which acts trivially on $`\mathbb{H}`, so no subset of
$`\mathbb{H}` is a fundamental domain for $`\Gamma_0(N)` itself. Its image $`P\Gamma_0(N)`, written
{forward_lean (ns := TauCeti.CongruenceSubgroup)}`gamma0PSL N`, in
$`\operatorname{PSL}(2, \mathbb{R})` has the same orbits and acts faithfully. This file names that
image and shows that its Dirichlet domain centred at any point of the open standard fundamental
domain $`\mathcal{D}^o` is a measurable fundamental domain of area
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3`. Such a centre has trivial
stabilizer in the image of $`\operatorname{PSL}(2, \mathbb{Z})`
({name}`TauCeti.ModularGroup.mem_freeLocus_of_mem_fdo`), so it works at every level. (At level $`1`
the point $`i` would not do: $`S` fixes it, and the Dirichlet domain centred at $`i` has twice the
area of a fundamental domain.)

## Main definitions

* {forward_lean}`TauCeti.CongruenceSubgroup.gamma0PSL N`: the image $`P\Gamma_0(N)` of
  $`\Gamma_0(N)` in $`\operatorname{PSL}(2, \mathbb{R})`.

## Main results

* {forward}`Subgroup.isFundamentalDomain_dirichletDomain_map_sl2zToPSL2R`: for any
  $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, the Dirichlet domain of the image of $`\Gamma` in
  $`\operatorname{PSL}(2, \mathbb{R})` centred at a point of $`\mathcal{D}^o` is a measurable
  fundamental domain.
* {forward}`Subgroup.volume_dirichletDomain_map_sl2zToPSL2R`: its area is the area of
  $`\Gamma \backslash \mathbb{H}`.
* {forward}`TauCeti.CongruenceSubgroup.isFundamentalDomain_dirichletDomain_gamma0PSL`: the Dirichlet
  domain of $`P\Gamma_0(N)` centred at a point of $`\mathcal{D}^o` is a measurable fundamental
  domain.
* {forward}`TauCeti.CongruenceSubgroup.volume_dirichletDomain_gamma0PSL`: its area is
  $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3`.
* {forward}`TauCeti.CongruenceSubgroup.gamma0PSL_le_of_dvd`,
  {forward}`TauCeti.CongruenceSubgroup.relIndex_gamma0PSL`: for $`M \mid N`,
  $`P\Gamma_0(N) \le P\Gamma_0(M)`, with the relative index of $`\Gamma_0(N)` in $`\Gamma_0(M)`,
  which is finite at positive level.

## References

* H. Iwaniec, _Spectral Methods of Automorphic Forms_, 2nd ed., Graduate Studies in Mathematics
  *53*, AMS, 2002, §2.1 (fundamental domains of Fuchsian groups).
-/

public section

open MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ)) {z₀ : ℍ}

/-- *The Dirichlet domain of the image of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` in
$`\operatorname{PSL}(2, \mathbb{R})`*, centred at a point of $`\mathcal{D}^o`, is a measurable
fundamental domain. -/
theorem isFundamentalDomain_dirichletDomain_map_sl2zToPSL2R
    (hz₀ : z₀ ∈ _root_.ModularGroup.fdo) :
    IsFundamentalDomain (Γ.map sl2zToPSL2R) (TauCeti.dirichletDomain (Γ.map sl2zToPSL2R) z₀) :=
  isFundamentalDomain_dirichletDomain _ <| TauCeti.ModularGroup.mem_freeLocus_of_mem_fdo
    Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R hz₀

/-- *The area of a Dirichlet domain of the image of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`*
in $`\operatorname{PSL}(2, \mathbb{R})`, centred at a point of $`\mathcal{D}^o`, is the area of
$`\Gamma \backslash \mathbb{H}`. -/
theorem volume_dirichletDomain_map_sl2zToPSL2R (hz₀ : z₀ ∈ _root_.ModularGroup.fdo) :
    volume (TauCeti.dirichletDomain (Γ.map sl2zToPSL2R) z₀) = Γ.quotientVolume Set.univ := by
  rw [← (Γ.isFundamentalDomain_dirichletDomain_map_sl2zToPSL2R hz₀).covolume_eq_volume,
    quotientVolume_univ]

end Subgroup

namespace TauCeti.CongruenceSubgroup

variable {N : ℕ}

variable (N) in
/-- *The effective group* $`P\Gamma_0(N)`: the image of $`\Gamma_0(N)` in
$`\operatorname{PSL}(2, \mathbb{R})`. It acts on $`\mathbb{H}` with the same orbits as
$`\Gamma_0(N)`, and, unlike $`\Gamma_0(N)`, it acts faithfully, so it has fundamental domains. -/
def gamma0PSL : Subgroup PSL(2, ℝ) :=
  (Gamma0 N).map sl2zToPSL2R

variable (N) in
theorem gamma0PSL_def : gamma0PSL N = (Gamma0 N).map sl2zToPSL2R := (rfl)

theorem mem_gamma0PSL {g : PSL(2, ℝ)} :
    g ∈ gamma0PSL N ↔ ∃ γ ∈ Gamma0 N, sl2zToPSL2R γ = g :=
  Subgroup.mem_map

/-- The image of $`\gamma : \operatorname{SL}(2, \mathbb{Z})` lies in $`P\Gamma_0(N)` exactly when
$`\gamma \in \Gamma_0(N)`, because the kernel $`\{\pm 1\}` of {name}`sl2zToPSL2R` lies in
$`\Gamma_0(N)`.
-/
theorem sl2zToPSL2R_mem_gamma0PSL_iff {γ : SL(2, ℤ)} :
    sl2zToPSL2R γ ∈ gamma0PSL N ↔ γ ∈ Gamma0 N := by
  refine (Subgroup.ext_iff.mp (Subgroup.comap_map_eq_self fun δ hδ ↦ ?_) γ)
  rw [sl2zToPSL2R_ker, Matrix.SpecialLinearGroup.mem_center_iff] at hδ
  obtain ⟨r, -, hr⟩ := hδ
  rw [Gamma0_mem, ← hr, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide),
    Int.cast_zero]

/-- The preimage of $`P\Gamma_0(N)` in $`\operatorname{SL}(2, \mathbb{Z})` is $`\Gamma_0(N)`. -/
theorem comap_sl2zToPSL2R_gamma0PSL : (gamma0PSL N).comap sl2zToPSL2R = Gamma0 N :=
  Subgroup.ext fun _ ↦ sl2zToPSL2R_mem_gamma0PSL_iff

/-- *Raising the level shrinks the effective group*: $`P\Gamma_0(N) \le P\Gamma_0(M)` when
$`M \mid N`. -/
theorem gamma0PSL_le_of_dvd {M : ℕ} (h : M ∣ N) : gamma0PSL N ≤ gamma0PSL M :=
  Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd h)

/-- The relative index of $`P\Gamma_0(N)` in $`P\Gamma_0(M)` is that of $`\Gamma_0(N)` in
$`\Gamma_0(M)`, because the kernel $`\{\pm 1\}` of {name}`sl2zToPSL2R` lies in $`\Gamma_0(N)`. -/
theorem relIndex_gamma0PSL (M : ℕ) :
    (gamma0PSL N).relIndex (gamma0PSL M) = (Gamma0 N).relIndex (Gamma0 M) := by
  rw [gamma0PSL_def M, ← Subgroup.relIndex_comap, comap_sl2zToPSL2R_gamma0PSL]

/-- At positive level {lean}`N`, $`P\Gamma_0(N)` has finite index in every $`P\Gamma_0(M)`, since
$`\Gamma_0(N)` has finite index in $`\operatorname{SL}(2, \mathbb{Z})`. -/
instance [NeZero N] (M : ℕ) : (gamma0PSL N).IsFiniteRelIndex (gamma0PSL M) :=
  ⟨by rw [relIndex_gamma0PSL]; exact Subgroup.FiniteIndex.index_ne_zero⟩

instance : DiscreteTopology (gamma0PSL N) :=
  Subgroup.discreteTopology_map_sl2zToPSL2R _

/-- *The Dirichlet domain of $`P\Gamma_0(N)` centred at a point of $`\mathcal{D}^o`* is a measurable
fundamental domain. -/
theorem isFundamentalDomain_dirichletDomain_gamma0PSL {z₀ : ℍ}
    (hz₀ : z₀ ∈ _root_.ModularGroup.fdo) :
    IsFundamentalDomain (gamma0PSL N) (dirichletDomain (gamma0PSL N) z₀) :=
  (Gamma0 N).isFundamentalDomain_dirichletDomain_map_sl2zToPSL2R hz₀

/-- *The area of a Dirichlet domain of $`P\Gamma_0(N)`* centred at a point of $`\mathcal{D}^o` is
the area $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] \cdot \pi / 3` of
$`\Gamma_0(N) \backslash \mathbb{H}`. -/
theorem volume_dirichletDomain_gamma0PSL [NeZero N] {z₀ : ℍ}
    (hz₀ : z₀ ∈ _root_.ModularGroup.fdo) :
    volume (dirichletDomain (gamma0PSL N) z₀) =
      (Gamma0 N).index * ENNReal.ofReal (Real.pi / 3) := by
  rw [gamma0PSL, (Gamma0 N).volume_dirichletDomain_map_sl2zToPSL2R hz₀,
    quotientVolume_Gamma0_univ]

end TauCeti.CongruenceSubgroup
