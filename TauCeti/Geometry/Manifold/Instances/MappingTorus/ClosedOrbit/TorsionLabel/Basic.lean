/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion labels of the closed orbits of a mapping torus

Let $`\varphi` be a diffeomorphism of a manifold $`M` and $`Y_{\varphi}` its smooth mapping torus.
The integral classes of the closed orbits of the suspension flow of $`Y_{\varphi}` live in
$`H_1(Y_{\varphi}; \mathbb{Z})`, which in general has torsion. This file describes
$`H_1(Y_{\varphi}; \mathbb{Z})` through the monodromy, keeping its torsion, and reads off the class
of each closed orbit from a label in the coinvariants of the monodromy.

*The coinvariants of the monodromy.* By the Wang sequence, the inclusion of the fibre induces an
injective map $`\iota` from the coinvariants $`H_m(M; k) / (1 - \varphi_*)` of the monodromy to
$`H_m(Y_{\varphi}; k)` ({name}`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap`,
{name}`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`, in
{module}`TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass`).

*Torsion labels.* Let $`M` be path-connected and let $`x_0` be a fixed point of $`\varphi`. For a
point $`x` of period $`d`, choose a path $`q` from $`x_0` to $`x`; then $`q' = \varphi^d \circ q` is
another one. The _torsion label_ $`\tau_d(x)` of $`x`
({forward}`TauCeti.SmoothMappingTorus.torsionLabel`) is the class in the coinvariants of the loop
$`q` followed by $`q'` backwards. It does not depend on $`q`
({forward}`TauCeti.SmoothMappingTorus.torsionLabel_eq_mk`): changing $`q` changes the loop by a
class $`(\varphi^d)_* c - c`, which lies in the image of $`1 - \varphi_*`. The class of the closed
orbit through $`x` is

$`[\gamma_x] = d [\gamma_0] - \iota(\tau_d(x))`

({forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap`),
where $`[\gamma_0]` is the class of the closed orbit of period $`1` through $`x_0` and $`\iota` is
the map induced by the inclusion of the fibre. This comes from comparing the closed orbits through
$`x` and through $`x_0` along the square swept by $`q`
({name}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`). Hence
two points of the same period have closed orbits of the same integral class exactly when they have
the same torsion label ({forward}`TauCeti.SmoothMappingTorus.torsionLabel_eq_torsionLabel_iff`).

*The first homology of the mapping torus.* For a smooth $`\varphi` of a finite-dimensional
path-connected manifold with a fixed point $`x_0`, the map $`(c, n) \mapsto n [\gamma_0] - \iota c`
is an isomorphism

$`H_1(M; \mathbb{Z}) / (1 - \varphi_*) \times \mathbb{Z} \simeq_{+} H_1(Y_{\varphi}; \mathbb{Z})`

({forward}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv`): its second coordinate is the
time period $`\int dt`, and surjectivity is the Wang sequence again, through which the classes of
time period zero are those coming from the fibre
({name}`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). It sends the torsion
label and the period of a periodic point to the class of its closed orbit
({forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom`), so
its inverse reads off both from the class
({forward}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv_symm_closedOrbitHomologyClass`).
For a linear map of a torus the coinvariants are $`\mathbb{Z}^i / (1 - A) \mathbb{Z}^i`, computed in
{module -checked}`TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel.Torus`.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.torsionLabel`: the torsion label $`\tau_d(x)` of a point of
  period $`d`, relative to a fixed point $`x_0`.
* {forward}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassHom`,
  {forward}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv`: the isomorphism
  $`H_1(M; \mathbb{Z}) / (1 - \varphi_*) \times \mathbb{Z} \simeq_{+} H_1(Y_{\varphi}; \mathbb{Z})`,
  $`(c, n) \mapsto n [\gamma_0] - \iota c`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.torsionLabel_eq_mk`: the torsion label is computed by any
  path from $`x_0` to $`x`.
* {forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap`:
  $`[\gamma_x] = d [\gamma_0] - \iota(\tau_d(x))`.
* {forward}`TauCeti.SmoothMappingTorus.torsionLabel_eq_torsionLabel_iff`: points of the same period
  have the same torsion label exactly when their closed orbits have the same integral class.
* {forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom`: the
  class of a closed orbit is the class of its torsion label and its period.
* {forward}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv_symm_closedOrbitHomologyClass`:
  the torsion label and the period of a closed orbit are read off from its class.

## References

* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158, §3.
* A. Hatcher, _Algebraic Topology_, Example 2.48 (the Wang sequence of a mapping torus) and
  Theorem 2A.1 (the Hurewicz theorem in degree one).
-/

public noncomputable section

open TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

/-! ### Torsion labels -/

section TorsionLabel

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {φ : M ≃ₘ^n⟮I, I⟯ M} {d : ℕ} {x₀ x : M}

/-- The class of the loop {lean}`q` followed by $`q' = \varphi^d \circ q` backwards, for a path
{lean}`q` from a fixed point {lean}`x₀` to a point {lean}`x` of period {lean}`d`, is sent by the
inclusion of the fibre to the class of the closed orbit of period {lean}`d` through {lean}`x₀` minus
that of the closed orbit through {lean}`x`. -/
private theorem singularHomologyMap_fiberInclusion_loopClass_trans_symm
    (hx₀ : Function.IsFixedPt φ x₀) (hx : Function.IsPeriodicPt φ d x) (q q' : Path x₀ x)
    (hq : ∀ t, q' t = (⇑φ)^[d] (q t)) :
    ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)
        (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of M) (q.trans q'.symm))) =
      closedOrbitHomologyClass (hx₀.isPeriodicPt d) - closedOrbitHomologyClass hx := by
  rw [← neg_sub, closedOrbitHomologyClass_sub_closedOrbitHomologyClass hx _ q q' hq, ← map_neg,
    ← map_neg, ← loopClass_symm, Path.trans_symm, Path.symm_symm]

variable (φ) in
/-- *The torsion label* of a point {lean}`x` of period {lean}`d` of {lean}`φ`, relative to a fixed
point {lean}`x₀`, in a path-connected manifold: the class in the coinvariants
$`H_1(M; \mathbb{Z}) / (1 - \varphi_*)` of the loop $`q` followed by $`\varphi^d \circ q` backwards,
for a path $`q` from {lean}`x₀` to {lean}`x`. It does not depend on the path
({forward}`TauCeti.SmoothMappingTorus.torsionLabel_eq_mk`), and it determines the class of the
closed orbit through {lean}`x`
({forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap`).
-/
def torsionLabel [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀)
    (hx : Function.IsPeriodicPt φ d x) :
    ((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩) :=
  Submodule.Quotient.mk (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of M)
    ((PathConnectedSpace.somePath x₀ x).trans
      (((PathConnectedSpace.somePath x₀ x).map (φ.continuous.iterate d)).cast
        (hx₀.iterate d).symm hx.symm).symm)))

/-- *The torsion label is computed by any path.* For every path {lean}`q` from the fixed point
{lean}`x₀` to the point {lean}`x` of period {lean}`d`, with $`q' = \varphi^d \circ q`, the torsion
label of {lean}`x` is the class of the loop {lean}`q` followed by {lean}`q'` backwards. -/
theorem torsionLabel_eq_mk [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀)
    (hx : Function.IsPeriodicPt φ d x)
    (q q' : Path x₀ x) (hq : ∀ t, q' t = (⇑φ)^[d] (q t)) :
    torsionLabel φ hx₀ hx =
      Submodule.Quotient.mk (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of M)
        (q.trans q'.symm))) := by
  -- both classes are sent by the injective map `ι` to `[γ_x₀] - [γ_x]`
  apply fiberCoinvariantsMap_injective φ ℤ 1
  rw [torsionLabel, fiberCoinvariantsMap_mk, fiberCoinvariantsMap_mk,
    singularHomologyMap_fiberInclusion_loopClass_trans_symm hx₀ hx q q' hq,
    singularHomologyMap_fiberInclusion_loopClass_trans_symm hx₀ hx _ _ fun _ ↦ rfl]

/-- *The class of a closed orbit through its torsion label.* For a fixed point {lean}`x₀` and a
point {lean}`x` of period {lean}`d` of {lean}`φ`, the class of the closed orbit through {lean}`x` is
{lean}`d` times the class $`[\gamma_0]` of the closed orbit of period $`1` through {lean}`x₀`, minus
the image of the torsion label $`\tau_d x` under the inclusion of the fibre:
$`[\gamma_x] = d [\gamma_0] - \iota(\tau_d(x))`. -/
theorem closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap [PathConnectedSpace M]
    (hx₀ : Function.IsFixedPt φ x₀) (hx : Function.IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = d • closedOrbitHomologyClass (hx₀.isPeriodicPt 1) -
      fiberCoinvariantsMap φ ℤ 1 (torsionLabel φ hx₀ hx) := by
  rw [torsionLabel, fiberCoinvariantsMap_mk,
    singularHomologyMap_fiberInclusion_loopClass_trans_symm hx₀ hx _ _ fun _ ↦ rfl,
    ← closedOrbitHomologyClass_eq_nsmul (hx₀.isPeriodicPt d) (hx₀.isPeriodicPt 1) (mul_one d)]
  abel

/-- *Closed orbits with the same torsion label.* Two points of period {lean}`d` have the same
torsion label exactly when their closed orbits have the same integral class in
$`H_1(Y_{\varphi}; \mathbb{Z})`. -/
theorem torsionLabel_eq_torsionLabel_iff [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀)
    {x' : M} (hx : Function.IsPeriodicPt φ d x) (hx' : Function.IsPeriodicPt φ d x') :
    torsionLabel φ hx₀ hx = torsionLabel φ hx₀ hx' ↔
      closedOrbitHomologyClass hx = closedOrbitHomologyClass hx' := by
  rw [closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap hx₀ hx,
    closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap hx₀ hx', sub_right_inj,
    (fiberCoinvariantsMap_injective φ ℤ 1).eq_iff]

variable (φ) in
/-- *The class of a torsion label and a period.* For a fixed point {lean}`x₀` of {lean}`φ`, the map
$`H_1(M; \mathbb{Z}) / (1 - \varphi_*) \times \mathbb{Z} \to H_1(Y_{\varphi}; \mathbb{Z})` sending
$`(c, n)` to $`n [\gamma_0] - \iota c`, where $`[\gamma_0]` is the class of the closed orbit of
period $`1` through {lean}`x₀` and $`\iota` is induced by the inclusion of the fibre
({name}`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap`). It sends the torsion label and the period
of a periodic point to the class of its closed orbit
({forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom`), and
it is an isomorphism for a smooth {lean}`φ` of a finite-dimensional path-connected manifold
({forward}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv`). -/
def coinvariantsPeriodClassHom (hx₀ : Function.IsFixedPt φ x₀) :
    (((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) × ℤ →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  (zmultiplesHom _ (closedOrbitHomologyClass (hx₀.isPeriodicPt 1))).comp (AddMonoidHom.snd _ ℤ) -
    (fiberCoinvariantsMap φ ℤ 1).toAddMonoidHom.comp (AddMonoidHom.fst _ ℤ)

@[simp]
theorem coinvariantsPeriodClassHom_apply (hx₀ : Function.IsFixedPt φ x₀)
    (c : ((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) (n : ℤ) :
    coinvariantsPeriodClassHom φ hx₀ (c, n) =
      n • closedOrbitHomologyClass (hx₀.isPeriodicPt 1) - fiberCoinvariantsMap φ ℤ 1 c :=
  (rfl)

/-- *The class of a closed orbit from its torsion label and its period.* For a fixed point
{lean}`x₀` and a point {lean}`x` of period {lean}`d` of {lean}`φ`, the class of the closed orbit
through {lean}`x` in $`H_1(Y_{\varphi}; \mathbb{Z})` is the class $`d [\gamma_0] - \iota(\tau_d(x))`
of its torsion label and its period. -/
theorem closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom [PathConnectedSpace M]
    (hx₀ : Function.IsFixedPt φ x₀) (hx : Function.IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = coinvariantsPeriodClassHom φ hx₀ (torsionLabel φ hx₀ hx, d) := by
  rw [closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap hx₀ hx,
    coinvariantsPeriodClassHom_apply, natCast_zsmul]

end TorsionLabel

/-! ### The first homology of the mapping torus -/

section PeriodClass

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {x₀ : M}

/-- The class of a torsion label $`c` and a period $`n` has integral time period $`n`. -/
@[simp]
theorem intTimePeriodHom_coinvariantsPeriodClassHom (hx₀ : Function.IsFixedPt φ x₀)
    (a : (((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) × ℤ) :
    intTimePeriodHom φ (coinvariantsPeriodClassHom φ hx₀ a) = a.2 := by
  obtain ⟨c, n⟩ := a
  simp [intTimePeriodHom_closedOrbitHomologyClass]

/-- The map $`(c, n) \mapsto n [\gamma_0] - \iota c` is injective: the period is read off from the
time period, and the inclusion of the fibre is injective on the coinvariants
({name}`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`). -/
theorem coinvariantsPeriodClassHom_injective (hx₀ : Function.IsFixedPt φ x₀) :
    Function.Injective (coinvariantsPeriodClassHom φ hx₀) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, n⟩ h
  obtain rfl : n = 0 := by
    simpa [h] using (intTimePeriodHom_coinvariantsPeriodClassHom hx₀ (c, n)).symm
  rw [coinvariantsPeriodClassHom_apply, zero_smul, zero_sub, neg_eq_zero,
    ← map_zero (fiberCoinvariantsMap φ ℤ 1)] at h
  rw [fiberCoinvariantsMap_injective φ ℤ 1 h, Prod.mk_zero_zero]

/-- The map $`(c, n) \mapsto n [\gamma_0] - \iota c` is surjective when {lean}`M` is path-connected:
a class $`h` differs from $`N(h) [\gamma_0]` by a class of time period zero, which comes from the
fibre ({name}`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). -/
theorem coinvariantsPeriodClassHom_surjective [PathConnectedSpace M]
    (hx₀ : Function.IsFixedPt φ x₀) :
    Function.Surjective (coinvariantsPeriodClassHom φ hx₀) := by
  intro h
  set g₀ := closedOrbitHomologyClass (hx₀.isPeriodicPt 1)
  obtain ⟨z, hz⟩ := (intTimePeriodHom_eq_zero_iff_mem_range φ
    (h - intTimePeriodHom φ h • g₀)).1 (by simp [g₀, intTimePeriodHom_closedOrbitHomologyClass])
  refine ⟨(Submodule.Quotient.mk (-z), intTimePeriodHom φ h), ?_⟩
  rw [coinvariantsPeriodClassHom_apply, Submodule.Quotient.mk_neg, map_neg, fiberCoinvariantsMap_mk,
    sub_neg_eq_add, hz]
  abel

variable (φ) in
/-- *The first homology of a mapping torus.* For a fixed point {lean}`x₀` of a diffeomorphism
{lean}`φ` of a path-connected manifold {lean}`M`, the isomorphism
$`H_1(M; \mathbb{Z}) / (1 - \varphi_*) \times \mathbb{Z} \simeq_{+} H_1(Y_{\varphi}; \mathbb{Z})`,
$`(c, n) \mapsto n [\gamma_0] - \iota c`
({name}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassHom`). -/
def coinvariantsPeriodClassEquiv [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀) :
    (((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) × ℤ ≃+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  AddEquiv.ofBijective (coinvariantsPeriodClassHom φ hx₀)
    ⟨coinvariantsPeriodClassHom_injective hx₀, coinvariantsPeriodClassHom_surjective hx₀⟩

@[simp]
theorem coe_coinvariantsPeriodClassEquiv [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀) :
    ⇑(coinvariantsPeriodClassEquiv φ hx₀) = coinvariantsPeriodClassHom φ hx₀ :=
  (rfl)

/-- The period coordinate of a class of $`H_1(Y_{\varphi}; \mathbb{Z})` in
{name}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv` is its time period. -/
@[simp]
theorem snd_coinvariantsPeriodClassEquiv_symm_apply [PathConnectedSpace M]
    (hx₀ : Function.IsFixedPt φ x₀)
    (h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((coinvariantsPeriodClassEquiv φ hx₀).symm h).2 = intTimePeriodHom φ h := by
  conv_rhs => rw [← (coinvariantsPeriodClassEquiv φ hx₀).apply_symm_apply h]
  rw [coe_coinvariantsPeriodClassEquiv, intTimePeriodHom_coinvariantsPeriodClassHom]

/-- *The torsion label and the period of a closed orbit from its class.* The inverse of
{name}`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv` sends the class of the closed orbit
through a point {lean}`x` of period {lean}`d` to its torsion label and its period. -/
@[simp]
theorem coinvariantsPeriodClassEquiv_symm_closedOrbitHomologyClass [PathConnectedSpace M] {d : ℕ}
    {x : M} (hx₀ : Function.IsFixedPt φ x₀) (hx : Function.IsPeriodicPt φ d x) :
    (coinvariantsPeriodClassEquiv φ hx₀).symm (closedOrbitHomologyClass hx) =
      (torsionLabel φ hx₀ hx, (d : ℤ)) := by
  rw [AddEquiv.symm_apply_eq, coe_coinvariantsPeriodClassEquiv,
    closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom hx₀ hx]

end PeriodClass

end TauCeti.SmoothMappingTorus
