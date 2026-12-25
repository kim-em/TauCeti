/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The group inverse of a linear map whose range and kernel are complementary

Let $`f : M \to M` be a linear endomorphism whose range and kernel are complementary submodules,
$`M = \operatorname{range} f \oplus \ker f`, and write $`\Pi` = {name}`Submodule.projection` applied
to $`\ker f` and $`\operatorname{range} f` for the projection onto the kernel along the range. Then
$`f` restricts to a linear automorphism of $`\operatorname{range} f`, and the *group inverse*
$`f^\#` of $`f` ({forward}`LinearMap.groupInverse`) inverts this automorphism after projecting onto
$`\operatorname{range} f` along $`\ker f`. It vanishes on $`\ker f`, takes values in
$`\operatorname{range} f` and

$`f(f^\# x) = x - \Pi x`, $`f^\#(f x) = x - \Pi x`

({forward}`LinearMap.apply_groupInverse_apply`, {forward}`LinearMap.groupInverse_apply_apply`).
These characterize it: $`f^\# x` is the only $`u \in \operatorname{range} f` with $`f u = x - \Pi x`
({forward}`LinearMap.groupInverse_eq_iff`). In the language of Drazin, $`f` has index at most one,
and $`f^\#` is its Drazin inverse; it commutes with $`f` ({forward}`LinearMap.commute_groupInverse`)
and with every linear map intertwining $`f` ({forward}`LinearMap.groupInverse_comp_of_comp_eq`).
Conversely, the three identities $`f g = g f`, $`f g f = f` and $`g f g = g` characterize the group
inverse ({forward}`LinearMap.groupInverse_eq_of_commute`), and the first two already force range and
kernel to be complementary ({forward}`LinearMap.isCompl_range_ker_of_commute`). This is how a Green
operator built by other means is recognized as the group inverse of its Laplacian.

This is the algebraic form of the *Green operator* of a Laplacian. On the smooth sections of a
bundle over a compact manifold, the range and kernel of an elliptic formally self-adjoint Laplacian
$`\Delta` are complementary; $`\Pi` is the projection onto the harmonic sections and
$`G = \Delta^\#` satisfies $`\Delta G = G \Delta = 1 - \Pi`. The primitives that $`G` chooses for
the Laplacian of a complex are treated in
{module -checked}`TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition`.

## Main definitions

* {forward}`LinearMap.groupInverse` applied to $`f` and $`h`: the group inverse of $`f`, for $`h`, a
  proof that $`\operatorname{range} f` and $`\ker f` are complementary ({name}`IsCompl`). It is
  built from the automorphism of $`\operatorname{range} f` induced by $`f`
  ({forward}`LinearMap.bijective_restrict_range_of_isCompl`).

## Main results

* {forward}`LinearMap.apply_groupInverse_apply`, {forward}`LinearMap.groupInverse_apply_apply`:
  $`f f^\# = f^\# f = 1 - \Pi`.
* {forward}`LinearMap.groupInverse_eq_iff`: the characterization of $`f^\# x`.
* {forward}`LinearMap.isCompl_range_ker_of_commute`,
  {forward}`LinearMap.groupInverse_eq_of_commute`: a map $`g` commuting with $`f` with $`f g f = f`
  makes range and kernel complementary, and if moreover $`g f g = g`, then $`g` is the group inverse
  of $`f`.
* {forward}`LinearMap.groupInverse_add_projection_comp_add_projection`,
  {forward}`LinearMap.add_projection_comp_groupInverse_add_projection`: $`f + \Pi` is invertible,
  with inverse $`f^\# + \Pi`.
* {forward}`LinearMap.ker_groupInverse`, {forward}`LinearMap.range_groupInverse`: $`f^\#` has the
  kernel and the range of $`f`; in particular $`f^\# = 0` exactly when $`f = 0`
  ({forward}`LinearMap.groupInverse_eq_zero_iff`).
* {forward}`LinearMap.projection_comp_of_comp_eq`,
  {forward}`LinearMap.groupInverse_comp_of_comp_eq`: a linear map intertwining two such
  endomorphisms intertwines their kernel projections and group inverses.

## References

* M. P. Drazin, _Pseudo-inverses in associative rings and semigroups_, Amer. Math. Monthly *65*
  (1958), 506–514.
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Springer GTM 94, §6.10
  (the Green operator).
-/

public section

noncomputable section

namespace LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {f : M →ₗ[R] M} (h : IsCompl (range f) (ker f))

/-- If the range and the kernel of {lean}`f` are complementary, {lean}`f` restricts to an
automorphism of its range. -/
theorem bijective_restrict_range_of_isCompl (h : IsCompl (range f) (ker f)) :
    Function.Bijective (f.restrict (p := range f) fun x _ ↦ mem_range_self f x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · -- An element of the range killed by `f` lies in the range and in the kernel.
    rw [Subtype.ext_iff, coe_restrict_apply] at hx
    exact Submodule.disjoint_def.1 h.disjoint _ x.property (mem_ker.2 hx)
  · -- `f` takes the same value at `z` and at its component in the range.
    obtain ⟨z, hz⟩ := y.property
    refine ⟨(range f).projectionOnto (ker f) h z, Subtype.ext ?_⟩
    have hk := mem_ker.1 (Submodule.sub_projection_mem h z)
    rw [map_sub, sub_eq_zero] at hk
    rw [coe_restrict_apply, Submodule.coe_projectionOnto_apply]
    exact hk.symm.trans hz

/-- The *group inverse* of a linear endomorphism {lean}`f` whose range and kernel are complementary:
it vanishes on {lean}`ker f` and inverts {lean}`f` on {lean}`range f`. For the projection $`\Pi`
onto {lean}`ker f` along {lean}`range f`, $`f^\# x` is the only element $`u` of {lean}`range f` with
$`f u = x - \Pi x` ({forward}`LinearMap.groupInverse_eq_iff`). -/
def groupInverse (f : M →ₗ[R] M) (h : IsCompl (range f) (ker f)) : M →ₗ[R] M :=
  (range f).subtype ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_restrict_range_of_isCompl h)).symm.toLinearMap ∘ₗ
      (range f).projectionOnto (ker f) h

/-- The group inverse at {lean}`x` is the preimage, under the automorphism of {lean}`range f`
induced by {lean}`f`, of the component of {lean}`x` in {lean}`range f`. -/
theorem groupInverse_apply (x : M) :
    f.groupInverse h x = (LinearEquiv.ofBijective _ (bijective_restrict_range_of_isCompl h)).symm
      ((range f).projectionOnto (ker f) h x) :=
  (rfl)

/-- The group inverse takes values in the range of {lean}`f`. -/
theorem groupInverse_apply_mem_range (x : M) : f.groupInverse h x ∈ range f := by
  rw [groupInverse_apply]
  exact Submodule.coe_mem _

/-- The group inverse takes values in the kernel of the projection onto {lean}`ker f` along
{lean}`range f`. -/
@[simp]
theorem projection_groupInverse (x : M) :
    (ker f).projection (range f) h.symm (f.groupInverse h x) = 0 :=
  Submodule.projection_apply_of_mem_right h.symm (groupInverse_apply_mem_range h x)

/-- *$`f f^\# = 1 - \Pi`*: the group inverse inverts {lean}`f` up to the projection $`\Pi` onto
{lean}`ker f` along {lean}`range f`. -/
@[simp]
theorem apply_groupInverse_apply (x : M) :
    f (f.groupInverse h x) = x - (ker f).projection (range f) h.symm x := by
  have hx := congrArg Subtype.val
    ((LinearEquiv.ofBijective _ (bijective_restrict_range_of_isCompl h)).apply_symm_apply
      ((range f).projectionOnto (ker f) h x))
  rw [LinearEquiv.ofBijective_apply, coe_restrict_apply, Submodule.coe_projectionOnto_apply] at hx
  rw [groupInverse_apply, hx, Submodule.projection_eq_self_sub_projection]

/-- *Uniqueness.* $`f^\# x` is the only element {lean}`u` of the range of {lean}`f` with
$`f u = x - \Pi x`. -/
theorem groupInverse_eq_iff {x u : M} :
    f.groupInverse h x = u ↔
      u ∈ range f ∧ f u = x - (ker f).projection (range f) h.symm x := by
  refine ⟨fun hu ↦ hu ▸ ⟨groupInverse_apply_mem_range h x, apply_groupInverse_apply h x⟩,
    fun ⟨hu, hfu⟩ ↦ ?_⟩
  -- The difference of `f^# x` and `u` lies in the range and in the kernel.
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 h.disjoint _ (sub_mem (groupInverse_apply_mem_range h x) hu) ?_
  rw [mem_ker, map_sub, apply_groupInverse_apply, hfu, sub_self]

/-- *$`f^\# f = 1 - \Pi`*: the group inverse is a left inverse of {lean}`f` up to the projection
$`\Pi` onto {lean}`ker f` along {lean}`range f`. -/
@[simp]
theorem groupInverse_apply_apply (x : M) :
    f.groupInverse h (f x) = x - (ker f).projection (range f) h.symm x := by
  refine (groupInverse_eq_iff h).2 ⟨Submodule.sub_projection_mem h.symm x, ?_⟩
  rw [map_sub, mem_ker.1 (Submodule.projection_apply_mem h.symm x),
    Submodule.projection_apply_of_mem_right h.symm (mem_range_self f x)]

/-- The group inverse commutes with {lean}`f`. -/
theorem commute_groupInverse : Commute f (f.groupInverse h) :=
  LinearMap.ext fun x ↦ (apply_groupInverse_apply h x).trans (groupInverse_apply_apply h x).symm

/-- The group inverse vanishes exactly on the kernel of {lean}`f`. -/
@[simp]
theorem groupInverse_apply_eq_zero_iff {x : M} : f.groupInverse h x = 0 ↔ x ∈ ker f := by
  rw [groupInverse_eq_iff, map_zero, eq_comm (a := (0 : M)), sub_eq_zero, eq_comm,
    Submodule.projection_eq_self_iff]
  exact and_iff_right (zero_mem _)

/-- The group inverse vanishes on the kernel of {lean}`f`. -/
@[simp]
theorem groupInverse_apply_of_mem_ker {x : M} (hx : x ∈ ker f) : f.groupInverse h x = 0 :=
  (groupInverse_apply_eq_zero_iff h).2 hx

/-- The kernel of the group inverse is the kernel of {lean}`f`. -/
@[simp]
theorem ker_groupInverse : ker (f.groupInverse h) = ker f :=
  Submodule.ext fun _ ↦ mem_ker.trans (groupInverse_apply_eq_zero_iff h)

/-- The range of the group inverse is the range of {lean}`f`. -/
@[simp]
theorem range_groupInverse : range (f.groupInverse h) = range f := by
  refine le_antisymm (range_le_iff_comap.2 (eq_top_iff.2 fun x _ ↦
    groupInverse_apply_mem_range h x)) fun y hy ↦ ⟨f y, ?_⟩
  rw [groupInverse_apply_apply, Submodule.projection_apply_of_mem_right h.symm hy, sub_zero]

/-- The group inverse is zero exactly when {lean}`f` is zero, that is when the kernel of {lean}`f`,
on which the group inverse vanishes, is everything. -/
theorem groupInverse_eq_zero_iff : f.groupInverse h = 0 ↔ f = 0 := by
  rw [← ker_eq_top, ker_groupInverse, ker_eq_top]

/-- *$`f^\# + \Pi` is a left inverse of $`f + \Pi`.* Adding the projection $`\Pi` onto {lean}`ker f`
along {lean}`range f` to {lean}`f` gives an invertible map, whose inverse is $`f^\# + \Pi`: indeed
$`(f^\# + \Pi)(f + \Pi) = (1 - \Pi) + 0 + 0 + \Pi = 1`, as $`f^\#` kills {lean}`ker f` and $`\Pi`
kills {lean}`range f`. For the Laplacian of an elliptic complex, $`\Pi` is the projection onto the
harmonic sections, and this inverts the Laplacian modulo an operator of finite rank. -/
theorem groupInverse_add_projection_comp_add_projection :
    (f.groupInverse h + (ker f).projection (range f) h.symm) ∘ₗ
        (f + (ker f).projection (range f) h.symm) = id := by
  ext x
  have hp := Submodule.projection_apply_mem h.symm x
  -- `f^# (f x) = x - Π x`, `f^# (Π x) = 0`, `Π (f x) = 0` and `Π (Π x) = Π x`.
  simp [groupInverse_apply_apply, groupInverse_apply_of_mem_ker h hp,
    Submodule.projection_apply_of_mem_right h.symm (mem_range_self f x),
    Submodule.projection_apply_of_mem_left h.symm hp]

/-- *$`f^\# + \Pi` is a right inverse of $`f + \Pi`.* The counterpart of
{name}`LinearMap.groupInverse_add_projection_comp_add_projection`: $`(f + \Pi)(f^\# + \Pi) = 1`. -/
theorem add_projection_comp_groupInverse_add_projection :
    (f + (ker f).projection (range f) h.symm) ∘ₗ
        (f.groupInverse h + (ker f).projection (range f) h.symm) = id := by
  ext x
  have hp := Submodule.projection_apply_mem h.symm x
  -- `f (f^# x) = x - Π x`, `f (Π x) = 0`, `Π (f^# x) = 0` and `Π (Π x) = Π x`.
  simp [apply_groupInverse_apply, projection_groupInverse, mem_ker.1 hp,
    Submodule.projection_apply_of_mem_left h.symm hp]

/-- *Intertwining the kernel projections.* If $`T : M \to N` intertwines {lean}`f` and {lean}`f'`,
both with complementary range and kernel, then {lean}`T` intertwines the projections onto their
kernels along their ranges. -/
theorem projection_comp_of_comp_eq {f' : N →ₗ[R] N} (h' : IsCompl (range f') (ker f'))
    {T : M →ₗ[R] N} (hT : f' ∘ₗ T = T ∘ₗ f) :
    (ker f').projection (range f') h'.symm ∘ₗ T = T ∘ₗ (ker f).projection (range f) h.symm := by
  ext x
  -- `T x` splits into `T (Π x)`, killed by `f'`, and `T (x - Π x) = T (f (f^# x))`, in the range.
  have hker : T ((ker f).projection (range f) h.symm x) ∈ ker f' := by
    rw [mem_ker, ← comp_apply, hT, comp_apply, mem_ker.1 (Submodule.projection_apply_mem _ x),
      map_zero]
  have hrange : T (x - (ker f).projection (range f) h.symm x) ∈ range f' := by
    rw [← apply_groupInverse_apply h, ← comp_apply T, ← hT, comp_apply]
    exact mem_range_self f' _
  rw [comp_apply, comp_apply, ← sub_add_cancel (T x) (T _), ← map_sub, map_add,
    Submodule.projection_apply_of_mem_right h'.symm hrange,
    Submodule.projection_apply_of_mem_left h'.symm hker, zero_add]

/-- *Intertwining the group inverses.* If $`T : M \to N` intertwines {lean}`f` and {lean}`f'`, both
with complementary range and kernel, then {lean}`T` intertwines their group inverses. -/
theorem groupInverse_comp_of_comp_eq {f' : N →ₗ[R] N} (h' : IsCompl (range f') (ker f'))
    {T : M →ₗ[R] N} (hT : f' ∘ₗ T = T ∘ₗ f) :
    f'.groupInverse h' ∘ₗ T = T ∘ₗ f.groupInverse h := by
  ext x
  rw [comp_apply, comp_apply, groupInverse_eq_iff]
  refine ⟨?_, ?_⟩
  · -- `f^# x = f (f^# (f^# x))` lies in the range of `f`, so `T (f^# x)` lies in that of `f'`.
    obtain ⟨y, hy⟩ := groupInverse_apply_mem_range h x
    rw [← hy, ← comp_apply T, ← hT, comp_apply]
    exact mem_range_self f' _
  · rw [← comp_apply f', hT, comp_apply, apply_groupInverse_apply, map_sub, ← comp_apply T,
      ← projection_comp_of_comp_eq h h' hT, comp_apply]

/-! ### Recognizing the group inverse -/

section Recognition

variable {g : M →ₗ[R] M}

/-- *Range and kernel are complementary* as soon as some {lean}`g` commuting with {lean}`f`
satisfies $`f g f = f`. -/
theorem isCompl_range_ker_of_commute (hfg : Commute f g) (hfgf : f ∘ₗ g ∘ₗ f = f) :
    IsCompl (range f) (ker f) := by
  have hfgf' (x : M) : f (g (f x)) = f x := LinearMap.congr_fun hfgf x
  have hgf (x : M) : f (g x) = g (f x) := LinearMap.congr_fun hfg.eq x
  refine ⟨Submodule.disjoint_def.2 fun y ⟨x, hx⟩ hy ↦ ?_, Submodule.codisjoint_iff_exists_add_eq.2
    fun z ↦ ⟨f (g z), z - f (g z), mem_range_self f _, ?_, add_sub_cancel _ _⟩⟩
  · rw [← hx, ← hfgf' x, hgf, hx, mem_ker.1 hy, map_zero]
  · rw [mem_ker, map_sub, hgf, hfgf', sub_self]

/-- *Uniqueness of the group inverse.* A map {lean}`g` commuting with {lean}`f` with $`f g f = f`
and $`g f g = g` is the group inverse of {lean}`f`. -/
theorem groupInverse_eq_of_commute (hfg : Commute f g) (hfgf : f ∘ₗ g ∘ₗ f = f)
    (hgfg : g ∘ₗ f ∘ₗ g = g) : f.groupInverse h = g := by
  have hgf (x : M) : f (g x) = g (f x) := LinearMap.congr_fun hfg.eq x
  ext x
  rw [groupInverse_eq_iff]
  refine ⟨⟨g (g x), ?_⟩, ?_⟩
  · -- `f (g (g x)) = g (f (g x)) = g x`.
    exact (hgf _).trans (LinearMap.congr_fun hgfg x)
  · -- `x - Π x = f y` lies in the range, where `f g` is the identity, and `Π x` in the kernel.
    obtain ⟨y, hy⟩ := Submodule.sub_projection_mem h.symm x
    have hp := mem_ker.1 (Submodule.projection_apply_mem h.symm x)
    conv_lhs => rw [← sub_add_cancel x ((ker f).projection (range f) h.symm x), ← hy]
    rw [map_add, map_add, hgf ((ker f).projection (range f) h.symm x), hp, map_zero, add_zero]
    exact (LinearMap.congr_fun hfgf y).trans hy

end Recognition

end LinearMap
