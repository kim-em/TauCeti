/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import TauCeti.LinearAlgebra.Determinant.Augmentation
public import TauCeti.LinearAlgebra.Determinant.Complex.Orientation
public import TauCeti.LinearAlgebra.Determinant.DirectSum.Augmentation
public import TauCeti.LinearAlgebra.Determinant.Pi.Augmentation
import TauCeti.LinearAlgebra.Determinant.Complex.Pi
import TauCeti.LinearAlgebra.Determinant.Complex.Prod
import TauCeti.LinearAlgebra.Ray
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex sign of an orientation of an augmented map

Let $`f : M \to N` be a real-linear map and $`g : M \to V` finitely many linear conditions with
values in a finite-dimensional complex vector space $`V`. When the augmented map
$`\operatorname{prod}(f, g) : M \to N \times V` is bijective, the determinant line of $`f` is
identified with the real determinant line of $`V` ({name}`LinearMap.detLineEquivOfBijectiveProd`),
which carries the complex orientation ({name}`TauCeti.IsComplexPositive`). An orientation $`o` of
the determinant line of $`f` then has a sign relative to the conditions
({forward}`Module.Ray.complexAugmentationSign`): $`1` if $`o` is carried to the complex orientation
of $`V`, $`-1` if it is carried to the opposite one. When {name}`LinearMap.prod` of $`f` and $`g` is
not bijective the sign is set to $`0`.

For a Cauchy–Riemann operator $`f` augmented by the evaluation $`g` of its sections at finitely many
points, this is the sign with which a curve through the points is counted.

The sign does not depend on how the conditions are presented: following $`g` by a complex-linear
isomorphism of $`V` does not change it
({forward}`Module.Ray.complexAugmentationSign_restrictScalars_comp`). It is multiplicative over
finite families: for maps $`f(i)` augmented by conditions $`g(i)`, the sign of the orientation of
$`\det(\operatorname{piMap}(f))` given by orientations of the $`\det(f(i))` through the splitting
$`\det(\operatorname{piMap}(f)) \simeq \bigotimes_i \det(f(i))`, relative to the conditions
$`\operatorname{piMap}(g)`, is the product of their signs
({forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_detLinePiMapOrderedEquiv_symm_tprod`). For
maps of even index the splitting needs no order of the family
({forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_detLinePiMapEquiv_symm_tprod`). The same
holds for the direct sum of two augmented maps, read through the direct sum isomorphism
$`\det(\operatorname{prodMap}(f, f')) \simeq \det f \otimes \det f'`
({forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_detLineProdMapEquiv_symm_tmul`), the form
in which canonical orientations of direct sums of Fredholm operators are compared.

These results are motivated by Taubes's count of curves through finitely many points, where the
sign of a configuration of disjoint curves should be the product of the signs of its components,
whatever order of the components or of the points is used. Applying them for that purpose still
requires identifying the incidence operator of a configuration, with its orientation, with the
coordinatewise map of the components' augmented normal operators and the product of their
orientations; this file proves only the linear algebra.

## Main definitions

* {forward}`Module.Ray.complexAugmentationSign`: the sign of an orientation of the determinant line
  of $`f` against the complex orientation of $`V`, through the conditions $`g`.

## Main results

* {forward}`Module.Ray.complexAugmentationSign_eq_zero_iff`: the sign vanishes exactly when
  {name}`LinearMap.prod` of $`f` and $`g` is not bijective.
* {forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_eq_one_iff`,
  {forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_eq_neg_one_iff`,
  {forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_eq_iff`: the sign is read off any vector
  of the orientation.
* {forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_detLineEquivOfBijectiveProd_symm`: the
  orientations corresponding to the same vector of $`\det V` for two bijective augmented maps have
  the same sign.
* {forward}`Module.Ray.complexAugmentationSign_neg`: the opposite orientation has the opposite sign.
* {forward}`Module.Ray.complexAugmentationSign_eq_of_eq_one_iff`: at bijective augmented maps, two
  orientations whose signs are $`1` together have the same sign.
* {forward}`Module.Ray.complexAugmentationSign_map_detLineCongrKerCoker`,
  {forward}`Module.Ray.complexAugmentationSign_map_detLineCongr`: the sign does not change when the
  orientation is carried along isomorphisms of kernels and cokernels, or along a commuting square
  of isomorphisms, compatible with the conditions.
* {forward}`Module.Ray.complexAugmentationSign_restrictScalars_comp`: the sign does not change when
  the conditions are followed by a complex-linear isomorphism.
* {forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_detLinePiMapOrderedEquiv_symm_tprod`,
  {forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_detLinePiMapEquiv_symm_tprod`: the signs
  multiply over coordinatewise augmented maps.
* {forward}`Module.Ray.complexAugmentationSign_rayOfNeZero_detLineProdMapEquiv_symm_tmul`: the signs
  multiply over direct sums of two augmented maps.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, AMS
  Colloquium Publications 52 (2012), Appendix A.2 (determinant lines).
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893 (curves through fixed points and their signs).
-/

public section

noncomputable section

open TauCeti

namespace Module.Ray

variable {M N V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup V] [Module ℝ V] [Module ℂ V] [FiniteDimensional ℝ V]
  {f : M →ₗ[ℝ] N}

/-- The *complex sign of an orientation* {lean}`o` of the determinant line of {lean}`f` relative to
conditions $`g : M \to V` with values in a finite-dimensional complex vector space. If the augmented
map {lean}`f.prod g` is bijective, it is $`1` when the identification $`\det f \simeq \det V`
({name}`LinearMap.detLineEquivOfBijectiveProd`) sends a vector of {lean}`o` to a complex positive
element of $`\det V` ({name}`TauCeti.IsComplexPositive`) and $`-1` otherwise; if {lean}`f.prod g` is
not bijective, it is $`0`. -/
def complexAugmentationSign (o : Module.Ray ℝ f.detLine) (g : M →ₗ[ℝ] V) : SignType :=
  open Classical in
  if h : Function.Bijective (f.prod g) then
    if IsComplexPositive (f.detLineEquivOfBijectiveProd g h o.someVector) then 1 else -1
  else 0

/-- The complex sign of an orientation is $`0` when the augmented map is not bijective. -/
theorem complexAugmentationSign_of_not_bijective {g : M →ₗ[ℝ] V}
    (h : ¬ Function.Bijective (f.prod g)) (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign g = 0 := by
  rw [complexAugmentationSign, dite_eq_right h]

/-- When the augmented map is bijective, the complex sign of an orientation is $`1` or $`-1`
according to whether the chosen vector of the orientation is sent to a complex positive
element. -/
theorem complexAugmentationSign_of_bijective {g : M →ₗ[ℝ] V} (h : Function.Bijective (f.prod g))
    (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign g =
      open Classical in
      if IsComplexPositive (f.detLineEquivOfBijectiveProd g h o.someVector) then 1 else -1 := by
  rw [complexAugmentationSign, dite_eq_left h]

/-- When the augmented map is bijective, the complex sign of an orientation is $`1` or $`-1`. -/
theorem complexAugmentationSign_eq_one_or_eq_neg_one {g : M →ₗ[ℝ] V}
    (h : Function.Bijective (f.prod g)) (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign g = 1 ∨ o.complexAugmentationSign g = -1 := by
  rw [complexAugmentationSign_of_bijective h]
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- *The complex sign vanishes exactly at degenerate augmented maps*: it is $`0` if and only if
{lean}`f.prod g` is not bijective. -/
theorem complexAugmentationSign_eq_zero_iff {g : M →ₗ[ℝ] V} (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign g = 0 ↔ ¬ Function.Bijective (f.prod g) := by
  refine ⟨fun hs h ↦ ?_, fun h ↦ complexAugmentationSign_of_not_bijective h o⟩
  rcases complexAugmentationSign_eq_one_or_eq_neg_one h o with h' | h' <;>
    exact absurd (h'.symm.trans hs) (by decide)

/-- *The complex sign is read off any vector of the orientation.* If {lean}`f.prod g` is bijective,
the complex sign of the orientation of a nonzero {lean}`z` is $`1` exactly when the identification
$`\det f \simeq \det V` sends {lean}`z` to a complex positive element. -/
theorem complexAugmentationSign_rayOfNeZero_eq_one_iff {g : M →ₗ[ℝ] V}
    (h : Function.Bijective (f.prod g)) {z : f.detLine} (hz : z ≠ 0) :
    (rayOfNeZero ℝ z hz).complexAugmentationSign g = 1 ↔
      IsComplexPositive (f.detLineEquivOfBijectiveProd g h z) := by
  -- The chosen vector of the ray of `z` is a positive multiple of `z`. The ray is taken for the
  -- additive group structure of the tensor product, which instance search reaches only through
  -- nested unification (as for `LinearMap.instNegRayDetLine`), so it is named here.
  let : AddCommGroup f.detLine := TensorProduct.addCommGroup
  obtain ⟨r, hr, hrz⟩ := exists_pos_someVector_eq_smul (R := ℝ) hz rfl
  rw [complexAugmentationSign_of_bijective h, hrz, LinearEquiv.map_smul]
  generalize f.detLineEquivOfBijectiveProd g h z = y
  by_cases hpos : IsComplexPositive y
  · rw [ite_eq_left (hpos.smul hr)]
    exact iff_of_true rfl hpos
  · refine iff_of_false ?_ hpos
    rw [ite_eq_right fun h' ↦ hpos (by
      simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using h'.smul (inv_pos.2 hr))]
    decide

/-- If {lean}`f.prod g` is bijective, the complex sign of the orientation of a nonzero {lean}`z` is
$`-1` exactly when the identification $`\det f \simeq \det V` sends {lean}`z` to the negative of a
complex positive element. -/
theorem complexAugmentationSign_rayOfNeZero_eq_neg_one_iff [IsScalarTower ℝ ℂ V] {g : M →ₗ[ℝ] V}
    (h : Function.Bijective (f.prod g)) {z : f.detLine} (hz : z ≠ 0) :
    (rayOfNeZero ℝ z hz).complexAugmentationSign g = -1 ↔
      IsComplexPositive (-f.detLineEquivOfBijectiveProd g h z) := by
  have := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hone := complexAugmentationSign_rayOfNeZero_eq_one_iff h hz
  have hne : f.detLineEquivOfBijectiveProd g h z ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hz
  generalize f.detLineEquivOfBijectiveProd g h z = y at hone hne
  rcases complexAugmentationSign_eq_one_or_eq_neg_one h (rayOfNeZero ℝ z hz) with hs | hs <;>
    rw [hs] at hone ⊢
  · exact iff_of_false (by decide) (hone.1 rfl).not_neg
  · refine iff_of_true rfl ((isComplexPositive_or_isComplexPositive_neg hne).resolve_left ?_)
    exact fun hpos ↦ absurd (hone.2 hpos) (by decide)

/-- *The opposite orientation has the opposite complex sign.* -/
@[simp]
theorem complexAugmentationSign_neg [IsScalarTower ℝ ℂ V] {g : M →ₗ[ℝ] V}
    (o : Module.Ray ℝ f.detLine) :
    (-o).complexAugmentationSign g = -o.complexAugmentationSign g := by
  by_cases h : Function.Bijective (f.prod g)
  · induction o using Module.Ray.ind with | h x hx => ?_
    -- Negation of orientations of determinant lines is negation of representatives
    -- (`LinearMap.instNegRayDetLine`).
    let : AddCommGroup f.detLine := TensorProduct.addCommGroup
    have key : (rayOfNeZero ℝ (-x) (neg_ne_zero.2 hx)).complexAugmentationSign g = 1 ↔
        (rayOfNeZero ℝ x hx).complexAugmentationSign g = -1 := by
      rw [complexAugmentationSign_rayOfNeZero_eq_one_iff h,
        complexAugmentationSign_rayOfNeZero_eq_neg_one_iff h, map_neg]
    rw [neg_rayOfNeZero]
    rcases complexAugmentationSign_eq_one_or_eq_neg_one h (rayOfNeZero ℝ x hx) with hs | hs
    · rw [hs]
      refine (complexAugmentationSign_eq_one_or_eq_neg_one h _).resolve_left fun ht ↦ ?_
      exact absurd (hs.symm.trans (key.1 ht)) (by decide)
    · rw [hs, key.2 hs]
      rfl
  · rw [complexAugmentationSign_of_not_bijective h, complexAugmentationSign_of_not_bijective h,
      neg_zero]

section KerCoker

variable {M' N' : Type*} [AddCommGroup M'] [Module ℝ M'] [AddCommGroup N'] [Module ℝ N']
  {f' : M' →ₗ[ℝ] N'} {g : M →ₗ[ℝ] V} {g' : M' →ₗ[ℝ] V}

/-- *Complex signs agreeing on $`1` are equal.* If {lean}`f.prod g` and {lean}`f'.prod g'` are
bijective, two orientations whose complex signs are $`1` together have the same complex sign, since
both signs are $`1` or $`-1`. -/
theorem complexAugmentationSign_eq_of_eq_one_iff (h : Function.Bijective (f.prod g))
    (h' : Function.Bijective (f'.prod g')) {o : Module.Ray ℝ f.detLine}
    {o' : Module.Ray ℝ f'.detLine}
    (key : o'.complexAugmentationSign g' = 1 ↔ o.complexAugmentationSign g = 1) :
    o'.complexAugmentationSign g' = o.complexAugmentationSign g := by
  rcases complexAugmentationSign_eq_one_or_eq_neg_one h o with hs | hs <;>
    rcases complexAugmentationSign_eq_one_or_eq_neg_one h' o' with ht | ht
  · rw [hs, ht]
  · exact absurd (key.2 hs) (by rw [ht]; decide)
  · exact absurd (key.1 ht) (by rw [hs]; decide)
  · rw [hs, ht]

/-- *The complex sign of the orientation corresponding to a vector of $`\det V`.* If
{lean}`f.prod g` and {lean}`f'.prod g'` are bijective, with conditions in the same space {lean}`V`,
the orientations of the elements of $`\det f` and $`\det f'` corresponding to a nonzero
$`c \in \det V` under {name}`LinearMap.detLineEquivOfBijectiveProd` have the same complex sign: both
are $`1` exactly when {lean}`c` is complex positive. -/
theorem complexAugmentationSign_rayOfNeZero_detLineEquivOfBijectiveProd_symm
    (h : Function.Bijective (f.prod g)) (h' : Function.Bijective (f'.prod g'))
    {c : detLine ℝ V} (hc : c ≠ 0) :
    (rayOfNeZero ℝ ((f'.detLineEquivOfBijectiveProd g' h').symm c)
        ((LinearEquiv.map_ne_zero_iff _).2 hc)).complexAugmentationSign g' =
      (rayOfNeZero ℝ ((f.detLineEquivOfBijectiveProd g h).symm c)
        ((LinearEquiv.map_ne_zero_iff _).2 hc)).complexAugmentationSign g := by
  refine complexAugmentationSign_eq_of_eq_one_iff h h' ?_
  rw [complexAugmentationSign_rayOfNeZero_eq_one_iff h',
    complexAugmentationSign_rayOfNeZero_eq_one_iff h, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- *The complex sign is invariant under isomorphisms of kernels and cokernels.* Let {lean}`e₁` and
{lean}`e₂` be isomorphisms of the kernels and of the cokernels of {lean}`f` and {lean}`f'`, with
{lean}`e₁` compatible with the conditions: {lean}`∀ k, g' (e₁ k) = g k` on the kernel of {lean}`f`.
Carrying an orientation of the determinant line of {lean}`f` to that of {lean}`f'` along them
({name}`LinearMap.detLineCongrKerCoker`) does not change its complex sign. For instance, the complex
sign of an orientation of the determinant line of an elliptic operator does not depend on the
Sobolev scale on which the operator is realized. -/
theorem complexAugmentationSign_map_detLineCongrKerCoker
    (e₁ : LinearMap.ker f ≃ₗ[ℝ] LinearMap.ker f')
    (e₂ : (N ⧸ LinearMap.range f) ≃ₗ[ℝ] N' ⧸ LinearMap.range f') (hg : ∀ k, g' (e₁ k) = g k)
    (o : Module.Ray ℝ f.detLine) :
    (Module.Ray.map (LinearMap.detLineCongrKerCoker e₁ e₂) o).complexAugmentationSign g' =
      o.complexAugmentationSign g := by
  have hfg := LinearMap.bijective_prod_iff_of_kerCokerEquiv e₁ e₂ hg
  by_cases h : Function.Bijective (f.prod g)
  · have h' := hfg.1 h
    induction o using Module.Ray.ind with | h x hx => ?_
    rw [Module.Ray.map_apply]
    have hx' : LinearMap.detLineCongrKerCoker e₁ e₂ x ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hx
    -- Both signs are `±1`, and they are `1` together.
    have key : (rayOfNeZero ℝ _ hx').complexAugmentationSign g' = 1 ↔
        (rayOfNeZero ℝ x hx).complexAugmentationSign g = 1 := by
      rw [complexAugmentationSign_rayOfNeZero_eq_one_iff h',
        complexAugmentationSign_rayOfNeZero_eq_one_iff h,
        LinearMap.detLineEquivOfBijectiveProd_detLineCongrKerCoker e₁ e₂ hg h h']
    exact complexAugmentationSign_eq_of_eq_one_iff h h' key
  · rw [complexAugmentationSign_of_not_bijective h,
      complexAugmentationSign_of_not_bijective (mt hfg.2 h)]

/-- *The complex sign is invariant under conjugation.* Transporting an orientation of the
determinant line of {lean}`f` along a commuting square $`f' \circ e_1 = e_2 \circ f` of isomorphisms
({name}`LinearMap.detLineCongr`) does not change its complex sign, when the conditions correspond:
{lean}`∀ m, g' (e₁ m) = g m`. -/
theorem complexAugmentationSign_map_detLineCongr (e₁ : M ≃ₗ[ℝ] M') (e₂ : N ≃ₗ[ℝ] N')
    (h : f' ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (hg : ∀ m, g' (e₁ m) = g m)
    (o : Module.Ray ℝ f.detLine) :
    (Module.Ray.map (f.detLineCongr e₁ e₂ h) o).complexAugmentationSign g' =
      o.complexAugmentationSign g := by
  rw [LinearMap.detLineCongr_eq_detLineCongrKerCoker]
  exact complexAugmentationSign_map_detLineCongrKerCoker _ _ (fun k ↦ hg k) o

end KerCoker

/-- For bijective {lean}`f.prod g` and a nonzero sign {lean}`s`, the complex sign of the orientation
of a nonzero {lean}`z` is {lean}`s` exactly when {lean}`s` times the image of {lean}`z` in $`\det V`
is complex positive. -/
theorem complexAugmentationSign_rayOfNeZero_eq_iff [IsScalarTower ℝ ℂ V]
    {g : M →ₗ[ℝ] V} (h : Function.Bijective (f.prod g)) {z : f.detLine} (hz : z ≠ 0)
    {s : SignType} (hs : s ≠ 0) :
    (rayOfNeZero ℝ z hz).complexAugmentationSign g = s ↔
      IsComplexPositive ((s : ℝ) • f.detLineEquivOfBijectiveProd g h z) := by
  rcases s with _ | _ | _
  · exact absurd rfl hs
  · rw [SignType.neg_eq_neg_one, SignType.coe_neg_one,
      complexAugmentationSign_rayOfNeZero_eq_neg_one_iff h hz]
    exact iff_of_eq (congrArg IsComplexPositive (neg_one_smul ℝ _).symm)
  · rw [SignType.pos_eq_one, SignType.coe_one, one_smul,
      complexAugmentationSign_rayOfNeZero_eq_one_iff h hz]

/-! ### Changing the conditions by a complex isomorphism -/

section Relabel

variable [IsScalarTower ℝ ℂ V] {V' : Type*} [AddCommGroup V'] [Module ℝ V'] [Module ℂ V']
  [IsScalarTower ℝ ℂ V'] [FiniteDimensional ℝ V'] {g : M →ₗ[ℝ] V}

/-- *The complex sign does not depend on how the conditions are presented*: following the conditions
{lean}`g` by a complex-linear isomorphism $`\psi : V \simeq V'` does not change the complex sign of
an orientation. For instance, listing finitely many point conditions in another order, or grouping
them by the components of a configuration of curves, permutes the factors of {lean}`V` complex
linearly. -/
@[simp]
theorem complexAugmentationSign_restrictScalars_comp (ψ : V ≃ₗ[ℂ] V')
    (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign ((ψ.toLinearMap.restrictScalars ℝ) ∘ₗ g) =
      o.complexAugmentationSign g := by
  -- The two augmented maps differ by the isomorphism `1 × ψ` of their targets.
  have hb : Function.Bijective (f.prod ((ψ.toLinearMap.restrictScalars ℝ) ∘ₗ g)) ↔
      Function.Bijective (f.prod g) :=
    LinearMap.bijective_prod_comp_iff f g (ψ.restrictScalars ℝ)
  by_cases h : Function.Bijective (f.prod g)
  · induction o using Module.Ray.ind with | h x hx => ?_
    -- The image of `x` for the conditions `ψ ∘ g` is the image of the one for `g` under `ψ`,
    -- which is complex linear.
    have hs := (complexAugmentationSign_eq_zero_iff (rayOfNeZero ℝ x hx) (g := g)).not.2
      (not_not.2 h)
    refine (complexAugmentationSign_rayOfNeZero_eq_iff (hb.2 h) hx hs).2 ?_
    rw [LinearMap.detLineEquivOfBijectiveProd_eq_trans_detLineCongr f g (ψ.restrictScalars ℝ)
      (fun _ ↦ rfl) h (hb.2 h), LinearEquiv.trans_apply, ← map_smul,
      isComplexPositive_detLineCongr_iff]
    exact (complexAugmentationSign_rayOfNeZero_eq_iff h hx hs).1 rfl
  · rw [complexAugmentationSign_of_not_bijective h,
      complexAugmentationSign_of_not_bijective (mt hb.1 h)]

end Relabel

/-! ### Coordinatewise augmented maps -/

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M N V : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module ℝ (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module ℝ (N i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℝ (V i)] [∀ i, Module ℂ (V i)] [∀ i, IsScalarTower ℝ ℂ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)] (f : ∀ i, M i →ₗ[ℝ] N i) (g : ∀ i, M i →ₗ[ℝ] V i)
  [∀ i, FiniteDimensional ℝ (LinearMap.ker (f i))]
  [∀ i, FiniteDimensional ℝ (N i ⧸ LinearMap.range (f i))] {n : ℕ}

/-- *Complex signs multiply over coordinatewise augmented maps.* Let $`f(i)` be a finite family of
maps augmented by conditions $`g(i)` with values in complex spaces $`V(i)`, and {lean}`e` an
enumeration of the index set. For nonzero $`x_i \in \det(f(i))`, the complex sign of the orientation
of the element of $`\det(\operatorname{piMap}(f))` that the ordered splitting
{name}`LinearMap.detLinePiMapOrderedEquiv` gives to $`\bigotimes_i x_i`, relative to the conditions
$`\operatorname{piMap}(g)`, is the product of the complex signs of the orientations of the $`x_i`
relative to the $`g(i)`. In particular it does not depend on {lean}`e`. -/
theorem complexAugmentationSign_rayOfNeZero_detLinePiMapOrderedEquiv_symm_tprod (e : Fin n ≃ ι)
    {x : (i : ι) → (f i).detLine} (hx : ∀ i, x i ≠ 0) :
    complexAugmentationSign
        (rayOfNeZero ℝ _ (LinearMap.detLinePiMapOrderedEquiv_symm_tprod_ne_zero f e hx))
        (LinearMap.piMap g) =
      ∏ i, (rayOfNeZero ℝ (x i) (hx i)).complexAugmentationSign (g i) := by
  by_cases hb : ∀ i, Function.Bijective ((f i).prod (g i))
  · -- Each `x i` maps to its sign times a complex positive element of `det (V i)`, and the ordered
    -- splitting of `det (Πᵢ V i)` respects complex orientations.
    set s := fun i ↦ (rayOfNeZero ℝ (x i) (hx i)).complexAugmentationSign (g i)
    have hs (i : ι) : s i ≠ 0 :=
      (complexAugmentationSign_eq_zero_iff (rayOfNeZero ℝ (x i) (hx i))).not.2 (not_not.2 (hb i))
    have hpos (i : ι) := (complexAugmentationSign_rayOfNeZero_eq_iff (hb i) (hx i) (hs i)).1 rfl
    have hprod := isComplexPositive_detLinePiOrderedEquiv_tprod e hpos
    have hcast : ((∏ i, s i : SignType) : ℝ) = ∏ i, (s i : ℝ) :=
      map_prod (SignType.castHom (α := ℝ)) s Finset.univ
    rw [(PiTensorProduct.tprod ℝ).map_smul_univ, map_smul,
      ← LinearMap.detLineEquivOfBijectiveProd_detLinePiMapOrderedEquiv_symm_tprod f g hb e x]
      at hprod
    simp only [RingHom.id_apply, ← hcast] at hprod
    exact (complexAugmentationSign_rayOfNeZero_eq_iff _ _
      (Finset.prod_ne_zero_iff.2 fun i _ ↦ hs i)).2 hprod
  · -- Some augmented map is not bijective, so neither is the coordinatewise one, and both sides
    -- vanish.
    obtain ⟨i, hi⟩ := not_forall.1 hb
    rw [complexAugmentationSign_of_not_bijective (mt (LinearMap.bijective_prod_piMap_iff f g).1 hb),
      Finset.prod_eq_zero (Finset.mem_univ i) (complexAugmentationSign_of_not_bijective hi _)]

/-- *Complex signs multiply over coordinatewise augmented maps of even index.* For maps $`f(i)` of
even index, augmented by conditions $`g(i)` with values in complex spaces $`V(i)`, and nonzero
$`x_i \in \det(f(i))`, the complex sign of the orientation of the element of
$`\det(\operatorname{piMap}(f))` that the order-free splitting {name}`LinearMap.detLinePiMapEquiv`
gives to $`\bigotimes_i x_i`, relative to the conditions $`\operatorname{piMap}(g)`, is the product
of the complex signs of the orientations of the $`x_i` relative to the $`g(i)`. This is the form
needed for the unordered components of a configuration of curves through points, when their normal
operators $`f(i)` have even index. -/
theorem complexAugmentationSign_rayOfNeZero_detLinePiMapEquiv_symm_tprod
    (h : ∀ i, Even (finrank ℝ (LinearMap.ker (f i)) + finrank ℝ (N i ⧸ LinearMap.range (f i))))
    {x : (i : ι) → (f i).detLine} (hx : ∀ i, x i ≠ 0) :
    complexAugmentationSign
        (rayOfNeZero ℝ _ (LinearMap.detLinePiMapEquiv_symm_tprod_ne_zero f h hx))
        (LinearMap.piMap g) =
      ∏ i, (rayOfNeZero ℝ (x i) (hx i)).complexAugmentationSign (g i) := by
  simp only [LinearMap.detLinePiMapEquiv_eq_detLinePiMapOrderedEquiv f h (Fintype.equivFin ι).symm]
  exact complexAugmentationSign_rayOfNeZero_detLinePiMapOrderedEquiv_symm_tprod f g _ hx

end Pi

/-! ### Direct sums of two augmented maps -/

section DirectSum

variable [IsScalarTower ℝ ℂ V] {M' N' V' : Type*} [AddCommGroup M'] [Module ℝ M'] [AddCommGroup N']
  [Module ℝ N'] [AddCommGroup V'] [Module ℝ V'] [Module ℂ V'] [IsScalarTower ℝ ℂ V']
  [FiniteDimensional ℝ V'] {f' : M' →ₗ[ℝ] N'} {g : M →ₗ[ℝ] V} {g' : M' →ₗ[ℝ] V'}
  [FiniteDimensional ℝ (LinearMap.ker f)] [FiniteDimensional ℝ (N ⧸ LinearMap.range f)]
  [FiniteDimensional ℝ (LinearMap.ker f')] [FiniteDimensional ℝ (N' ⧸ LinearMap.range f')]

/-- *Complex signs multiply over direct sums.* Let {lean}`f` and {lean}`f'` be maps augmented by
conditions {lean}`g` and {lean}`g'` with values in complex spaces {lean}`V` and {lean}`V'`. For
nonzero $`x \in \det f` and $`x' \in \det f'`, the complex sign of the orientation of their direct
sum in $`\det(\operatorname{prodMap}(f, f'))` ({name}`LinearMap.detLineProdMapEquiv`), relative to
the conditions {lean}`g.prodMap g'` with values in $`V \times V'`, is the product of the complex
signs of the orientations of {lean}`x` and {lean}`x'` relative to {lean}`g` and {lean}`g'`. -/
theorem complexAugmentationSign_rayOfNeZero_detLineProdMapEquiv_symm_tmul {x : f.detLine}
    {x' : f'.detLine} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    complexAugmentationSign
        (rayOfNeZero ℝ _ (LinearMap.detLineProdMapEquiv_symm_tmul_ne_zero f f' hx hx'))
        (g.prodMap g') =
      (rayOfNeZero ℝ x hx).complexAugmentationSign g *
        (rayOfNeZero ℝ x' hx').complexAugmentationSign g' := by
  by_cases hb : Function.Bijective (f.prod g) ∧ Function.Bijective (f'.prod g')
  · -- `x` and `x'` map to their signs times complex positive elements of `det V` and `det V'`, and
    -- the identification of the direct sum is the product of the two identifications.
    obtain ⟨h, h'⟩ := hb
    set s := (rayOfNeZero ℝ x hx).complexAugmentationSign g
    set s' := (rayOfNeZero ℝ x' hx').complexAugmentationSign g'
    have hs : s ≠ 0 := (complexAugmentationSign_eq_zero_iff _).not.2 (not_not.2 h)
    have hs' : s' ≠ 0 := (complexAugmentationSign_eq_zero_iff _).not.2 (not_not.2 h')
    have hprod := isComplexPositive_detLineProdEquiv_tmul
      ((complexAugmentationSign_rayOfNeZero_eq_iff h hx hs).1 rfl)
      ((complexAugmentationSign_rayOfNeZero_eq_iff h' hx' hs').1 rfl)
    rw [TensorProduct.smul_tmul_smul, map_smul,
      ← LinearMap.detLineEquivOfBijectiveProd_prodMap_detLineProdMapEquiv_symm_tmul h h' x x']
      at hprod
    refine (complexAugmentationSign_rayOfNeZero_eq_iff
      ((LinearMap.bijective_prod_prodMap_iff f f' g g').2 ⟨h, h'⟩) _ (mul_ne_zero hs hs')).2 ?_
    rwa [SignType.coe_mul]
  · -- Some augmented map is not bijective, so neither is the direct sum, and both sides vanish.
    rw [complexAugmentationSign_of_not_bijective
      (mt (LinearMap.bijective_prod_prodMap_iff f f' g g').1 hb)]
    rcases not_and_or.1 hb with h | h
    · rw [complexAugmentationSign_of_not_bijective h, zero_mul]
    · rw [complexAugmentationSign_of_not_bijective h, mul_zero]

end DirectSum

end Module.Ray
