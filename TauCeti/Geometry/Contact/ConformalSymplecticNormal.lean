/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Symplectic.Rescale
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Geometry.Manifold.Distribution.Levi.Opens
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The conformal symplectic normal spaces of an isotropic map

Let $`\xi` be a contact structure on a manifold $`M` of dimension $`2 m + 1`, with Levi form
$`L_\xi : \xi \times \xi \to TM / \xi` ({name}`TauCeti.distributionLeviForm`), and let
$`f : N \to M` be a map. At a point $`y` of $`N`, let $`W = df_y(T_y N) \cap \xi_{f y}` be the part
of the tangent image lying in the contact hyperplane. The *conformal symplectic normal space* of
$`f` at $`y` ({forward}`TauCeti.ConformalSymplecticNormal` applied to J, ξ, f and y) is the
symplectic normal space $`W^\perp / (W \cap W^\perp)` of $`W` for the Levi form, where $`W^\perp` is
the Levi orthogonal of $`W` inside $`\xi_{f y}`. When $`f` is isotropic, that is horizontal for
$`\xi`, $`W` is the whole tangent image $`T_y N` and is isotropic for the Levi form, so this is
$`(T_y N)^\perp / T_y N`.

The Levi form descends to an alternating form on this space with values in the contact line
$`T_{f y} M / \xi_{f y}` ({forward}`TauCeti.conformalSymplecticNormalForm`), and this form is
nondegenerate ({forward}`TauCeti.IsContactDistribution.injective_conformalSymplecticNormalForm`).
Everything here is defined from $`\xi` alone: no defining one-form or coorientation is chosen, so
the construction applies to contact structures which are not the kernel of any global one-form.

* For an isotropic map with injective differential at $`y`, the space has dimension
  $`2 (m - \dim N)`: $`\dim + 2 \dim N + 1 = \dim M`
  ({forward}`TauCeti.IsHorizontalMap.finrank_conformalSymplecticNormal_add`).
* It vanishes at such a point when $`\dim N = m`
  ({forward}`TauCeti.IsHorizontalMap.subsingleton_conformalSymplecticNormal_of_two_mul_finrank_add_one`),
  in particular for Legendrian immersions, and a smooth isotropic immersion from a nonempty manifold
  is Legendrian exactly when all its conformal symplectic normal spaces vanish
  ({forward}`TauCeti.isLegendrianImmersion_iff_forall_subsingleton_conformalSymplecticNormal`).
* At the other extreme, if the tangent image $`df_y(T_y N)` meets $`\xi_{f y}` only in zero, as it
  does when $`N` is a point ({forward}`TauCeti.disjoint_range_mfderiv_of_subsingleton`) or $`f` is a
  curve transverse to $`\xi` at $`y`, then $`W = 0` and the conformal symplectic normal space is the
  whole contact hyperplane $`\xi_{f y}`
  ({forward}`TauCeti.conformalSymplecticNormalEquivOfDisjoint`), with the Levi form of $`\xi` as its
  line-valued form ({forward}`TauCeti.conformalSymplecticNormalForm_eq_of_disjoint`). The Levi
  orthogonal is then all of $`\xi_{f y}` ({forward}`TauCeti.leviOrthogonal_eq_of_disjoint`).

The Levi orthogonal $`(T_y N)^\perp \subseteq \xi_{f y}` of the tangent image, as a subspace of
$`T_{f y} M`, is {forward}`TauCeti.leviOrthogonal` applied to J, ξ, f and y. For an isotropic map
with injective differential at $`y` it has dimension $`\dim M - \dim N - 1`
({forward}`TauCeti.IsHorizontalMap.finrank_leviOrthogonal_add`), and if a smooth one-form $`\alpha`
has kernel $`\xi` near $`f(y)`, it consists of the vectors $`v` with $`\alpha (v) = 0` and
$`d\alpha (df_y w, v) = 0` for every $`w \in T_y N`
({forward}`TauCeti.mem_leviOrthogonal_iff_of_ker_eq`,
{forward}`TauCeti.mem_leviOrthogonal_iff_of_basis`). For a map into an open subset $`U`, it is the
same for the restriction of $`\xi` to $`U` as for $`\xi`
({forward}`TauCeti.leviOrthogonal_comp_subtypeVal`). Taking the Levi orthogonal twice gives back the
part of the tangent image in $`\xi_{f y}`: a vector of $`\xi_{f y}` Levi-orthogonal to the Levi
orthogonal lies in $`df_y(T_y N)`
({forward}`TauCeti.IsContactDistribution.mem_range_mfderiv_of_forall_mem_leviOrthogonal`).

The spaces are invariants of local contactomorphisms. Let $`\Phi : M \to M_2` be a $`C^2` local
diffeomorphism at $`f(y)` whose differential carries $`\xi` onto a $`C^1` distribution $`\xi_2` near
$`f(y)`. Then $`d\Phi` induces a linear equivalence $`[u] \mapsto [d\Phi u]` from the conformal
symplectic normal space of $`f` at $`y` onto that of $`\Phi \circ f`
({forward}`TauCeti.conformalSymplecticNormalCongr`), which carries the line-valued form of $`\xi` to
that of $`\xi_2` up to the isomorphism
$`T_{f y} M / \xi_{f y} \simeq T_{\Phi(f y)} M_2 / \xi_{2, \Phi(f y)}` of contact lines induced by
$`d\Phi` ({name}`IsLocalDiffeomorphAt.mfderivQuotientEquiv`,
{forward}`TauCeti.conformalSymplecticNormalForm_conformalSymplecticNormalCongr`). Both isomorphisms
are compatible with composition ({forward}`TauCeti.conformalSymplecticNormalCongr_trans`,
{name}`IsLocalDiffeomorphAt.mfderivQuotientEquiv_trans`). This rests on the naturality of the Levi
form ({name}`TauCeti.distributionLeviForm_mfderivRestrictEquiv`).

The same holds under weaker smoothness assumptions on the map. Let $`F : M \to M_1` be $`C^2` at
$`f(y)` with invertible differential there, mapping $`\xi_{f y}` into $`\xi_{1, F(f y)}`, and whose
inverse differentials map $`\xi_1` into $`\xi` near $`f(y)`, for $`C^1` distributions $`\xi` and
$`\xi_1`, as a contactomorphism between open neighbourhoods of $`f(N)` and $`F(f(N))` does. Its
differential induces an isomorphism of contact lines
$`T_{f y} M / \xi_{f y} \simeq T_{F(f y)} M_1 / \xi_{1, F(f y)}`
({forward}`TauCeti.contactLineEquiv`), compatibly with composition
({forward}`TauCeti.contactLineEquiv_trans`), and carries the Levi form of $`\xi` to that of $`\xi_1`
up to this isomorphism ({name}`TauCeti.distributionLeviForm_restrict_mfderiv`). Hence
$`[u] \mapsto [dF u]` is an isomorphism from the conformal symplectic normal space of $`f` onto that
of $`F \circ f` ({forward}`TauCeti.conformalSymplecticNormalEquiv`), conformally symplectic for the
two line-valued forms
({forward}`TauCeti.conformalSymplecticNormalForm_conformalSymplecticNormalEquiv`), and compatible
with composition ({forward}`TauCeti.conformalSymplecticNormalEquiv_trans`). It is induced by the map
$`u \mapsto dF u` of Levi orthogonals: $`dF` maps the Levi orthogonal of the tangent image of $`f`
onto that of $`F \circ f` ({forward}`TauCeti.map_orthogonalBilin_comap_range_mfderiv`,
{forward}`TauCeti.mfderiv_mem_leviOrthogonal`). For a point, or any map whose tangent images meet
the distributions trivially, this isomorphism is the restriction $`\xi_{f y} \simeq \xi_{1, F(f y)}`
of $`dF` under the identifications of the conformal symplectic normal spaces with the contact
hyperplanes
({forward}`TauCeti.coe_conformalSymplecticNormalEquivOfDisjoint_conformalSymplecticNormalEquiv`).

A local defining form $`\alpha` of $`\xi` at $`f(y)`, with $`\ker \alpha_{f y} = \xi_{f y}`,
identifies the contact line with $`\mathbb{R}` and turns the line-valued form into a linear
symplectic form ({forward}`TauCeti.IsContactDistribution.normalSymplecticForm`). If $`\alpha` is
differentiable at $`f(y)` and defines $`\xi` on a neighbourhood of $`f(y)`, this symplectic form is
$`[u], [v] \mapsto d\alpha(u, v)`
({forward}`TauCeti.IsContactDistribution.normalSymplecticForm_mk_eq_mextDeriv`), so it is the
symplectic normal space of $`T_y N` in the symplectic vector space $`(\xi_{f y}, d\alpha)`.
Replacing $`\alpha` by $`g \alpha`, for a function $`g` not vanishing at $`f(y)`, rescales it by
$`g(f(y))` ({forward}`TauCeti.IsContactDistribution.normalSymplecticForm_fun_smul`). This is the
transition law of the local descriptions, and the reason the normal spaces carry only a conformal
class of symplectic forms, together with the contact line in which it takes values.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the conformal symplectic normal bundle and the isotropic neighbourhood
  theorem).
* S. Courte and S. Guillermou, _Introduction to symplectic and contact geometry_, course notes,
  Université Grenoble Alpes (2018), Proposition 3.5, p. 35 (the conformal symplectic normal bundle
  with values in the contact line).
-/

public section

noncomputable section

open Set Filter Function Module Bundle
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {f : N → M} {y : N}

variable [CompleteSpace E] [IsManifold I 2 M]

/-! ### The conformal symplectic normal space and its line-valued form -/

variable (J D f y) in
/-- The *conformal symplectic normal space* of a map $`f : N \to M` at {lean}`y` for a hyperplane
field {lean}`D`: the symplectic normal space $`W^\perp / (W \cap W^\perp)`, for the Levi form of
{lean}`D` at {lean}`f y`, of the part $`W = df_y(T_y N) \cap D_{f y}` of the tangent image lying in
$`D_{f y}`. For a map horizontal for {lean}`D`, $`W` is the whole tangent image and this is
$`(T_y N)^\perp / T_y N`.
-/
abbrev ConformalSymplecticNormal : Type _ :=
  LinearMap.SymplecticNormal (distributionLeviForm D (f y))
    ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype)

variable (J D f y) in
/-- The alternating form on the conformal symplectic normal space of {lean}`f` at {lean}`y` induced
by the Levi form of {lean}`D`, with values in the line $`T_{f y} M / D_{f y}`:
$`[u], [v] \mapsto L_D (u, v)`. -/
def conformalSymplecticNormalForm :
    ConformalSymplecticNormal J D f y →ₗ[ℝ] ConformalSymplecticNormal J D f y →ₗ[ℝ]
      TangentSpace I (f y) ⧸ D (f y) :=
  isAlt_distributionLeviForm.isRefl.symplecticNormalForm
    ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype)

/-- The defining formula $`[u], [v] \mapsto L_D (u, v)` of the form on the conformal symplectic
normal space. -/
@[simp]
theorem conformalSymplecticNormalForm_mk
    (u v : ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
      (distributionLeviForm D (f y))) :
    conformalSymplecticNormalForm J D f y (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      distributionLeviForm D (f y) u v :=
  LinearMap.IsRefl.symplecticNormalForm_mk _ u v

/-- The form on the conformal symplectic normal space is alternating. -/
theorem isAlt_conformalSymplecticNormalForm : (conformalSymplecticNormalForm J D f y).IsAlt :=
  isAlt_distributionLeviForm.isAlt_symplecticNormalForm

/-! ### The Levi orthogonal of the tangent image -/

variable (J D f) in
/-- The *Levi orthogonal* of the tangent image of $`f : N \to M` at {lean}`y` for a hyperplane field
{lean}`D`: the vectors $`v \in D_{f y}` with $`L_D (w, v) = 0` for every $`w \in D_{f y}` in the
tangent image $`df_y (T_y N)`, as a subspace of $`T_{f y} M`. It is the image in $`T_{f y} M` of the
orthogonal whose quotient is the conformal symplectic normal space
{name}`TauCeti.ConformalSymplecticNormal`. -/
def leviOrthogonal (y : N) : Submodule ℝ (TangentSpace I (f y)) :=
  (((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
    (distributionLeviForm D (f y))).map (D (f y)).subtype

/-- The Levi orthogonal of the tangent image is the image in $`T_{f y} M` of the orthogonal, inside
$`D_{f y}`, of the part of the tangent image lying in $`D_{f y}` for the Levi form. -/
theorem map_subtype_orthogonalBilin_eq_leviOrthogonal :
    (((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
      (distributionLeviForm D (f y))).map (D (f y)).subtype = leviOrthogonal J D f y :=
  (rfl)

/-- A vector lies in the Levi orthogonal of the tangent image exactly when it lies in {lean}`D` and
the Levi form pairs every tangent image vector in {lean}`D` with it to zero. -/
theorem mem_leviOrthogonal_iff {v : TangentSpace I (f y)} :
    v ∈ leviOrthogonal J D f y ↔ ∃ h : v ∈ D (f y), ∀ w : D (f y),
      (w : TangentSpace I (f y)) ∈ LinearMap.range (mfderiv J I f y).toLinearMap →
        distributionLeviForm D (f y) w ⟨v, h⟩ = 0 := by
  simp only [← map_subtype_orthogonalBilin_eq_leviOrthogonal, Submodule.mem_map,
    Submodule.subtype_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, fun w hw ↦ hu w hw⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨v, h⟩, fun w hw ↦ hv w hw, rfl⟩

/-- The Levi orthogonal lies in {lean}`D`. -/
theorem leviOrthogonal_le : leviOrthogonal J D f y ≤ D (f y) := fun _ hv ↦
  (mem_leviOrthogonal_iff.1 hv).1

/-- *The Levi orthogonal in an open subset.* For a map {lean}`g` into an open subset {lean}`U` of
{lean}`M`, the Levi orthogonal of the tangent image of {lean}`g` for the restriction
$`x \mapsto D x` of a $`C^1` distribution {lean}`D` to {lean}`U` is that of the composite
$`N \to U \to M` for {lean}`D`. -/
theorem leviOrthogonal_comp_subtypeVal {n : ℕ∞ω} {k : ℕ} (hD : IsContMDiffDistribution I n k D)
    (hn : 1 ≤ n) (U : TopologicalSpace.Opens M) (g : N → U) (y : N) :
    leviOrthogonal (I := I) J (fun x : U ↦ D x) g y = leviOrthogonal J D (Subtype.val ∘ g) y := by
  have hr : LinearMap.range (mfderiv J I (Subtype.val ∘ g) y).toLinearMap =
      LinearMap.range (mfderiv J I g y).toLinearMap := by
    ext v
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
    · rw [← hw]
      exact (Manifold.mfderiv_subtype_val_comp_apply w).symm
    · rw [← hw]
      exact Manifold.mfderiv_subtype_val_comp_apply w
  ext v
  refine (mem_leviOrthogonal_iff (I := I) (J := J) (D := fun x : U ↦ D x) (f := g)).trans
    (Iff.trans ?_ mem_leviOrthogonal_iff.symm)
  refine exists_congr fun hv ↦ forall_congr' fun w ↦ imp_congr ?_ ?_
  · exact Iff.of_eq (congrArg (_ ∈ ·) hr.symm)
  · have h := distributionLeviForm_comp_subtypeVal hD hn (g y) w ⟨v, hv⟩
    exact ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩

/-! ### Tangent images meeting the hyperplane trivially -/

section Disjoint

omit [CompleteSpace E] [IsManifold I 2 M] in
/-- If the tangent image $`df_y(T_y N)` meets $`D_{f y}` only in zero, its part lying in $`D_{f y}`
is zero. -/
private theorem comap_range_mfderiv_eq_bot
    (h : Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y))) :
    (LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype = ⊥ :=
  Submodule.disjoint_iff_comap_eq_bot.1 h.symm

/-- *The Levi orthogonal of a tangent image meeting the hyperplane trivially is the whole
hyperplane.* If $`df_y(T_y N) \cap D_{f y} = 0`, every vector of $`D_{f y}` is Levi orthogonal to
the tangent image. -/
theorem leviOrthogonal_eq_of_disjoint
    (h : Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y))) :
    leviOrthogonal J D f y = D (f y) := by
  rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal, comap_range_mfderiv_eq_bot h,
    Submodule.orthogonalBilin_bot, Submodule.map_top, Submodule.range_subtype]

/-- *The conformal symplectic normal space of a tangent image meeting the hyperplane trivially is
the hyperplane.* If $`df_y(T_y N) \cap D_{f y} = 0`, for instance when {lean}`N` is a point
({forward}`TauCeti.disjoint_range_mfderiv_of_subsingleton`) or {lean}`f` is a curve whose velocity
at {lean}`y` is transverse to $`D_{f y}`, the conformal symplectic normal space of {lean}`f` at
{lean}`y` is $`D_{f y}` itself, $`[u] \mapsto u`. Its line-valued form is the Levi form of {lean}`D`
at {lean}`f y` ({forward}`TauCeti.conformalSymplecticNormalForm_eq_of_disjoint`). -/
def conformalSymplecticNormalEquivOfDisjoint
    (h : Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y))) :
    ConformalSymplecticNormal J D f y ≃ₗ[ℝ] D (f y) :=
  LinearMap.symplecticNormalEquivOfEqBot (comap_range_mfderiv_eq_bot h)

/-- The identification of the conformal symplectic normal space with $`D_{f y}` sends the class of
{lean}`u` to {lean}`u`. -/
@[simp]
theorem conformalSymplecticNormalEquivOfDisjoint_mk
    (h : Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y)))
    (u : ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
      (distributionLeviForm D (f y))) :
    conformalSymplecticNormalEquivOfDisjoint h (Submodule.Quotient.mk u) = u :=
  LinearMap.symplecticNormalEquivOfEqBot_mk _ u

/-- The inverse identification sends $`u \in D_{f y}` to its class in the conformal symplectic
normal space. -/
@[simp]
theorem conformalSymplecticNormalEquivOfDisjoint_symm_apply
    (h : Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y))) (u : D (f y)) :
    (conformalSymplecticNormalEquivOfDisjoint h).symm u =
      Submodule.Quotient.mk ⟨u, by simp [comap_range_mfderiv_eq_bot h]⟩ :=
  LinearMap.symplecticNormalEquivOfEqBot_symm_apply _ u

/-- *The form on the conformal symplectic normal space of a tangent image meeting the hyperplane
trivially is the Levi form.* Through {name}`TauCeti.conformalSymplecticNormalEquivOfDisjoint`, the
line-valued form on the conformal symplectic normal space is $`L_D` on $`D_{f y}`. -/
theorem conformalSymplecticNormalForm_eq_of_disjoint
    (h : Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y)))
    (u v : ConformalSymplecticNormal J D f y) :
    conformalSymplecticNormalForm J D f y u v =
      distributionLeviForm D (f y) (conformalSymplecticNormalEquivOfDisjoint h u)
        (conformalSymplecticNormalEquivOfDisjoint h v) :=
  isAlt_distributionLeviForm.isRefl.symplecticNormalForm_eq_of_eq_bot _ u v

omit [CompleteSpace E] [IsManifold I 2 M] in
/-- *A map from a point meets every hyperplane trivially.* If {lean}`N` is modelled on a
zero-dimensional space, as a point is, the tangent image of any map $`f : N \to M` is zero. -/
theorem disjoint_range_mfderiv_of_subsingleton [Subsingleton E'] :
    Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y)) := by
  -- `TangentSpace J y` is the model space `E'` by definition.
  have : Subsingleton (TangentSpace J y) := ‹Subsingleton E'›
  rw [LinearMap.range_eq_bot.2 (Subsingleton.elim _ _)]
  exact disjoint_bot_left

end Disjoint

/-! ### Naturality under local diffeomorphisms preserving the distributions -/

section Naturality

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] {D₂ : Π x : M₂, Submodule ℝ (TangentSpace I₂ x)}
  {Φ : M → M₂} {n m : ℕ∞ω} {k : ℕ} {x : M}

omit [CompleteSpace E] [IsManifold I 2 M] [CompleteSpace E₂] [IsManifold I₂ 2 M₂] in
/-- The restricted differential carries the part $`df_y(T_y N) \cap D_{f y}` of the tangent image of
{lean}`f` onto that of $`\Phi \circ f`. -/
private theorem map_mfderivRestrictEquiv (hΦ : IsLocalDiffeomorphAt I I₂ m Φ (f y)) (hm : m ≠ 0)
    (hD : D (f y) = (D₂ (Φ (f y))).comap (mfderiv I I₂ Φ (f y)).toLinearMap)
    (hf : MDifferentiableAt J I f y) :
    ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).map
        (hΦ.mfderivRestrictEquiv hm hD : D (f y) →ₗ[ℝ] D₂ (Φ (f y))) =
      (LinearMap.range (mfderiv J I₂ (Φ ∘ f) y).toLinearMap).comap (D₂ ((Φ ∘ f) y)).subtype := by
  ext w
  obtain ⟨u, rfl⟩ := (hΦ.mfderivRestrictEquiv hm hD).surjective w
  simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_comap,
    Submodule.subtype_apply, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    mfderiv_comp y (hΦ.mdifferentiableAt hm) hf, ContinuousLinearMap.comp_apply,
    IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha]⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, (hΦ.isInvertible_mfderiv hm).injective ha⟩⟩

variable (J) in
/-- *The conformal symplectic normal map of a local contactomorphism.* Let $`\Phi : M \to M_2` be a
$`C^2` local diffeomorphism at {lean}`f y` whose differential carries {lean}`D` onto the $`C^1`
distribution {lean}`D₂` near {lean}`f y`, and let {lean}`f` be differentiable at {lean}`y`. Then
$`d\Phi` induces a linear equivalence $`[u] \mapsto [d\Phi u]` from the conformal symplectic normal
space of {lean}`f` at {lean}`y` for {lean}`D` onto that of $`\Phi \circ f` for {lean}`D₂`
({forward}`TauCeti.conformalSymplecticNormalCongr_mk`). It carries the line-valued form on the first
to the form on the second, up to the isomorphism $`T_{f y} M / D \simeq T_{\Phi(f y)} M_2 / D_2` of
contact lines induced by $`d\Phi` ({name}`IsLocalDiffeomorphAt.mfderivQuotientEquiv`,
{forward}`TauCeti.conformalSymplecticNormalForm_conformalSymplecticNormalCongr`), and it is
compatible with composition ({forward}`TauCeti.conformalSymplecticNormalCongr_trans`). -/
def conformalSymplecticNormalCongr (hD₂ : IsContMDiffDistribution I₂ n k D₂) (hn : 1 ≤ n)
    (hΦ : IsLocalDiffeomorphAt I I₂ m Φ (f y)) (hm : 2 ≤ m)
    (hDΦ : ∀ᶠ z in 𝓝 (f y), D z = (D₂ (Φ z)).comap (mfderiv I I₂ Φ z).toLinearMap)
    (hf : MDifferentiableAt J I f y) :
    ConformalSymplecticNormal J D f y ≃ₗ[ℝ] ConformalSymplecticNormal J D₂ (Φ ∘ f) y :=
  have hm0 : m ≠ 0 := (zero_lt_two.trans_le hm).ne'
  LinearMap.symplecticNormalCongr _ _ (hΦ.mfderivRestrictEquiv hm0 hDΦ.self_of_nhds)
    (map_mfderivRestrictEquiv hΦ hm0 hDΦ.self_of_nhds hf) <| by
      rw [← map_mfderivRestrictEquiv hΦ hm0 hDΦ.self_of_nhds hf]
      exact (hΦ.mfderivRestrictEquiv hm0 hDΦ.self_of_nhds).map_orthogonalBilin
        (hΦ.mfderivQuotientEquiv hm0 hDΦ.self_of_nhds).injective
        (distributionLeviForm_mfderivRestrictEquiv hD₂ hn hΦ hm hDΦ) _

/-- The conformal symplectic normal map of {lean}`Φ` sends the class of {lean}`u` to the class of
$`d\Phi u`. -/
theorem conformalSymplecticNormalCongr_mk (hD₂ : IsContMDiffDistribution I₂ n k D₂) (hn : 1 ≤ n)
    (hΦ : IsLocalDiffeomorphAt I I₂ m Φ (f y)) (hm : 2 ≤ m)
    (hDΦ : ∀ᶠ z in 𝓝 (f y), D z = (D₂ (Φ z)).comap (mfderiv I I₂ Φ z).toLinearMap)
    (hf : MDifferentiableAt J I f y)
    (u : ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
      (distributionLeviForm D (f y)))
    (v : ((LinearMap.range (mfderiv J I₂ (Φ ∘ f) y).toLinearMap).comap
      (D₂ ((Φ ∘ f) y)).subtype).orthogonalBilin (distributionLeviForm D₂ ((Φ ∘ f) y)))
    (huv : ((v : D₂ ((Φ ∘ f) y)) : TangentSpace I₂ ((Φ ∘ f) y)) =
      mfderiv I I₂ Φ (f y) (u : D (f y))) :
    conformalSymplecticNormalCongr J hD₂ hn hΦ hm hDΦ hf (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk v := by
  rw [conformalSymplecticNormalCongr, LinearMap.symplecticNormalCongr_mk]
  congr 1
  ext
  rw [IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, huv]

/-- *The conformal symplectic normal map is conformally symplectic.* It carries the line-valued form
on the conformal symplectic normal space of {lean}`f` for {lean}`D` to the form on that of
$`\Phi \circ f` for {lean}`D₂`, up to the isomorphism
$`T_{f y} M / D \simeq T_{\Phi(f y)} M_2 / D_2` of contact lines induced by $`d\Phi`. -/
theorem conformalSymplecticNormalForm_conformalSymplecticNormalCongr
    (hD₂ : IsContMDiffDistribution I₂ n k D₂) (hn : 1 ≤ n)
    (hΦ : IsLocalDiffeomorphAt I I₂ m Φ (f y)) (hm : 2 ≤ m)
    (hDΦ : ∀ᶠ z in 𝓝 (f y), D z = (D₂ (Φ z)).comap (mfderiv I I₂ Φ z).toLinearMap)
    (hf : MDifferentiableAt J I f y) (a b : ConformalSymplecticNormal J D f y) :
    conformalSymplecticNormalForm J D₂ (Φ ∘ f) y
        (conformalSymplecticNormalCongr J hD₂ hn hΦ hm hDΦ hf a)
        (conformalSymplecticNormalCongr J hD₂ hn hΦ hm hDΦ hf b) =
      hΦ.mfderivQuotientEquiv (zero_lt_two.trans_le hm).ne' hDΦ.self_of_nhds
        (conformalSymplecticNormalForm J D f y a b) :=
  LinearMap.IsRefl.symplecticNormalForm_symplecticNormalCongr _ _
    (eQ := (hΦ.mfderivQuotientEquiv _ hDΦ.self_of_nhds).toLinearMap)
    (distributionLeviForm_mfderivRestrictEquiv hD₂ hn hΦ hm hDΦ) _ _ a b

/-- *The conformal symplectic normal maps compose.* For local diffeomorphisms $`\Phi : M \to M_2` at
{lean}`f y` and $`\Phi' : M_2 \to M_3` at {lean}`Φ (f y)`, carrying {lean}`D` to {lean}`D₂` and
{lean}`D₂` to {lean}`D₃`, the map of the composite $`\Phi' \circ \Phi` is the composite of the maps
of {lean}`Φ` and of {lean}`Φ'`, the latter for the map $`\Phi \circ f`. -/
theorem conformalSymplecticNormalCongr_trans {E₃ H₃ M₃ : Type*} [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [CompleteSpace E₃] [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [IsManifold I₃ 2 M₃]
    {D₃ : Π x : M₃, Submodule ℝ (TangentSpace I₃ x)} {Φ' : M₂ → M₃} {k₃ : ℕ}
    (hD₂ : IsContMDiffDistribution I₂ n k D₂) (hD₃ : IsContMDiffDistribution I₃ n k₃ D₃)
    (hn : 1 ≤ n) (hΦ : IsLocalDiffeomorphAt I I₂ m Φ (f y))
    (hΦ' : IsLocalDiffeomorphAt I₂ I₃ m Φ' ((Φ ∘ f) y)) (hm : 2 ≤ m)
    (hDΦ : ∀ᶠ z in 𝓝 (f y), D z = (D₂ (Φ z)).comap (mfderiv I I₂ Φ z).toLinearMap)
    (hDΦ' : ∀ᶠ z in 𝓝 ((Φ ∘ f) y), D₂ z = (D₃ (Φ' z)).comap (mfderiv I₂ I₃ Φ' z).toLinearMap)
    (hf : MDifferentiableAt J I f y) :
    conformalSymplecticNormalCongr J hD₃ hn (hΦ.comp (hg := hΦ')) hm
        (hΦ.eventually_eq_comap_mfderiv_comp hΦ' (zero_lt_two.trans_le hm).ne' hDΦ hDΦ') hf =
      (conformalSymplecticNormalCongr J hD₂ hn hΦ hm hDΦ hf).trans
        (conformalSymplecticNormalCongr J hD₃ hn hΦ' hm hDΦ'
          ((hΦ.mdifferentiableAt (zero_lt_two.trans_le hm).ne').comp y hf)) := by
  ext a
  induction a using Submodule.Quotient.induction_on with
  | H u =>
    simp only [conformalSymplecticNormalCongr, LinearEquiv.trans_apply,
      LinearMap.symplecticNormalCongr_mk, hΦ.mfderivRestrictEquiv_trans hΦ'
        (zero_lt_two.trans_le hm).ne' hDΦ.self_of_nhds hDΦ'.self_of_nhds]

end Naturality

/-! ### Naturality under maps with invertible differential -/

section NaturalityInvertible

variable {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ 2 M₁] {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [CompleteSpace E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] {k k₁ k₂ : ℕ}
  {D₁ : Π x : M₁, Submodule ℝ (TangentSpace I₁ x)} {D₂ : Π x : M₂, Submodule ℝ (TangentSpace I₂ x)}
  {F : M → M₁} {G : M₁ → M₂}

omit [CompleteSpace E] [IsManifold I 2 M] [CompleteSpace E₁] [IsManifold I₁ 2 M₁] in
/-- *The isomorphism of contact lines induced by a map carrying one distribution to another.* If the
differential of {lean}`F` at {lean}`x` is invertible, maps {lean}`D x` into {lean}`D₁ (F x)`, and
only vectors of {lean}`D x` into {lean}`D₁ (F x)`, then $`[u] \mapsto [dF u]` is an isomorphism of
the lines $`T_x M / D(x) \simeq T_{F x} M_1 / D_1(F(x))`. As a linear map it is the map of quotients
induced by $`dF` ({forward}`TauCeti.coe_contactLineEquiv`). -/
def contactLineEquiv {x : M} (hFx : (mfderiv I I₁ F x).IsInvertible)
    (hFD : ∀ u ∈ D x, mfderiv I I₁ F x u ∈ D₁ (F x))
    (hFD₁ : ∀ u, mfderiv I I₁ F x u ∈ D₁ (F x) → u ∈ D x) :
    (TangentSpace I x ⧸ D x) ≃ₗ[ℝ] TangentSpace I₁ (F x) ⧸ D₁ (F x) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective _ hFx.bijective)
    (Submodule.map_equiv_eq_iff.2 fun u ↦ ⟨hFD₁ u, hFD u⟩)

omit [CompleteSpace E] [IsManifold I 2 M] [CompleteSpace E₁] [IsManifold I₁ 2 M₁] in
/-- The isomorphism of contact lines induced by {lean}`F` sends the class of {lean}`u` to the class
of $`\operatorname{dF}(u)`. -/
@[simp]
theorem contactLineEquiv_mk {x : M} (hFx : (mfderiv I I₁ F x).IsInvertible)
    (hFD : ∀ u ∈ D x, mfderiv I I₁ F x u ∈ D₁ (F x))
    (hFD₁ : ∀ u, mfderiv I I₁ F x u ∈ D₁ (F x) → u ∈ D x) (u : TangentSpace I x) :
    contactLineEquiv hFx hFD hFD₁ (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (mfderiv I I₁ F x u) :=
  (rfl)

omit [CompleteSpace E] [IsManifold I 2 M] [CompleteSpace E₁] [IsManifold I₁ 2 M₁] in
/-- As a linear map, the isomorphism of contact lines induced by {lean}`F` is the map of quotients
induced by $`dF`. -/
theorem coe_contactLineEquiv {x : M} (hFx : (mfderiv I I₁ F x).IsInvertible)
    (hFD : ∀ u ∈ D x, mfderiv I I₁ F x u ∈ D₁ (F x))
    (hFD₁ : ∀ u, mfderiv I I₁ F x u ∈ D₁ (F x) → u ∈ D x) :
    (contactLineEquiv hFx hFD hFD₁ :
      (TangentSpace I x ⧸ D x) →ₗ[ℝ] TangentSpace I₁ (F x) ⧸ D₁ (F x)) =
      (D x).mapQ (D₁ (F x)) (mfderiv I I₁ F x).toLinearMap hFD := by
  ext u
  simp

omit [CompleteSpace E] [IsManifold I 2 M] [CompleteSpace E₁] [IsManifold I₁ 2 M₁] [CompleteSpace E₂]
  [IsManifold I₂ 2 M₂] in
/-- *The isomorphisms of contact lines are compatible with composition.* For maps {lean}`F` and
{lean}`G` differentiable at {lean}`x` and {lean}`F x`, the isomorphism of contact lines induced by
$`G \circ F` is the composite of those induced by {lean}`F` and by {lean}`G`. -/
theorem contactLineEquiv_trans {x : M} (hFx : (mfderiv I I₁ F x).IsInvertible)
    (hFD : ∀ u ∈ D x, mfderiv I I₁ F x u ∈ D₁ (F x))
    (hFD₁ : ∀ u, mfderiv I I₁ F x u ∈ D₁ (F x) → u ∈ D x)
    (hGx : (mfderiv I₁ I₂ G (F x)).IsInvertible)
    (hGD : ∀ u ∈ D₁ (F x), mfderiv I₁ I₂ G (F x) u ∈ D₂ (G (F x)))
    (hGD₁ : ∀ u, mfderiv I₁ I₂ G (F x) u ∈ D₂ (G (F x)) → u ∈ D₁ (F x))
    (hGFx : (mfderiv I I₂ (G ∘ F) x).IsInvertible)
    (hGFD : ∀ u ∈ D x, mfderiv I I₂ (G ∘ F) x u ∈ D₂ (G (F x)))
    (hGFD₁ : ∀ u, mfderiv I I₂ (G ∘ F) x u ∈ D₂ (G (F x)) → u ∈ D x)
    (hF : MDifferentiableAt I I₁ F x) (hG : MDifferentiableAt I₁ I₂ G (F x)) :
    (contactLineEquiv hFx hFD hFD₁).trans (contactLineEquiv hGx hGD hGD₁) =
      contactLineEquiv hGFx hGFD hGFD₁ := by
  ext a
  induction a using Submodule.Quotient.induction_on with
  | H u => simp [mfderiv_comp x hG hF]

omit [CompleteSpace E] [IsManifold I 2 M] [CompleteSpace E₁] [IsManifold I₁ 2 M₁] in
/-- An invertible differential $`dF_x` mapping {lean}`D x` into {lean}`D₁ (F x)`, whose inverse maps
{lean}`D₁ (F x)` into {lean}`D x`, carries {lean}`D x` onto {lean}`D₁ (F x)`. -/
theorem map_ofBijective_mfderiv_eq {x : M} (hFx : (mfderiv I I₁ F x).IsInvertible)
    (hFD : ∀ u ∈ D x, mfderiv I I₁ F x u ∈ D₁ (F x))
    (hFD' : ∀ v ∈ D₁ (F x), (mfderiv I I₁ F x).inverse v ∈ D x) :
    (D x).map (LinearEquiv.ofBijective (mfderiv I I₁ F x).toLinearMap
      hFx.bijective : TangentSpace I x →ₗ[ℝ] TangentSpace I₁ (F x)) = D₁ (F x) :=
  Submodule.map_equiv_eq_iff.2 fun u ↦
    ⟨fun hu ↦ hFx.inverse_apply_self u ▸ hFD' _ hu, hFD u⟩

omit [CompleteSpace E] [IsManifold I 2 M] [CompleteSpace E₁] [IsManifold I₁ 2 M₁] in
/-- The differential of {lean}`F` carries the part of the tangent image of {lean}`f` lying in
{lean}`D` onto the part of the tangent image of $`F \circ f` lying in {lean}`D₁`. -/
theorem map_comap_range_mfderiv (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hmap : (D (f y)).map (LinearEquiv.ofBijective (mfderiv I I₁ F (f y)).toLinearMap
      hFx.bijective : TangentSpace I (f y) →ₗ[ℝ] TangentSpace I₁ (F (f y))) = D₁ (F (f y)))
    (hFd : MDifferentiableAt I I₁ F (f y)) (hf : MDifferentiableAt J I f y) :
    ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).map
        ((LinearEquiv.ofBijective (mfderiv I I₁ F (f y)).toLinearMap hFx.bijective).ofSubmodules
          _ _ hmap : D (f y) →ₗ[ℝ] D₁ (F (f y))) =
      (LinearMap.range (mfderiv J I₁ (F ∘ f) y).toLinearMap).comap (D₁ ((F ∘ f) y)).subtype := by
  ext w
  simp [mfderiv_comp y hFd hf, LinearEquiv.eq_symm_apply]

omit [CompleteSpace E] [IsManifold I 2 M] [CompleteSpace E₁] [IsManifold I₁ 2 M₁] in
/-- If the tangent image of {lean}`f` at {lean}`y` meets {lean}`D (f y)` only in zero, and
$`dF_{f y}` is invertible with inverse mapping {lean}`D₁ (F (f y))` into {lean}`D (f y)`, then the
tangent image of $`F \circ f` at {lean}`y` meets {lean}`D₁ (F (f y))` only in zero. -/
theorem disjoint_range_mfderiv_comp (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hFD' : ∀ v ∈ D₁ (F (f y)), (mfderiv I I₁ F (f y)).inverse v ∈ D (f y))
    (hFd : MDifferentiableAt I I₁ F (f y)) (hf : MDifferentiableAt J I f y)
    (h : Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y))) :
    Disjoint (LinearMap.range (mfderiv J I₁ (F ∘ f) y).toLinearMap) (D₁ ((F ∘ f) y)) := by
  rw [Submodule.disjoint_def] at h ⊢
  rintro _ ⟨w, rfl⟩ hw
  rw [mfderiv_comp y hFd hf] at hw ⊢
  have := h _ ⟨w, rfl⟩ (hFx.inverse_apply_self (mfderiv J I f y w) ▸ hFD' _ hw)
  simp_all

/-- The restriction of $`dF` to {lean}`D x ≃ D₁ (F x)` carries the Levi form of {lean}`D` to that of
{lean}`D₁`, up to the map of quotients induced by $`dF`. -/
private theorem distributionLeviForm_ofSubmodules_ofBijective {n : ℕ∞ω} {x : M}
    (hD : IsContMDiffDistribution I 1 k D) (hD₁ : IsContMDiffDistribution I₁ 1 k₁ D₁)
    (hF : ContMDiffAt I I₁ n F x) (hn : 2 ≤ n) (hFx : (mfderiv I I₁ F x).IsInvertible)
    (hFD : ∀ u ∈ D x, mfderiv I I₁ F x u ∈ D₁ (F x))
    (hFD' : ∀ᶠ z in 𝓝 x, ∀ v ∈ D₁ (F z), (mfderiv I I₁ F z).inverse v ∈ D z)
    (hmap : (D x).map (LinearEquiv.ofBijective (mfderiv I I₁ F x).toLinearMap
      hFx.bijective : TangentSpace I x →ₗ[ℝ] TangentSpace I₁ (F x)) = D₁ (F x)) (u v : D x) :
    distributionLeviForm D₁ (F x)
        ((LinearEquiv.ofBijective (mfderiv I I₁ F x).toLinearMap hFx.bijective).ofSubmodules _ _
          hmap u)
        ((LinearEquiv.ofBijective (mfderiv I I₁ F x).toLinearMap hFx.bijective).ofSubmodules _ _
          hmap v) =
      (D x).mapQ (D₁ (F x)) (mfderiv I I₁ F x).toLinearMap hFD (distributionLeviForm D x u v) := by
  rw [LinearEquiv.ofSubmodules_ofBijective_apply _ hFx.bijective hmap hFD u,
    LinearEquiv.ofSubmodules_ofBijective_apply _ hFx.bijective hmap hFD v]
  exact distributionLeviForm_restrict_mfderiv hD hD₁ hF hn hFx hFD hFD' u v

/-- *Levi orthogonals are natural.* Let {lean}`F` be $`C^2` at {lean}`f y` with invertible
differential, mapping {lean}`D (f y)` into {lean}`D₁ (F (f y))`, and whose inverse differentials map
{lean}`D₁` into {lean}`D` near {lean}`f y`, and let {lean}`f` be differentiable at {lean}`y`. Then
the isomorphism {lean}`D (f y) ≃ D₁ (F (f y))` induced by $`dF` carries the Levi orthogonal, inside
{lean}`D`, of the part of the tangent image of {lean}`f` lying in {lean}`D` onto that of
$`F \circ f`. -/
theorem map_orthogonalBilin_comap_range_mfderiv {n : ℕ∞ω} (hD : IsContMDiffDistribution I 1 k D)
    (hD₁ : IsContMDiffDistribution I₁ 1 k₁ D₁) (hF : ContMDiffAt I I₁ n F (f y)) (hn : 2 ≤ n)
    (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hFD : ∀ u ∈ D (f y), mfderiv I I₁ F (f y) u ∈ D₁ (F (f y)))
    (hFD' : ∀ᶠ z in 𝓝 (f y), ∀ v ∈ D₁ (F z), (mfderiv I I₁ F z).inverse v ∈ D z)
    (hmap : (D (f y)).map (LinearEquiv.ofBijective (mfderiv I I₁ F (f y)).toLinearMap
      hFx.bijective : TangentSpace I (f y) →ₗ[ℝ] TangentSpace I₁ (F (f y))) = D₁ (F (f y)))
    (hf : MDifferentiableAt J I f y) :
    (((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
        (distributionLeviForm D (f y))).map
        ((LinearEquiv.ofBijective (mfderiv I I₁ F (f y)).toLinearMap hFx.bijective).ofSubmodules
          _ _ hmap : D (f y) →ₗ[ℝ] D₁ (F (f y))) =
      ((LinearMap.range (mfderiv J I₁ (F ∘ f) y).toLinearMap).comap
        (D₁ ((F ∘ f) y)).subtype).orthogonalBilin (distributionLeviForm D₁ ((F ∘ f) y)) := by
  rw [← map_comap_range_mfderiv hFx hmap (hF.mdifferentiableAt (two_pos.trans_le hn).ne') hf]
  exact LinearEquiv.map_orthogonalBilin _
    ((Submodule.mapQ_injective_iff _ _ _ hFD).2 fun u ↦ (Submodule.map_equiv_eq_iff.1 hmap u).1)
    (distributionLeviForm_ofSubmodules_ofBijective hD hD₁ hF hn hFx hFD hFD' hmap) _

variable (J D f y) in
/-- *The conformal symplectic normal spaces under a map carrying one distribution to another.* Let
$`F : M \to M_1` be $`C^2` at {lean}`f y`, with invertible differential there, and let {lean}`D`,
{lean}`D₁` be $`C^1` distributions such that $`dF_{f y}` maps {lean}`D (f y)` into
{lean}`D₁ (F (f y))`, while near {lean}`f y` the inverse differentials map $`D_1(F(z))` into
$`D(z)`; a contactomorphism of contact structures between open neighbourhoods is the main example.
Then $`[u] \mapsto [dF u]` is an isomorphism from the conformal symplectic normal space of {lean}`f`
at {lean}`y` onto that of $`F \circ f`. It is conformally symplectic: it carries the line-valued
form of {lean}`D₁` to the image of the form of {lean}`D` under the isomorphism of contact lines
induced by $`dF` ({forward}`TauCeti.conformalSymplecticNormalForm_conformalSymplecticNormalEquiv`).
-/
def conformalSymplecticNormalEquiv {n : ℕ∞ω} (hD : IsContMDiffDistribution I 1 k D)
    (hD₁ : IsContMDiffDistribution I₁ 1 k₁ D₁) (hF : ContMDiffAt I I₁ n F (f y)) (hn : 2 ≤ n)
    (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hFD : ∀ u ∈ D (f y), mfderiv I I₁ F (f y) u ∈ D₁ (F (f y)))
    (hFD' : ∀ᶠ z in 𝓝 (f y), ∀ v ∈ D₁ (F z), (mfderiv I I₁ F z).inverse v ∈ D z)
    (hf : MDifferentiableAt J I f y) :
    ConformalSymplecticNormal J D f y ≃ₗ[ℝ] ConformalSymplecticNormal J D₁ (F ∘ f) y :=
  have hmap := map_ofBijective_mfderiv_eq hFx hFD hFD'.self_of_nhds
  LinearMap.symplecticNormalCongr _ _
    ((LinearEquiv.ofBijective (mfderiv I I₁ F (f y)).toLinearMap hFx.bijective).ofSubmodules _ _
      hmap) (map_comap_range_mfderiv hFx hmap (hF.mdifferentiableAt (two_pos.trans_le hn).ne') hf)
    (map_orthogonalBilin_comap_range_mfderiv hD hD₁ hF hn hFx hFD hFD' hmap hf)

/-- The isomorphism of conformal symplectic normal spaces induced by {lean}`F` sends the class of
{lean}`u` to the class of $`\operatorname{dF}(u)`. -/
theorem conformalSymplecticNormalEquiv_mk {n : ℕ∞ω} (hD : IsContMDiffDistribution I 1 k D)
    (hD₁ : IsContMDiffDistribution I₁ 1 k₁ D₁) (hF : ContMDiffAt I I₁ n F (f y)) (hn : 2 ≤ n)
    (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hFD : ∀ u ∈ D (f y), mfderiv I I₁ F (f y) u ∈ D₁ (F (f y)))
    (hFD' : ∀ᶠ z in 𝓝 (f y), ∀ v ∈ D₁ (F z), (mfderiv I I₁ F z).inverse v ∈ D z)
    (hf : MDifferentiableAt J I f y)
    (u : ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
      (distributionLeviForm D (f y)))
    (u' : ((LinearMap.range (mfderiv J I₁ (F ∘ f) y).toLinearMap).comap
      (D₁ ((F ∘ f) y)).subtype).orthogonalBilin (distributionLeviForm D₁ ((F ∘ f) y)))
    (hu : ((u' : D₁ ((F ∘ f) y)) : TangentSpace I₁ ((F ∘ f) y)) =
      mfderiv I I₁ F (f y) ((u : D (f y)) : TangentSpace I (f y))) :
    conformalSymplecticNormalEquiv J D f y hD hD₁ hF hn hFx hFD hFD' hf
        (Submodule.Quotient.mk u) = Submodule.Quotient.mk u' := by
  rw [conformalSymplecticNormalEquiv]
  refine (LinearMap.symplecticNormalCongr_mk _ _ _ u).trans
    (congrArg _ (Subtype.ext (Subtype.ext ?_)))
  simpa using hu.symm

/-- *The isomorphism of conformal symplectic normal spaces is conformally symplectic.* The
isomorphism induced by {lean}`F` carries the line-valued form of {lean}`D₁` on the conformal
symplectic normal space of $`F \circ f` to the image of the form of {lean}`D` under the map of
contact lines $`T_{f y} M / D(f(y)) \to T_{F(f y)} M_1 / D_1(F(f(y)))` induced by $`dF`, which is
the isomorphism {name}`TauCeti.contactLineEquiv` ({name}`TauCeti.coe_contactLineEquiv`). -/
theorem conformalSymplecticNormalForm_conformalSymplecticNormalEquiv {n : ℕ∞ω}
    (hD : IsContMDiffDistribution I 1 k D) (hD₁ : IsContMDiffDistribution I₁ 1 k₁ D₁)
    (hF : ContMDiffAt I I₁ n F (f y)) (hn : 2 ≤ n) (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hFD : ∀ u ∈ D (f y), mfderiv I I₁ F (f y) u ∈ D₁ (F (f y)))
    (hFD' : ∀ᶠ z in 𝓝 (f y), ∀ v ∈ D₁ (F z), (mfderiv I I₁ F z).inverse v ∈ D z)
    (hf : MDifferentiableAt J I f y) (a b : ConformalSymplecticNormal J D f y) :
    conformalSymplecticNormalForm J D₁ (F ∘ f) y
        (conformalSymplecticNormalEquiv J D f y hD hD₁ hF hn hFx hFD hFD' hf a)
        (conformalSymplecticNormalEquiv J D f y hD hD₁ hF hn hFx hFD hFD' hf b) =
      (D (f y)).mapQ (D₁ (F (f y))) (mfderiv I I₁ F (f y)).toLinearMap hFD
        (conformalSymplecticNormalForm J D f y a b) :=
  LinearMap.IsRefl.symplecticNormalForm_symplecticNormalCongr _ _
    (distributionLeviForm_ofSubmodules_ofBijective hD hD₁ hF hn hFx hFD hFD' _) _ _ a b

/-- *Naturality is compatible with composition.* For maps $`F : M \to M_1` and $`G : M_1 \to M_2`
carrying {lean}`D` to {lean}`D₁` and {lean}`D₁` to {lean}`D₂` near {lean}`f y` and {lean}`F (f y)`,
the isomorphism of conformal symplectic normal spaces induced by $`G \circ F` is the composite of
those induced by {lean}`F` and by {lean}`G`. -/
theorem conformalSymplecticNormalEquiv_trans {n n₁ n₂ : ℕ∞ω}
    (hD : IsContMDiffDistribution I 1 k D) (hD₁ : IsContMDiffDistribution I₁ 1 k₁ D₁)
    (hD₂ : IsContMDiffDistribution I₂ 1 k₂ D₂) (hF : ContMDiffAt I I₁ n F (f y)) (hn : 2 ≤ n)
    (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hFD : ∀ u ∈ D (f y), mfderiv I I₁ F (f y) u ∈ D₁ (F (f y)))
    (hFD' : ∀ᶠ z in 𝓝 (f y), ∀ v ∈ D₁ (F z), (mfderiv I I₁ F z).inverse v ∈ D z)
    (hG : ContMDiffAt I₁ I₂ n₁ G (F (f y))) (hn₁ : 2 ≤ n₁)
    (hGx : (mfderiv I₁ I₂ G (F (f y))).IsInvertible)
    (hGD : ∀ u ∈ D₁ (F (f y)), mfderiv I₁ I₂ G (F (f y)) u ∈ D₂ (G (F (f y))))
    (hGD' : ∀ᶠ z in 𝓝 (F (f y)), ∀ v ∈ D₂ (G z), (mfderiv I₁ I₂ G z).inverse v ∈ D₁ z)
    (hGF : ContMDiffAt I I₂ n₂ (G ∘ F) (f y)) (hn₂ : 2 ≤ n₂)
    (hGFx : (mfderiv I I₂ (G ∘ F) (f y)).IsInvertible)
    (hGFD : ∀ u ∈ D (f y), mfderiv I I₂ (G ∘ F) (f y) u ∈ D₂ (G (F (f y))))
    (hGFD' : ∀ᶠ z in 𝓝 (f y), ∀ v ∈ D₂ (G (F z)), (mfderiv I I₂ (G ∘ F) z).inverse v ∈ D z)
    (hf : MDifferentiableAt J I f y) :
    (conformalSymplecticNormalEquiv J D f y hD hD₁ hF hn hFx hFD hFD' hf).trans
        (conformalSymplecticNormalEquiv J D₁ (F ∘ f) y hD₁ hD₂ hG hn₁ hGx hGD hGD'
          ((hF.mdifferentiableAt (two_pos.trans_le hn).ne').comp y hf)) =
      conformalSymplecticNormalEquiv J D f y hD hD₂ hGF hn₂ hGFx hGFD hGFD' hf := by
  ext a
  induction a using Submodule.Quotient.induction_on with
  | H u =>
    have hcomp : mfderiv I I₂ (G ∘ F) (f y) = (mfderiv I₁ I₂ G (F (f y))).comp
        (mfderiv I I₁ F (f y)) :=
      mfderiv_comp (f y) (hG.mdifferentiableAt (two_pos.trans_le hn₁).ne')
        (hF.mdifferentiableAt (two_pos.trans_le hn).ne')
    rw [LinearEquiv.trans_apply, conformalSymplecticNormalEquiv, conformalSymplecticNormalEquiv,
      conformalSymplecticNormalEquiv]
    -- The base points `G ((F ∘ f) y)` and `(G ∘ F ∘ f) y` agree only up to unfolding `∘`, which
    -- `rw` does not see through; the formula for the classes is applied in term mode instead.
    refine ((congrArg _ (LinearMap.symplecticNormalCongr_mk _ _ _ u)).trans
      (LinearMap.symplecticNormalCongr_mk _ _ _ _)).trans
      ((congrArg _ (Subtype.ext (Subtype.ext ?_))).trans
        (LinearMap.symplecticNormalCongr_mk _ _ _ u).symm)
    simp [hcomp]

/-- *The differential of a contactomorphism maps Levi orthogonals into Levi orthogonals.* Let
{lean}`F` be $`C^2` at {lean}`f y` with invertible differential, mapping {lean}`D (f y)` into
{lean}`D₁ (F (f y))`, and whose inverse differentials map {lean}`D₁` into {lean}`D` near
{lean}`f y`, and let {lean}`f` be differentiable at {lean}`y`; these are the hypotheses of
{name}`TauCeti.conformalSymplecticNormalEquiv`. Then $`dF` maps the Levi orthogonal of the tangent
image of {lean}`f` at {lean}`y` into that of $`F \circ f`. This is the map of Levi orthogonals
inducing {name}`TauCeti.conformalSymplecticNormalEquiv`. -/
theorem mfderiv_mem_leviOrthogonal {n : ℕ∞ω} (hD : IsContMDiffDistribution I 1 k D)
    (hD₁ : IsContMDiffDistribution I₁ 1 k₁ D₁) (hF : ContMDiffAt I I₁ n F (f y)) (hn : 2 ≤ n)
    (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hFD : ∀ u ∈ D (f y), mfderiv I I₁ F (f y) u ∈ D₁ (F (f y)))
    (hFD' : ∀ᶠ z in 𝓝 (f y), ∀ v ∈ D₁ (F z), (mfderiv I I₁ F z).inverse v ∈ D z)
    (hf : MDifferentiableAt J I f y) {u : TangentSpace I (f y)}
    (hu : u ∈ leviOrthogonal J D f y) :
    mfderiv I I₁ F (f y) u ∈ leviOrthogonal J D₁ (F ∘ f) y := by
  have hmap := map_ofBijective_mfderiv_eq hFx hFD hFD'.self_of_nhds
  rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal] at hu ⊢
  obtain ⟨w, hw, rfl⟩ := hu
  rw [← map_orthogonalBilin_comap_range_mfderiv hD hD₁ hF hn hFx hFD hFD' hmap hf]
  exact ⟨_, Submodule.mem_map_of_mem hw, by simp⟩

/-- *The identification of the conformal symplectic normal space of a point with the hyperplane is
natural.* If the tangent image of {lean}`f` at {lean}`y` meets {lean}`D (f y)` trivially, as it does
when {lean}`N` is a point, then so does that of $`F \circ f` with {lean}`D₁ (F (f y))`
({name}`TauCeti.disjoint_range_mfderiv_comp`). Through the identifications of the conformal
symplectic normal spaces with {lean}`D (f y)` and {lean}`D₁ (F (f y))`
({name}`TauCeti.conformalSymplecticNormalEquivOfDisjoint`), the isomorphism induced by {lean}`F` is
the differential $`dF_{f y}`. -/
theorem coe_conformalSymplecticNormalEquivOfDisjoint_conformalSymplecticNormalEquiv {n : ℕ∞ω}
    (hD : IsContMDiffDistribution I 1 k D) (hD₁ : IsContMDiffDistribution I₁ 1 k₁ D₁)
    (hF : ContMDiffAt I I₁ n F (f y)) (hn : 2 ≤ n) (hFx : (mfderiv I I₁ F (f y)).IsInvertible)
    (hFD : ∀ u ∈ D (f y), mfderiv I I₁ F (f y) u ∈ D₁ (F (f y)))
    (hFD' : ∀ᶠ z in 𝓝 (f y), ∀ v ∈ D₁ (F z), (mfderiv I I₁ F z).inverse v ∈ D z)
    (hf : MDifferentiableAt J I f y)
    (h : Disjoint (LinearMap.range (mfderiv J I f y).toLinearMap) (D (f y)))
    (a : ConformalSymplecticNormal J D f y) :
    ((conformalSymplecticNormalEquivOfDisjoint (disjoint_range_mfderiv_comp hFx hFD'.self_of_nhds
        (hF.mdifferentiableAt (two_pos.trans_le hn).ne') hf h)
        (conformalSymplecticNormalEquiv J D f y hD hD₁ hF hn hFx hFD hFD' hf a) :
          D₁ ((F ∘ f) y)) : TangentSpace I₁ ((F ∘ f) y)) =
      mfderiv I I₁ F (f y) (conformalSymplecticNormalEquivOfDisjoint h a : D (f y)) := by
  induction a using Submodule.Quotient.induction_on with
  | H u =>
    have hu : (⟨_, hFD _ (u : D (f y)).property⟩ : D₁ ((F ∘ f) y)) ∈
        ((LinearMap.range (mfderiv J I₁ (F ∘ f) y).toLinearMap).comap
          (D₁ ((F ∘ f) y)).subtype).orthogonalBilin (distributionLeviForm D₁ ((F ∘ f) y)) := by
      rw [comap_range_mfderiv_eq_bot (disjoint_range_mfderiv_comp hFx hFD'.self_of_nhds
        (hF.mdifferentiableAt (two_pos.trans_le hn).ne') hf h), Submodule.orthogonalBilin_bot]
      exact Submodule.mem_top
    rw [conformalSymplecticNormalEquiv_mk hD hD₁ hF hn hFx hFD hFD' hf u ⟨_, hu⟩ rfl]
    simp

end NaturalityInvertible

variable [FiniteDimensional ℝ E] {n : ℕ∞ω}

/-- *The form on the conformal symplectic normal space of a contact structure is
nondegenerate*: $`[u] \mapsto L_D (u, \cdot)` is injective, for any map {lean}`f`. -/
theorem IsContactDistribution.injective_conformalSymplecticNormalForm
    (hD : IsContactDistribution I n D) : Injective (conformalSymplecticNormalForm J D f y) :=
  have : FiniteDimensional ℝ (TangentSpace I (f y)) := inferInstanceAs (FiniteDimensional ℝ E)
  isAlt_distributionLeviForm.isRefl.injective_symplecticNormalForm
    (hD.bijective_distributionLeviForm (f y)).injective (hD.finrank_quotient (f y))

/-- *Vectors Levi-orthogonal to the Levi orthogonal lie in the tangent image.* For a contact
structure {lean}`D` and any map {lean}`f`, a vector of $`D_{f y}` which the Levi form pairs to zero
with every vector of the Levi orthogonal of the tangent image lies in the tangent image
$`df_y(T_y N)`. -/
theorem IsContactDistribution.mem_range_mfderiv_of_forall_mem_leviOrthogonal
    (hD : IsContactDistribution I n D) {a : D (f y)}
    (ha : ∀ l : D (f y), (l : TangentSpace I (f y)) ∈ leviOrthogonal J D f y →
      distributionLeviForm D (f y) l a = 0) :
    (a : TangentSpace I (f y)) ∈ LinearMap.range (mfderiv J I f y).toLinearMap := by
  have : FiniteDimensional ℝ (TangentSpace I (f y)) := inferInstanceAs (FiniteDimensional ℝ E)
  -- The Levi form is a nondegenerate form with values in a line, so taking orthogonals twice
  -- gives back every subspace of `D_(f y)`, here the part `W` of the tangent image in `D_(f y)`.
  set W := (LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype
  have hW := isAlt_distributionLeviForm.isRefl.orthogonalBilin_orthogonalBilin_of_injective
    (hD.bijective_distributionLeviForm (f y)).injective (hD.finrank_quotient (f y)) W
  have haW : a ∈ W := by
    rw [← hW, Submodule.mem_orthogonalBilin]
    exact fun l hl ↦ ha l ⟨l, hl, rfl⟩
  simpa [W] using haW

/-! ### Isotropic and Legendrian maps -/

section Isotropic

variable [IsManifold J 2 N]

/-- *Dimension of the conformal symplectic normal space.* Let {lean}`D` be a $`C^n` contact
structure, with $`1 \le n`, on a manifold of dimension $`2 m + 1`, and let {lean}`f` be horizontal
for {lean}`D`, of class $`C^2` at {lean}`y` and with injective differential at {lean}`y`. Then its
conformal symplectic normal space at {lean}`y` has dimension $`2 (m - \dim N)`:
$`\dim + 2 \dim N + 1 = \dim M`. -/
theorem IsHorizontalMap.finrank_conformalSymplecticNormal_add [IsManifold I (n + 1) M]
    (hD : IsContactDistribution I n D) (hn : 1 ≤ n) (hf : IsHorizontalMap J D f)
    (hfy : ContMDiffAt J I 2 f y) (hinj : Injective (mfderiv J I f y)) :
    finrank ℝ (ConformalSymplecticNormal J D f y) + 2 * finrank ℝ E' + 1 = finrank ℝ E := by
  have : FiniteDimensional ℝ (TangentSpace I (f y)) := inferInstanceAs (FiniteDimensional ℝ E)
  set W := (LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype
  have hdim : finrank ℝ (ConformalSymplecticNormal J D f y) + 2 * finrank ℝ W =
      finrank ℝ (D (f y)) :=
    LinearMap.finrank_symplecticNormal_add_two_mul_finrank
      (hD.bijective_distributionLeviForm (f y)).injective (hD.finrank_quotient (f y))
      (hf.le_orthogonalBilin hD hn hfy)
  -- The tangent image has the dimension of `N`, since the differential is injective.
  have hW : finrank ℝ W = finrank ℝ E' := by
    rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hf.range_mfderiv_le y)),
      LinearMap.finrank_range_of_inj hinj]
    exact finrank_tangentSpace y
  have := hD.finrank_add_one (f y)
  omega

/-- *The dimension of the Levi orthogonal.* For an isotropic map {lean}`f` into a contact manifold
with injective differential at {lean}`y`, the Levi orthogonal of the tangent image has dimension
$`\dim M - \dim N - 1`. -/
theorem IsHorizontalMap.finrank_leviOrthogonal_add [IsManifold I (n + 1) M]
    (hD : IsContactDistribution I n D) (hn : 1 ≤ n)
    (hf : IsHorizontalMap J D f) (hfy : ContMDiffAt J I 2 f y)
    (hinj : Injective (mfderiv J I f y)) :
    finrank ℝ (leviOrthogonal J D f y) + (finrank ℝ E' + 1) = finrank ℝ E := by
  have hcsn := hf.finrank_conformalSymplecticNormal_add hD hn hfy hinj
  set Wt := (LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype
  set B := distributionLeviForm D (f y)
  -- `W^⊥ ⧸ W` is the conformal symplectic normal space, and `W ≤ W^⊥` has dimension `dim N`.
  have h1 : finrank ℝ (leviOrthogonal J D f y) = finrank ℝ (Wt.orthogonalBilin B) :=
    Submodule.finrank_map_subtype_eq _ _
  have h2 := Submodule.finrank_quotient_add_finrank (Wt.comap (Wt.orthogonalBilin B).subtype)
  have h3 : finrank ℝ (Wt.comap (Wt.orthogonalBilin B).subtype) = finrank ℝ Wt :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hf.le_orthogonalBilin hD hn hfy))
  have h4 : finrank ℝ Wt = finrank ℝ E' := by
    rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hf.range_mfderiv_le y)),
      LinearMap.finrank_range_of_inj hinj]
    -- `TangentSpace J y` is the model space `E'` by definition.
    rfl
  -- `ConformalSymplecticNormal` and `LinearMap.SymplecticNormal` are abbreviations unfolding to
  -- this quotient.
  have h5 : finrank ℝ (ConformalSymplecticNormal J D f y) =
      finrank ℝ (Wt.orthogonalBilin B ⧸ Wt.comap (Wt.orthogonalBilin B).subtype) := rfl
  omega

/-- *Isotropic maps of maximal dimension have zero conformal symplectic normal spaces.* Let
{lean}`D` be a $`C^n` contact structure, with $`1 \le n`, on a manifold of dimension $`2 m + 1`, and
let {lean}`f` be horizontal for {lean}`D` from a manifold of dimension $`m`. If {lean}`f` is of
class $`C^2` at {lean}`y` with injective differential at {lean}`y`, its conformal symplectic normal
space at {lean}`y` is zero. -/
theorem IsHorizontalMap.subsingleton_conformalSymplecticNormal_of_two_mul_finrank_add_one
    [IsManifold I (n + 1) M] (hD : IsContactDistribution I n D) (hn : 1 ≤ n)
    (hf : IsHorizontalMap J D f) (hfy : ContMDiffAt J I 2 f y)
    (hinj : Injective (mfderiv J I f y)) (hdim : 2 * finrank ℝ E' + 1 = finrank ℝ E) :
    Subsingleton (ConformalSymplecticNormal J D f y) := by
  have := hf.finrank_conformalSymplecticNormal_add hD hn hfy hinj
  exact finrank_zero_iff (R := ℝ) |>.1 (by omega)

/-- *Legendrian immersions have zero conformal symplectic normal spaces.* -/
theorem IsLegendrianImmersion.subsingleton_conformalSymplecticNormal
    (h : IsLegendrianImmersion J D f) (y : N) :
    Subsingleton (ConformalSymplecticNormal J D f y) :=
  have : IsManifold I (1 + 1) M := .of_le (n := 2) (by norm_num)
  h.isHorizontalMap.subsingleton_conformalSymplecticNormal_of_two_mul_finrank_add_one
    h.isContactDistribution le_rfl ((h.isImmersion.contMDiff y).of_le (by simp))
    (h.isImmersion.mfderiv_injective (by simp) y) h.two_mul_finrank_add_one

/-- *Legendrian immersions are the isotropic immersions with zero conformal symplectic normal
spaces.* A smooth immersion from a nonempty manifold, horizontal for a contact structure {lean}`D`,
is a Legendrian immersion exactly when all its conformal symplectic normal spaces are zero. -/
theorem isLegendrianImmersion_iff_forall_subsingleton_conformalSymplecticNormal [Nonempty N]
    [IsManifold I (n + 1) M] (hD : IsContactDistribution I n D) (hn : 1 ≤ n)
    (hf : Manifold.IsImmersion J I ∞ f) (hfD : IsHorizontalMap J D f) :
    IsLegendrianImmersion J D f ↔ ∀ y, Subsingleton (ConformalSymplecticNormal J D f y) := by
  refine ⟨fun h ↦ h.subsingleton_conformalSymplecticNormal, fun h ↦ ?_⟩
  rw [isLegendrianImmersion_iff_finrank_le hD hn hf hfD]
  obtain ⟨y⟩ := ‹Nonempty N›
  have := hfD.finrank_conformalSymplecticNormal_add hD hn ((hf.contMDiff y).of_le (by simp))
    (hf.mfderiv_injective (by simp) y)
  rw [finrank_zero_of_subsingleton] at this
  omega

end Isotropic

/-! ### Local defining forms -/

section DefiningForm

variable (J f y) in
/-- The *symplectic form on the conformal symplectic normal space defined by a local defining form.*
If the one-form {lean}`α` has kernel $`D_{f y}` at {lean}`f y`, then $`\alpha_{f y}` identifies the
line $`T_{f y} M / D_{f y}` with $`\mathbb{R}`, and turns the Levi form on the conformal symplectic
normal space of {lean}`f` at {lean}`y` into the symplectic form
$`[u], [v] \mapsto \alpha_{f y} (L_D (u, v))`. -/
def IsContactDistribution.normalSymplecticForm (hD : IsContactDistribution I n D)
    (α : RoughForm I M ℝ 1) (hα : α.ker (f y) = D (f y)) :
    SymplecticForm (ConformalSymplecticNormal J D f y) where
  toBilinForm := (conformalSymplecticNormalForm J D f y).compr₂
    ((D (f y)).liftQ (α.eval (f y)) ((α.ker_eq_ker_eval (f y)).symm.trans hα).ge)
  isAlt x := by simp [isAlt_conformalSymplecticNormalForm.self_eq_zero x]
  nondegenerate :=
    have : FiniteDimensional ℝ (TangentSpace I (f y)) := inferInstanceAs (FiniteDimensional ℝ E)
    isAlt_distributionLeviForm.isRefl.nondegenerate_compr₂_symplecticNormalForm
      (hD.bijective_distributionLeviForm (f y)).injective (hD.finrank_quotient (f y))
      (LinearMap.ker_eq_bot.1
        (Submodule.ker_liftQ_eq_bot _ _ _ ((α.ker_eq_ker_eval (f y)).symm.trans hα).le))

/-- *The symplectic form of a defining form evaluates the Levi form.* If {lean}`w` represents
$`L_D (u, v)` in the line $`T_{f y} M / D_{f y}`, then the symplectic form of {lean}`α` sends
$`([u], [v])` to $`\alpha_{f y} (w)`. -/
theorem IsContactDistribution.normalSymplecticForm_mk (hD : IsContactDistribution I n D)
    {α : RoughForm I M ℝ 1} (hα : α.ker (f y) = D (f y))
    {u v : ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
      (distributionLeviForm D (f y))} {w : TangentSpace I (f y)}
    (hw : (D (f y)).mkQ w = distributionLeviForm D (f y) u v) :
    hD.normalSymplecticForm J f y α hα (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      α (f y) ![w] := by
  simp only [normalSymplecticForm, LinearMap.compr₂_apply, conformalSymplecticNormalForm_mk]
  rw [← hw, Submodule.mkQ_apply, Submodule.liftQ_apply, RoughForm.eval_apply]

/-- *The symplectic form of a local defining form is $`d\alpha`.* Let {lean}`D` be a $`C^n` contact
structure, with $`1 \le n`, and let the one-form {lean}`α` be differentiable at {lean}`f y` with
kernel {lean}`D` on a neighbourhood of {lean}`f y`. Then the symplectic form of {lean}`α` on the
conformal symplectic normal space of {lean}`f` at {lean}`y` is
$`[u], [v] \mapsto d\alpha_{f y} (u, v)`. -/
theorem IsContactDistribution.normalSymplecticForm_mk_eq_mextDeriv
    (hD : IsContactDistribution I n D) (hn : 1 ≤ n) {α : RoughForm I M ℝ 1}
    (hαd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α z)) (f y))
    (hDα : ∀ᶠ z in 𝓝 (f y), α.ker z = D z)
    (u v : ((LinearMap.range (mfderiv J I f y).toLinearMap).comap (D (f y)).subtype).orthogonalBilin
      (distributionLeviForm D (f y))) :
    hD.normalSymplecticForm J f y α hDα.self_of_nhds (Submodule.Quotient.mk u)
        (Submodule.Quotient.mk v) =
      mextDeriv α (f y) ![(u : D (f y)), (v : D (f y))] := by
  obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.1 hD.isContMDiffDistribution (f y)
  obtain ⟨w, hw⟩ := (D (f y)).mkQ_surjective (distributionLeviForm D (f y) u v)
  rw [hD.normalSymplecticForm_mk hDα.self_of_nhds hw]
  exact RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm (hX.of_le hn)
    (hU.mem_nhds hxU) hαd (hDα.mono fun _ h ↦ h.ge) hw

omit [FiniteDimensional ℝ E] in
/-- *The Levi orthogonal in terms of a local defining form.* Let {lean}`D` have a $`C^1` local frame
near {lean}`f y` and let the smooth one-form {lean}`α` have kernel {lean}`D` near {lean}`f y`. For a
map {lean}`f` horizontal for {lean}`D`, a vector {lean}`v` lies in the Levi orthogonal of the
tangent image of {lean}`f` at {lean}`y` exactly when $`\alpha (v) = 0` and
$`d\alpha (df_y w, v) = 0` for every $`w \in T_y N`. -/
theorem mem_leviOrthogonal_iff_of_ker_eq {k : ℕ} (hD : IsContMDiffDistribution I 1 k D)
    (hf : IsHorizontalMap J D f) {α : SmoothForm I M ℝ 1}
    (hα : ∀ᶠ z in 𝓝 (f y), RoughForm.ker α.val z = D z) {v : TangentSpace I (f y)} :
    v ∈ leviOrthogonal J D f y ↔ α.val (f y) ![v] = 0 ∧
      ∀ w : TangentSpace J y, mextDeriv α.val (f y) ![mfderiv J I f y w, v] = 0 := by
  obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.1 hD (f y)
  have hαd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α.val z)) (f y) :=
    α.contMDiff.mdifferentiableAt (by simp)
  have hDα : ∀ᶠ z in 𝓝 (f y), D z ≤ RoughForm.ker α.val z := hα.mono fun _ h ↦ h.ge
  have hker : ∀ u : TangentSpace I (f y), u ∈ D (f y) ↔ α.val (f y) ![u] = 0 := fun u ↦ by
    rw [← hα.self_of_nhds, RoughForm.mem_ker]
  -- The Levi form vanishes on a pair of vectors of `D` exactly when `dα` does.
  have hL : ∀ u w : D (f y), distributionLeviForm D (f y) u w = 0 ↔
      mextDeriv α.val (f y) ![(u : TangentSpace I (f y)), (w : TangentSpace I (f y))] = 0 := by
    intro u w
    obtain ⟨w', hw'⟩ := (D (f y)).mkQ_surjective (distributionLeviForm D (f y) u w)
    rw [← RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm hX (hU.mem_nhds hxU) hαd
      hDα hw', ← hw', ← hker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [mem_leviOrthogonal_iff]
  constructor
  · rintro ⟨hvD, hv⟩
    refine ⟨(hker v).1 hvD, fun w ↦ ?_⟩
    exact (hL ⟨_, hf.range_mfderiv_le y ⟨w, rfl⟩⟩ ⟨v, hvD⟩).1 (hv _ ⟨w, rfl⟩)
  · rintro ⟨hv₀, hv⟩
    refine ⟨(hker v).2 hv₀, fun w ⟨w₀, hw₀⟩ ↦ ?_⟩
    refine (hL w ⟨v, _⟩).2 ?_
    rw [← hw₀]
    exact hv w₀

omit [FiniteDimensional ℝ E] in
/-- *The Levi orthogonal in terms of a local defining form and a basis.* If the smooth one-form
{lean}`α` has kernel {lean}`D` near {lean}`f y`, then {lean}`v` lies in the Levi orthogonal of the
tangent image of a horizontal map {lean}`f` at {lean}`y` exactly when $`\alpha (v) = 0` and
$`d\alpha (df_y (b(i)), v) = 0` for every member of a basis {lean}`b` of $`T_y N`. -/
theorem mem_leviOrthogonal_iff_of_basis {k : ℕ} (hD : IsContMDiffDistribution I 1 k D)
    (hf : IsHorizontalMap J D f) {α : SmoothForm I M ℝ 1}
    (hα : ∀ᶠ z in 𝓝 (f y), RoughForm.ker α.val z = D z) {ι : Type*}
    (b : Module.Basis ι ℝ (TangentSpace J y)) {v : TangentSpace I (f y)} :
    v ∈ leviOrthogonal J D f y ↔ α.val (f y) ![v] = 0 ∧
      ∀ i, mextDeriv α.val (f y) ![mfderiv J I f y (b i), v] = 0 := by
  rw [mem_leviOrthogonal_iff_of_ker_eq hD hf hα]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ h (b i), fun h w ↦ ?_⟩
  -- `w ↦ dα (df_y w, v)` is linear and vanishes on the basis `b`.
  let L : TangentSpace J y →ₗ[ℝ] ℝ :=
    (((mextDeriv α.val (f y)).toContinuousMultilinearMap.toContinuousLinearMap
      ![0, v] 0).comp (mfderiv J I f y) : TangentSpace J y →L[ℝ] ℝ)
  have hL (w : TangentSpace J y) : L w = mextDeriv α.val (f y) ![mfderiv J I f y w, v] := by
    simp only [L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
    exact congrArg _ (by simp [funext_iff, Fin.forall_fin_two])
  have hL0 : L = 0 := b.ext fun i ↦ by rw [hL, LinearMap.zero_apply]; exact h i
  rw [← hL, hL0, LinearMap.zero_apply]

/-- *Transition law.* Multiplying a defining form {lean}`α` by a function {lean}`g` not vanishing at
{lean}`f y` multiplies its symplectic form on the conformal symplectic normal space by
{lean}`g (f y)`. -/
theorem IsContactDistribution.normalSymplecticForm_fun_smul (hD : IsContactDistribution I n D)
    {α : RoughForm I M ℝ 1} (hα : α.ker (f y) = D (f y)) {g : M → ℝ} (hg : g (f y) ≠ 0) :
    hD.normalSymplecticForm J f y (fun z ↦ g z • α z) (by rw [RoughForm.ker_fun_smul hg, hα]) =
      (hD.normalSymplecticForm J f y α hα).rescale (g (f y)) hg := by
  apply SymplecticForm.toBilinForm_injective
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  induction a using Submodule.Quotient.induction_on with
  | H u =>
    induction b using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨w, hw⟩ := (D (f y)).mkQ_surjective (distributionLeviForm D (f y) u v)
      have h₁ := hD.normalSymplecticForm_mk (J := J) (by rw [RoughForm.ker_fun_smul hg, hα]) hw
      have h₂ := hD.normalSymplecticForm_mk (J := J) hα hw
      beta_reduce at h₁ h₂
      rw [SymplecticForm.rescale_toBilinForm, LinearMap.smul_apply, LinearMap.smul_apply, h₁, h₂,
        _root_.smul_apply]

end DefiningForm

end TauCeti
