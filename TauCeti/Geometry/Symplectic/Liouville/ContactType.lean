/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Manifold.VectorField.Transverse
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Hypersurfaces of contact type

Let $`\omega` be a two-form on a manifold $`M` and let $`\iota : S \to M` be a map, typically the
inclusion of an embedded hypersurface. The hypersurface is of *contact type* when some Liouville
vector field ($`L_Z \omega = \omega`) defined near it is transverse to it, and of *restricted
contact type* when such a field exists on all of $`M`. These are the hypersurfaces whose
characteristic foliations are preserved, up to conjugation, by the flow of $`Z`, which is how
existence of closed characteristics on them is deduced from almost existence.

The definitions are predicates on an arbitrary map $`\iota` and an arbitrary two-form $`\omega`:
they do not require $`\iota` to be an immersion, an embedding or of codimension one, nor $`\omega`
to be nondegenerate. They are the standard notions when $`\iota` is the inclusion of a
$`C^1`-embedded hypersurface of a symplectic manifold. Otherwise transversality can degenerate: for
a constant map, or where $`\iota` is not differentiable for the atlas of $`S` (so that
{name}`mfderiv` takes its junk value $`0`), it only asks that $`Z` does not vanish along $`\iota`,
and for $`\omega = 0` every map along which some smooth vector field is nowhere tangent is of
restricted contact type with primitive $`0`.

For a closed $`\omega`, a Liouville vector field $`Z` is the same as a primitive
$`\alpha = \iota_Z \omega` of $`\omega`
({name}`TauCeti.isLiouvilleVectorField_iff_mextDeriv_interior_eq`), and when $`\omega` is
nondegenerate the primitive determines the field. The definitions below keep the primitive explicit:

* {forward}`TauCeti.IsContactType` applied to J ω α ι: on some open neighbourhood $`U` of the image
  of $`\iota`, $`d\alpha = \omega`, and some vector field $`Z`, smooth on $`U` and satisfying
  $`\iota_Z \omega = \alpha` on $`U`, is transverse along $`\iota`;
* {forward}`TauCeti.IsRestrictedContactType` applied to J ω α ι: $`d\alpha = \omega` on $`M`, and
  some smooth vector field $`Z` on $`M` with $`\iota_Z \omega = \alpha` is transverse along
  $`\iota`.

The primitive is part of the data because a Liouville vector field need not be the Liouville field
of a given primitive: on the plane, $`x \partial_x + \partial_y` is a Liouville vector field of
$`d(x\,dy)` whose primitive is $`x\,dy - dx`, not $`x\,dy`
({name}`Prod.curryLeft_extDeriv_realPlaneXDy_ne`).

A hypersurface of restricted contact type is of contact type, with the same primitive
({forward}`TauCeti.IsRestrictedContactType.isContactType`). For a closed $`C^1` form $`\omega`, a
hypersurface is of restricted contact type for some primitive exactly when some smooth Liouville
vector field of $`\omega` is transverse along it
({forward}`TauCeti.exists_isRestrictedContactType_iff`), which is the definition of McDuff and
Salamon. The basic example is the unit cosphere bundle of a Riemannian manifold, with the primitive
$`-\lambda` of the canonical symplectic form of the cotangent bundle
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.ContactType")}`TauCeti.CotangentBundle.isRestrictedContactType_cosphereBundle`).

A hypersurface of contact type is a contact manifold: if $`\omega` is nondegenerate and $`\iota` is
an immersion of codimension one of contact type for $`\omega` with primitive $`\alpha`, then
$`\iota^* \alpha` is a contact form ({forward}`TauCeti.IsContactType.isContactForm_mpullback`). At a
point $`\iota s` the image $`W` of the differential of $`\iota` is a hyperplane and $`Z` lies
outside it. The covector $`\alpha = \iota_Z \omega` cannot vanish on $`W`, since it vanishes on $`Z`
and $`\omega` is nondegenerate. A vector of $`W \cap \ker \alpha` that is $`\omega`-orthogonal to
$`W \cap \ker \alpha` is also $`\omega`-orthogonal to $`Z`, hence to all of $`\ker \alpha`, so it is
a multiple of $`Z` lying in $`W` and therefore zero. The pointwise version
({forward}`TauCeti.isContactFormAt_mpullback`) only uses the data at a single point, and the global
version ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isContactForm_mpullback_of_interior_eq`)
only uses, along $`\iota`, transverse vectors contracting $`\omega` to $`\alpha`, with no smoothness
assumed of them.

## Main definitions

* {forward}`TauCeti.IsContactType`: contact type, with an explicit primitive near the hypersurface.
* {forward}`TauCeti.IsRestrictedContactType`: restricted contact type, with an explicit global
  primitive.

## Main results

* {forward}`TauCeti.IsRestrictedContactType.isContactType`: restricted contact type implies contact
  type.
* {forward}`TauCeti.exists_isRestrictedContactType_iff`: the characterization by transverse
  Liouville vector fields.
* {forward}`TauCeti.isRestrictedContactType_neg_iff_of_mextDeriv_eq_neg`: restricted contact type
  for the primitive $`-\theta` of $`\sigma = -d\theta`, through the vector fields $`Z` with
  $`\iota_Z \sigma = -\theta`.
* {forward}`TauCeti.isContactFormAt_mpullback`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isContactForm_mpullback_of_interior_eq`,
  {forward}`TauCeti.IsContactType.isContactForm_mpullback`: the primitive restricts to a contact
  form on a hypersurface of contact type.
* {forward}`TauCeti.isContactForm_mpullback_neg_of_mextDeriv_eq_neg`: for $`\sigma = -d\theta`, the
  boundary form $`-\theta|_S` of a hypersurface transverse to a vector field $`Z` with
  $`\iota_Z \sigma = -\theta` is a contact form.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (hypersurfaces of contact type).
* H. Hofer, E. Zehnder, _Symplectic Invariants and Hamiltonian Dynamics_, Birkhäuser, 1994,
  Chapter 4.
-/

public section

open Bundle Module Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {ω : RoughForm I M ℝ 2} {α : RoughForm I M ℝ 1} {ι : S → M}

variable (J) in
/-- A map $`\iota : S \to M`, typically an embedded hypersurface, is *of contact type* for the
two-form {lean}`ω`, with primitive {lean}`α`, when on some open neighbourhood $`U` of the image of
{lean}`ι` the one-form {lean}`α` is a primitive of {lean}`ω`, $`d\alpha = \omega`, and some vector
field $`Z`, smooth on $`U` and satisfying $`\iota_Z \omega = \alpha` on $`U`, is transverse along
{lean}`ι`. When {lean}`ω` is smooth, such a $`Z` is a Liouville vector field of {lean}`ω` on $`U`.

Neither {lean}`ι` being a codimension-one embedding nor {lean}`ω` being symplectic is part of the
definition; these are the hypotheses under which this is the standard notion (and under which
{lean}`α` restricts to a contact form on {lean}`S`). In general transversality degenerates to
$`Z \ne 0` along {lean}`ι` where {lean}`ι` is constant or not differentiable for the atlas of
{lean}`S`. -/
def IsContactType (ω : RoughForm I M ℝ 2) (α : RoughForm I M ℝ 1) (ι : S → M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ range ι ⊆ U ∧ (∀ x ∈ U, mextDeriv α x = ω x) ∧
    ∃ Z : (x : M) → TangentSpace I x, ContMDiffOn I I.tangent (⊤ : ℕ∞) (T% Z) U ∧
      (∀ x ∈ U, ω.interior Z x = α x) ∧ IsTransverseAlong J Z ι

variable (J) in
/-- A map $`\iota : S \to M`, typically an embedded hypersurface, is *of restricted contact type*
for the two-form {lean}`ω`, with primitive {lean}`α`, when {lean}`α` is a primitive of {lean}`ω` on
all of {lean}`M`, $`d\alpha = \omega`, and some smooth vector field $`Z` on {lean}`M` with
$`\iota_Z \omega = \alpha` is transverse along {lean}`ι`. For a closed $`C^1` form {lean}`ω`, such a
$`Z` is a Liouville vector field of {lean}`ω`
({forward}`TauCeti.exists_isRestrictedContactType_iff`).

As for {name}`TauCeti.IsContactType`, {lean}`ι` need not be a codimension-one embedding nor
{lean}`ω` symplectic: these are the hypotheses under which this is the standard notion, and
otherwise transversality can degenerate to $`Z \ne 0` along {lean}`ι` (for $`\omega = 0` any map
along which some smooth vector field is nowhere tangent qualifies, with primitive $`0`). -/
def IsRestrictedContactType (ω : RoughForm I M ℝ 2) (α : RoughForm I M ℝ 1) (ι : S → M) : Prop :=
  mextDeriv α = ω ∧ ∃ Z : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) ∧
    ω.interior Z = α ∧ IsTransverseAlong J Z ι

/-- The defining characterization of contact type. -/
theorem isContactType_iff :
    IsContactType J ω α ι ↔ ∃ U : Set M, IsOpen U ∧ range ι ⊆ U ∧
      (∀ x ∈ U, mextDeriv α x = ω x) ∧ ∃ Z : (x : M) → TangentSpace I x,
        ContMDiffOn I I.tangent (⊤ : ℕ∞) (T% Z) U ∧ (∀ x ∈ U, ω.interior Z x = α x) ∧
          IsTransverseAlong J Z ι :=
  Iff.rfl

/-- The defining characterization of restricted contact type. -/
theorem isRestrictedContactType_iff :
    IsRestrictedContactType J ω α ι ↔ mextDeriv α = ω ∧ ∃ Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) ∧ ω.interior Z = α ∧ IsTransverseAlong J Z ι :=
  Iff.rfl

/-- *Restricted contact type in the convention $`\sigma = -d\theta`.* If $`d\theta = -\sigma`, a map
{lean}`ι` is of restricted contact type for {lean}`σ` with primitive $`-\theta`, the primitive
$`\theta_D` of the convention $`\sigma = d\theta_D`, exactly when some smooth vector field $`Z` with
$`\iota_Z \sigma = -\theta` is transverse along {lean}`ι`. Such a $`Z` is the Liouville field of
{lean}`θ` in the convention $`\sigma = -d\theta`. -/
theorem isRestrictedContactType_neg_iff_of_mextDeriv_eq_neg {σ : RoughForm I M ℝ 2}
    {θ : RoughForm I M ℝ 1} (hθ : mextDeriv θ = -σ) :
    IsRestrictedContactType J σ (-θ) ι ↔ ∃ Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) ∧ σ.interior Z = -θ ∧ IsTransverseAlong J Z ι := by
  rw [isRestrictedContactType_iff, mextDeriv_neg, hθ, neg_neg]
  exact and_iff_right rfl

namespace IsRestrictedContactType

/-- The primitive of a hypersurface of restricted contact type is a primitive: $`d\alpha = \omega`.
-/
theorem mextDeriv_eq (h : IsRestrictedContactType J ω α ι) : mextDeriv α = ω :=
  h.1

/-- *Restricted contact type implies contact type*, with the same primitive: take the whole
manifold as the neighbourhood of the hypersurface. -/
theorem isContactType (h : IsRestrictedContactType J ω α ι) : IsContactType J ω α ι := by
  obtain ⟨hα, Z, hZ, hZα, hZι⟩ := h
  exact ⟨univ, isOpen_univ, subset_univ _, fun x _ ↦ congrFun hα x, Z, hZ.contMDiffOn,
    fun x _ ↦ congrFun hZα x, hZι⟩

end IsRestrictedContactType

/-- *Restricted contact type through Liouville vector fields.* For a closed $`C^1` two-form
{lean}`ω`, a map {lean}`ι` is of restricted contact type for some primitive of {lean}`ω` exactly
when some smooth Liouville vector field $`Z` of {lean}`ω` on {lean}`M` is transverse along
{lean}`ι`; the primitive is then $`\iota_Z \omega`. -/
theorem exists_isRestrictedContactType_iff (hω : IsSmoothForm I 1 ω) (hdω : mextDeriv ω = 0) :
    (∃ α, IsRestrictedContactType J ω α ι) ↔
      ∃ Z : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) ∧
        IsLiouvilleVectorField ω Z ∧ IsTransverseAlong J Z ι := by
  have hω' := hω.contMDiff.mdifferentiable one_ne_zero
  constructor
  · rintro ⟨α, hdα, Z, hZ, hZα, hZι⟩
    refine ⟨Z, hZ, ?_, hZι⟩
    rw [isLiouvilleVectorField_iff_mextDeriv_interior_eq hω' (hZ.mdifferentiable (by simp)) hdω,
      hZα, hdα]
  · rintro ⟨Z, hZ, hZω, hZι⟩
    exact ⟨ω.interior Z,
      (isLiouvilleVectorField_iff_mextDeriv_interior_eq hω' (hZ.mdifferentiable (by simp))
        hdω).1 hZω, Z, hZ, rfl, hZι⟩

/-! ### The contact form of a hypersurface of contact type -/

/-- *The primitive restricts to a contact form on a transverse hypersurface*, pointwise. Let
$`\iota : S \to M` be $`C^2` at {lean}`s`, with injective differential there, from a manifold of one
dimension less. Let {lean}`ω` be nondegenerate at {lean}`ι s`, let {lean}`α` be a $`C^1` primitive
of {lean}`ω` at {lean}`ι s`, and let {lean}`z` be a tangent vector at {lean}`ι s`, outside the image
of the differential of {lean}`ι`, with $`\iota_z \omega = \alpha`. Then the pullback
$`\iota^* \alpha` is a contact form at {lean}`s`. -/
theorem isContactFormAt_mpullback [IsManifold I 2 M] [IsManifold J 2 S] {s : S}
    (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hι : ContMDiffAt J I 2 ι s) (hιs : Function.Injective (mfderiv J I ι s))
    (hω : ∀ v : TangentSpace I (ι s), (∀ w, ω (ι s) ![v, w] = 0) → v = 0)
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (ι s))
    (hdα : mextDeriv α (ι s) = ω (ι s)) {z : TangentSpace I (ι s)}
    (hz : z ∉ (mfderiv J I ι s).range) (hzα : ∀ v, ω (ι s) ![z, v] = α (ι s) ![v]) :
    IsContactFormAt (mpullback J I ι α) s := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨B, hBω⟩ : ∃ B : LinearMap.BilinForm ℝ (TangentSpace I (ι s)),
      ∀ v w, B v w = ω (ι s) ![v, w] :=
    ⟨(ω (ι s)).toMultilinearMap.toBilinMap, fun _ _ ↦ MultilinearMap.toBilinMap_apply _ _ _⟩
  have hB : B.IsAlt := fun v ↦ by
    rw [hBω]
    exact (ω (ι s)).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl Fin.zero_ne_one
  let L : TangentSpace J s →ₗ[ℝ] TangentSpace I (ι s) := mfderiv J I ι s
  have : FiniteDimensional ℝ (TangentSpace J s) := Module.Finite.of_injective L hιs
  have hLz : LinearMap.range L ⊔ ℝ ∙ z = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Submodule.finrank_sup_span_singleton hz, LinearMap.finrank_range_of_inj hιs]
    exact hdim
  obtain ⟨hne, hnd⟩ := (Module.Dual.isContact_iff_of_isRefl (B := B.compl₁₂ L L)
    fun x y hxy ↦ hB.isRefl (L x) (L y) hxy).1
    (Module.Dual.isContact_comp_compl₁₂ hB (fun v hv ↦ hω v fun w ↦ hBω v w ▸ hv w) hιs hz hLz)
  simp only [L, LinearMap.comp_apply, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe, hBω,
    hzα, ne_eq, LinearMap.ext_iff, LinearMap.zero_apply, not_forall] at hne hnd
  -- Evaluate the pullback and its exterior derivative through the differential of `ι`.
  have h₁ (u : TangentSpace J s) :
      mpullback J I ι α s ![u] = α (ι s) ![mfderiv J I ι s u] := by
    rw [mpullback_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  have h₂ (u w : TangentSpace J s) : mextDeriv (mpullback J I ι α) s ![u, w] =
      ω (ι s) ![mfderiv J I ι s u, mfderiv J I ι s w] := by
    rw [← mpullback_mextDeriv_at hι hα, mpullback_apply, hdα]
    congr 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨u₀, hu₀⟩ := hne
  refine ⟨fun h0 ↦ hu₀ ?_, fun u hu huw ↦ hnd u ?_ fun w hw ↦ ?_⟩
  · rw [← h₁, h0, FunLike.coe_zero, Pi.zero_apply]
  · rwa [RoughForm.mem_ker, h₁] at hu
  · rw [← h₂]
    exact huw w (by rwa [RoughForm.mem_ker, h₁])

/-- *The primitive restricts to a contact form on a hypersurface transverse to a Liouville field.*
Let $`\iota : S \to M` be a smooth map with injective differentials, from a manifold of one
dimension less, and let {lean}`σ` be a nondegenerate two-form with a primitive {lean}`α`,
$`d\alpha = \sigma` along {lean}`ι`. If at each $`s` some tangent vector $`z(s)` at $`\iota s`,
outside the image of the differential of {lean}`ι`, satisfies $`\iota_{z s} \sigma = \alpha`, such
as the value of a transverse Liouville field, then the pullback $`\iota^* \alpha` is a contact form
on {lean}`S`. -/
theorem SmoothTwoForm.IsNondegenerate.isContactForm_mpullback_of_interior_eq
    [IsManifold I (⊤ : ℕ∞) M] [IsManifold J 2 S] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : SmoothForm I M ℝ 1} (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hdα : ∀ s, mextDeriv α.val (ι s) = σ.val (ι s)) {z : (s : S) → TangentSpace I (ι s)}
    (hz : ∀ s, z s ∉ (mfderiv J I ι s).range)
    (hzα : ∀ s v, σ.val (ι s) ![z s, v] = α.val (ι s) ![v]) :
    (SmoothForm.mpullback ι hι α).IsContactForm := by
  refine SmoothForm.isContactForm_iff_forall_isContactFormAt.2 fun s ↦ ?_
  rw [SmoothForm.coe_mpullback]
  refine isContactFormAt_mpullback hdim ((hι s).of_le (by simp)) (hιs s) (fun v hv ↦ ?_)
    ((α.contMDiff (ι s)).of_le (by simp)) (hdα s) (hz s) (hzα s)
  exact (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hσ) _ v fun w ↦ by
    simpa [SmoothBundleForm.eval₂_apply] using hv w

/-- *Hypersurfaces of contact type carry contact forms.* If a smooth map $`\iota : S \to M` with
injective differentials, from a manifold of one dimension less, is of contact type for a
nondegenerate two-form {lean}`σ`, with primitive {lean}`α`, then the pullback $`\iota^* \alpha` is a
contact form on {lean}`S`. -/
theorem IsContactType.isContactForm_mpullback [IsManifold I (⊤ : ℕ∞) M] [IsManifold J 2 S]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : SmoothForm I M ℝ 1} (h : IsContactType J σ.val α.val ι) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    (SmoothForm.mpullback ι hι α).IsContactForm := by
  obtain ⟨U, -, hιU, hdα, Z, -, hZα, hZι⟩ := h
  have hs (s : S) : ι s ∈ U := hιU (mem_range_self s)
  refine hσ.isContactForm_mpullback_of_interior_eq hι hιs hdim (fun s ↦ hdα _ (hs s))
    (isTransverseAlong_iff.1 hZι) fun s v ↦ ?_
  simpa only [RoughForm.interior_apply] using congrArg (fun a ↦ a ![v]) (hZα _ (hs s))

/-- *The boundary contact form in the convention $`\sigma = -d\theta`.* Let {lean}`σ` be a
nondegenerate two-form with $`\sigma = -d\theta`, let {lean}`Z` be a smooth vector field with
$`\iota_Z \sigma = -\theta`, and let $`\iota : S \to M` be a smooth immersion, transverse to
{lean}`Z`, of a manifold of one dimension less. Then the boundary form
$`\alpha = \iota^* (-\theta)`, which is $`\iota^* \theta_D` for the primitive $`\theta_D = -\theta`
of the convention $`\sigma = d\theta_D`, is a contact form. The restriction
$`\iota^* \theta = -\alpha` is then a contact form too, by
{name}`TauCeti.SmoothForm.isContactForm_neg_iff`, with Reeb field $`-R_{\alpha}`, by
{name (scope := "TauCeti.Geometry.Contact.Reeb")}`TauCeti.SmoothForm.IsContactForm.reebVectorField_neg`.
-/
theorem isContactForm_mpullback_neg_of_mextDeriv_eq_neg [IsManifold I (⊤ : ℕ∞) M]
    [IsManifold J 2 S] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {θ : SmoothForm I M ℝ 1}
    (hθ : mextDeriv θ.val = -σ.val) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z)) (hZθ : RoughForm.interior Z σ.val = -θ.val)
    (hZι : IsTransverseAlong J Z ι) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    (SmoothForm.mpullback ι hι (-θ)).IsContactForm := by
  have hct : IsRestrictedContactType J σ.val (-θ).val ι := by
    rw [NegMemClass.coe_neg]
    exact (isRestrictedContactType_neg_iff_of_mextDeriv_eq_neg hθ).2 ⟨Z, hZ, hZθ, hZι⟩
  exact hct.isContactType.isContactForm_mpullback hσ hι hιs hdim

end TauCeti
