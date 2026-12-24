/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Groupoid.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit directions and levels of a symplectic groupoid action

Let $`\Gamma \rightrightarrows M` be a Lie groupoid, with source $`s`, target $`t` and unit $`u`,
carrying a multiplicative two-form $`\Omega` ({name}`TauCeti.SmoothTwoForm.IsMultiplicative`), and
let it act smoothly on a manifold $`X` along the moment map $`\mu : X \to M`, preserving a two-form
$`\sigma` in the sense that $`\sigma` is multiplicative for the action
({name}`TauCeti.SmoothTwoForm.IsMultiplicativeAction`), as for a symplectic action of a symplectic
groupoid ({name}`TauCeti.SmoothTwoForm.IsSymplecticGroupoidAction`). The infinitesimal action
$`a \mapsto a_X(x)` of the Lie algebroid at $`\mu(x)`
({name}`TauCeti.IsLieGroupoidAction.infinitesimalAction`) differentiates the orbit map
$`g \mapsto g \cdot x` on the source fibre $`s^{-1}(\mu x)` at the unit $`1_{\mu x}`, whose tangent
space there is the fibre $`\ker ds` of the Lie algebroid. This file proves:

* *The infinitesimal moment identity.* For $`a` tangent to the source fibre at the unit and every
  $`w \in T_x X`,

  $`\sigma(a_X(x), w) = \Omega(a, du(d\mu(w)))`

  ({forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.eval₂_infinitesimalAction`). This only
  uses the multiplicativity
  $`\operatorname{act}^* \sigma = \operatorname{pr}_{\Gamma}^* \Omega + \operatorname{pr}_X^* \sigma`,
  at the point $`(1_{\mu x}, x)` of the action domain: $`a` is the velocity of the family
  $`g \mapsto (g, x)`, which acts as the orbit map, and $`w` is the velocity of
  $`z \mapsto (1_{\mu z}, z)`, which acts as the identity. Writing
  $`\sigma_{\Omega}(a) = -\Omega(a, du(\cdot))` for the identification of the Lie algebroid with the
  cotangent algebroid of the base, it reads $`\iota_{a_X} \sigma = -\mu^* \sigma_{\Omega}(a)`.
* *The level is the orthogonal of the orbit.* When $`\Omega` is nondegenerate, a vector
  $`w \in T_x X` is $`\sigma`-orthogonal to every orbit direction $`a_X(x)` exactly when
  $`d\mu(w) = 0`
  ({forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.forall_eval₂_infinitesimalAction_eq_zero_iff`).
  Indeed, by the identity this says that $`du(d\mu(w))` is $`\Omega`-orthogonal to $`\ker ds`, that
  is, lies in $`\ker dt`
  ({name}`TauCeti.SmoothTwoForm.IsMultiplicative.ker_mfderiv_target_eq_orthogonal`), and
  $`dt \circ du` is the identity. So, when $`\sigma` is nondegenerate too, $`\ker d\mu_x` is the
  $`\sigma`-orthogonal of the orbit directions and the orbit directions are the $`\sigma`-orthogonal
  of $`\ker d\mu_x`
  ({forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.ker_mfderiv_eq_orthogonal_range`,
  {forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.orthogonal_ker_mfderiv`).
* *The kernel of the restricted form.* Hence, at a point $`x` of the level $`Z = \mu^{-1}(\xi)` of a
  regular value $`\xi`, whose tangent space is $`\ker d\mu_x`, the kernel of the restriction of
  $`\sigma` to $`T_x Z` is the space of orbit directions of the isotropy algebra, the vectors
  $`a_X(x)` with $`\operatorname{dt}(a) = 0`:

  $`\ker d\mu_x \cap (\ker d\mu_x)^{\sigma} = \{a_X(x) \mid ds(a) = 0, dt(a) = 0\}`

  ({forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.ker_inf_orthogonal_ker`). The vectors $`a`
  tangent to the source fibre at the unit with $`\operatorname{dt}(a) = 0` form the tangent space of
  the isotropy group $`\Gamma_{\xi}`
  ({name (scope := "TauCeti.Geometry.Manifold.Groupoid.Isotropy.Basic")}`TauCeti.IsLieGroupoid.range_mfderiv_isotropyToSourceFiber`),
  so this kernel is spanned by the directions of the orbit of $`x` under $`\Gamma_{\xi}`. When
  $`\Gamma_{\xi}` acts freely and properly on $`Z`, these are the vertical vectors of the quotient
  map $`Z \to Z / \Gamma_{\xi}`, which is the condition for the restricted form to descend to the
  isotropy quotient; the quotient is not constructed here.

The image of $`a_X(x)` under $`d\mu` is the anchor $`\operatorname{dt}(a)` of $`a`
({name}`TauCeti.IsLieGroupoidAction.mfderiv_infinitesimalAction`), so the orbit directions in
$`\ker d\mu_x` are those of the isotropy algebra.

For the cotangent groupoid $`T^*G \rightrightarrows \mathfrak{g}^*` acting through a Hamiltonian
$`G`-action
({name (scope := "TauCeti.Geometry.Symplectic.Groupoid.Hamiltonian")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSymplecticGroupoidAction`),
the isotropy group at $`\xi` is the coadjoint stabilizer $`G_{\xi}`, and the kernel statement is the
groupoid form of the classical $`\ker(\sigma|_Z) = \mathfrak{g}_{\xi} \cdot x` of Marsden–Weinstein
reduction; the identification of the two infinitesimal actions is not made in this file.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.eval₂_infinitesimalAction`: the
  infinitesimal moment identity $`\sigma(a_X(x), w) = \Omega(a, du(d\mu(w)))`.
* {forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.forall_eval₂_infinitesimalAction_eq_zero_iff`,
  {forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.ker_mfderiv_eq_orthogonal_range`,
  {forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.orthogonal_ker_mfderiv`: the
  $`\sigma`-orthogonal of the orbit directions at $`x` is $`\ker d\mu_x`, and conversely.
* {forward}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.ker_inf_orthogonal_ker`: the kernel of the
  restriction of $`\sigma` to $`\ker d\mu_x` is the space of orbit directions of the isotropy
  algebra.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, _Lectures on Poisson Geometry_, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Section 14.4 (Proposition 14.45 and the
  reduction of symplectic groupoid actions).
* K. Mikami and A. Weinstein, _Moments and reduction for symplectic groupoids_, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Function Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  {Ω : SmoothTwoForm J (Quiver.Total C)} {σ : SmoothTwoForm K X} {μ : X → C}
  [GroupoidAction C μ] [IsLieGroupoidAction I J K μ]

/-! ### Two families through $`(1_{\mu x}, x)` in the action domain -/

/-- Along a family {lean}`φ` into the action domain that is differentiable at {lean}`y`, the
differentials of the action map and of the projections $`pr_{\Gamma}` and $`pr_X` at {lean}`φ y`,
applied to the velocity $`d\varphi(v)`, are the differentials at {lean}`y` of their composites with
{lean}`φ`. -/
private theorem mfderiv_actionDomain_comp {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    (φ : M → {q : Quiver.Total C × X // q.1.left = μ q.2}) (y : M)
    (hφ :
      letI := IsLieGroupoid.actionDomainChartedSpace I J
        (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
      MDifferentiableAt IM 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ y)
    (v : TangentSpace IM y) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
        (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
          GroupoidAction.act q.val.1 q.val.2 q.property) (φ y)
        (mfderiv IM 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ y v) =
      mfderiv IM K (fun z ↦ GroupoidAction.act (φ z).val.1 (φ z).val.2 (φ z).property) y v ∧
    mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) J
        (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1) (φ y)
        (mfderiv IM 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ y v) =
      mfderiv IM J (fun z ↦ (φ z).val.1) y v ∧
    mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
        (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2) (φ y)
        (mfderiv IM 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ y v) =
      mfderiv IM K (fun z ↦ (φ z).val.2) y v := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have hact := ((IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ))
    (φ y)).mdifferentiableAt (by simp)
  have hpr₁ := ((IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hμ).contMDiff.fst
    (φ y)).mdifferentiableAt (by simp)
  have hpr₂ := ((IsLieGroupoid.isSubmersion_snd_actionDomain I J hμ).contMDiff
    (φ y)).mdifferentiableAt (by simp)
  exact ⟨(mfderiv_comp_apply y hact hφ v).symm, (mfderiv_comp_apply y hpr₁ hφ v).symm,
    (mfderiv_comp_apply y hpr₂ hφ v).symm⟩

/-- The velocity at the unit of the family $`g \mapsto (g, x)` on the source fibre $`s^{-1}(\mu x)`
is a tangent vector of the action domain at $`(1_{\mu x}, x)` with projections $`a` and $`0`, which
the action map carries to the differential of the orbit map $`g \mapsto g \cdot x` at $`a`. -/
private theorem exists_mfderiv_act_eq_mfderiv_orbit (x : X)
    (v : letI := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩ : {g : Quiver.Total C // g.left = μ x})) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
    ∃ ξ : TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
        (⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ : {q : Quiver.Total C × X // q.1.left = μ q.2}),
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
            GroupoidAction.act q.val.1 q.val.2 q.property) ⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ ξ =
        mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) K
          (fun g : {g : Quiver.Total C // g.left = μ x} ↦ GroupoidAction.act g.val x g.property)
          ⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩ v ∧
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) J
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1)
          ⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ ξ =
        mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val
          (⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩ : {g : Quiver.Total C // g.left = μ x}) v ∧
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2)
          ⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ ξ = 0 := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  let := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
  let g₀ : {g : Quiver.Total C // g.left = μ x} := ⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩
  let φ : {g : Quiver.Total C // g.left = μ x} → {q : Quiver.Total C × X // q.1.left = μ q.2} :=
    fun g ↦ ⟨(g.val, x), g.property⟩
  have hφ := ((IsLieGroupoid.contMDiff_actionDomain_iff I J hμ le_rfl (f := φ)).2
    ⟨(IsLieGroupoid.isSmoothEmbedding_coe_sourceFiber I J (μ x)).contMDiff, contMDiff_const⟩
    g₀).mdifferentiableAt (by simp)
  -- Along `φ`, the action map is the orbit map, `pr_Γ` the inclusion and `pr_X` constant.
  obtain ⟨hact, hpr₁, hpr₂⟩ := mfderiv_actionDomain_comp (I := I) (J := J) (K := K) φ g₀ hφ v
  refine ⟨mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ g₀ v, hact, hpr₁,
    hpr₂.trans ?_⟩
  exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ))
    (I' := K) (c := x)) v

/-- The velocity at {lean}`x` of the family $`z \mapsto (1_{\mu z}, z)` on {lean}`X` is a tangent
vector of the action domain at $`(1_{\mu x}, x)` with projections $`du(d\mu(w))` and {lean}`w`,
which the action map carries to {lean}`w`, since $`1_{\mu z} \cdot z = z`. -/
private theorem exists_mfderiv_act_eq_tangentSpaceCast (x : X) (w : TangentSpace K x) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    ∃ η : TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
        (⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ : {q : Quiver.Total C × X // q.1.left = μ q.2}),
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
            GroupoidAction.act q.val.1 q.val.2 q.property) ⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ η =
        tangentSpaceCast K x (GroupoidAction.act ⟨μ x, μ x, 𝟙 (μ x)⟩ x rfl) w ∧
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) J
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1)
          ⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ η =
        mfderiv I J (fun m : C ↦ (⟨m, m, 𝟙 m⟩ : Quiver.Total C)) (μ x) (mfderiv K I μ x w) ∧
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2)
          ⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ η = w := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have hunit := IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C)
  let φ : X → {q : Quiver.Total C × X // q.1.left = μ q.2} :=
    fun z ↦ ⟨(⟨μ z, μ z, 𝟙 (μ z)⟩, z), rfl⟩
  have hφ := ((IsLieGroupoid.contMDiff_actionDomain_iff I J hμ le_rfl (f := φ)).2
    ⟨hunit.comp hμ, contMDiff_id⟩ x).mdifferentiableAt (by simp)
  -- Along `φ`, the action map is the identity, `pr_Γ` is `u ∘ μ` and `pr_X` the identity.
  obtain ⟨hact, hpr₁, hpr₂⟩ := mfderiv_actionDomain_comp (I := I) (J := J) (K := K) φ x hφ w
  have hid : (fun z ↦ GroupoidAction.act (φ z).val.1 (φ z).val.2 (φ z).property) =ᶠ[nhds x] id :=
    Filter.Eventually.of_forall GroupoidAction.act_unit
  refine ⟨mfderiv K 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ x w, ?_,
    hpr₁.trans (mfderiv_comp_apply x ((hunit _).mdifferentiableAt (by simp))
      ((hμ x).mdifferentiableAt (by simp)) w),
    hpr₂.trans (DFunLike.congr_fun (mfderiv_id (I := K) (x := x)) w)⟩
  rw [hact, hid.mfderiv_eq, mfderiv_id, ContinuousLinearMap.comp_id, ContinuousLinearEquiv.coe_coe,
    id_eq]

namespace IsMultiplicativeAction

/-- *The infinitesimal moment identity.* If {lean}`σ` is multiplicative for the action, then for a
vector $`a` tangent to the source fibre $`s^{-1}(\mu x)` at the unit $`1_{\mu x}` and every
$`w \in T_x X`, $`\sigma(a_X(x), w) = \Omega(a, du(d\mu(w)))`, where $`a_X(x)` is the infinitesimal
action of $`a` and $`u` the unit section. -/
theorem eval₂_infinitesimalAction (h : σ.IsMultiplicativeAction Ω I μ) (x : X)
    (v : letI := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩ : {g : Quiver.Total C // g.left = μ x}))
    (w : TangentSpace K x) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
    σ.eval₂ x (IsLieGroupoidAction.infinitesimalAction I J K μ x v) w =
      Ω.eval₂ ⟨μ x, μ x, 𝟙 (μ x)⟩
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val
          (⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩ : {g : Quiver.Total C // g.left = μ x}) v)
        (mfderiv I J (fun m : C ↦ (⟨m, m, 𝟙 m⟩ : Quiver.Total C)) (μ x)
          (mfderiv K I μ x w)) := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  let := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
  -- Multiplicativity at `(1_{μ x}, x)`, on the velocities of `g ↦ (g, x)` and `z ↦ (1_{μ z}, z)`.
  obtain ⟨ξ, hξ₁, hξ₂, hξ₃⟩ := exists_mfderiv_act_eq_mfderiv_orbit (I := I) (J := J) (K := K) x v
  obtain ⟨η, hη₁, hη₂, hη₃⟩ :=
    exists_mfderiv_act_eq_tangentSpaceCast (I := I) (J := J) (K := K) (μ := μ) x w
  have key := isMultiplicativeAction_iff.1 h ⟨(⟨μ x, μ x, 𝟙 (μ x)⟩, x), rfl⟩ ξ η
  rw [hξ₁, hη₁, hξ₂, hη₂, hξ₃, hη₃, SmoothBundleForm.eval₂_zero_left, add_zero] at key
  -- Move the base point from `1_{μ x} · x` back to `x`; `w` is the round trip of `w` through the
  -- tangent space at `1_{μ x} · x`.
  have hcast := SmoothForm.eval₂_tangentSpaceCast σ (GroupoidAction.act_unit x)
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) K
      (fun g : {g : Quiver.Total C // g.left = μ x} ↦ GroupoidAction.act g.val x g.property)
      ⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩ v)
    (tangentSpaceCast K x (GroupoidAction.act ⟨μ x, μ x, 𝟙 (μ x)⟩ x rfl) w)
  rw [tangentSpaceCast_trans (GroupoidAction.act_unit x).symm (GroupoidAction.act_unit x),
    tangentSpaceCast_self] at hcast
  rw [IsLieGroupoidAction.infinitesimalAction_apply]
  exact hcast.trans key

/-- *The level is the orthogonal of the orbit.* For a nondegenerate multiplicative form {lean}`Ω` on
the arrows and a form {lean}`σ` multiplicative for the action, a vector $`w \in T_x X` is
{lean}`σ`-orthogonal to every orbit direction $`a_X(x)` exactly when $`d\mu(w) = 0`. -/
theorem forall_eval₂_infinitesimalAction_eq_zero_iff (h : σ.IsMultiplicativeAction Ω I μ)
    (hΩ : Ω.IsMultiplicative I) (hnd : Ω.IsNondegenerate) (x : X) (w : TangentSpace K x) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
    (∀ v, σ.eval₂ x (IsLieGroupoidAction.infinitesimalAction I J K μ x v) w = 0) ↔
      mfderiv K I μ x w = 0 := by
  let := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
  simp_rw [h.eval₂_infinitesimalAction]
  -- `du(dμ w)` is `Ω`-orthogonal to the tangent space `ker ds` of the source fibre exactly when it
  -- lies in `ker dt`, and `dt ∘ du` is the identity.
  have hker := congrArg (mfderiv I J (fun m : C ↦ (⟨m, m, 𝟙 m⟩ : Quiver.Total C)) (μ x)
    (mfderiv K I μ x w) ∈ ·) (hΩ.ker_mfderiv_target_eq_orthogonal hnd ⟨μ x, μ x, 𝟙 (μ x)⟩)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, IsLieGroupoid.mfderiv_target_mfderiv_unit,
    ← IsLieGroupoid.range_mfderiv_coe_sourceFiber I J (μ x) ⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩,
    SymplecticForm.mem_orthogonal_iff] at hker
  rw [hker]
  simp

/-- *The level is the symplectic orthogonal of the orbit.* For a nondegenerate multiplicative form
{lean}`Ω` on the arrows and a nondegenerate form {lean}`σ` multiplicative for the action,
$`\ker d\mu_x` is the $`\sigma_x`-orthogonal of the space of orbit directions $`a_X(x)`. At a
regular value of {lean}`μ`, $`\ker d\mu_x` is the tangent space of the level through {lean}`x`. -/
theorem ker_mfderiv_eq_orthogonal_range (h : σ.IsMultiplicativeAction Ω I μ)
    (hΩ : Ω.IsMultiplicative I) (hnd : Ω.IsNondegenerate) (hσ : σ.IsNondegenerate) (x : X) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
    (mfderiv K I μ x).ker = (hσ.symplecticFormAt x).orthogonal
      (LinearMap.range (IsLieGroupoidAction.infinitesimalAction I J K μ x).toLinearMap) := by
  ext w
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← h.forall_eval₂_infinitesimalAction_eq_zero_iff hΩ hnd, SymplecticForm.mem_orthogonal_iff]
  simp

/-- *The orbit is the symplectic orthogonal of the level.* For a nondegenerate multiplicative form
{lean}`Ω` on the arrows and a nondegenerate form {lean}`σ` multiplicative for the action, the space
of orbit directions $`a_X(x)` is the $`\sigma_x`-orthogonal of $`\ker d\mu_x`. -/
theorem orthogonal_ker_mfderiv (h : σ.IsMultiplicativeAction Ω I μ) (hΩ : Ω.IsMultiplicative I)
    (hnd : Ω.IsNondegenerate) (hσ : σ.IsNondegenerate) (x : X) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
    (hσ.symplecticFormAt x).orthogonal (mfderiv K I μ x).ker =
      LinearMap.range (IsLieGroupoidAction.infinitesimalAction I J K μ x).toLinearMap := by
  rw [h.ker_mfderiv_eq_orthogonal_range hΩ hnd hσ, SymplecticForm.orthogonal_orthogonal]

/-- *The kernel of the form restricted to a level.* For a nondegenerate multiplicative form
{lean}`Ω` on the arrows and a nondegenerate form {lean}`σ` multiplicative for the action, the kernel
of the restriction of $`\sigma_x` to $`\ker d\mu_x`, the tangent space of the level of {lean}`μ`
through {lean}`x` at a regular value, consists of the orbit directions $`a_X(x)` of the vectors $`a`
tangent to the source fibre at $`1_{\mu x}` with $`\operatorname{dt}(a) = 0`. These $`a` are the
tangent vectors of the isotropy group at {lean}`μ x`
({name (scope := "TauCeti.Geometry.Manifold.Groupoid.Isotropy.Basic")}`TauCeti.IsLieGroupoid.range_mfderiv_isotropyToSourceFiber`).
-/
theorem ker_inf_orthogonal_ker (h : σ.IsMultiplicativeAction Ω I μ) (hΩ : Ω.IsMultiplicative I)
    (hnd : Ω.IsNondegenerate) (hσ : σ.IsNondegenerate) (x : X) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
    (mfderiv K I μ x).ker ⊓ (hσ.symplecticFormAt x).orthogonal (mfderiv K I μ x).ker =
      ((mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun g : {g : Quiver.Total C // g.left = μ x} ↦ g.val.right)
        ⟨⟨μ x, μ x, 𝟙 (μ x)⟩, rfl⟩).ker).map
        (IsLieGroupoidAction.infinitesimalAction I J K μ x).toLinearMap := by
  rw [h.orthogonal_ker_mfderiv hΩ hnd hσ]
  -- An orbit direction `a_X(x)` lies in `ker dμ_x` exactly when `dt(a) = 0`.
  ext w
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_map,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨hw, v, rfl⟩
    exact ⟨v, by rwa [← IsLieGroupoidAction.mfderiv_infinitesimalAction I J (K := K)], rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨by rwa [IsLieGroupoidAction.mfderiv_infinitesimalAction I J (K := K)], v, rfl⟩

end IsMultiplicativeAction

end SmoothTwoForm

end TauCeti
