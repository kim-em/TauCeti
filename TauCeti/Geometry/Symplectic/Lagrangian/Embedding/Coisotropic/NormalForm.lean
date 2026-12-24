/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.CoisotropicModel
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Coisotropic.Neighborhood
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# Gotay's normal form near a coisotropic submanifold

Let $`\theta` be a symplectic form on a Hausdorff, second-countable manifold $`M` and let
$`i : Q \to M` be an embedding of a boundaryless manifold $`Q`, compact or not, with coisotropic
tangent images. The form $`\sigma = i^* \theta` induced on $`Q` is closed, and its kernels have
constant dimension $`r`, the codimension of $`Q` in $`M`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsCoisotropicMap.finrank_ker_bilinFormAt_mpullback`).
Gotay's coisotropic model of $`(Q, \sigma)` is the total space of the annihilator bundle
$`D^0 \cong (\ker \sigma)^*` of a smooth complement $`D` of the kernel distribution of $`\sigma`,
with the form $`\Omega = \pi^* \sigma + \iota^* \omega`
({name}`TauCeti.CotangentBundle.coisotropicModelForm`), which is symplectic on a neighbourhood of
the zero section
({name}`TauCeti.CotangentBundle.exists_isCoisotropicEmbedding_coisotropicModelForm`).

This file proves *Gotay's coisotropic normal form*
({forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding)}`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsSymplectic`): a neighbourhood of $`i(Q)` in
$`(M, \theta)` is symplectomorphic to a neighbourhood of the zero section of the model, by a map
sending each point $`i(q)` to the zero covector over $`q`. So the germ of a symplectic manifold
along a coisotropic submanifold depends only on the presymplectic form induced on the submanifold,
and it is the germ of the model along its zero section. Every complement $`D` and every
neighbourhood of the zero section on which the model form is nondegenerate will do
({forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl)}`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl`).

The same comparison applies to the zero sections of two models. The model is therefore *independent
of the choices* made to build it: for a diffeomorphism $`\psi : Q \simeq Q'` with
$`\psi^* \sigma' = \sigma`, and complements $`D` of the kernels of $`\sigma` and $`D'` of those of
$`\sigma'`, the models of $`(Q, \sigma)` built from $`D` and of $`(Q', \sigma')` built from $`D'`
are symplectomorphic near their zero sections, by a map sending the zero covector over $`q` to the
zero covector over $`\psi q`
({forward}`TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm_of_mpullback_eq`).
In particular the germ of the model along its zero section does not depend on the complement $`D`
({forward}`TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm`), so it is an
invariant of the presymplectic manifold $`(Q, \sigma)`, the coisotropic model of the dual
$`(\ker \sigma)^*` of its kernel bundle.

The zero section of the model is itself a coisotropic embedding of $`Q` pulling $`\Omega` back to
$`\sigma`, so the coisotropic embedding theorem
({name}`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap`) compares the germs of
$`\theta` along $`i(Q)` and of $`\Omega` along the zero section. The model is Hausdorff and second
countable because $`Q` is, being embedded in $`M`. For a Lagrangian embedding $`\sigma = 0`, the
complementary distribution is $`D = 0`, and the model is the whole cotangent bundle $`T\cdot Q` with
its canonical form ({name}`TauCeti.CotangentBundle.exists_diffeomorph_coisotropicModelForm_zero`),
the model of Weinstein's Lagrangian neighbourhood theorem
({name (scope := "TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Neighborhood")}`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`).

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding)}`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding`:
  a coisotropic embedding has a neighbourhood symplectomorphic to a neighbourhood of the zero
  section of Gotay's coisotropic model of the induced form, each point of the submanifold going to
  the zero covector over it.
* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl)}`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl`:
  the same for the model built from any complement of the kernels.
* {forward}`TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm_of_mpullback_eq`:
  the models of two presymplectic manifolds related by a diffeomorphism are symplectomorphic near
  their zero sections.
* {forward}`TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm`: the model is
  independent of the complement of the kernels.

## References

* M. J. Gotay, _On coisotropic imbeddings of presymplectic manifolds_, Proceedings of the
  American Mathematical Society 84 (1982), 111–114.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 8.6.
-/

public section

noncomputable section

open Bundle Manifold TopologicalSpace Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E F H G Q M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]

section Complement

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {D : Π x : Q, Submodule ℝ (TangentSpace I x)}
  [FiberBundle W fun x ↦ CotangentBundle.annihilatorSpace I D x]
  [VectorBundle ℝ W fun x ↦ CotangentBundle.annihilatorSpace I D x]
  [ContMDiffVectorBundle ∞ W (fun x ↦ CotangentBundle.annihilatorSpace I D x) I]

local notation "Nᴰ" => TotalSpace W fun x ↦ CotangentBundle.annihilatorSpace I D x

/-- *Gotay's coisotropic normal form, for a given complement.* Let {lean}`θ` be a symplectic form on
a Hausdorff, second-countable boundaryless manifold {lean}`M`, and let $`i : Q \to M` be an
embedding of a boundaryless manifold {lean}`Q` with coisotropic tangent images. Let {lean}`D` be any
distribution on {lean}`Q` complementary to the kernels of the induced form $`\sigma = i^* \theta`,
whose annihilator bundle $`D^0 \cong (\ker \sigma)^*` carries a smooth vector bundle structure with
smooth inclusion into $`T\cdot Q`, and let {lean}`U` be an open neighbourhood of the zero section of
$`D^0` on which Gotay's coisotropic model form is nondegenerate, hence symplectic since $`\sigma` is
closed. Then a neighbourhood $`U_0` of $`i(Q)` in {lean}`M` is symplectomorphic to a neighbourhood
$`U_1 \subseteq U` of the zero section by a diffeomorphism $`\varphi : U_0 \to U_1` sending each
$`i(q)` to the zero covector over $`q`. -/
theorem exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl
    [I.Boundaryless] [J.Boundaryless] [T2Space M] [SecondCountableTopology M]
    {θ : SmoothTwoForm J M} (hθ : θ.IsSymplectic) {i : Q → M}
    (hi : hθ.isNondegenerate.IsCoisotropicEmbedding I i)
    (hι : ContMDiff (I.prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (CotangentBundle.annihilatorInclusion I D W))
    (hDC : ∀ q, IsCompl (D q)
      (LinearMap.ker ((SmoothForm.mpullback i hi.isImmersion.contMDiff θ).bilinFormAt q)))
    {U : Opens Nᴰ}
    (hζU : ∀ q, zeroSection W (fun x ↦ CotangentBundle.annihilatorSpace I D x) q ∈ U)
    (hU : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → Nᴰ)
      contMDiff_subtypeVal (CotangentBundle.coisotropicModelForm
        (SmoothForm.mpullback i hi.isImmersion.contMDiff θ) hι))) :
    ∃ (U₀ : Opens M) (U₁ : Opens U) (φ : U₀ ≃ₘ⟮J, I.prod 𝓘(ℝ, W)⟯ U₁),
      (∀ q, ∃ h : i q ∈ U₀, ((φ ⟨i q, h⟩ : U) : Nᴰ) =
        zeroSection W (fun x ↦ CotangentBundle.annihilatorSpace I D x) q) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → U) contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
              (CotangentBundle.coisotropicModelForm
                (SmoothForm.mpullback i hi.isImmersion.contMDiff θ) hι))) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  -- `Q` is Hausdorff and second countable as a subspace of `M`, hence so is the model.
  have : T2Space Q := hi.isEmbedding.t2Space
  have : SecondCountableTopology Q := hi.isEmbedding.secondCountableTopology
  set σ := SmoothForm.mpullback i hi.isImmersion.contMDiff θ
  -- The zero section of the model is a coisotropic embedding pulling the model form back to `σ`,
  -- so the coisotropic embedding theorem compares it with `i`.
  have hz :=
    CotangentBundle.isCoisotropicEmbedding_zeroSection_coisotropicModelForm σ hι hDC hζU hU
  -- The model form is closed because `σ = i^* θ` is.
  have hUc := ((CotangentBundle.isClosed_coisotropicModelForm_iff σ hι).2
    (hθ.isClosed.mpullback _ _)).mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
  let i' : SmoothEmbedding I J ∞ Q M := ⟨⟨i, hi.isImmersion.contMDiff⟩, hi.isSmoothEmbedding⟩
  let z : SmoothEmbedding I (I.prod 𝓘(ℝ, W)) ∞ Q U :=
    ⟨⟨_, hz.isImmersion.contMDiff⟩, hz.isSmoothEmbedding⟩
  obtain ⟨U₀, U₁, φ, hφi, hφ⟩ := SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap
    hθ.isClosed hUc i' hi.isCoisotropicMap z hz.isCoisotropicMap
    (CotangentBundle.mpullback_zeroSection_mpullback_coisotropicModelForm σ hι hζU _)
  exact ⟨U₀, U₁, φ, fun q ↦ (hφi q).imp fun _ h ↦ congrArg Subtype.val h, hφ⟩

end Complement

/-- *Gotay's coisotropic normal form.* Let {lean}`θ` be a symplectic form on a Hausdorff,
second-countable boundaryless manifold {lean}`M`, and let $`i : Q \to M` be an embedding of a
boundaryless manifold {lean}`Q` with coisotropic tangent images, of codimension {lean}`r`, and let
$`k + r = \dim Q`. Then there is a smooth distribution $`D` of rank {lean}`k` on {lean}`Q`
complementary to the kernels of the induced form $`\sigma = i^* \theta`, and an open neighbourhood
$`U` of the zero section of the annihilator bundle $`D^0 \cong (\ker \sigma)^*` on which Gotay's
coisotropic model form is symplectic, such that a neighbourhood $`U_0` of $`i(Q)` in {lean}`M` is
symplectomorphic to a neighbourhood $`U_1 \subseteq U` of the zero section by a diffeomorphism
$`\varphi : U_0 \to U_1` sending each $`i(q)` to the zero covector over $`q`. Every such $`D` and
$`U` will do
({name}`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl`). -/
theorem exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding
    [I.Boundaryless] [J.Boundaryless] [T2Space M] [SecondCountableTopology M]
    {θ : SmoothTwoForm J M} (hθ : θ.IsSymplectic) {i : Q → M}
    (hi : hθ.isNondegenerate.IsCoisotropicEmbedding I i) {k r : ℕ}
    (hr : finrank ℝ E + r = finrank ℝ F) (hk : k + r = finrank ℝ E) :
    ∃ (D : Π x : Q, Submodule ℝ (TangentSpace I x)) (hD : IsContMDiffDistribution I ∞ k D),
      (∀ q, IsCompl (D q) (LinearMap.ker
        ((SmoothForm.mpullback i hi.isImmersion.contMDiff θ).bilinFormAt q))) ∧
      -- `∞ + 1` is definitionally `∞` in `WithTop ℕ∞`, so the smooth structure is reused as is.
      haveI : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
      letI := hD.annihilatorFiberBundle hk
      letI := hD.annihilatorVectorBundle hk
      letI := hD.annihilatorContMDiffVectorBundle hk
      ∃ (U : Opens (TotalSpace (Fin r → ℝ) fun x ↦ CotangentBundle.annihilatorSpace I D x))
        (_ : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → _)
          contMDiff_subtypeVal (CotangentBundle.coisotropicModelForm
            (SmoothForm.mpullback i hi.isImmersion.contMDiff θ)
            (hD.contMDiff_annihilatorInclusion hk))))
        (U₀ : Opens M) (U₁ : Opens U) (φ : U₀ ≃ₘ⟮J, I.prod 𝓘(ℝ, Fin r → ℝ)⟯ U₁),
        (∀ q, ∃ h : i q ∈ U₀, ((φ ⟨i q, h⟩ : U) : TotalSpace (Fin r → ℝ) _) =
          zeroSection (Fin r → ℝ) (fun x ↦ CotangentBundle.annihilatorSpace I D x) q) ∧
        SmoothForm.mpullback φ φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : U₁ → U) contMDiff_subtypeVal
              (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
                (CotangentBundle.coisotropicModelForm
                  (SmoothForm.mpullback i hi.isImmersion.contMDiff θ)
                  (hD.contMDiff_annihilatorInclusion hk)))) =
          SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  have : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
  -- `Q` is Hausdorff and second countable as a subspace of `M`, hence σ-compact.
  have : T2Space Q := hi.isEmbedding.t2Space
  have : SecondCountableTopology Q := hi.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace H Q
  set σ := SmoothForm.mpullback i hi.isImmersion.contMDiff θ
  -- The induced form is closed, and its kernels have the codimension `r` as dimension.
  have hσ : σ.IsClosed := hθ.isClosed.mpullback i hi.isImmersion.contMDiff
  have hrank (q : Q) : finrank ℝ (LinearMap.ker (σ.bilinFormAt q)) = r := by
    rw [hi.isCoisotropicMap.finrank_ker_bilinFormAt_mpullback hi.isImmersion
      hi.isImmersion.contMDiff q]
    omega
  obtain ⟨D, hD, hDC, U, hU, z, -, hzζ, -, -⟩ :=
    CotangentBundle.exists_isCoisotropicEmbedding_coisotropicModelForm σ hσ hrank hk
  refine ⟨D, hD, hDC, ?_⟩
  let := hD.annihilatorFiberBundle hk
  let := hD.annihilatorVectorBundle hk
  let := hD.annihilatorContMDiffVectorBundle hk
  exact ⟨U, hU, exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl
    hθ hi _ hDC (fun q ↦ hzζ q ▸ (z q).property) hU.isNondegenerate⟩

end TauCeti.SmoothTwoForm.IsSymplectic

/-! ### Independence of the model from the choices -/

namespace TauCeti.CotangentBundle

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {D : Π x : Q, Submodule ℝ (TangentSpace I x)}
  [FiberBundle W fun x ↦ annihilatorSpace I D x] [VectorBundle ℝ W fun x ↦ annihilatorSpace I D x]
  [ContMDiffVectorBundle ∞ W (fun x ↦ annihilatorSpace I D x) I]

local notation "Nᴰ" => TotalSpace W fun x ↦ annihilatorSpace I D x

/-- *Gotay's coisotropic model depends only on the presymplectic manifold.* Let
$`\psi : Q \simeq Q'` be a diffeomorphism of Hausdorff second-countable boundaryless manifolds
carrying a two-form {lean}`σ'` on {lean}`Q'` to $`\sigma = \psi^* \sigma'` on {lean}`Q`. Let
{lean}`D` and {lean}`D'` be distributions on {lean}`Q` and {lean}`Q'` complementary to the kernels
of {lean}`σ` and of {lean}`σ'`, with smooth annihilator bundles, and let {lean}`U` and {lean}`U'` be
open neighbourhoods of the zero sections of $`D^0` and $`D'^0` on which the coisotropic model forms
of {lean}`σ` and {lean}`σ'` are symplectic. Then neighbourhoods $`U_0 \subseteq U` and
$`U_1 \subseteq U'` of the zero sections are symplectomorphic by a diffeomorphism
$`\varphi : U_0 \to U_1` sending the zero covector over each $`q` to the zero covector over
$`\psi q`. -/
theorem exists_diffeomorph_opens_coisotropicModelForm_of_mpullback_eq [T2Space Q]
    [SecondCountableTopology Q] {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace H Q']
    [IsManifold I ∞ Q'] {D' : Π x : Q', Submodule ℝ (TangentSpace I x)}
    [FiberBundle W' fun x ↦ annihilatorSpace I D' x]
    [VectorBundle ℝ W' fun x ↦ annihilatorSpace I D' x]
    [ContMDiffVectorBundle ∞ W' (fun x ↦ annihilatorSpace I D' x) I]
    {σ : SmoothTwoForm I Q} {σ' : SmoothTwoForm I Q'} (ψ : Q ≃ₘ⟮I, I⟯ Q')
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ' = σ)
    (hι : ContMDiff (I.prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D W))
    (hι' : ContMDiff (I.prod 𝓘(ℝ, W')) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D' W'))
    (hDC : ∀ q, IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q)))
    (hDC' : ∀ q, IsCompl (D' q) (LinearMap.ker (σ'.bilinFormAt q)))
    {U : Opens Nᴰ} (hζU : ∀ q, zeroSection W (fun x ↦ annihilatorSpace I D x) q ∈ U)
    (hU : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → Nᴰ)
      contMDiff_subtypeVal (coisotropicModelForm σ hι)))
    {U' : Opens (TotalSpace W' fun x ↦ annihilatorSpace I D' x)}
    (hζU' : ∀ q, zeroSection W' (fun x ↦ annihilatorSpace I D' x) q ∈ U')
    (hU' : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U' → _)
      contMDiff_subtypeVal (coisotropicModelForm σ' hι'))) :
    ∃ (U₀ : Opens U) (U₁ : Opens U') (φ : U₀ ≃ₘ⟮I.prod 𝓘(ℝ, W), I.prod 𝓘(ℝ, W')⟯ U₁),
      (∀ q, ∃ h : (⟨zeroSection W (fun x ↦ annihilatorSpace I D x) q, hζU q⟩ : U) ∈ U₀,
        ((φ ⟨_, h⟩ : U') : TotalSpace W' fun x ↦ annihilatorSpace I D' x) =
          zeroSection W' (fun x ↦ annihilatorSpace I D' x) (ψ q)) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → U') contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U' → _) contMDiff_subtypeVal
              (coisotropicModelForm σ' hι'))) =
        SmoothForm.mpullback (Subtype.val : U₀ → U) contMDiff_subtypeVal
          (SmoothForm.mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
            (coisotropicModelForm σ hι)) := by
  -- `Q'` is Hausdorff and second countable, being homeomorphic to `Q`.
  have : T2Space Q' := ψ.toHomeomorph.symm.isEmbedding.t2Space
  have : SecondCountableTopology Q' := ψ.toHomeomorph.symm.isEmbedding.secondCountableTopology
  -- The two zero sections, the second one precomposed with `ψ`, are coisotropic embeddings of `Q`
  -- inducing the same form `σ`, so the coisotropic embedding theorem compares them.
  have hz := isCoisotropicEmbedding_zeroSection_coisotropicModelForm σ hι hDC hζU hU.isNondegenerate
  have hz' :=
    isCoisotropicEmbedding_zeroSection_coisotropicModelForm σ' hι' hDC' hζU' hU'.isNondegenerate
  let z : SmoothEmbedding I (I.prod 𝓘(ℝ, W)) ∞ Q U :=
    ⟨⟨_, hz.isImmersion.contMDiff⟩, hz.isSmoothEmbedding⟩
  let z' : SmoothEmbedding I (I.prod 𝓘(ℝ, W')) ∞ Q U' :=
    ⟨⟨_, hz'.isImmersion.contMDiff.comp ψ.contMDiff⟩,
      isSmoothEmbedding_comp_diffeomorph ψ hz'.isSmoothEmbedding⟩
  have hpull : SmoothForm.mpullback z' z'.contMDiff
      (SmoothForm.mpullback (Subtype.val : U' → _) contMDiff_subtypeVal
        (coisotropicModelForm σ' hι')) =
      SmoothForm.mpullback z z.contMDiff
        (SmoothForm.mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
          (coisotropicModelForm σ hι)) := by
    -- The bundled embeddings `z'` and `z` are, as maps, the zero section of `U'` after `ψ` and
    -- the zero section of `U`, which pull the model forms back to `σ'` and `σ`.
    refine ((SmoothForm.mpullback_mpullback (ψ : Q → Q') _ ψ.contMDiff hz'.isImmersion.contMDiff
      _).symm.trans ?_).trans
        (mpullback_zeroSection_mpullback_coisotropicModelForm σ hι hζU z.contMDiff).symm
    rw [mpullback_zeroSection_mpullback_coisotropicModelForm σ' hι' hζU', hψ]
  obtain ⟨U₀, U₁, φ, hφz, hφ⟩ := SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap
    hU.isClosed hU'.isClosed z hz.isCoisotropicMap z'
    ((SmoothTwoForm.IsNondegenerate.isCoisotropicMap_comp_diffeomorph_iff ψ (by simp)).2
      hz'.isCoisotropicMap) hpull
  exact ⟨U₀, U₁, φ, fun q ↦ (hφz q).imp fun _ h ↦ congrArg Subtype.val h, hφ⟩

/-- *Gotay's coisotropic model is independent of the complement.* Let {lean}`σ` be a two-form on a
Hausdorff second-countable boundaryless manifold {lean}`Q`, and let {lean}`D` and {lean}`D'` be two
distributions complementary to the kernels of {lean}`σ`, with smooth annihilator bundles
$`D^0 \cong (\ker \sigma)^* \cong D'^0`. Let {lean}`U` and {lean}`U'` be open neighbourhoods of the
zero sections of $`D^0` and $`D'^0` on which the two coisotropic model forms of {lean}`σ` are
symplectic. Then neighbourhoods $`U_0 \subseteq U` and $`U_1 \subseteq U'` of the zero sections are
symplectomorphic by a diffeomorphism $`\varphi : U_0 \to U_1` sending the zero covector over each
$`q` in $`D^0` to the zero covector over $`q` in $`D'^0`. -/
theorem exists_diffeomorph_opens_coisotropicModelForm [T2Space Q]
    [SecondCountableTopology Q] {D' : Π x : Q, Submodule ℝ (TangentSpace I x)}
    [FiberBundle W' fun x ↦ annihilatorSpace I D' x]
    [VectorBundle ℝ W' fun x ↦ annihilatorSpace I D' x]
    [ContMDiffVectorBundle ∞ W' (fun x ↦ annihilatorSpace I D' x) I] {σ : SmoothTwoForm I Q}
    (hι : ContMDiff (I.prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D W))
    (hι' : ContMDiff (I.prod 𝓘(ℝ, W')) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D' W'))
    (hDC : ∀ q, IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q)))
    (hDC' : ∀ q, IsCompl (D' q) (LinearMap.ker (σ.bilinFormAt q)))
    {U : Opens Nᴰ} (hζU : ∀ q, zeroSection W (fun x ↦ annihilatorSpace I D x) q ∈ U)
    (hU : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → Nᴰ)
      contMDiff_subtypeVal (coisotropicModelForm σ hι)))
    {U' : Opens (TotalSpace W' fun x ↦ annihilatorSpace I D' x)}
    (hζU' : ∀ q, zeroSection W' (fun x ↦ annihilatorSpace I D' x) q ∈ U')
    (hU' : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U' → _)
      contMDiff_subtypeVal (coisotropicModelForm σ hι'))) :
    ∃ (U₀ : Opens U) (U₁ : Opens U') (φ : U₀ ≃ₘ⟮I.prod 𝓘(ℝ, W), I.prod 𝓘(ℝ, W')⟯ U₁),
      (∀ q, ∃ h : (⟨zeroSection W (fun x ↦ annihilatorSpace I D x) q, hζU q⟩ : U) ∈ U₀,
        ((φ ⟨_, h⟩ : U') : TotalSpace W' fun x ↦ annihilatorSpace I D' x) =
          zeroSection W' (fun x ↦ annihilatorSpace I D' x) q) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → U') contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U' → _) contMDiff_subtypeVal
              (coisotropicModelForm σ hι'))) =
        SmoothForm.mpullback (Subtype.val : U₀ → U) contMDiff_subtypeVal
          (SmoothForm.mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
            (coisotropicModelForm σ hι)) :=
  exists_diffeomorph_opens_coisotropicModelForm_of_mpullback_eq (Diffeomorph.refl I Q ∞)
    (SmoothForm.mpullback_refl σ) hι hι' hDC hDC' hζU hU hζU' hU'

end TauCeti.CotangentBundle
