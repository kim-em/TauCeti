/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.Neighborhood
import TauCeti.Geometry.Contact.OneJet.Connection
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartialDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Contactomorphisms of Legendrian neighbourhood germs

Let $`\alpha` and $`\alpha'` be contact forms on manifolds $`M` and $`M'` of dimension $`2n + 1`,
and let $`\iota : \Lambda \to M` and $`\iota' : \Lambda' \to M'` be smooth embeddings of
$`n`-manifolds which are Legendrian for $`\ker \alpha` and $`\ker \alpha'`. The contact forms
trivialize the contact lines $`TM / \ker \alpha` and $`TM' / \ker \alpha'`, so an isomorphism of
contact lines along $`\Lambda`, over a diffeomorphism $`\psi : \Lambda \to \Lambda'`, is
multiplication by a smooth nowhere vanishing function $`c` on $`\Lambda`. This file proves that
every such pair $`(\psi, c)` is realized by a contactomorphism of neighbourhood germs: there is a
partial diffeomorphism $`\Phi` from a neighbourhood of $`\iota(\Lambda)` to $`M'` with
$`\Phi \circ \iota = \iota' \circ \psi` and $`\Phi^* \alpha' = h \alpha` on its source, for a
function $`h` with $`h(\iota(q)) = c(q)`
({forward (full := TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion)}`exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion`,
in the namespace {name}`TauCeti.SmoothEmbedding`). So $`\Phi` carries $`\ker \alpha` onto
$`\ker \alpha'` and induces exactly the given isomorphism of contact lines along $`\Lambda`:
$`\alpha'(d\Phi\, v) = c(q) \alpha(v)` at $`\iota q`. For $`c = 1` the map is a strict
contactomorphism, $`\Phi^* \alpha' = \alpha`
({forward (full := TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion)}`exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion`).
In particular any two Legendrian embeddings of the same manifold have strictly contactomorphic
neighbourhood germs. Neither compactness of $`\Lambda` nor closedness of the images is assumed, and
$`c` may be negative, in which case $`\Phi` reverses the coorientations.

This is the Legendrian case of the isotropic neighbourhood theorem, where the conformal symplectic
normal bundle vanishes and the data are $`\psi` and the identification of contact lines alone. The
proof passes through the one-jet spaces $`J^1\Lambda = T^* \Lambda \times \mathbb{R}` and
$`J^1\Lambda'`, with the contact forms $`dz - \lambda` and $`dz - \lambda'`.

* *The local models.* The strict Legendrian neighbourhood theorem
  ({name}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mpullback_eq_contactization`) gives
  partial diffeomorphisms $`\varphi` from $`J^1\Lambda` to $`M` and $`\varphi'` from $`J^1\Lambda'`
  to $`M'`, defined near the zero sections, with $`\varphi(0_q, 0) = \iota q`,
  $`\varphi^* \alpha = dz - \lambda`, and likewise for $`\varphi'`.
* *Rescaling the contact line.* The frame change $`(q, p, z) \mapsto (q, c q p, c q z)` followed by
  the connection shift by $`-c^{-1} dc` pulls $`dz - \lambda` back to $`c (dz - \lambda)` and fixes
  the zero section
  ({name (full := TauCeti.CotangentBundle.mpullback_connectionFrameChange_trans_connectionShift_contactization_liouvilleForm)}`mpullback_connectionFrameChange_trans_connectionShift_contactization_liouvilleForm`,
  in the namespace {name}`TauCeti.CotangentBundle`).
* *Changing the base.* The one-jet lift $`(p, z) \mapsto (T^* \psi\, p, z)` of $`\psi` pulls
  $`dz - \lambda'` back to $`dz - \lambda`
  ({name}`Diffeomorph.mpullback_prodCongr_cotangent_contactization_liouvilleForm`, in
  {module}`TauCeti.Geometry.Contact.OneJet`), since the cotangent lift preserves the Liouville
  forms, and it carries the zero section over $`q` to the zero section over $`\psi q`.

Composing, $`\Phi = \varphi' \circ D \circ \varphi^{-1}` with $`D` the rescaling followed by the
one-jet lift, and $`\Phi^* \alpha' = (c \circ \pi \circ \varphi^{-1}) \alpha` for the projection
$`\pi : J^1\Lambda \to \Lambda` ({name}`PartialDiffeomorph.mpullback_symm_trans_trans_apply`).

## Main results

All declarations below are in the namespace {name}`TauCeti.SmoothEmbedding`.

* {forward (full := TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion)}`exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion`:
  a diffeomorphism of Legendrian submanifolds and an isomorphism of their contact lines extend to a
  contactomorphism of neighbourhood germs inducing them.
* {forward (full := TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion)}`exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion`:
  a diffeomorphism of Legendrian submanifolds extends to a strict contactomorphism of neighbourhood
  germs.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (neighbourhoods of isotropic and Legendrian submanifolds).
* A. Kriegl, P. W. Michor, _The Convenient Setting of Global Analysis_, Mathematical Surveys and
  Monographs 53, AMS (1997), Proposition 43.18.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H Λ E' H' Λ' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Λ'] [ChartedSpace H' Λ'] [IsManifold I' ∞ Λ']

/-- A diffeomorphism $`\psi : \Lambda \to \Lambda'` and a smooth nowhere vanishing function
{lean}`c` on {lean}`Λ` are realized by a diffeomorphism $`D` of one-jet spaces which carries the
zero section over $`q` to the zero section over $`\psi q` and pulls $`dz - \lambda'` back to
$`c (dz - \lambda)`: the rescaling of the contact line by {lean}`c` followed by the one-jet lift of
{lean}`ψ`. -/
private theorem exists_diffeomorph_mpullback_contactization_eq_smul (ψ : Λ ≃ₘ⟮I, I'⟯ Λ')
    {c : Λ → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c) (hc₀ : ∀ q, c q ≠ 0) :
    ∃ D : (CotangentBundle I Λ × ℝ) ≃ₘ⟮(I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ),
        (I'.prod 𝓘(ℝ, E' →L[ℝ] ℝ)).prod 𝓘(ℝ)⟯ (CotangentBundle I' Λ' × ℝ),
      (∀ q, D (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) q, 0) =
        (zeroSection (E' →L[ℝ] ℝ) (fun x : Λ' ↦ TangentSpace I' x →L[ℝ] ℝ) (ψ q), 0)) ∧
      ∀ w, TauCeti.mpullback _ _ D (liouvilleForm I' Λ').contactization.val w =
        c w.1.proj • (liouvilleForm I Λ).contactization.val w := by
  -- The one-form `-c⁻¹ dc` on `Λ`.
  obtain ⟨a, ha⟩ : ∃ a : SmoothForm I Λ ℝ 1,
      a.val = -fun q ↦ (c q)⁻¹ • mextDeriv (RoughForm.ofFunction I c) q :=
    ⟨-SmoothForm.funSMulₗ (show C^∞⟮I, Λ; ℝ⟯ from ⟨fun q ↦ (c q)⁻¹, hc.inv₀ hc₀⟩)
      (mextDerivₗ I 0 (SmoothForm.ofFunction (show C^∞⟮I, Λ; ℝ⟯ from ⟨c, hc⟩))), by
        rw [SmoothForm.neg_toRoughForm, SmoothForm.coe_funSMulₗ, mextDerivₗ_apply,
          SmoothForm.coe_ofFunction]
        -- Both sides are `-c⁻¹ dc`, with `c` and `c⁻¹` read through the bundled smooth maps.
        rfl⟩
  refine ⟨((connectionFrameChange I hc hc₀).trans (connectionShift I a)).trans
    (ψ.cotangent.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)), fun q ↦ ?_, fun w ↦ ?_⟩
  · simp only [coe_trans, Function.comp_apply, connectionFrameChange_zeroSection,
      connectionShift_zeroSection, coe_prodCongr, coe_refl, Prod.map_apply,
      ψ.cotangent_zeroSection, id_eq]
  · rw [← SmoothForm.coe_mpullback _ (Diffeomorph.contMDiff _), SmoothForm.mpullback_trans,
      mpullback_prodCongr_cotangent_contactization_liouvilleForm,
      mpullback_connectionFrameChange_trans_connectionShift_contactization_liouvilleForm hc hc₀ ha]

end Diffeomorph

namespace TauCeti.SmoothEmbedding

variable {E H Λ F G M E' H' Λ' F' G' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace Λ'] [ChartedSpace H' Λ'] [IsManifold I' ∞ Λ']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless]
  [TopologicalSpace M'] [ChartedSpace G' M'] [IsManifold J' ∞ M'] [T2Space M']
  [SecondCountableTopology M']
  {α : SmoothForm J M ℝ 1} {α' : SmoothForm J' M' ℝ 1}

/-- *Contactomorphisms of Legendrian neighbourhood germs.* Let {lean}`α` and {lean}`α'` be contact
forms on Hausdorff second-countable manifolds {lean}`M` and {lean}`M'`, and let
$`\iota : \Lambda \to M` and $`\iota' : \Lambda' \to M'` be smooth embeddings, {lean}`Λ` nonempty,
which are Legendrian for $`\ker \alpha` and $`\ker \alpha'`. Let $`\psi : \Lambda \to \Lambda'` be a
diffeomorphism and {lean}`c` a smooth nowhere vanishing function on {lean}`Λ`, the isomorphism of
contact lines along {lean}`Λ` read in the trivializations given by {lean}`α` and {lean}`α'`. Then
there is a partial diffeomorphism $`\Phi` from {lean}`M` to {lean}`M'` whose source contains
$`\iota(\Lambda)`, with $`\Phi \circ \iota = \iota' \circ \psi` and $`\Phi^* \alpha' = h \alpha` on
its source, for a function $`h` taking only values of {lean}`c`, with $`h(\iota(q)) = c(q)`. So
$`\Phi` is a contactomorphism of neighbourhood germs inducing multiplication by {lean}`c` on the
contact lines along {lean}`Λ`. Neither compactness of {lean}`Λ` nor closedness of $`\iota(\Lambda)`
or $`\iota'(\Lambda')` is needed. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion [Nonempty Λ]
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I α.kerDistribution ι)
    (ι' : SmoothEmbedding I' J' ∞ Λ' M') (hι' : IsLegendrianImmersion I' α'.kerDistribution ι')
    (ψ : Λ ≃ₘ⟮I, I'⟯ Λ') {c : Λ → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c) (hc₀ : ∀ q, c q ≠ 0) :
    ∃ Φ : PartialDiffeomorph J J' M M' ∞, range ι ⊆ Φ.source ∧ ⇑Φ ∘ ι = ι' ∘ ψ ∧
      ∃ h : M → ℝ, (∀ q, h (ι q) = c q) ∧ MapsTo h Φ.source (range c) ∧
        ∀ x ∈ Φ.source, TauCeti.mpullback J J' Φ α'.val x = h x • α.val x := by
  have : Nonempty Λ' := ⟨ψ (Classical.arbitrary Λ)⟩
  -- The strict neighbourhood models of `ι` and `ι'` in the one-jet spaces.
  obtain ⟨φ, hsrc, hval, hφ⟩ := ι.exists_partialDiffeomorph_mpullback_eq_contactization hι
  obtain ⟨φ', hsrc', hval', hφ'⟩ := ι'.exists_partialDiffeomorph_mpullback_eq_contactization hι'
  -- The rescaling of the contact line by `c`, followed by the one-jet lift of `ψ`.
  obtain ⟨D, hD₀, hD⟩ := Diffeomorph.exists_diffeomorph_mpullback_contactization_eq_smul ψ hc hc₀
  -- The comparison map `Φ = φ' ∘ D ∘ φ⁻¹`, defined near `ι(Λ)`.
  have hsymm (q : Λ) : φ.symm (ι q) =
      (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) q, 0) := by
    rw [← hval q]
    exact φ.left_inv (hsrc q)
  have hmem (q : Λ) : ι q ∈ (φ.symm.trans (D.toPartialDiffeomorph.trans φ')).source := by
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source]
    refine ⟨hval q ▸ φ.map_source (hsrc q), by simp, ?_⟩
    rw [mem_preimage, Diffeomorph.coe_toPartialDiffeomorph, hsymm, hD₀]
    exact hsrc' (ψ q)
  refine ⟨φ.symm.trans (D.toPartialDiffeomorph.trans φ'), range_subset_iff.2 hmem,
    funext fun q ↦ ?_, fun x ↦ c (φ.symm x).1.proj,
    fun q ↦ by beta_reduce; rw [hsymm, zeroSection_proj], fun _ _ ↦ mem_range_self _,
    fun x hx ↦ φ.mpullback_symm_trans_trans_apply φ' D hφ hφ' hD hx⟩
  simp only [Function.comp_apply, PartialDiffeomorph.coe_trans,
    Diffeomorph.coe_toPartialDiffeomorph, hsymm, hD₀, hval']

/-- *Strict contactomorphisms of Legendrian neighbourhood germs.* Let {lean}`α` and {lean}`α'` be
contact forms on Hausdorff second-countable manifolds {lean}`M` and {lean}`M'`, and let
$`\iota : \Lambda \to M` and $`\iota' : \Lambda' \to M'` be smooth embeddings, {lean}`Λ` nonempty,
which are Legendrian for $`\ker \alpha` and $`\ker \alpha'`. Then every diffeomorphism
$`\psi : \Lambda \to \Lambda'` extends to a partial diffeomorphism $`\Phi` from {lean}`M` to
{lean}`M'` whose source contains $`\iota(\Lambda)`, with $`\Phi \circ \iota = \iota' \circ \psi` and
$`\Phi^* \alpha' = \alpha` on its source. So any two Legendrian embeddings of the same manifold have
strictly contactomorphic neighbourhood germs. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion [Nonempty Λ]
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I α.kerDistribution ι)
    (ι' : SmoothEmbedding I' J' ∞ Λ' M') (hι' : IsLegendrianImmersion I' α'.kerDistribution ι')
    (ψ : Λ ≃ₘ⟮I, I'⟯ Λ') :
    ∃ Φ : PartialDiffeomorph J J' M M' ∞, range ι ⊆ Φ.source ∧ ⇑Φ ∘ ι = ι' ∘ ψ ∧
      ∀ x ∈ Φ.source, TauCeti.mpullback J J' Φ α'.val x = α.val x := by
  obtain ⟨Φ, hsrc, hΦ, h, -, hh, hpull⟩ :=
    exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion ι hι ι' hι' ψ
      contMDiff_const fun _ ↦ one_ne_zero
  refine ⟨Φ, hsrc, hΦ, fun x hx ↦ ?_⟩
  -- The multiplier takes only the value `1`.
  obtain ⟨_, hx1⟩ := hh hx
  rw [hpull x hx, ← hx1]
  exact one_smul ℝ _

end TauCeti.SmoothEmbedding
