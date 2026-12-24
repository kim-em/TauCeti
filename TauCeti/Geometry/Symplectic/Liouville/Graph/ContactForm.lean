/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Transition
public import TauCeti.Geometry.Symplectic.Liouville.Graph.Basic
import TauCeti.Geometry.Contact.ClosedOrbit.Rescale
import TauCeti.Geometry.Contact.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Every contact form defining the boundary contact structure, through a Liouville graph

Let $`W` be a Liouville domain in a manifold $`M`, with primitive $`\alpha` and complete Liouville
field $`Z`, and let $`\iota : S \to M` be a smooth injective immersion of a compact boundaryless
manifold of one dimension less into the frontier of $`W`. Then $`\alpha_0 = \iota^* \alpha` is a
contact form, with contact structure $`\xi = \ker \alpha_0`. For a smooth $`f > 1` on $`S`, the
Liouville graph $`j_f(s) = \varphi_{\log f(s)}(\iota s)` ({name}`TauCeti.liouvilleGraph`) restricts
$`\alpha` to the contact form $`f \alpha_0` ({name}`TauCeti.mpullback_liouvilleGraph_apply`), and a
contractible closed characteristic on it, if the graph is a regular level, gives a closed Reeb orbit
of $`f \alpha_0` whose loop on the boundary is contractible in $`M`
({name (full := TauCeti.IsLiouvilleDomain.exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic)}`IsLiouvilleDomain.exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic`
in the namespace TauCeti).

Every smooth one-form $`\beta` on $`S` with $`\ker \beta = \xi` is contact, with either
coorientation ({name}`TauCeti.SmoothForm.IsContactForm.isContactForm_of_kerDistribution_eq`).
Multiplying $`\beta` by a nonzero constant on each connected component of $`S` turns it into some
$`f \alpha_0` with a smooth $`f > 1`
({name}`TauCeti.SmoothForm.exists_isLocallyConstant_smul_eq_smul`), and such a rescaling keeps the
closed Reeb orbits as subsets of $`S`, changing only their speed and, where the constant is
negative, their direction
({name}`TauCeti.SmoothForm.IsContactForm.isMIntegralCurve_comp_mul_of_eq_smul_of_isLocallyConstant`).
So there is a smooth $`f > 1` such that a contractible closed characteristic on the graph of $`f`,
as a regular level, gives a closed Reeb orbit of $`\beta` itself, contractible in $`M`
({forward}`TauCeti.IsLiouvilleDomain.exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField`).

This is the step of the proof of Corollary E of Barraud–Damian–Humilière–Oancea that passes from an
arbitrary contact form $`\alpha` defining $`\xi` to the factor $`f_{\alpha} > 1` with
$`\alpha = f_{\alpha} \alpha_0`, up to a constant on each component. The constant may be negative:
$`-\alpha_0` defines $`\xi`, its Reeb field is $`-R_{\alpha_0}`, and its closed Reeb orbits are
those of $`\alpha_0`, reversed.

## Main results

* {forward}`TauCeti.IsLiouvilleDomain.exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField`:
  for every smooth one-form $`\beta` with kernel $`\xi`, some Liouville graph turns contractible
  closed characteristics into contractible closed Reeb orbits of $`\beta`.
* {forward (full := TauCeti.IsLiouvilleDomain.exists_isMIntegralCurve_reebVectorField_of_kerDistribution_eq)}`IsLiouvilleDomain.exists_isMIntegralCurve_reebVectorField_of_kerDistribution_eq`
  in the namespace TauCeti: if the graphs of all smooth $`f > 1` are regular levels of $`C^2`
  functions and carry contractible closed characteristics, every one-form with the kernel of
  $`\iota^* \alpha` has a closed Reeb orbit whose loop on $`S` is contractible in $`M`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Corollary E and its proof.
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {ι : S → M} [TopologicalSpace S]
  [ChartedSpace H' S] [I.Boundaryless] [T2Space M]
  [IsManifold I (⊤ : ℕ∞) M] [BoundarylessManifold J S] [CompactSpace S]
  [IsManifold J (⊤ : ℕ∞) S] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}

namespace IsLiouvilleDomain

/-- *A graph detecting closed Reeb orbits of a given boundary contact form.* Let {lean}`ι` be a
smooth injective immersion of a compact boundaryless manifold {lean}`S`, of one dimension less than
{lean}`M`, into the frontier of a Liouville domain {lean}`W` with primitive {lean}`α` and complete
Liouville field {lean}`Z`, and let {lean}`β` be a smooth one-form on {lean}`S` with the same kernel
as $`\iota^* \alpha`. Thus {lean}`β` is contact, with either coorientation. There is a smooth
$`f > 1` such that if its Liouville graph is the regular level $`K^{-1}(c)` of a $`C^2` function
$`K`, and this level carries a closed characteristic contractible in some set $`V`, then {lean}`β`
has a closed Reeb orbit $`\gamma` whose loop $`\iota \circ \gamma`, run at another speed, is
contractible in {lean}`M`.

This is the step of the proof of Corollary E of Barraud–Damian–Humilière–Oancea that reaches every
contact form defining $`\xi`. -/
theorem exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hc : IsCompleteVectorField Z) (hι : ContMDiff J I (⊤ : ℕ∞) ι) (hιi : Injective ι)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιW : ∀ s, ι s ∈ frontier W)
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E) {β : SmoothForm J S ℝ 1}
    (hker : β.kerDistribution = (SmoothForm.mpullback ι hι α).kerDistribution) :
    ∃ f : S → ℝ, ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f ∧ (∀ s, 1 < f s) ∧
      ∀ {K : M → ℝ} {c : ℝ} {V : Set M}, ContMDiff I 𝓘(ℝ) 2 K → IsRegularValue I 𝓘(ℝ) K c →
        {x | K x = c} = range (liouvilleGraph Z ι f) →
        ω.HasContractibleClosedCharacteristic V K c →
        ∃ γ : ℝ → S, IsMIntegralCurve γ β.reebVectorField ∧ (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧
          ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
            ∃ g : C(AddCircle T, M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = ι (γ (ψ t)) := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ hdim.symm
  have hα₀ := h.isContactForm_mpullback hι hιW hιs hdim
  have hβ := hα₀.isContactForm_of_kerDistribution_eq hker
  -- Take `f` with `a β = f ι^* α` for a nonzero constant `a` on each connected component of `S`;
  -- the closed Reeb orbits of `f ι^* α = a β` are those of `β`, reparametrized.
  obtain ⟨a, f, ha, ha₀, hf, hf₁, haf⟩ :=
    SmoothForm.exists_isLocallyConstant_smul_eq_smul hα₀.apply_ne_zero hker 1
  refine ⟨f, hf, hf₁, fun hK hreg hlevel hV ↦ ?_⟩
  have hf₀ (s : S) : 0 < f s := zero_lt_one.trans (hf₁ s)
  obtain ⟨γ, hγ, ⟨τ, hτ, hper⟩, T, ψ, hT, g, hg, hgγ⟩ :=
    h.exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic hZ hc hι
      hιi hιs hιW hf hf₀ hdim hK hreg hlevel hV
  -- The graph restricts `α` to `f ι^* α = a β`.
  have hθ (s : S) : (SmoothForm.mpullback (liouvilleGraph Z ι f)
      (contMDiff_liouvilleGraph le_top (h.contMDiff_of_interior_eq hZ) hc hι hf
        fun s ↦ (hf₀ s).ne') α).val s = a s • β.val s := by
    rw [haf, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      mpullback_liouvilleGraph_apply ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
        α.mdifferentiable h.mextDeriv_eq hZ (hc.mem_flowDomain _ _)
        ((hι s).mdifferentiableAt (by simp)) ((hf s).mdifferentiableAt (by simp)) (hf₀ s)]
  -- The orbit supplies a point of `S`, even though no nonemptiness was assumed.
  have : FiniteDimensional ℝ E' :=
    SmoothForm.finiteDimensional_of_isContactForm_mpullback hι hα₀ (γ 0)
  -- Along `γ` the constant is `a₀`, and `t ↦ γ (t a₀)` is a closed Reeb orbit of `β`.
  set a₀ := a (γ 0)
  refine ⟨γ ∘ (· * a₀),
    hβ.isMIntegralCurve_comp_mul_of_eq_smul_of_isLocallyConstant ha hθ hγ (ha₀ _),
    ⟨τ / a₀, div_ne_zero hτ (ha₀ _), hper.mul_const' a₀⟩, T,
    ψ.trans (Homeomorph.mulRight₀ a₀⁻¹ (inv_ne_zero (ha₀ _))), hT, g, hg, fun t ↦ ?_⟩
  simp [hgγ, a₀, inv_mul_cancel_right₀ (ha₀ (γ 0))]

/-- *Closed Reeb orbits from closed characteristics on all Liouville graphs.* Let {lean}`ι` be a
smooth injective immersion of a compact boundaryless manifold {lean}`S` of codimension one into the
frontier of a Liouville domain {lean}`W` with complete Liouville field {lean}`Z`, and let {lean}`β`
be a smooth one-form on {lean}`S` with the same kernel as the contact form $`\iota^* \alpha`, such
as any contact form defining the same contact structure, with either coorientation. Suppose that the
Liouville graph of every smooth function $`f > 1` over {lean}`ι` is a regular level $`K^{-1}(c)` of
a $`C^2` function $`K`, carrying a closed characteristic contractible in {lean}`V`. Then {lean}`β`
has a closed Reeb orbit $`\gamma` whose loop $`\iota \circ \gamma` on the boundary of {lean}`W`, run
at another speed, is contractible in {lean}`M`.

This is the reduction, in the proof of Corollary E of Barraud–Damian–Humilière–Oancea, of the
contact forms defining the contact structure of $`\partial W` to the forms $`f \iota^* \alpha` with
$`f > 1`: up to a nonzero constant factor on each component of {lean}`S`, {lean}`β` is the
restriction of {lean}`α` to the graph of such an $`f`. -/
theorem exists_isMIntegralCurve_reebVectorField_of_kerDistribution_eq
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hc : IsCompleteVectorField Z) (hι : ContMDiff J I (⊤ : ℕ∞) ι) (hιi : Injective ι)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιW : ∀ s, ι s ∈ frontier W)
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E) {V : Set M}
    (hV : ∀ f : S → ℝ, ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f → (∀ s, 1 < f s) →
      ∃ (K : M → ℝ) (c : ℝ), ContMDiff I 𝓘(ℝ) 2 K ∧ IsRegularValue I 𝓘(ℝ) K c ∧
        {x | K x = c} = range (liouvilleGraph Z ι f) ∧ ω.HasContractibleClosedCharacteristic V K c)
    {β : SmoothForm J S ℝ 1}
    (hβ : β.kerDistribution = (SmoothForm.mpullback ι hι α).kerDistribution) :
    ∃ γ : ℝ → S, IsMIntegralCurve γ β.reebVectorField ∧ (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧
      ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
        ∃ g : C(AddCircle T, M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = ι (γ (ψ t)) := by
  obtain ⟨f, hf, hf₁, hE⟩ :=
    h.exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField hZ hc hι hιi hιs hιW hdim hβ
  obtain ⟨K, c, hK, hreg, hlevel, hVK⟩ := hV f hf hf₁
  exact hE hK hreg hlevel hVK

end IsLiouvilleDomain

end TauCeti
