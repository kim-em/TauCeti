/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.ContactLine
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan.Splitting
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Legendrian neighbourhood theorem in the twisted one-jet model

Let $`D` be a contact structure on a manifold $`M` of dimension $`2 n + 1`, given by its hyperplanes
alone, let $`\iota : \Lambda \to M` be a Legendrian embedding, and let $`V` be a smooth real line
bundle over $`\Lambda`, possibly nontrivial, identified with the contact line $`TM / D` along
$`\iota` by linear maps $`\lambda(q) : T_{\iota(q)} M \to V(q)` with kernel $`D(\iota(q))`. A smooth
covariant derivative $`\nabla` on $`V` gives the _twisted one-jet model_: the total space of the
direct sum $`V \oplus \operatorname{Hom}(T\Lambda, V)`, with tautological fibre coordinates $`z` and
$`p`, carrying the $`V`-valued one-form $`\theta_\nabla = \nabla z - p`
({name}`TauCeti.FirstJetBundle.splitCartanForm`), whose kernel $`\xi_\nabla`
({name}`TauCeti.FirstJetBundle.splitCartanDistribution`) is a contact structure
({name (scope := "TauCeti.Geometry.Contact.OneJet.Splitting")}`TauCeti.FirstJetBundle.isContactDistribution_splitCartanDistribution`).

This file proves the Legendrian neighbourhood theorem in this model
({forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_apply_mfderiv_eq_splitCartanForm`):
there is a partial diffeomorphism $`\psi` from the total space of
$`V \oplus \operatorname{Hom}(T\Lambda, V)` to $`M`, defined near the zero section, with
$`\psi (0_q) = \iota q`, whose differential carries $`\xi_\nabla` onto $`D` at every point of its
source, and which induces $`\lambda` on contact lines along the zero section:

$`\lambda(q)(d\psi_{0_q}(w)) = \theta_\nabla(w)`.

So the canonical line-valued forms correspond along $`\Lambda`: $`\theta_\nabla` is the pullback of
the quotient map $`TM \to TM / D \cong V` read through $`\lambda`. When $`V` is trivial and
$`\nabla` is flat, $`\theta_\nabla` is the form $`dz - \Sigma p_i dq_i` in coordinates
({module -checked}`TauCeti.Geometry.Contact.OneJet.TrivialLine`).

The proof transports the theorem for the first-jet bundle $`J^1V`
({name}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_apply_mfderiv_eq_cartanForm`) along the
connection splitting $`\Phi_\nabla : J^1V \simeq V \oplus \operatorname{Hom}(T\Lambda, V)`,
$`j \mapsto (z j, \nabla j)` ({name}`TauCeti.FirstJetBundle.connectionDiffeomorph`). The splitting
fixes the zero section ({name}`TauCeti.FirstJetBundle.connectionDiffeomorph_zeroSection`), and it
pulls $`\theta_\nabla` back to the Cartan form of $`J^1V`
({name}`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph`), so its differential
carries the Cartan distribution onto $`\xi_\nabla`
({name}`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`). If
$`\varphi` is a neighbourhood map out of $`J^1V`, then $`\psi = \varphi \circ \Phi_\nabla^{-1}` has
the stated properties.

As for the first-jet theorem, neither compactness of $`\Lambda` nor closedness of $`\iota(\Lambda)`
is assumed.

## Main results

* {forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_apply_mfderiv_eq_splitCartanForm`: the
  Legendrian neighbourhood theorem modelled on
  $`(V \oplus \operatorname{Hom}(T\Lambda, V), \ker(\nabla z - p))`, by a contactomorphism inducing
  a given smooth identification of $`V` with the contact line.

## References

* S. Courte and S. Guillermou, _Introduction to symplectic and contact geometry_, course notes,
  Université Grenoble Alpes (2018), Theorem 3.13 (the Legendrian neighbourhood theorem).
* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (neighbourhood theorems for Legendrian submanifolds).
-/

public section

noncomputable section

open Bundle Set Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

open FirstJetBundle

variable {F G M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  {D : Π x : M, Submodule ℝ (TangentSpace J x)}
  {E H Λ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  {V : Λ → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ q, AddCommGroup (V q)]
  [∀ q, Module ℝ (V q)] [∀ q, TopologicalSpace (V q)] [∀ q, IsTopologicalAddGroup (V q)]
  [∀ q, ContinuousSMul ℝ (V q)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I]
  {cov : (Π q : Λ, V q) → (Π q : Λ, TangentSpace I q →L[ℝ] V q)}

/-! ### Transporting first-jet neighbourhood maps along the connection splitting -/

section Transport

variable [ContMDiffVectorBundle (∞ + 1) ℝ V I] (hcov : IsCovariantDerivativeOn ℝ cov)
  (hsm : ∀ q, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V q).baseSet)
  (φ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
    (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) M ∞)

omit [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ M] [I.Boundaryless] in
/-- If {lean}`φ` is defined at the zero jet over {lean}`q` and $`\lambda \circ d\varphi` is the
Cartan form there, then $`\lambda \circ d(\varphi \circ \Phi_\nabla^{-1})` is $`\nabla z - p` at the
zero vector over {lean}`q`. -/
private theorem apply_mfderiv_symm_trans_eq_splitCartanForm {q : Λ} {x : M}
    (lam : TangentSpace J x →L[ℝ] V q)
    (hq : zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q ∈ φ.source)
    (hlam : ∀ w, lam (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) =
        cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w)
    (w : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun q ↦ TangentSpace I q →L[ℝ] V q) q)) :
    lam (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
        ((connectionDiffeomorph hcov hsm).toPartialDiffeomorph.symm.trans φ)
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun q ↦ TangentSpace I q →L[ℝ] V q) q) w) =
      splitCartanForm hcov
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun q ↦ TangentSpace I q →L[ℝ] V q) q) w := by
  have hn1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  set Φ := connectionDiffeomorph hcov hsm
  -- `w = dΦ_∇ ζ` for a tangent vector `ζ` at the zero jet, and `θ_∇ (dΦ_∇ ζ) = θ ζ`.
  obtain ⟨ζ, rfl⟩ := ((Φ.isLocalDiffeomorph
    (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)).isInvertible_mfderiv
      (by simp)).surjective
      (w : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (Φ (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)))
  have e1 := PartialDiffeomorph.mfderiv_symm_trans_apply_mfderiv_apply Φ.toPartialDiffeomorph φ
    (by simp) (by simp) hq ζ
  have e2 := splitCartanForm_mfderiv_connectionDiffeomorph hcov hsm hn1
    (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) ζ
  -- `Φ_∇` sends the zero jet over `q` to the zero vector over `q`. In `e2`, which reads `Φ_∇ 0_q`
  -- as `(q, (z 0, ∇ 0))`, only the fibre component is rewritten: `θ_∇` takes values in the fibre
  -- of `V` over the base point, so rewriting the whole point would not be type correct.
  rw [Diffeomorph.coe_toPartialDiffeomorph, connectionDiffeomorph_zeroSection] at e1
  rw [zeroSection_snd, map_zero, map_zero, Prod.mk_zero_zero] at e2
  exact (congrArg lam e1).trans ((hlam ζ).trans e2.symm)

end Transport

/-! ### The neighbourhood theorem -/

/-- *The Legendrian neighbourhood theorem in the twisted one-jet model.* Let {lean}`D` be a contact
structure on a Hausdorff second-countable manifold {lean}`M` of dimension $`2 n + 1`, given by its
hyperplanes alone, and let $`\iota : \Lambda \to M` be a smooth embedding of a nonempty
$`n`-manifold which is Legendrian for {lean}`D`. Let {lean}`V` be a smooth real line bundle over
{lean}`Λ`, possibly nontrivial, identified with the contact line $`TM / D` along {lean}`ι`:
$`\lambda(q) : T_{\iota(q)} M \to V(q)` is a linear map with kernel $`D(\iota(q))`, depending
smoothly on $`q` in the preferred local frames of {lean}`V`. Let $`\nabla` be a smooth covariant
derivative on {lean}`V`. Then there is a partial diffeomorphism $`\psi` from the total space of
$`V \oplus \operatorname{Hom}(T\Lambda, V)` to {lean}`M`, whose source contains the zero section,
with $`\psi (0_q) = \iota q` for every $`q`, whose differential carries the kernel of
$`\nabla z - p` onto {lean}`D` at every point of its source, and which induces $`\lambda` on contact
lines along the zero section: $`\lambda(q)(d\psi_{0_q}(w)) = (\nabla z - p)(w)`. Neither compactness
of {lean}`Λ` nor closedness of $`\iota(\Lambda)` is needed. -/
theorem exists_partialDiffeomorph_apply_mfderiv_eq_splitCartanForm [T2Space M]
    [SecondCountableTopology M] [Nonempty Λ] (hD : IsContactDistribution J ∞ D)
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I D ι)
    (lam : Π q, TangentSpace J (ι q) →L[ℝ] V q)
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q))
    (hlams : ∀ q₀, ContMDiffOn I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (ι q)
      ((trivializationAt ℝ V q₀).continuousLinearMapAt ℝ q ∘L lam q))
      (trivializationAt ℝ V q₀).baseSet)
    (hcov : IsCovariantDerivativeOn ℝ cov)
    (hsm : ∀ q, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V q).baseSet) :
    ∃ ψ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
        (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun q ↦ TangentSpace I q →L[ℝ] V q)) M ∞,
      range (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun q ↦ TangentSpace I q →L[ℝ] V q)) ⊆
          ψ.source ∧
        ⇑ψ ∘ zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun q ↦ TangentSpace I q →L[ℝ] V q) = ι ∧
        (∀ x ∈ ψ.source, (splitCartanDistribution hcov x).map
          (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J ψ x).toLinearMap = D (ψ x)) ∧
        ∀ q w, lam q (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J ψ
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun q ↦ TangentSpace I q →L[ℝ] V q) q) w) =
            splitCartanForm hcov
              (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun q ↦ TangentSpace I q →L[ℝ] V q) q) w := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hn1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- The splitting of a smooth connection needs `V` of class `C^(∞ + 1)`, which is `C^∞`.
  have : ContMDiffVectorBundle (∞ + 1) ℝ V I := by rw [ENat.coe_top_add_one]; infer_instance
  obtain ⟨φ, hs, hv, hC, hlamφ⟩ :=
    ι.exists_partialDiffeomorph_apply_mfderiv_eq_cartanForm hD hι lam hlam hlams
  set Φ := connectionDiffeomorph hcov hsm
  -- The inverse of a diffeomorphism, as a partial diffeomorphism, is defined everywhere, so
  -- `φ ∘ Φ_∇⁻¹` is defined at `Φ_∇ j` exactly when `φ` is defined at `j`.
  have hsymm : ⇑Φ.toPartialDiffeomorph.symm = Φ.symm := by funext x; simp
  have hψsrc (j) : Φ j ∈ (Φ.toPartialDiffeomorph.symm.trans φ).source ↔ j ∈ φ.source := by
    rw [PartialDiffeomorph.trans_source, mem_inter_iff, mem_preimage, hsymm, Φ.symm_apply_apply]
    exact and_iff_right (by simp)
  refine ⟨Φ.toPartialDiffeomorph.symm.trans φ, ?_, ?_,
    fun x hx ↦ PartialDiffeomorph.map_mfderiv_symm_trans Φ.toPartialDiffeomorph φ hn
      (fun j _ ↦ by
        rw [Diffeomorph.coe_toPartialDiffeomorph]
        exact cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph hcov hsm hn1 j)
      (fun j hj ↦ (φ.isLocalDiffeomorphAt _ _ _ hj).eq_comap_mfderiv_of_map_mfderiv_eq hn
        (hC j hj)) hx,
    fun q ↦ apply_mfderiv_symm_trans_eq_splitCartanForm hcov hsm φ (lam q)
      (hs (mem_range_self q)) (hlamφ q)⟩
  · rintro _ ⟨q, rfl⟩
    rw [← connectionDiffeomorph_zeroSection hcov hsm, hψsrc]
    exact hs (mem_range_self q)
  · funext q
    rw [comp_apply, ← connectionDiffeomorph_zeroSection hcov hsm, PartialDiffeomorph.coe_trans,
      hsymm, comp_apply, Φ.symm_apply_apply]
    exact congrFun hv q

end TauCeti.SmoothEmbedding
