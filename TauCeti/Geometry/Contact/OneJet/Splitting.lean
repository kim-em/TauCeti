/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.OneJet.Cartan
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan.Splitting
import TauCeti.Geometry.Contact.OneJet.Levi
import TauCeti.Geometry.Manifold.Distribution.Levi
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted one-jet model of a connection on a real line bundle

Let $`V \to M` be a smooth real line bundle, possibly nontrivial, over a smooth boundaryless
finite-dimensional manifold, and let $`\nabla` be a smooth covariant derivative on $`V`. On the
total space of the direct sum $`V \oplus \operatorname{Hom}(TM, V)`, with tautological fibre
coordinates $`z` and $`p`, the $`V`-valued one-form $`\theta_\nabla = \nabla z - p`
({name}`TauCeti.FirstJetBundle.splitCartanForm`) has kernel a hyperplane field $`\xi_\nabla`
({name}`TauCeti.FirstJetBundle.splitCartanDistribution`). This file shows that $`\xi_\nabla` is a
contact structure ({forward}`TauCeti.FirstJetBundle.isContactDistribution_splitCartanDistribution`).
Since $`\theta_\nabla` is onto the fibres of $`V`
({name}`TauCeti.FirstJetBundle.splitCartanForm_surjective`), it identifies the contact line of
$`\xi_\nabla` with the pullback of $`V`, so there need be no global contact form defining
$`\xi_\nabla`.

The connection splitting $`\Phi_\nabla : J^1V \simeq V \oplus \operatorname{Hom}(TM, V)` pulls
$`\theta_\nabla` back to the Cartan form of $`J^1V`, so its differential carries the Cartan
distribution onto $`\xi_\nabla`
({name}`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`). The
Cartan distribution is a contact structure
({name}`TauCeti.FirstJetBundle.isContactDistribution_cartanDistribution`), and contact structures
correspond along diffeomorphisms
({name}`TauCeti.isContactDistribution_comap_mfderiv_iff_of_surjective`).

Since $`\theta_\nabla` identifies the contact line with $`V`, it reads the Levi form of
$`\xi_\nabla` as a $`V`-valued alternating form. Along the zero section this is the *tautological
pairing* between $`T_xM` and $`\operatorname{Hom}(T_xM, V_x)`. Write the tangent vectors at the zero
vector over $`x` in the canonical splitting
$`T_xM \times (V_x \times \operatorname{Hom}(T_xM, V_x))`
({name}`TauCeti.Bundle.zeroSectionTangentEquiv`); there $`\theta_\nabla` sends $`(a, (v, B))` to
$`v` ({name}`TauCeti.FirstJetBundle.splitCartanForm_zeroSection`), so $`\xi_\nabla` consists of the
vectors $`(a, (0, B))`. On two of them,

$`\theta_\nabla(L_{\xi_\nabla}((a, (0, B)), (a', (0, B')))) = B'(a) - B(a')`

({forward}`TauCeti.FirstJetBundle.liftQ_distributionLeviForm_splitCartanDistribution_zeroSection`).
The proof transports the same formula for the Cartan distribution of $`J^1V`
({name}`TauCeti.FirstJetBundle.liftQ_distributionLeviForm_cartanDistribution_zeroSection`) along
$`\Phi_\nabla`, which fixes the zero section and whose differential there sends $`(a, j^1B)` to
$`(a, (0, B))`
({name}`TauCeti.FirstJetBundle.zeroSectionTangentEquiv_mfderiv_connectionDiffeomorph`). In
particular the pairing does not depend on the connection.

For a second smooth covariant derivative $`\nabla'`, the fibre shift
$`(v, A) \mapsto (v, A - (\nabla - \nabla') v)` pulls $`\theta_{\nabla'}` back to $`\theta_\nabla`
({name}`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans`), so the
contact manifolds $`(V \oplus \operatorname{Hom}(TM, V), \xi_\nabla)` and
$`(V \oplus \operatorname{Hom}(TM, V), \xi_{\nabla'})` are contactomorphic by a diffeomorphism
fixing the zero section. The trivial line bundle, where the model forms are $`dz + z a - \lambda` on
$`T\cdot M \times \mathbb{R}`, is treated in coordinates in
{module -checked}`TauCeti.Geometry.Contact.OneJet.TrivialLine`.

## Main results

* {forward}`TauCeti.FirstJetBundle.isContactDistribution_splitCartanDistribution`: the kernel of
  $`\nabla z - p` is a contact structure.
* {forward}`TauCeti.FirstJetBundle.liftQ_distributionLeviForm_splitCartanDistribution_zeroSection`:
  along the zero section, its Levi form is the tautological pairing of $`T_xM` and
  $`\operatorname{Hom}(T_xM, V_x)`.

## References

* S. Courte and S. Guillermou, _Introduction to symplectic and contact geometry_, course notes,
  Université Grenoble Alpes (2018), Section 3 (the one-jet model of a Legendrian submanifold with
  values in its contact line).
* I. Kolář, P. W. Michor and J. Slovák, _Natural Operations in Differential Geometry_, Springer
  (1993), §17 (connections and first jets).
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.FirstJetBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)}

/-- *The twisted one-jet model is a contact manifold.* For a smooth covariant derivative $`\nabla`
on a smooth real line bundle {lean}`V` over a smooth boundaryless finite-dimensional manifold, the
kernel of the {lean}`V`-valued one-form $`\nabla z - p` on the total space of
$`V \oplus \operatorname{Hom}(TM, V)` is a contact structure of every class $`C^n`, $`n \le \infty`.
-/
theorem isContactDistribution_splitCartanDistribution (hcov : IsCovariantDerivativeOn ℝ cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V x).baseSet)
    {n : ℕ∞ω} [ENat.LEInfty n] :
    IsContactDistribution (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) n (splitCartanDistribution hcov) := by
  suffices h : IsContactDistribution (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ∞
      (splitCartanDistribution hcov) from h.of_le ENat.LEInfty.out
  have hn : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- The splitting of a smooth connection needs `V` of class `C^(∞ + 1)`, which is `C^∞`.
  have : ContMDiffVectorBundle (∞ + 1) ℝ V I := by rw [ENat.coe_top_add_one]; infer_instance
  have h := isContactDistribution_cartanDistribution (I := I) (V := V) (n := ∞)
  rw [funext (cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph hcov hsm hn)] at h
  exact (isContactDistribution_comap_mfderiv_iff_of_surjective hn
    (connectionDiffeomorph hcov hsm).isLocalDiffeomorph ENat.coe_top_add_one.le
    (connectionDiffeomorph hcov hsm).surjective).1 h

section ZeroSection

-- The splitting of a smooth connection needs `V` of class `C^(∞ + 1)`, which is `C^∞` but is not
-- found by instance search; the helper below takes it as an instance argument.

/-- The differential of the connection splitting carries the Levi form of the Cartan distribution at
{lean}`j` to that of $`\ker (\nabla z - p)` at $`q = \Phi_\nabla(j)`: if {lean}`w` represents the
Levi form on {lean}`u` and {lean}`v`, then $`d\Phi_\nabla(w)` represents the Levi form on their
images {lean}`u'` and {lean}`v'`. -/
private theorem distributionLeviForm_splitCartanDistribution_of_mfderiv
    [ContMDiffVectorBundle (∞ + 1) ℝ V I] (hcov : IsCovariantDerivativeOn ℝ cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V x).baseSet)
    {j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)}
    {q : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x)}
    (hq : connectionDiffeomorph hcov hsm j = q) (u v : cartanDistribution I ℝ V j)
    (u' v' : splitCartanDistribution hcov q)
    (hu : (u' : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) q) =
      mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (connectionDiffeomorph hcov hsm) j u)
    (hv : (v' : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) q) =
      mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (connectionDiffeomorph hcov hsm) j v)
    {w : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j}
    (hw : Submodule.Quotient.mk w = distributionLeviForm (cartanDistribution I ℝ V) j u v) :
    distributionLeviForm (splitCartanDistribution hcov) q u' v' =
      Submodule.Quotient.mk (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (connectionDiffeomorph hcov hsm) j w) := by
  subst hq
  have hn : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- `Φ_∇` carries the Cartan distribution onto `ξ_∇`, so its differential carries the Levi form of
  -- the Cartan distribution to that of `ξ_∇` (`TauCeti.distributionLeviForm_mfderivRestrictEquiv`).
  have hloc := (connectionDiffeomorph hcov hsm).isLocalDiffeomorph j
  have hDf : ∀ᶠ z in 𝓝 j, cartanDistribution I ℝ V z =
      (splitCartanDistribution hcov (connectionDiffeomorph hcov hsm z)).comap
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (connectionDiffeomorph hcov hsm) z).toLinearMap :=
    Eventually.of_forall (cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph hcov hsm hn)
  have hnat := distributionLeviForm_mfderivRestrictEquiv
    (isContactDistribution_splitCartanDistribution (n := ∞) hcov hsm).isContMDiffDistribution
    hn hloc (by simp) hDf u v
  rw [← hw, IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk] at hnat
  rw [← hnat]
  congr 2
  exacts [Subtype.ext (hu.trans (hloc.coe_mfderivRestrictEquiv_apply _ _ _).symm),
    Subtype.ext (hv.trans (hloc.coe_mfderivRestrictEquiv_apply _ _ _).symm)]

/-- *Along the zero section, the Levi form of $`\ker (\nabla z - p)` is the tautological pairing.*
For a smooth covariant derivative $`\nabla` on a smooth real line bundle {lean}`V`, possibly
nontrivial, write the tangent vectors of $`V \oplus \operatorname{Hom}(TM, V)` at the zero vector
over {lean}`x` in the canonical splitting $`T_xM \times (V_x \times \operatorname{Hom}(T_xM, V_x))`
along the zero section. The vectors $`(a, (0, B))` and $`(a', (0, B'))`, for $`a, a' \in T_xM` and
$`B, B' : T_xM \to L V_x`, lie in $`\xi_\nabla = \ker(\nabla z - p)`, and $`\nabla z - p` carries
the Levi form of $`\xi_\nabla` on them to $`B' a - B a' \in V_x`. So the Levi form pairs the tangent
vector {lean}`a` of the zero section with the vertical vector {lean}`B` to {lean}`B a`, and it
vanishes on pairs of vectors tangent to the zero section. It does not depend on $`\nabla`. -/
theorem liftQ_distributionLeviForm_splitCartanDistribution_zeroSection
    (hcov : IsCovariantDerivativeOn ℝ cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn ℝ ∞ cov (trivializationAt ℝ V x).baseSet) (x : M)
    (a a' : TangentSpace I x) (B B' : TangentSpace I x →L[ℝ] V x) :
    (splitCartanDistribution hcov
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x)).liftQ
        (splitCartanForm hcov
            (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x) :
          TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
              (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x) →ₗ[ℝ]
            V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x).proj)
        (splitCartanDistribution_def hcov _).le
        (distributionLeviForm (splitCartanDistribution hcov)
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (V ×ᵇ fun x ↦ TangentSpace I x →L[ℝ] V x) x)
          ⟨_, (zeroSectionTangentEquiv_symm_mem_splitCartanDistribution_iff hcov x a 0 B).2 rfl⟩
          ⟨_, (zeroSectionTangentEquiv_symm_mem_splitCartanDistribution_iff hcov x a' 0 B').2
            rfl⟩) =
      B' a - B a' := by
  -- The splitting of a smooth connection needs `V` of class `C^(∞ + 1)`, which is `C^∞`.
  have : ContMDiffVectorBundle (∞ + 1) ℝ V I := by rw [ENat.coe_top_add_one]; infer_instance
  -- Represent the Levi form of the Cartan distribution at the zero jet by a tangent vector `w`;
  -- the Levi form of `ξ_∇` is the class of `dΦ_∇ w`, on which `∇z - p` is the Cartan form of `w`.
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _
    (distributionLeviForm (cartanDistribution I ℝ V)
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x)
      ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution x a B⟩
      ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution x a' B'⟩)
  have hn : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- `Φ_∇` fixes the zero section and sends `(a, j¹B)` to `(a, (0, B))`.
  rw [distributionLeviForm_splitCartanDistribution_of_mfderiv hcov hsm
    (connectionDiffeomorph_zeroSection hcov hsm x) _ _ _ _
    (mfderiv_connectionDiffeomorph_zeroSectionTangentEquiv_symm_ofDeriv hcov hsm hn x a B).symm
    (mfderiv_connectionDiffeomorph_zeroSectionTangentEquiv_symm_ofDeriv hcov hsm hn x a' B').symm
    hw]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  -- The Levi form of the Cartan distribution there is the tautological pairing.
  have hc := liftQ_distributionLeviForm_cartanDistribution_zeroSection x a a' B B'
  rw [← hw, Submodule.mkQ_apply, Submodule.liftQ_apply, ContinuousLinearMap.coe_coe] at hc
  refine Eq.trans ?_ hc
  -- `∇z - p` reads `dΦ_∇ w` as the Cartan form of `w` at `Φ_∇ 0ₓ = (z 0ₓ, ∇ 0ₓ)`, which is the
  -- zero vector over `x` once the linear maps `z` and `∇` are evaluated at `0`.
  have hθ := splitCartanForm_mfderiv_connectionDiffeomorph hcov hsm hn _ w
  rw [zeroSection_snd, map_zero, map_zero] at hθ
  rw [ContinuousLinearMap.coe_coe]
  exact hθ

end ZeroSection

end TauCeti.FirstJetBundle
