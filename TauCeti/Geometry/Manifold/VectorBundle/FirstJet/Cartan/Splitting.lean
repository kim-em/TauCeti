/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connector
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan form in the connection splitting

Let $`V \to M` be a vector bundle of finite rank with first-jet bundle $`J^1V`, and let $`\nabla` be
a smooth covariant derivative on $`V`. The connection splitting
({name}`TauCeti.FirstJetBundle.connectionDiffeomorph`) is a diffeomorphism

$`\Phi_\nabla : J^1V \simeq V \oplus \operatorname{Hom}(TM, V)`, $`j \mapsto (z j, \nabla j)`,

over the identity of $`M`, recording a first jet by its value and its covariant derivative. This
file transports the $`V`-valued Cartan form of $`J^1V` ({name}`TauCeti.FirstJetBundle.cartanForm`)
to the direct sum, where it is the one-form

$`\theta_\nabla = \nabla z - p`

({forward}`TauCeti.FirstJetBundle.splitCartanForm`): at a point $`(v, A)` over $`x`, with $`z` and
$`p` the tautological fibre coordinates, it sends a tangent vector $`\zeta` to
$`K(dz(\zeta)) - A(d\pi(\zeta))`, where $`K` is the connector of $`\nabla`
({name}`IsCovariantDerivativeOn.connector`), so that $`K(dz(\zeta))` is the covariant derivative of
$`z` along $`\zeta`, and $`\pi` is the projection to $`M`. It takes values in the fibre $`V_x`, so
for a real line bundle $`V` it is a one-form with values in a line bundle which may be nontrivial:
this is the twisted one-jet model of a neighbourhood of a Legendrian submanifold whose contact line
is $`V`.

* *The splitting pulls $`\theta_\nabla` back to the Cartan form.*
  $`\theta_\nabla(d\Phi_\nabla(\zeta)) = \theta(\zeta)` for every tangent vector $`\zeta` of $`J^1V`
  ({forward}`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph`). Indeed
  $`z \circ \Phi_\nabla` is the value map of $`J^1V`, $`\pi \circ \Phi_\nabla` is its projection and
  the homomorphism component of $`\Phi_\nabla(j)` is $`\nabla j`, so this is the identity
  $`\theta = \nabla z - p` of the Cartan form
  ({name}`TauCeti.FirstJetBundle.cartanForm_apply_eq_connector_sub`). Hence the differential of
  $`\Phi_\nabla` carries the Cartan distribution of $`J^1V` onto the kernel of $`\theta_\nabla`
  ({forward}`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`).
* *Along the zero section.* In the canonical splitting
  $`T_xM \times (V_x \times \operatorname{Hom}(T_xM, V_x))` of the tangent space at the zero vector
  over $`x` ({name}`TauCeti.Bundle.zeroSectionTangentEquiv`), $`\theta_\nabla` sends $`(a, (v, B))`
  to $`v`, whatever the connection ({forward}`TauCeti.FirstJetBundle.splitCartanForm_zeroSection`),
  so its kernel there consists of the vectors $`(a, (0, B))`. The splitting $`\Phi_\nabla` fixes the
  zero section, and its differential there sends $`(a, J)` to $`(a, (z J, \nabla J))`
  ({forward}`TauCeti.FirstJetBundle.zeroSectionTangentEquiv_mfderiv_connectionDiffeomorph`).
* *Change of connection.* For a second smooth covariant derivative $`\nabla'`, the composite
  $`\Phi_{\nabla'} \circ \Phi_\nabla^{-1}` is the fibre shift
  $`(v, A) \mapsto (v, A - (\nabla - \nabla') v)`
  ({name}`TauCeti.FirstJetBundle.connectionDiffeomorph_symm_trans_apply`), and it pulls
  $`\theta_{\nabla'}` back to $`\theta_\nabla`
  ({forward}`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans`). So
  the models of two connections are identified by a fibre shift preserving the forms themselves, not
  only their kernels ({name}`TauCeti.FirstJetBundle`.
  {forward (full := TauCeti.FirstJetBundle.splitCartanDistribution_eq_comap_mfderiv_connectionDiffeomorph_symm_trans)}`splitCartanDistribution_eq_comap_mfderiv_connectionDiffeomorph_symm_trans`).

For the trivial line bundle $`M \times \mathbb{R}` with the connection $`d + a`, the direct sum is
$`T\cdot M \times \mathbb{R}`, and the splitting pulls the form $`dz + z a - \lambda` of
{name (scope := "TauCeti.Geometry.Contact.OneJet.Connection")}`TauCeti.CotangentBundle.connectionOneJetForm`
back to the Cartan form; for the flat connection this form is $`dz - \Sigma p_i dq_i` in
coordinates. That case is treated in coordinates in
{module -checked}`TauCeti.Geometry.Contact.OneJet.TrivialLine`.

## Main definitions

* {forward}`TauCeti.FirstJetBundle.splitCartanForm` hcov: the $`V`-valued one-form $`\nabla z - p`
  on the total space of $`V \oplus \operatorname{Hom}(TM, V)`.
* {forward}`TauCeti.FirstJetBundle.splitCartanDistribution` hcov: its kernel.

## Main results

* {forward}`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph`: the connection
  splitting pulls $`\nabla z - p` back to the Cartan form.
* {forward}`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`: the
  Cartan distribution is the preimage of the kernel of $`\nabla z - p` under the splitting.
* {forward}`TauCeti.FirstJetBundle.splitCartanForm_surjective`: $`\nabla z - p` is onto the fibres
  of $`V`.
* {forward}`TauCeti.FirstJetBundle.splitCartanForm_zeroSection`: along the zero section,
  $`\nabla z - p` is the $`V`-component of the canonical splitting.
* {forward}`TauCeti.FirstJetBundle.zeroSectionTangentEquiv_mfderiv_connectionDiffeomorph`: the
  differential of the splitting along the zero section.
* {forward}`TauCeti.FirstJetBundle.mfderiv_connectionDiffeomorph_zeroSectionTangentEquiv_symm_ofDeriv`:
  it sends the Cartan vector $`(a, j^1B)` at the zero jet to $`(a, (0, B))`.
* {forward}`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans`: the
  fibre shift between the splittings of two connections pulls one form $`\nabla'z - p` back to the
  other.

## References

* I. Kolář, P. W. Michor and J. Slovák, _Natural Operations in Differential Geometry_, Springer
  (1993), §11.11 (the connector) and §17 (connections and first jets).
* S. Courte and S. Guillermou, _Introduction to symplectic and contact geometry_, course notes,
  Université Grenoble Alpes (2018), Section 3 (the one-jet model of a Legendrian submanifold with
  values in its contact line).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.FirstJetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  {cov cov' : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

section Form

variable (hcov : IsCovariantDerivativeOn F cov)

/-- *The one-form $`\nabla z - p` of the connection splitting.* On the total space of the direct sum
$`V \oplus \operatorname{Hom}(TM, V)`, at a point $`(v, A)` over $`x`, the $`V_x`-valued covector
which sends a tangent vector $`\zeta` to $`K(dz(\zeta)) - A(d\pi(\zeta))`. Here $`z` is the
projection onto the summand {lean}`V`, $`\pi` the projection to {lean}`M` and $`K` the connector of
$`\nabla` at $`v`, so $`K(dz(\zeta))` is the covariant derivative of the tautological section $`z`
along $`\zeta`. The connection splitting pulls it back to the Cartan form of $`J^1V`
({forward}`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph`). -/
def splitCartanForm
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q →L[𝕜] V q.proj :=
  hcov.connector (TotalSpace.mk' F q.proj q.snd.1) ∘L
      mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F))
        (fun q' : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
          TotalSpace.mk' F q'.proj q'.snd.1) q -
    q.snd.2 ∘L mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) I
      (π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) q

/-- The form $`\nabla z - p` at $`(v, A)` sends {lean}`ζ` to the connector of $`\nabla` applied to
the derivative of the value component along {lean}`ζ`, minus $`A` applied to the derivative of the
base point. -/
@[simp]
theorem splitCartanForm_apply
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x))
    (ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q) :
    splitCartanForm hcov q ζ =
      hcov.connector (TotalSpace.mk' F q.proj q.snd.1)
          (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F))
            (fun q' : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
              TotalSpace.mk' F q'.proj q'.snd.1) q ζ) -
        q.snd.2 (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) I
          (π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) q ζ) :=
  (rfl)

/-- The kernel of the one-form $`\nabla z - p` on the total space of
$`V \oplus \operatorname{Hom}(TM, V)`. The connection splitting carries the Cartan distribution of
$`J^1V` onto it
({forward}`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`). -/
def splitCartanDistribution
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    Submodule 𝕜 (TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q) :=
  LinearMap.ker (splitCartanForm hcov q :
    TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q →ₗ[𝕜] V q.proj)

/-- The kernel of $`\nabla z - p` at {lean}`q` is the kernel of the form at {lean}`q`. -/
theorem splitCartanDistribution_def
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    splitCartanDistribution hcov q =
      LinearMap.ker (splitCartanForm hcov q :
        TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q →ₗ[𝕜] V q.proj) :=
  (rfl)

/-- A tangent vector lies in the kernel of $`\nabla z - p` exactly when the form vanishes on it. -/
theorem mem_splitCartanDistribution_iff_splitCartanForm_eq_zero
    {q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)}
    {ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q} :
    ζ ∈ splitCartanDistribution hcov q ↔ splitCartanForm hcov q ζ = 0 :=
  LinearMap.mem_ker

/-- *The form $`\nabla z - p` along a map.* For a map {lean}`f` into the total space of
$`V \oplus \operatorname{Hom}(TM, V)`, differentiable at {lean}`y`, the form $`\nabla z - p` at
{lean}`f y` sends $`df_y \zeta` to the connector of $`\nabla` applied to the derivative of the value
component $`z \circ f` along {lean}`ζ`, minus the homomorphism component of {lean}`f y` applied to
the derivative of the base point $`\pi \circ f`. -/
theorem splitCartanForm_mfderiv_comp
    {f : N → TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)} {y : N}
    (hf : MDiffAt f y) (ζ : TangentSpace I' y) :
    splitCartanForm hcov (f y) (mfderiv I' (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) f y ζ) =
      hcov.connector (TotalSpace.mk' F (f y).proj (f y).snd.1)
          (mfderiv I' (I.prod 𝓘(𝕜, F))
            ((fun q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
              TotalSpace.mk' F q.proj q.snd.1) ∘ f) y ζ) -
        (f y).snd.2 (mfderiv I' I
          (π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ∘ f) y ζ) := by
  have hz := mfderiv_comp_apply (x := y)
    ((Bundle.Prod.contMDiff_fst (n := 1) _).mdifferentiableAt one_ne_zero) hf ζ
  have hπ := mfderiv_comp_apply (x := y)
    ((contMDiff_proj (fun x ↦ V x × (TangentSpace I x →L[𝕜] V x))).mdifferentiableAt
      (n := 1) one_ne_zero) hf ζ
  rw [hz, hπ, splitCartanForm_apply]

/-- The form $`\nabla z - p` at a point {lean}`q` over $`x` is onto $`V_x`: it sends the velocity of
the vertical line $`r \mapsto q + r \cdot (w, 0)` to $`w`. So it identifies the quotient of the
tangent space at {lean}`q` by the kernel of $`\nabla z - p` with $`V_x`. -/
theorem splitCartanForm_surjective
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    Function.Surjective (splitCartanForm hcov q) := fun w ↦ by
  obtain ⟨x, v, A⟩ := q
  -- The vertical line `γ` through `(v, A)` in the direction `(w, 0)`.
  set γ := fun r : 𝕜 ↦
    TotalSpace.mk' (F × (E →L[𝕜] F)) (E := V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x
      (((v, A) : V x × (TangentSpace I x →L[𝕜] V x)) + r • (w, 0)) with hγ_def
  have hγ : MDiffAt γ 0 := (TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul (IB := I)
    (F := F × (E →L[𝕜] F)) (V := V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x
    ((v, A) : V x × (TangentSpace I x →L[𝕜] V x))
    ((w, 0) : V x × (TangentSpace I x →L[𝕜] V x))).mdifferentiableAt
  refine ⟨mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) γ 0 (1 : 𝕜), ?_⟩
  have h0 : γ 0 = ⟨x, (v, A)⟩ := by simp only [hγ_def, zero_smul, add_zero]
  have h := splitCartanForm_mfderiv_comp hcov hγ (1 : 𝕜)
  rw [h0] at h
  refine h.trans ?_
  -- Along `γ` the value component is the line `r ↦ v + r • w` in `Vₓ`, and the base point is
  -- constant.
  have hzγ : (fun q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
      TotalSpace.mk' F q.proj q.snd.1) ∘ γ = fun r ↦ TotalSpace.mk' F x (v + r • w) := by
    funext r
    simp only [hγ_def, Function.comp_apply, Prod.fst_add, Prod.smul_fst]
  have hπγ : π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ∘ γ =
      fun _ ↦ x := by
    funext r
    simp only [hγ_def, Function.comp_apply]
  have hdπγ : mfderiv 𝓘(𝕜) I
      (π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ∘ γ) 0 (1 : 𝕜) = 0 := by
    rw [hπγ]
    exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(𝕜)) (I' := I) (c := x) (x := (0 : 𝕜))) (1 : 𝕜)
  rw [hdπγ, map_zero, sub_zero, hzγ]
  -- The connector's base point `⟨⟨x, (v, A)⟩.proj, ⟨x, (v, A)⟩.snd.1⟩` is `⟨x, v⟩` by projection.
  exact hcov.connector_mfderiv_add_smul x v w

/-- *The form $`\nabla z - p` along the zero section.* At the zero vector over {lean}`x`, in the
canonical splitting $`T_xM \times (V_x \times \operatorname{Hom}(T_xM, V_x))` of the tangent space
along the zero section ({name}`TauCeti.Bundle.zeroSectionTangentEquiv`), the form $`\nabla z - p`
sends $`(a, (v, B))` to {lean}`v`. It does not depend on the connection there. -/
theorem splitCartanForm_zeroSection (x : M) (a : TangentSpace I x) (v : V x)
    (B : TangentSpace I x →L[𝕜] V x) :
    splitCartanForm hcov
        (zeroSection (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x)
        ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, (v, B))) = v := by
  -- The value component `q ↦ z q` is the bundle map of the first projections, so its differential
  -- along the zero section is `(a, (v, B)) ↦ (a, v)`.
  have hz := Bundle.zeroSectionTangentEquiv_mfderiv_zeroSectionTangentEquiv_symm
    (f := fun q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
      TotalSpace.mk' F q.proj q.snd.1) (fun _ ↦ rfl)
    (L := LinearMap.fst 𝕜 (V x) (TangentSpace I x →L[𝕜] V x)) (fun _ ↦ rfl)
    ((Bundle.Prod.contMDiff_fst (n := 1) _).mdifferentiableAt one_ne_zero) a (v, B)
  rw [splitCartanForm_apply]
  -- At the zero vector the homomorphism component is `0`, and the connector is the vertical
  -- component of the canonical splitting (`IsCovariantDerivativeOn.connector_zeroSection`).
  exact (sub_zero _).trans ((hcov.connector_zeroSection x _).trans (congrArg Prod.snd hz))

/-- *The kernel of $`\nabla z - p` along the zero section.* At the zero vector over {lean}`x`, a
tangent vector $`(a, (v, B))` in the canonical splitting
$`T_xM \times (V_x \times \operatorname{Hom}(T_xM, V_x))` lies in the kernel of $`\nabla z - p`
exactly when $`v = 0`. -/
theorem zeroSectionTangentEquiv_symm_mem_splitCartanDistribution_iff (x : M)
    (a : TangentSpace I x) (v : V x) (B : TangentSpace I x →L[𝕜] V x) :
    (Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, (v, B)) ∈
        splitCartanDistribution hcov
          (zeroSection (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x) ↔
      v = 0 := by
  rw [mem_splitCartanDistribution_iff_splitCartanForm_eq_zero, splitCartanForm_zeroSection]
  exact Iff.rfl

end Form

section Diffeomorph

variable [FiniteDimensional 𝕜 E] {n : ℕ∞ω}
  [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I] [ContMDiffVectorBundle (n + 1) F V I]
  (hcov : IsCovariantDerivativeOn F cov)
  (hsm : ∀ x, ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V x).baseSet)

/-- *The connection splitting pulls $`\nabla z - p` back to the Cartan form.* For a $`C^n` covariant
derivative $`\nabla` with $`1 \le n`, the splitting
$`\Phi_\nabla : J^1V \simeq V \oplus \operatorname{Hom}(TM, V)` sends a first jet {lean}`j` to
$`\Phi_\nabla(j) = (z(j), \nabla j)` ({name}`TauCeti.FirstJetBundle.connectionDiffeomorph_apply`),
and there $`\theta_\nabla(d\Phi_\nabla(\zeta)) = \theta(\zeta)` for every tangent vector {lean}`ζ`
of $`J^1V` at {lean}`j`, where $`\theta` is the Cartan form of $`J^1V` and
$`\theta_\nabla = \nabla z - p`. -/
theorem splitCartanForm_mfderiv_connectionDiffeomorph (hn : 1 ≤ n)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V))
    (ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    splitCartanForm hcov
        ⟨j.proj, ((value I F j.proj j.snd, covariantDerivative hcov j.proj j.snd) :
          V j.proj × (TangentSpace I j.proj →L[𝕜] V j.proj))⟩
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (connectionDiffeomorph hcov hsm) j ζ) =
      cartanForm I F V j ζ := by
  have hΦ : MDiffAt (connectionDiffeomorph hcov hsm) j :=
    (connectionDiffeomorph hcov hsm).mdifferentiable (ne_of_gt (zero_lt_one.trans_le hn)) j
  -- The value component of the splitting is the value map of `J¹V`, and the splitting lies over
  -- the identity of `M`.
  have hzΦ : (fun q : TotalSpace (F × (E →L[𝕜] F))
        (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦ TotalSpace.mk' F q.proj q.snd.1) ∘
      connectionDiffeomorph hcov hsm =
        fun p ↦ TotalSpace.mk' F p.proj (value I F p.proj p.snd) := by
    funext p
    rw [Function.comp_apply, connectionDiffeomorph_apply]
  have hπΦ : π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ∘
      connectionDiffeomorph hcov hsm = π (F × (E →L[𝕜] F)) (FirstJetBundle I F V) := by
    funext p
    rw [Function.comp_apply, connectionDiffeomorph_apply]
  have h := splitCartanForm_mfderiv_comp hcov hΦ ζ
  rw [hzΦ, hπΦ, connectionDiffeomorph_apply] at h
  refine h.trans ?_
  rw [cartanForm_apply_eq_connector_sub hcov j ζ]

/-- *The Cartan distribution in the connection splitting.* For a $`C^n` covariant derivative
$`\nabla` with $`1 \le n`, the Cartan distribution of $`J^1V` is the preimage, under the
differential of the splitting $`\Phi_\nabla`, of the kernel of $`\nabla z - p`. -/
theorem cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph (hn : 1 ≤ n)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    cartanDistribution I F V j =
      (splitCartanDistribution hcov (connectionDiffeomorph hcov hsm j)).comap
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (connectionDiffeomorph hcov hsm) j).toLinearMap := by
  ext ζ
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    mem_splitCartanDistribution_iff_splitCartanForm_eq_zero,
    mem_cartanDistribution_iff_cartanForm_eq_zero, connectionDiffeomorph_apply]
  exact iff_of_eq
    (congrArg (· = 0) (splitCartanForm_mfderiv_connectionDiffeomorph hcov hsm hn j ζ).symm)

/-- The connection splitting sends the zero jet over {lean}`x` to the zero vector over {lean}`x`. -/
theorem connectionDiffeomorph_zeroSection (x : M) :
    connectionDiffeomorph hcov hsm (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x) =
      zeroSection (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x := by
  have h := map_zero (connectionEquiv hcov x)
  rw [connectionEquiv_apply] at h
  rw [connectionDiffeomorph_apply]
  exact congrArg (TotalSpace.mk x) h

/-- *The differential of the connection splitting along the zero section.* For a $`C^n` covariant
derivative $`\nabla` with $`1 \le n`, in the canonical splittings of the tangent spaces along the
zero sections, the differential of $`\Phi_\nabla` at the zero jet over {lean}`x` sends $`(a, J)`,
for $`a \in T_xM` and a vertical first jet $`J \in J^1V_x`, to $`(a, (z J, \nabla J))`. -/
theorem zeroSectionTangentEquiv_mfderiv_connectionDiffeomorph (hn : 1 ≤ n) (x : M)
    (a : TangentSpace I x) (J : FirstJetBundle I F V x) :
    Bundle.zeroSectionTangentEquiv (I := I) (V := V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (connectionDiffeomorph hcov hsm)
          (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x)
          ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, J))) =
      (a, (value I F x J, covariantDerivative hcov x J)) := by
  -- `Φ_∇` fixes the zero section and is the splitting `j ↦ (z j, ∇ j)` on each fibre.
  refine (Bundle.zeroSectionTangentEquiv_mfderiv_zeroSectionTangentEquiv_symm
    (W := V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) (connectionDiffeomorph_zeroSection hcov hsm)
    (L := ((connectionEquiv hcov x : FirstJetBundle I F V x →L[𝕜]
      V x × (TangentSpace I x →L[𝕜] V x)) : FirstJetBundle I F V x →ₗ[𝕜]
        V x × (TangentSpace I x →L[𝕜] V x)))
    (fun J ↦ ?_)
    ((connectionDiffeomorph hcov hsm).mdifferentiable (ne_of_gt (zero_lt_one.trans_le hn)) _)
    a J).trans ?_
  · rw [connectionDiffeomorph_apply, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
      connectionEquiv_apply]
  · rw [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe, connectionEquiv_apply]

/-- The differential of the connection splitting at the zero jet over {lean}`x` sends the vector
$`(a, j^1B)` of the Cartan distribution, in the canonical splitting $`T_xM \times J^1V_x` along the
zero section, to the vector $`(a, (0, B))` of the kernel of $`\nabla z - p`. -/
theorem mfderiv_connectionDiffeomorph_zeroSectionTangentEquiv_symm_ofDeriv (hn : 1 ≤ n) (x : M)
    (a : TangentSpace I x) (B : TangentSpace I x →L[𝕜] V x) :
    mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
        (connectionDiffeomorph hcov hsm) (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x)
        ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, ofDeriv I F x B)) =
      ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, ((0 : V x), B)) :
        TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (zeroSection (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x)) := by
  refine ((Bundle.zeroSectionTangentEquiv (I := I) x).symm_apply_eq.2 ?_).symm
  rw [zeroSectionTangentEquiv_mfderiv_connectionDiffeomorph hcov hsm hn, value_ofDeriv,
    covariantDerivative_ofDeriv]

variable {hcov} in
/-- *Change of connection.* For two $`C^n` covariant derivatives $`\nabla` and $`\nabla'` with
$`1 \le n`, the composite $`\Phi_{\nabla'} \circ \Phi_\nabla^{-1}` of the two splittings is the
fibre shift $`(v, A) \mapsto (v, A - (\nabla - \nabla') v)` of $`V \oplus \operatorname{Hom}(TM, V)`
({name}`TauCeti.FirstJetBundle.connectionDiffeomorph_symm_trans_apply`), and it pulls the form
$`\nabla'z - p` back to $`\nabla z - p`. -/
theorem splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans (hn : 1 ≤ n)
    (hcov' : IsCovariantDerivativeOn F cov')
    (hsm' : ∀ x, ContMDiffCovariantDerivativeOn F n cov' (trivializationAt F V x).baseSet)
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x))
    (ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q) :
    splitCartanForm hcov'
        ⟨q.proj, ((q.snd.1, q.snd.2 - hcov.difference hcov' q.proj q.snd.1) :
          V q.proj × (TangentSpace I q.proj →L[𝕜] V q.proj))⟩
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          ((connectionDiffeomorph hcov hsm).symm.trans (connectionDiffeomorph hcov' hsm')) q ζ) =
      splitCartanForm hcov q ζ := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  -- Write `q = Φ_∇ j` and `ζ = dΦ_∇ ξ`.
  obtain ⟨j, rfl⟩ : ∃ j, connectionDiffeomorph hcov hsm j = q :=
    ⟨_, (connectionDiffeomorph hcov hsm).apply_symm_apply q⟩
  obtain ⟨ξ, rfl⟩ :=
    (((connectionDiffeomorph hcov hsm).isLocalDiffeomorph j).isInvertible_mfderiv hn0).surjective ζ
  -- The shift after `Φ_∇` is `Φ_∇'`.
  have hS : ((connectionDiffeomorph hcov hsm).symm.trans (connectionDiffeomorph hcov' hsm')) ∘
      connectionDiffeomorph hcov hsm = connectionDiffeomorph hcov' hsm' := by
    funext p
    rw [Function.comp_apply, Diffeomorph.coe_trans, Function.comp_apply,
      Diffeomorph.symm_apply_apply]
  have hdS := mfderiv_comp_apply (x := j)
    (((connectionDiffeomorph hcov hsm).symm.trans
      (connectionDiffeomorph hcov' hsm')).mdifferentiable hn0 _)
    ((connectionDiffeomorph hcov hsm).mdifferentiable hn0 j) ξ
  rw [hS] at hdS
  rw [← hdS, connectionDiffeomorph_apply]
  -- In the splitting of `∇`, the first jet `j` has homomorphism `∇ j`, and the shift sends it to
  -- `∇ j - (∇ - ∇') (z j) = ∇' j`.
  dsimp only
  rw [← covariantDerivative_sub_covariantDerivative hcov hcov' (mem_univ _), sub_sub_cancel]
  exact (splitCartanForm_mfderiv_connectionDiffeomorph hcov' hsm' hn j ξ).trans
    (splitCartanForm_mfderiv_connectionDiffeomorph hcov hsm hn j ξ).symm

variable {hcov} in
/-- *Change of connection on the kernels.* The fibre shift $`\Phi_{\nabla'} \circ \Phi_\nabla^{-1}`
between the splittings of two $`C^n` covariant derivatives, $`1 \le n`, carries the kernel of
$`\nabla z - p` onto the kernel of $`\nabla'z - p`. -/
theorem splitCartanDistribution_eq_comap_mfderiv_connectionDiffeomorph_symm_trans (hn : 1 ≤ n)
    (hcov' : IsCovariantDerivativeOn F cov')
    (hsm' : ∀ x, ContMDiffCovariantDerivativeOn F n cov' (trivializationAt F V x).baseSet)
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    splitCartanDistribution hcov q =
      (splitCartanDistribution hcov'
          ((connectionDiffeomorph hcov hsm).symm.trans (connectionDiffeomorph hcov' hsm') q)).comap
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          ((connectionDiffeomorph hcov hsm).symm.trans
            (connectionDiffeomorph hcov' hsm')) q).toLinearMap := by
  ext ζ
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    mem_splitCartanDistribution_iff_splitCartanForm_eq_zero,
    mem_splitCartanDistribution_iff_splitCartanForm_eq_zero,
    ← splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans hsm hn hcov' hsm',
    connectionDiffeomorph_symm_trans_apply]

end Diffeomorph

end TauCeti.FirstJetBundle
