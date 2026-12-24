/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Sequence
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import scripts.DocRoles

set_option doc.verso true

/-!
# The connector of a covariant derivative

Let $`\nabla` be a covariant derivative on a vector bundle $`V \to M` of finite rank, and let $`w`
be a point of the total space over $`x`. A tangent vector $`\xi` of the total space at $`w` has a
base component $`d\pi(\xi) \in T_xM`, but no canonical fibre component: the vertical vectors form a
canonical copy of $`V_x` in $`T_w V`, without a canonical complement. The *connector* of $`\nabla`
({forward}`IsCovariantDerivativeOn.connector`) is the linear map $`K : T_w V \to V_x` that supplies
one. Its kernel is the horizontal space of $`\nabla`, and on the derivative of a section it is the
covariant derivative:

$`K(d\sigma_x(u)) = \nabla_u \sigma` for every section $`\sigma` differentiable at $`x` with
$`\sigma x = w`, when $`\nabla` is defined over a set containing $`x`
({forward}`IsCovariantDerivativeOn.connector_mfderiv`),

while it restricts to the identity on vertical vectors, the velocities $`r \mapsto w + r \cdot b` in
the fibre ({forward}`IsCovariantDerivativeOn.connector_mfderiv_add_smul`). These two properties
determine it ({forward}`IsCovariantDerivativeOn.eq_connector_iff`). In the chart of the total space
at $`w` a tangent vector is a pair $`(u, n)`, and $`K(u, n) = n - A(u)` read back in $`V_x`, where
$`A` is the derivative coordinate of the horizontal lift of $`w` to the first jets
({name}`TauCeti.FirstJetBundle.horizontalLift`). Along the zero section the horizontal lift
vanishes, so there the connector is the canonical vertical projection and does not depend on
$`\nabla` ({forward}`IsCovariantDerivativeOn.connector_zeroSection`).

*The Cartan form is $`\nabla z - p`.* On the first-jet bundle $`J^1V` write $`z : J^1V \to V` for
the value of a jet and $`p j = \nabla j \in \operatorname{Hom}(T_xM, V_x)` for its covariant
derivative ({name}`TauCeti.FirstJetBundle.covariantDerivative`), the two components of the
connection splitting $`J^1V \cong V \oplus \operatorname{Hom}(TM, V)`. The covariant derivative of
the tautological map $`z` along a tangent vector $`\zeta` of $`J^1V` is the connector applied to
$`dz \zeta`, and the $`V_x`-valued Cartan form $`\theta` of $`J^1V`
({name}`TauCeti.FirstJetBundle.cartanForm`) is

$`\theta(\zeta) = K(dz(\zeta)) - p(d\pi(\zeta))`

({forward}`TauCeti.FirstJetBundle.cartanForm_apply_eq_connector_sub`), for every covariant
derivative. This is the description $`\theta = \nabla z - p` of the contact structure of $`J^1V`
through a connection, which for a line bundle $`V` is the twisted one-jet model of a Legendrian
submanifold whose contact line is $`V`. In a chart the identity reads
$`dz - A dq = (dz - A_h dq) - (A - A_h) dq`, where $`A_h` is the derivative coordinate of the
horizontal lift of the value.

## Main definitions

* {forward}`IsCovariantDerivativeOn.connector`: the connector $`K : T_w V \to V_x` of a covariant
  derivative.

## Main results

* {forward}`IsCovariantDerivativeOn.connector_mfderiv`: the connector of the derivative of a section
  is its covariant derivative.
* {forward}`IsCovariantDerivativeOn.connector_mfderiv_add_smul`: the connector is the identity on
  vertical vectors.
* {forward}`IsCovariantDerivativeOn.eq_connector_iff`: these two properties characterize the
  connector.
* {forward}`IsCovariantDerivativeOn.connector_surjective`: the connector is onto the fibre.
* {forward}`IsCovariantDerivativeOn.mem_ker_connector_iff`: the kernel of the connector, the
  horizontal space, in the chart of the total space.
* {forward}`IsCovariantDerivativeOn.isCompl_ker_connector_ker_mfderiv_proj`: the horizontal space is
  a complement of the vertical space, the kernel of the derivative of the projection.
* {forward}`IsCovariantDerivativeOn.connector_zeroSection`: along the zero section the connector is
  the canonical vertical projection.
* {forward}`TauCeti.FirstJetBundle.cartanForm_apply_eq_connector_sub`: the Cartan form of $`J^1V` is
  $`\nabla z - p`.

## References

* I. Kolář, P. W. Michor and J. Slovák, _Natural Operations in Differential Geometry_, Springer
  (1993), §11.11 (the connector of a linear connection) and §17 (connections and first jets).
* S. Courte and S. Guillermou, _Introduction to symplectic and contact geometry_, course notes,
  Université Grenoble Alpes (2018), Section 3 (the one-jet model of a Legendrian submanifold with
  values in its contact line).
-/

public section

noncomputable section

open Bundle FiberBundle Set Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {U : Set M} {x : M}

namespace IsCovariantDerivativeOn

open TauCeti TauCeti.FirstJetBundle

/-- The *connector* of a covariant derivative $`\nabla` over a set, at a point {lean}`w` of the
total space over $`x`: the continuous linear map $`K : T_w V \to V_x` which, read in the chart of
the total space at {lean}`w`, sends a tangent vector $`(u, n)` to $`n - A(u)`, where $`A` is the
derivative coordinate of the horizontal lift of {lean}`w` to the first jets. It sends the derivative
of a section through {lean}`w` to its covariant derivative
({forward}`IsCovariantDerivativeOn.connector_mfderiv`) and is the identity on vertical vectors
({forward}`IsCovariantDerivativeOn.connector_mfderiv_add_smul`); these properties characterize it
when $`x \in U` ({forward}`IsCovariantDerivativeOn.eq_connector_iff`). For $`x \notin U` it depends
on the trivialization at $`x` and carries no information about $`\nabla`. -/
def connector (hcov : IsCovariantDerivativeOn F cov U) (w : TotalSpace F V) :
    TangentSpace (I.prod 𝓘(𝕜, F)) w →L[𝕜] V w.proj :=
  -- A tangent vector is a pair `(u, n)` in `E × F`, as for `TauCeti.FirstJetBundle.cartanForm`.
  (trivializationAt F V w.proj).symmL 𝕜 w.proj ∘L
    (ContinuousLinearMap.snd 𝕜 E F -
      (horizontalLift hcov w.proj w.snd).2 ∘L ContinuousLinearMap.fst 𝕜 E F)

/-- The connector at {lean}`w` sends a tangent vector $`(u, n)`, read in the chart of the total
space at {lean}`w`, to $`n - A(u)` read back in $`V_x`, for the derivative coordinate $`A` of the
horizontal lift of {lean}`w`. -/
theorem connector_apply (hcov : IsCovariantDerivativeOn F cov U) (w : TotalSpace F V)
    (v : TangentSpace (I.prod 𝓘(𝕜, F)) w) :
    hcov.connector w v =
      (trivializationAt F V w.proj).symmL 𝕜 w.proj
        (v.2 - (horizontalLift hcov w.proj w.snd).2 v.1) :=
  (rfl)

/-- *The connector of the derivative of a section is its covariant derivative.* For a section
{lean}`σ` differentiable at a point {lean}`x` of {lean}`U`, the connector at {lean}`σ x` sends the
derivative $`d\sigma_x(u)` to $`\nabla_u \sigma`. -/
theorem connector_mfderiv (hcov : IsCovariantDerivativeOn F cov U) (hx : x ∈ U)
    {σ : Π x : M, V x} (hσ : MDiffAt (T% σ) x) (u : TangentSpace I x) :
    hcov.connector ⟨x, σ x⟩ (mfderiv I (I.prod 𝓘(𝕜, F)) (T% σ) x u) = cov σ x u := by
  have h := congrArg (fun L : TangentSpace I x →L[𝕜] V x ↦ L u)
    (covariantDerivative_eq_symmL_comp_snd_sub hcov (jet I F σ x))
  simp only [covariantDerivative_jet hcov hx hσ, value_jet] at h
  rw [h, connector_apply, mfderiv_section_apply hσ]
  -- The pair `(u, A u)` has components `u` and `A u`, and `⟨x, σ x⟩` lies over `x`.
  dsimp only
  exact ((ContinuousLinearMap.comp_apply _ _ u).trans
    (congrArg _ (sub_apply (F := E →L[𝕜] F) _ _ u))).symm

/-- *The connector is the identity on vertical vectors.* In the fibre over {lean}`x`, the line
$`r \mapsto a + r \cdot b` has a velocity at $`r = 0` which the connector at {lean}`a` sends to
{lean}`b`. -/
@[simp]
theorem connector_mfderiv_add_smul (hcov : IsCovariantDerivativeOn F cov U) (x : M) (a b : V x) :
    hcov.connector ⟨x, a⟩
        (mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun r : 𝕜 ↦ TotalSpace.mk' F x (a + r • b)) 0
          (1 : 𝕜)) = b := by
  rw [TauCeti.Manifold.mfderiv_totalSpaceMk_add_smul_apply_one]
  refine (connector_apply hcov _ _).trans ?_
  simp only [map_zero, sub_zero]
  exact (trivializationAt F V x).symmL_continuousLinearMapAt (R := 𝕜)
    (mem_baseSet_trivializationAt F V x) b

/-- The connector at every point of the total space is onto the fibre: it takes every value on
vertical vectors. -/
theorem connector_surjective (hcov : IsCovariantDerivativeOn F cov U) (w : TotalSpace F V) :
    Function.Surjective (hcov.connector w) := fun b ↦
  ⟨_, hcov.connector_mfderiv_add_smul w.proj w.snd b⟩

/-- *The horizontal space.* A tangent vector $`(u, n)` at {lean}`w`, read in the chart of the total
space at {lean}`w`, lies in the kernel of the connector exactly when $`n = A(u)`, for the derivative
coordinate $`A` of the horizontal lift of {lean}`w`. -/
theorem mem_ker_connector_iff (hcov : IsCovariantDerivativeOn F cov U) {w : TotalSpace F V}
    {v : TangentSpace (I.prod 𝓘(𝕜, F)) w} :
    v ∈ LinearMap.ker (hcov.connector w).toLinearMap ↔
      v.2 = (horizontalLift hcov w.proj w.snd).2 v.1 := by
  have hb := mem_baseSet_trivializationAt F V w.proj
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, connector_apply, ← sub_eq_zero (a := v.2)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← (trivializationAt F V w.proj).continuousLinearMapAt_symmL (R := 𝕜) hb (v.2 - _), h,
    map_zero]

/-- *The connector splits the tangent space of the total space.* At every point {lean}`w`, the
kernel of the connector (the horizontal space) is a complement of the kernel of the derivative of
the projection (the vertical space, which is the image of the derivative of the inclusion of the
fibre by
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Trivialization")}`TauCeti.Manifold.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk`).
-/
theorem isCompl_ker_connector_ker_mfderiv_proj (hcov : IsCovariantDerivativeOn F cov U)
    (w : TotalSpace F V) :
    IsCompl (LinearMap.ker (hcov.connector w).toLinearMap)
      (LinearMap.ker (mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) w).toLinearMap) := by
  set A := (horizontalLift hcov w.proj w.snd).2
  constructor
  · -- A vertical vector `(0, n)` is horizontal only when `n = A 0 = 0`.
    rw [Submodule.disjoint_def]
    intro v hK hπ
    rw [mem_ker_connector_iff] at hK
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Bundle.mfderiv_proj_apply] at hπ
    exact Prod.ext hπ (hK.trans ((congrArg A hπ).trans (map_zero A)))
  · -- Every vector `(u, n)` is the horizontal vector `(u, A u)` plus the vertical `(0, n - A u)`.
    rw [codisjoint_iff, eq_top_iff]
    rintro v -
    exact Submodule.mem_sup.2 ⟨((v.1, A v.1) : E × F), hcov.mem_ker_connector_iff.2 rfl,
      ((0 : E), v.2 - A v.1), LinearMap.mem_ker.2 (Bundle.mfderiv_proj_apply w _),
      Prod.ext (add_zero _) (add_sub_cancel _ _)⟩

/-- *Along the zero section the connector does not depend on the connection*: at the zero
vector over {lean}`x` it is the vertical component of the canonical splitting
$`T_{0_x} V \simeq T_xM \times V_x` ({name}`TauCeti.Bundle.zeroSectionTangentEquiv`). -/
theorem connector_zeroSection (hcov : IsCovariantDerivativeOn F cov U) (x : M)
    (v : TangentSpace (I.prod 𝓘(𝕜, F)) (zeroSection F V x)) :
    hcov.connector (zeroSection F V x) v =
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x v).2 := by
  rw [TauCeti.Bundle.zeroSectionTangentEquiv_apply]
  refine (connector_apply hcov _ v).trans ?_
  -- The horizontal lift of the zero vector is the zero jet.
  have h0 : (horizontalLift hcov (zeroSection F V x).proj (zeroSection F V x).snd).2 = 0 :=
    congrArg Prod.snd (map_zero (horizontalLift hcov x))
  rw [h0, zero_apply, sub_zero]
  -- `zeroSection F V x` lies over `x` by definition, and the right side is the second
  -- component of a pair.
  rfl

/-- *Characterization of the connector.* At a point {lean}`w` of the total space over a point of
{lean}`U`, a continuous linear map $`K : T_w V \to V_x` is the connector exactly when it sends the
derivative $`d\sigma_x(u)` of every section $`\sigma` through {lean}`w` that is differentiable at
$`x` to $`\nabla_u \sigma`, and the velocity of every vertical line $`r \mapsto w + r \cdot b` at
$`r = 0` to $`b`. -/
theorem eq_connector_iff (hcov : IsCovariantDerivativeOn F cov U) {w : TotalSpace F V}
    (hw : w.proj ∈ U) {K : TangentSpace (I.prod 𝓘(𝕜, F)) w →L[𝕜] V w.proj} :
    K = hcov.connector w ↔
      (∀ σ : Π x : M, V x, MDiffAt (T% σ) w.proj → σ w.proj = w.snd →
          ∀ u : TangentSpace I w.proj, K (mfderiv I (I.prod 𝓘(𝕜, F)) (T% σ) w.proj u) =
            cov σ w.proj u) ∧
        ∀ b : V w.proj, K (mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
          (fun r : 𝕜 ↦ TotalSpace.mk' F w.proj (w.snd + r • b)) 0 (1 : 𝕜)) = b := by
  obtain ⟨x, a⟩ := w
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · rintro rfl
    refine ⟨fun σ hσ hσa u ↦ ?_, hcov.connector_mfderiv_add_smul x a⟩
    dsimp only at hσa
    subst hσa
    exact hcov.connector_mfderiv hw hσ u
  -- A section through `a` whose first jet is the horizontal lift of `a`.
  set j := horizontalLift hcov x a
  obtain ⟨σ, hσ, hσj⟩ := exists_contMDiffAt_jet_eq I F (n := 1) x j
  have hσ' : MDiffAt (T% σ) x := hσ.mdifferentiableAt one_ne_zero
  have hσa : σ x = a := by rw [← value_jet I F σ x, hσj, value_horizontalLift]
  have hcovσ : cov σ x = 0 := by
    rw [← covariantDerivative_jet hcov hw hσ', hσj, covariantDerivative_horizontalLift]
  -- Split `v = (u, n)` as the derivative of `σ` along `u` plus the vertical vector `n - A u`.
  set b := (trivializationAt F V x).symmL 𝕜 x (v.2 - j.2 v.1)
  have hdσ := mfderiv_section_apply hσ' v.1
  rw [hσj] at hdσ
  have hvert := TauCeti.Manifold.mfderiv_totalSpaceMk_add_smul_apply_one (IB := I) (F := F) x a b
  rw [(trivializationAt F V x).continuousLinearMapAt_symmL (R := 𝕜)
    (mem_baseSet_trivializationAt F V x)] at hvert
  have hdec : (v : E × F) = ((v.1, j.2 v.1) : E × F) + ((0 : E), v.2 - j.2 v.1) :=
    Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
  have hKσ : K ((v.1, j.2 v.1) : E × F) = 0 :=
    (congrArg K hdσ.symm).trans
      ((h₁ σ hσ' hσa v.1).trans (congrArg (fun L : TangentSpace I x →L[𝕜] V x ↦ L v.1) hcovσ))
  have hKv : K (((0 : E), v.2 - j.2 v.1) : E × F) = b := (congrArg K hvert.symm).trans (h₂ b)
  calc K v = K (((v.1, j.2 v.1) : E × F) + ((0 : E), v.2 - j.2 v.1)) := congrArg K hdec
    _ = K ((v.1, j.2 v.1) : E × F) + K (((0 : E), v.2 - j.2 v.1) : E × F) := map_add K _ _
    _ = b := by rw [hKσ, hKv, zero_add]
    _ = hcov.connector ⟨x, a⟩ v := (connector_apply hcov _ v).symm

end IsCovariantDerivativeOn

namespace TauCeti.FirstJetBundle

/-- *The Cartan form is $`\nabla z - p`.* Let $`\nabla` be a covariant derivative over a set,
{lean}`j` a first jet over $`x`, and {lean}`ζ` a tangent vector of $`J^1V` at {lean}`j`. Write
$`z : J^1V \to V` for the value map and $`p j = \nabla j` for the covariant derivative of the first
jet. Then the Cartan form of $`J^1V` is the connector of $`\nabla` applied to the derivative of
$`z`, minus $`p` applied to the derivative of the base point:

$`\theta(\zeta) = K(dz(\zeta)) - (\nabla j)(d\pi(\zeta))`.

This holds for every covariant derivative, also when $`x \notin U`, where both terms depend on the
trivialization at $`x`. -/
theorem cartanForm_apply_eq_connector_sub (hcov : IsCovariantDerivativeOn F cov U)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V))
    (ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    cartanForm I F V j ζ =
      hcov.connector ⟨j.proj, value I F j.proj j.snd⟩
          (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F))
            (fun p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V) ↦
              TotalSpace.mk' F p.proj (value I F p.proj p.snd)) j ζ) -
        covariantDerivative hcov j.proj j.snd
          (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) I
            (π (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) j ζ) := by
  rw [mfderiv_totalSpace_value_apply, Bundle.mfderiv_proj_apply,
    covariantDerivative_eq_symmL_comp_snd_sub, cartanForm_apply]
  refine Eq.trans ?_ (congrArg₂ (· - ·) (hcov.connector_apply _ _).symm
    (ContinuousLinearMap.comp_apply _ _ _).symm)
  -- In the trivialization at `x`, `w - A u = (w - A_h u) - (A - A_h) u` for the derivative
  -- coordinate `A_h` of the horizontal lift of the value of `j`.
  dsimp only
  rw [← map_sub]
  exact congrArg _ ((sub_sub_sub_cancel_right _ _ _).symm.trans
    (congrArg (HSub.hSub _) (sub_apply (F := E →L[𝕜] F) _ _ ζ.1).symm))

end TauCeti.FirstJetBundle
