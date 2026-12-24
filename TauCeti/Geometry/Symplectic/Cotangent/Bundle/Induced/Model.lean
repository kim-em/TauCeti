/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Nondegenerate
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
import TauCeti.LinearAlgebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Marle–Guillemin–Sternberg local model

Let a Hamiltonian action of a Lie group $`G` have a point $`p` with stabilizer $`K` and moment value
$`\nu`. Near the orbit of $`p` the action is modelled by the balanced product

$`Y = G \times_K (\mathfrak{m}^* \times V)`,
$`k \cdot (g, a, v) = (g k^{-1}, k \cdot a, k \cdot v)`,

where $`V` is the symplectic slice at $`p`, a symplectic representation of $`K`, and $`\mathfrak{m}`
is a $`K`-invariant complement of the Lie algebra $`\mathfrak{k}` of $`K` in the Lie algebra
$`\mathfrak{g}_{\nu}` of the coadjoint stabilizer of $`\nu`. This file instantiates the symplectic
induction of {module}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.BalancedProduct` on this
model, for linear data:

* a symplectic vector space $`(V, \omega)` on which $`K` acts smoothly by linear symplectomorphisms,
  with its quadratic moment map $`\mu_V(v)(\kappa) = \tfrac{1}{2} \omega(\kappa_V v, v)`
  ({name}`TauCeti.SymplecticForm.linearActionMomentMap`);
* a smooth linear action of $`K` on $`\mathfrak{m}^*`, a continuous linear map
  $`P : \mathfrak{g} \to \mathfrak{m}` vanishing on $`\mathfrak{k}` with
  $`(k \cdot a) \circ P = \operatorname{Ad}^*_k (a \circ P)`, and a continuous linear map
  $`R : \mathfrak{g} \to \mathfrak{k}` restricting to the identity of $`\mathfrak{k}` and
  intertwining the adjoint actions; for invariant splittings
  $`\mathfrak{g} = \mathfrak{k} \oplus \mathfrak{m} \oplus \mathfrak{q}`, these are the projections
  onto $`\mathfrak{m}` and onto $`\mathfrak{k}`;
* a covector $`\nu \in \mathfrak{g}^*` fixed by the coadjoint action of $`K`.

The fibre $`\mathfrak{m}^* \times V` carries the closed two-form $`\operatorname{pr}_V^* \omega`
({forward}`TauCeti.CotangentBundle.localModelForm`) and the map

$`f(a, v) = \nu + a \circ P + \mu_V(v) \circ R`

({forward}`TauCeti.CotangentBundle.localModelMap`). It is smooth
({forward}`TauCeti.CotangentBundle.contDiff_localModelMap`) and $`K`-equivariant,
$`f(k \cdot (a, v)) = \operatorname{Ad}^*_k f(a, v)`
({forward}`TauCeti.CotangentBundle.localModelMap_smul`); the form is $`K`-invariant
({forward}`TauCeti.CotangentBundle.mpullback_smul_localModelForm`), exactly when $`K` acts on $`V`
by linear symplectomorphisms
({forward}`TauCeti.CotangentBundle.mpullback_smul_localModelForm_eq_iff`); and the restriction of
$`f` to $`\mathfrak{k}` is the moment map $`\nu|_{\mathfrak{k}} + \mu_V` of the action of $`K`
({forward}`TauCeti.CotangentBundle.isMomentMap_localModelForm`). These are the hypotheses of the
descent, so the induced form $`\Omega = -d\langle f, \theta \rangle + \operatorname{pr}^* \omega`
descends to a closed two-form on $`Y`, with the coadjoint-equivariant moment map
$`[g, a, v] \mapsto \operatorname{Ad}^*_g (\nu + a \circ P + \mu_V(v) \circ R)` for the left action
of $`G` ({name}`TauCeti.CotangentBundle.balancedProductInducedForm`,
{name}`TauCeti.CotangentBundle.isEquivariantMomentMap_balancedProductInducedForm`), equal to
$`\operatorname{Ad}^*_g \nu` on the zero orbit
({forward}`TauCeti.CotangentBundle.balancedProductInducedMomentMap_localModelMap_mk_zero`).

*The level of the fibre map.* Conversely, any $`f` whose restriction to $`\mathfrak{k}` is a moment
map of $`(\mathfrak{m}^* \times V, \operatorname{pr}_V^* \omega)` agrees with
$`\nu|_{\mathfrak{k}} + \mu_V` on $`\mathfrak{k}`, since moment maps on the connected space
$`\mathfrak{m}^* \times V` are unique up to constants and both take the value $`\nu|_{\mathfrak{k}}`
at the origin ({forward}`TauCeti.CotangentBundle.localModelMap_comp_eq_add_linearActionMomentMap`).
So when $`P` is onto, $`f(a, v) = \nu` exactly when $`a = 0` and $`\mu_V(v) = 0`
({forward}`TauCeti.CotangentBundle.localModelMap_eq_iff`): the level of $`f` through the base point
is the zero level $`\{0\} \times \mu_V^{-1}(0)` of the slice representation. When moreover
$`\mathfrak{g} = \mathfrak{k} \oplus j(\mathfrak{m})` for a section $`j` of $`P`, as for a
commutative group, the values of $`f` are exactly the covectors whose restriction to $`\mathfrak{k}`
lies in $`\nu|_{\mathfrak{k}} + \mu_V(V)` ({forward}`TauCeti.CotangentBundle.range_localModelMap`):
the coordinate $`a` reaches every covector vanishing on $`\mathfrak{k}`.

*The form at the base point.* The quadratic moment map $`\mu_V` has zero derivative at the origin,
so $`df` at $`(0, 0)` is $`(a, v) \mapsto a \circ P`
({forward}`TauCeti.CotangentBundle.fderiv_localModelMap_zero`), and at $`[1, 0, 0]` the descended
form is

$`\Omega((\xi, a, u), (\zeta, b, w)) = b(P \xi) - a(P \zeta) + \nu [\xi, \zeta] + \omega(u, w)`

({forward}`TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_localModelForm_mfderiv_one_zero`):
the pairing of $`\mathfrak{m}` with $`\mathfrak{m}^*`, the Kirillov–Kostant–Souriau tensor of
$`\nu`, which only sees the components in a complement of $`\mathfrak{g}_{\nu}`, and the slice form.

*The tangent space at the base point.* Let $`j : \mathfrak{m} \to \mathfrak{g}` be a section of $`P`
and $`\mathfrak{q}` a subspace of $`\mathfrak{g}` on which $`P` vanishes, such that
$`j(\mathfrak{m}) \oplus \mathfrak{q}` is a complement of $`\mathfrak{k}`; for invariant splittings
$`\mathfrak{g} = \mathfrak{k} \oplus \mathfrak{m} \oplus \mathfrak{q}` these are the inclusions.
Then $`((m, a), (q, u)) \mapsto dq(j m + q, a, u)` identifies the model
$`(\mathfrak{m} \times \mathfrak{m}^*) \times (\mathfrak{q} \times V)` of the linear normal form of
a Hamiltonian action at a point
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LinearNormalForm")}`TauCeti.SymplecticForm.exists_equivariant_isSymplectomorphism_cotangent_prod_kirillov_prod_reduction`)
with the tangent space of $`Y` at $`[1, 0, 0]`
({forward}`TauCeti.CotangentBundle.localModelTangentEquiv`). When $`j(\mathfrak{m})` lies in
$`\mathfrak{g}_{\nu}`, it carries the induced form to the form of that model,

$`((m, a), (q, u)), ((m', b), (q', w)) \mapsto b(m) - a(m') + \nu [q, q'] + \omega(u, w)`

({forward}`TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_localModelTangentEquiv`): the
canonical form of $`\mathfrak{m} \times \mathfrak{m}^*`, the Kirillov form of $`\nu` on
$`\mathfrak{q}` and the slice form.

*Nondegeneracy near the zero orbit.* If $`P` maps $`\mathfrak{g}_{\nu}` onto $`\mathfrak{m}` and
$`\mathfrak{g}_{\nu} \cap \ker P \subseteq \mathfrak{k}`, that is
$`\mathfrak{g}_{\nu} = \mathfrak{k} \oplus \mathfrak{m}`, the descended form is nondegenerate at
every point $`[g, 0, 0]` of the zero orbit
({forward}`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm_mk`),
hence on an open $`G`-invariant neighbourhood of it
({forward (full := TauCeti.CotangentBundle.exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm)}`exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm`,
in the namespace {name}`TauCeti.CotangentBundle`), on which $`Y` is a Hamiltonian $`G`-manifold. No
properness or compactness is used here: they enter when the model is compared with a neighbourhood
of an actual orbit.

*The model at a fixed point.* At a fixed point the stabilizer is all of $`G` and
$`\mathfrak{m} = 0`: the model is $`G \times_G V`, where $`G` acts linearly on $`(V, \omega)`, with
the fibre map $`v \mapsto \nu + \mu_V(v)` for the quadratic momentum map $`\mu_V` of $`G`
({forward}`TauCeti.CotangentBundle.fixedPointModelMap`). It is smooth for any linear action
({forward}`TauCeti.CotangentBundle.contDiff_fixedPointModelMap`), equivariant when $`\nu` is fixed
by the coadjoint action ({forward}`TauCeti.CotangentBundle.fixedPointModelMap_smul`), and its
restriction to a Lie subgroup $`K` is a momentum map of $`K`
({forward}`TauCeti.CotangentBundle.isMomentMap_fixedPointModelMap`).

## Main definitions

All declarations are in the namespace {name}`TauCeti.CotangentBundle`.

* {forward (full := TauCeti.CotangentBundle.localModelMap)}`localModelMap`: the map
  $`f(a, v) = \nu + a \circ P + \mu_V(v) \circ R`.
* {forward (full := TauCeti.CotangentBundle.localModelForm)}`localModelForm`: the fibre form
  $`\operatorname{pr}_V^* \omega` on $`\mathfrak{m}^* \times V`.
* {forward (full := TauCeti.CotangentBundle.localModelTangentEquiv)}`localModelTangentEquiv`: the
  identification of $`(\mathfrak{m} \times \mathfrak{m}^*) \times (\mathfrak{q} \times V)` with the
  tangent space of $`G \times_K (\mathfrak{m}^* \times V)` at $`[1, 0, 0]`.
* {forward (full := TauCeti.CotangentBundle.fixedPointModelMap)}`fixedPointModelMap`: the map
  $`v \mapsto \nu + \mu_V(v)` of the model at a fixed point.

## Main results

* {forward (full := TauCeti.CotangentBundle.localModelMap_smul)}`localModelMap_smul`,
  {forward (full := TauCeti.CotangentBundle.mpullback_smul_localModelForm)}`mpullback_smul_localModelForm`,
  {forward (full := TauCeti.CotangentBundle.isMomentMap_localModelForm)}`isMomentMap_localModelForm`:
  the hypotheses of symplectic induction.
* {forward (full := TauCeti.CotangentBundle.mpullback_smul_localModelForm_eq_iff)}`mpullback_smul_localModelForm_eq_iff`:
  an element of $`K` preserves the fibre form exactly when it acts on $`V` by a linear
  symplectomorphism.
* {forward (full := TauCeti.CotangentBundle.isMomentMap_localModelForm_linearActionMomentMap)}`isMomentMap_localModelForm_linearActionMomentMap`:
  $`\mu_V \circ pr_V` is a moment map of the fibre.
* {forward (full := TauCeti.CotangentBundle.localModelMap_comp_eq_add_linearActionMomentMap)}`localModelMap_comp_eq_add_linearActionMomentMap`,
  {forward (full := TauCeti.CotangentBundle.localModelMap_eq_iff)}`localModelMap_eq_iff`: on
  $`\mathfrak{k}` the fibre map is $`\nu|_{\mathfrak{k}} + \mu_V`, and its level through the base
  point is $`\{0\} \times \mu_V^{-1}(0)`.
* {forward (full := TauCeti.CotangentBundle.range_localModelMap)}`range_localModelMap`: when
  $`\mathfrak{g} = \mathfrak{k} \oplus j(\mathfrak{m})`, the values of the fibre map are the
  covectors whose restriction to $`\mathfrak{k}` is $`\nu|_{\mathfrak{k}} + \mu_V(v)` for some
  $`v \in V`.
* {forward (full := TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_localModelForm_mfderiv_one_zero)}`eval₂_balancedProductInducedForm_localModelForm_mfderiv_one_zero`:
  the model tensor at the base point.
* {forward (full := TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_localModelTangentEquiv)}`eval₂_balancedProductInducedForm_localModelTangentEquiv`:
  read through
  {forward (full := TauCeti.CotangentBundle.localModelTangentEquiv)}`localModelTangentEquiv`, the
  model tensor at the base point is the form of the linear normal form.
* {forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm_mk)}`nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm_mk`,
  {forward (full := TauCeti.CotangentBundle.exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm)}`exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm`:
  nondegeneracy along the zero orbit and on an invariant neighbourhood of it.
* {forward (full := TauCeti.CotangentBundle.contDiff_fixedPointModelMap)}`contDiff_fixedPointModelMap`,
  {forward (full := TauCeti.CotangentBundle.fixedPointModelMap_smul)}`fixedPointModelMap_smul`,
  {forward (full := TauCeti.CotangentBundle.isMomentMap_fixedPointModelMap)}`isMomentMap_fixedPointModelMap`:
  the hypotheses of symplectic induction for the model at a fixed point.

## References

* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* L. Bates, E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J. Math. 181
  (1997), 201–229, §2 (the local model $`G \times_H (\mathfrak{m}^* \times V)`, its form and its
  moment map).
-/

public section

noncomputable section

open Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  (ωV : SymplecticForm V)

/-! ### The map $`f (a, v) = \nu + a \circ P + \mu_V(v) \circ R` -/

variable (ν : E →L[ℝ] ℝ) (P : E →L[ℝ] 𝔪) (R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K)

/-- The moment map of the fibre of the local model $`G \times_K (\mathfrak{m}^* \times V)`,
$`f (a, v) = \nu + a \circ P + \mu_V(v) \circ R`, where
$`\mu_V(v)(\kappa) = \tfrac{1}{2} \omega(\kappa_V v, v)` is the quadratic moment map of the linear
action of {lean}`K` on $`(V, \omega)` ({name}`TauCeti.SymplecticForm.linearActionMomentMap`). -/
def localModelMap (p : StrongDual ℝ 𝔪 × V) : E →L[ℝ] ℝ :=
  ν + p.1.comp P + LinearMap.toContinuousLinearMap
    ((SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2).comp R.toLinearMap)

omit [FiniteDimensional ℝ V] in
/-- The fibre moment map of the local model evaluated at $`\xi \in \mathfrak{g}`. -/
@[simp]
theorem localModelMap_apply (p : StrongDual ℝ 𝔪 × V) (ξ : E) :
    localModelMap ωV ν P R p ξ =
      ν ξ + p.1 (P ξ) + SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2 (R ξ) :=
  (rfl)

/-- The fibre moment map of the local model is smooth: it is the sum of a constant, a continuous
linear map and a continuous quadratic map. -/
theorem contDiff_localModelMap : ContDiff ℝ ∞ (localModelMap ωV ν P R) :=
  (contDiff_const.add (contDiff_fst.clm_comp contDiff_const)).add
    ((ωV.contDiff_linearActionMomentMap_comp R).comp contDiff_snd)

omit [FiniteDimensional ℝ V] in
/-- At the base point $`(0, 0)` the fibre moment map of the local model is {lean}`ν`. -/
@[simp]
theorem localModelMap_zero : localModelMap ωV ν P R 0 = ν := by
  ext ξ
  simp [localModelMap_apply]

omit [FiniteDimensional ℝ V] in
/-- Along the line through $`u = (a, v)`, $`f(t u) = \nu + t (a \circ P) + t^2 \mu_V(v) \circ R`. -/
private theorem localModelMap_real_smul (t : ℝ) (u : StrongDual ℝ 𝔪 × V) :
    localModelMap ωV ν P R (t • u) =
      ν + t • u.1.comp P + (t ^ 2) • (localModelMap ωV ν P R u - ν - u.1.comp P) := by
  ext ξ
  simp only [localModelMap_apply, Prod.smul_fst, Prod.smul_snd, add_apply,
    smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    SymplecticForm.linearActionMomentMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- *The derivative of the fibre moment map at the base point* is $`(a, v) \mapsto a \circ P`: the
quadratic slice moment map has zero derivative at the origin. -/
theorem fderiv_localModelMap_zero (u : StrongDual ℝ 𝔪 × V) :
    fderiv ℝ (localModelMap ωV ν P R) 0 u = u.1.comp P := by
  -- Differentiate `t ↦ f (t u)` at `0` in two ways: by the chain rule, and from its expression
  -- as a polynomial in `t`.
  have hchain := ((contDiff_localModelMap ωV ν P R).differentiable (by simp) 0).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const u) (zero_smul ℝ u).symm
  have hpoly : HasDerivAt (fun t : ℝ ↦ localModelMap ωV ν P R (t • u)) (u.1.comp P) 0 := by
    simp_rw [localModelMap_real_smul]
    exact (((hasDerivAt_const (0 : ℝ) ν).add ((hasDerivAt_id (0 : ℝ)).smul_const
      (u.1.comp P))).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
        (localModelMap ωV ν P R u - ν - u.1.comp P))).congr_deriv (by simp)
  simpa using hchain.unique hpoly

/-- The derivative of the fibre moment map at the base point, read as a manifold derivative:
$`df_0(a, v) = a \circ P`. -/
theorem mvfderiv_localModelMap_zero (u : TangentSpace 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 0) :
    mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (localModelMap ωV ν P R) 0 u = u.1.comp P := by
  rw [mvfderiv_eq_fderiv_apply]
  exact fderiv_localModelMap_zero ωV ν P R u

/-! ### The fibre form $`\operatorname{pr}_V^* \omega` -/

variable (𝔪) in
/-- The two-form $`\operatorname{pr}_V^* \omega` on the fibre $`\mathfrak{m}^* \times V` of the
local model $`G \times_K (\mathfrak{m}^* \times V)`: it pairs $`(a, u)` and $`(b, w)` to
$`\omega(u, w)` ({forward}`TauCeti.CotangentBundle.eval₂_localModelForm`). -/
def localModelForm : SmoothTwoForm 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V) :=
  SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff ωV.constSmooth

/-- The fibre form of the local model pairs $`(a, u)` and $`(b, w)` to $`\omega(u, w)`. -/
theorem eval₂_localModelForm (p : StrongDual ℝ 𝔪 × V)
    (u w : TangentSpace 𝓘(ℝ, StrongDual ℝ 𝔪 × V) p) :
    (localModelForm 𝔪 ωV).eval₂ p u w = ωV u.2 w.2 := by
  rw [localModelForm, SmoothForm.eval₂_mpullback, ωV.eval₂_constSmooth_mfderiv_eq,
    mvfderiv_eq_fderiv_apply, mvfderiv_eq_fderiv_apply, fderiv_snd]
  -- `snd u` is `u.2`, read through the identification of the tangent space with the model.
  rfl

/-- The fibre form of the local model is closed. -/
theorem isClosed_localModelForm : (localModelForm 𝔪 ωV).IsClosed :=
  ωV.isClosed_constSmooth.mpullback Prod.snd
    (contDiff_snd (𝕜 := ℝ) (E := StrongDual ℝ 𝔪) (F := V)).contMDiff

variable [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]

/-- *The fibre form of the local model is {lean}`K`-invariant*: an element of {lean}`K` preserves it
when it acts on {lean}`V` by a linear symplectomorphism. -/
theorem mpullback_smul_localModelForm (k : K) (hω : ∀ u w : V, ωV (k • u) (k • w) = ωV u w) :
    SmoothForm.mpullback (fun p : StrongDual ℝ 𝔪 × V ↦ k • p)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV := by
  rw [localModelForm, SmoothForm.mpullback_mpullback_of_comp_eq _ _ contDiff_snd.contMDiff
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) k)
    (funext fun p ↦ Prod.smul_snd k p), ωV.mpullback_smul_constSmooth 𝓘(ℝ, F) hω]

/-- *An element of {lean}`K` preserves the fibre form of the local model exactly when it acts on
{lean}`V` by a linear symplectomorphism.* The pullback of $`\operatorname{pr}_V^* \omega` by
{lean}`k` evaluates on $`(0, u)` and $`(0, w)` at the origin to $`\omega(k \cdot u, k \cdot w)`. -/
theorem mpullback_smul_localModelForm_eq_iff (k : K) :
    SmoothForm.mpullback (fun p : StrongDual ℝ 𝔪 × V ↦ k • p)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV ↔ ∀ u w : V, ωV (k • u) (k • w) = ωV u w := by
  refine ⟨fun h u w ↦ ?_, fun h ↦ mpullback_smul_localModelForm (F := F) ωV k h⟩
  -- The second component of `d(k •)₀ (0, u)` is `k • u`, since `snd ∘ (k •) = (k •) ∘ snd`.
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap ℝ V k)
  have hd : DifferentiableAt ℝ (fun p : StrongDual ℝ 𝔪 × V ↦ k • p) 0 :=
    ((ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) (n := ∞) k).contDiff.differentiable
      (by simp)) 0
  have hsnd (x : StrongDual ℝ 𝔪 × V) :
      (fderiv ℝ (fun p : StrongDual ℝ 𝔪 × V ↦ k • p) 0 x).2 = k • x.2 := by
    have hcomp : (fun p : StrongDual ℝ 𝔪 × V ↦ (k • p).2) = L.comp (.snd ℝ _ _) := by
      ext p
      simp [L]
    have := fderiv.snd hd
    rw [hcomp, ContinuousLinearMap.fderiv] at this
    simpa [L] using congrArg (· x) this.symm
  -- Evaluate both sides at the origin on the tangent vectors corresponding to `(0, u)` and
  -- `(0, w)` under the canonical identification `fromTangentSpace` of the tangent space of the
  -- vector space `𝔪* × V` with `𝔪* × V`.
  have := congrArg (fun σ : SmoothTwoForm 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V) ↦
    σ.eval₂ 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm (0, u))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm (0, w))) h
  -- `mfderiv_eq_fderiv` conjugates `fderiv` by these identifications; cancel them, then use
  -- `hsnd`.
  rw [SmoothForm.eval₂_mpullback, eval₂_localModelForm, eval₂_localModelForm,
    mfderiv_eq_fderiv] at this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at this
  simpa only [NormedSpace.fromTangentSpace_symm_apply, hsnd] using this

variable [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K]

/-- *The quadratic moment map of the slice is a moment map of the fibre.* When {lean}`K` acts on
{lean}`V` by linear symplectomorphisms, $`(a, v) \mapsto \mu_V(v)` is a moment map of the action of
{lean}`K` on $`(\mathfrak{m}^* \times V, \operatorname{pr}_V^* \omega)`: it is the pullback of the
moment map $`\mu_V` of $`(V, \omega)` along the equivariant projection $`pr_V`. -/
theorem isMomentMap_localModelForm_linearActionMomentMap
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) :
    (localModelForm 𝔪 ωV).IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
      fun p ↦ SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2 := by
  -- The projection `pr_V` is equivariant, so it relates the fundamental vector fields.
  have hrel (κ : GroupLieAlgebra 𝓘(ℝ, F) K) (p : StrongDual ℝ 𝔪 × V) :
      mfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, V) Prod.snd p
        (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V)
          (StrongDual ℝ 𝔪 × V) κ p) =
        InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, V) V κ p.2 := by
    rw [InfinitesimalAction.fundamental_apply, InfinitesimalAction.fundamental_apply]
    exact mfderiv_fundamentalVectorField_of_map_smul
      ((contDiff_snd (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
      ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, F)) (n := ∞) p).mdifferentiableAt
        (by simp)) (fun k ↦ Prod.smul_snd k p) κ
  rw [localModelForm]
  exact (ωV.isMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F)) hω).mpullback
    contDiff_snd.contMDiff hrel

/-- *The fibre moment map of the local model restricts to a moment map of {lean}`K`.* The
restriction $`p \mapsto f p \circ \iota` of $`f` to the Lie algebra $`\mathfrak{k}` of {lean}`K` is
the moment map $`\nu \circ \iota + \mu_V \circ pr_V` of the action of {lean}`K` on
$`(\mathfrak{m}^* \times V, \operatorname{pr}_V^* \omega)`, when {lean}`P` vanishes on
$`\mathfrak{k}` and {lean}`R` restricts to the identity of $`\mathfrak{k}`. -/
theorem isMomentMap_localModelForm (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hPι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, P (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0)
    (hRι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, R (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ) :
    (localModelForm 𝔪 ωV).IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
      fun p ↦ (localModelMap ωV ν P R p : E →ₗ[ℝ] ℝ) ∘ₗ
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap := by
  convert (isMomentMap_localModelForm_linearActionMomentMap ωV hω).add_const
    ((ν : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap) using 1
  funext p
  ext κ
  -- `(f p ∘ ι) κ` is `f p (ι κ)` by definition of the composition.
  have hκ := localModelMap_apply ωV ν P R p (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ)
  rw [hPι, hRι, map_zero, add_zero, add_comm] at hκ
  exact hκ

variable {ωV ν P R}

/-- *On $`\mathfrak{k}` the fibre map of the local model is $`\nu|_{\mathfrak{k}} + \mu_V`.* If the
restriction $`p \mapsto f p \circ \iota` of $`f` to the Lie algebra $`\mathfrak{k}` of {lean}`K` is
a moment map of $`(\mathfrak{m}^* \times V, \operatorname{pr}_V^* \omega)`, and {lean}`K` acts on
{lean}`V` by linear symplectomorphisms, then $`f(a, v) \circ \iota = \nu \circ \iota + \mu_V(v)`:
two moment maps on the connected space $`\mathfrak{m}^* \times V` differ by a constant, and both
take the value $`\nu \circ \iota` at the origin. -/
theorem localModelMap_comp_eq_add_linearActionMomentMap
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hμ : (localModelForm 𝔪 ωV).IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
      fun p ↦ (localModelMap ωV ν P R p : E →ₗ[ℝ] ℝ) ∘ₗ
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
    (p : StrongDual ℝ 𝔪 × V) :
    (localModelMap ωV ν P R p : E →ₗ[ℝ] ℝ) ∘ₗ
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap =
      (ν : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap +
        SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2 := by
  obtain ⟨c, hc⟩ :=
    ((isMomentMap_localModelForm_linearActionMomentMap ωV hω).isMomentMap_iff_exists_eq_add).1 hμ
  -- At the origin `f = ν` and `μ_V = 0`, so the constant `c` is `ν ∘ ι`.
  have h0 := congrFun hc 0
  simp only [localModelMap_zero, Prod.snd_zero, SymplecticForm.linearActionMomentMap_zero,
    zero_add] at h0
  rw [congrFun hc p, ← h0, add_comm]

/-- *The level of the fibre map of the local model through the base point* is the zero level of the
slice: if the restriction of $`f` to $`\mathfrak{k}` is a moment map of
$`(\mathfrak{m}^* \times V, \operatorname{pr}_V^* \omega)`, {lean}`K` acts on {lean}`V` by linear
symplectomorphisms and {lean}`P` is onto, then $`f(a, v) = \nu` exactly when $`a = 0` and
$`\mu_V(v) = 0`. -/
theorem localModelMap_eq_iff (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hμ : (localModelForm 𝔪 ωV).IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
      fun p ↦ (localModelMap ωV ν P R p : E →ₗ[ℝ] ℝ) ∘ₗ
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
    (hP : Surjective P) (p : StrongDual ℝ 𝔪 × V) :
    localModelMap ωV ν P R p = ν ↔
      p.1 = 0 ∧ SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2 = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ContinuousLinearMap.ext fun ξ ↦ by simp [h₁, h₂]⟩
  -- On `𝔨` the equation reads `ν ∘ ι = ν ∘ ι + μ_V(v)`.
  have hμ0 : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2 = 0 := by
    have := localModelMap_comp_eq_add_linearActionMomentMap hω hμ p
    rwa [h, left_eq_add] at this
  -- Then it reads `a ∘ P = 0`, so `a = 0` since `P` is onto.
  refine ⟨ContinuousLinearMap.ext fun m ↦ ?_, hμ0⟩
  obtain ⟨ξ, rfl⟩ := hP m
  simpa [hμ0] using DFunLike.congr_fun h ξ

omit [FiniteDimensional ℝ V] [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K] in
/-- *The image of the fibre map of the local model.* Let $`\iota : \mathfrak{k} \to \mathfrak{g}` be
the inclusion, let {lean}`R` restrict to the identity of $`\mathfrak{k}`, and let {lean}`P` vanish
on $`\mathfrak{k}`, have a section {lean}`j` and kernel contained in $`\mathfrak{k}`, as for the
projections of a splitting $`\mathfrak{g} = \mathfrak{k} \oplus j(\mathfrak{m})`. This is the case
$`\mathfrak{q} = 0`, when the coadjoint stabilizer of {lean}`ν` is all of $`\mathfrak{g}`, for
instance for a commutative group. Then a covector $`c \in \mathfrak{g}^*` is a value
$`\nu + a \circ P + \mu_V(v) \circ R` of the fibre map exactly when its restriction to
$`\mathfrak{k}` is $`\nu|_{\mathfrak{k}} + \mu_V(v)` for some $`v \in V`. -/
theorem range_localModelMap [FiniteDimensional ℝ 𝔪]
    (hPι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, P (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0)
    (hRι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, R (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ)
    {j : 𝔪 →ₗ[ℝ] E} (hj : ∀ m, P (j m) = m)
    (hker : ∀ ξ, P ξ = 0 →
      ξ ∈ LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap) :
    Set.range (localModelMap ωV ν P R) = {c : E →L[ℝ] ℝ | ∃ v : V,
      (c : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap =
        (ν : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap +
          SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v} := by
  set ι := K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  set μV := SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV
  ext c
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.2, LinearMap.ext fun κ ↦ ?_⟩
    -- `(f z ∘ ι) κ` is `f z (ι κ)` by definition of the composition.
    have hκ := localModelMap_apply ωV ν P R z (ι κ)
    rw [hPι, hRι, map_zero, add_zero] at hκ
    exact hκ
  · rintro ⟨v, hv⟩
    -- The covector `δ = c - ν - μ_V(v) ∘ R` vanishes on `𝔨`, so it factors through `P`.
    set δ : E →L[ℝ] ℝ := c - ν - LinearMap.toContinuousLinearMap ((μV v).comp R.toLinearMap)
    refine ⟨(LinearMap.toContinuousLinearMap (δ.toLinearMap ∘ₗ j), v), ?_⟩
    ext ξ
    -- `ξ - j (P ξ)` lies in the kernel of `P`, hence is `ι κ` for some `κ ∈ 𝔨`, where `c` is
    -- `ν + μ_V(v)` and `R` is the identity.
    obtain ⟨κ, hκ⟩ := hker (ξ - j (P ξ)) (by simp [hj])
    -- `(c ∘ ι) κ` is `c (ι κ)` by definition of the composition.
    have hc : c (ι κ) = ν (ι κ) + μV v κ := LinearMap.congr_fun hv κ
    have hR := hRι κ
    rw [ContinuousLinearMap.coe_coe] at hκ
    rw [hκ, map_sub, map_sub] at hc
    rw [hκ, map_sub] at hR
    have hμ : μV v (R ξ) - μV v (R (j (P ξ))) = μV v κ := by rw [← map_sub, hR]
    simp only [localModelMap_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      ContinuousLinearMap.coe_coe, Function.comp_apply]
    simp only [δ, sub_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    linarith

variable (ωV ν P R)

variable [LieGroup I ∞ G]

omit [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)] in
/-- *The fibre moment map of the local model is equivariant*,
$`f(k \cdot p) = \operatorname{Ad}^*_k (f(p))`, when {lean}`ν` is fixed by the coadjoint action of
{lean}`K`, $`a \mapsto a \circ P` intertwines the action of {lean}`K` on $`\mathfrak{m}^*` with its
coadjoint action, {lean}`R` intertwines the adjoint actions, and {lean}`K` acts on {lean}`V` by
linear symplectomorphisms. -/
theorem localModelMap_smul
    (hν : ∀ k : K, ν.comp (Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹) = ν)
    (hPK : ∀ (k : K) (a : StrongDual ℝ 𝔪),
      (k • a).comp P = (a.comp P).comp (Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹))
    (hR : ∀ (k : K) (ξ : E), R (Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹ ξ) =
      Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, F)) k⁻¹ (R ξ))
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (k : K) (p : StrongDual ℝ 𝔪 × V) :
    localModelMap ωV ν P R (k • p) =
      (localModelMap ωV ν P R p).comp (Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹) := by
  ext ξ
  set Ad := Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹
  have hμ := (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F)) hω).apply_smul k p.2
  -- A composite `φ ∘ Ad_{k⁻¹}` evaluates at `ξ` to `φ (Ad_{k⁻¹} ξ)` by definition.
  have h₁ : ν (Ad ξ) = ν ξ := DFunLike.congr_fun (hν k) ξ
  have h₂ : (k • p.1) (P ξ) = p.1 (P (Ad ξ)) := DFunLike.congr_fun (hPK k p.1) ξ
  trans ν (Ad ξ) + p.1 (P (Ad ξ)) +
    SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2 (R (Ad ξ))
  · rw [localModelMap_apply, Prod.smul_fst, Prod.smul_snd, hμ, Lie.coadjointRepresentation_apply,
      ← hR, h₁, h₂]
  · exact (localModelMap_apply ωV ν P R p _).symm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)] in
/-- *The moment map of the local model on its zero orbit*: at $`[g, 0, 0]` the moment map
$`[g, a, v] \mapsto \operatorname{Ad}^*_g (\nu + a \circ P + \mu_V(v) \circ R)` of the local model
is $`\operatorname{Ad}^*_g \nu`; in particular it takes the value {lean}`ν` at the base point
$`[1, 0, 0]`. -/
theorem balancedProductInducedMomentMap_localModelMap_mk_zero
    (hfK : ∀ (k : K) (p : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • p) =
      localModelMap ωV ν P R p ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹) (g : G) :
    balancedProductInducedMomentMap G hfK
        (BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V)) =
      Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) := by
  rw [balancedProductInducedMomentMap_mk, localModelMap_zero]

/-! ### The local model $`G \times_K (\mathfrak{m}^* \times V)` -/

section BalancedProduct

variable [FiniteDimensional ℝ 𝔪] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [I.Boundaryless]
  [IsClosed (K : Set G)]
  {hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R)}
  {hfK : ∀ (k : K) (p : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • p) =
    localModelMap ωV ν P R p ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun p : StrongDual ℝ 𝔪 × V ↦ k • p)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV}
  {hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun p ↦ (localModelMap ωV ν P R p : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

/-- *The form of the local model at its base point.* On images of tangent vectors $`(\xi, a, u)` and
$`(\zeta, b, w)` at $`(1, 0, 0)`, the induced form of $`G \times_K (\mathfrak{m}^* \times V)` is

$`b(P \xi) - a(P \zeta) + \nu [\xi, \zeta] + \omega(u, w)`:

the pairing of {lean}`𝔪` with $`\mathfrak{m}^*`, the Kirillov–Kostant–Souriau tensor of {lean}`ν`
and the symplectic form of the slice. -/
theorem eval₂_balancedProductInducedForm_localModelForm_mfderiv_one_zero
    (v w : TangentSpace (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
      (K.toRightTranslation 1, (0 : StrongDual ℝ 𝔪 × V))) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V)))
          (K.toRightTranslation 1, 0))
        (mfderiv (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V)))) _ v)
        (mfderiv (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V)))) _ w) =
      w.2.1 (P v.1) - v.2.1 (P w.1) +
        Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (ν : E →ₗ[ℝ] ℝ) v.1 w.1 +
        ωV v.2.2 w.2.2 := by
  rw [eval₂_balancedProductInducedForm_mfderiv_one]
  have hw := mvfderiv_localModelMap_zero ωV ν P R w.2
  have hv := mvfderiv_localModelMap_zero ωV ν P R v.2
  have hσ := eval₂_localModelForm ωV 0 v.2 w.2
  simp only [hw, hv, hσ, localModelMap_zero]
  -- `(b ∘ P) ξ` is `b (P ξ)` and the Kirillov form of `ν` is read through `ν : 𝔤 →ₗ ℝ`, both by
  -- definition.
  rfl

/-! ### The tangent space at the base point -/

section Tangent

variable {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G}

variable (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
  (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
    (LinearMap.range (j.coprod 𝔮.subtype)))

variable (F) in
/-- *The tangent space of the local model at its base point.* Let
$`j : \mathfrak{m} \to \mathfrak{g}` be a section of {lean}`P` and
$`\mathfrak{q} \subseteq \mathfrak{g}` a subspace on which {lean}`P` vanishes, such that
$`j(\mathfrak{m}) \oplus \mathfrak{q}` is a complement of $`\mathfrak{k}`. Then
$`((m, a), (q, u)) \mapsto dq(j m + q, a, u)`, for the differential $`dq` of the projection
$`G \times (\mathfrak{m}^* \times V) \to G \times_K (\mathfrak{m}^* \times V)` at $`(1, 0, 0)`, is a
linear isomorphism

$`(\mathfrak{m} \times \mathfrak{m}^*) \times (\mathfrak{q} \times V) \simeq T_{[1, 0, 0]} (G \times_K (\mathfrak{m}^* \times V))`

from the model of the linear normal form. -/
def localModelTangentEquiv :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V)))
          (K.toRightTranslation 1, (0 : StrongDual ℝ 𝔪 × V))) :=
  letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  (LinearEquiv.prodProdProdComm ℝ 𝔪 (Module.Dual ℝ 𝔪) 𝔮 V ≪≫ₗ
    (LinearEquiv.refl ℝ (𝔪 × 𝔮)).prodCongr
      (LinearMap.toContinuousLinearMap.prodCongr (LinearEquiv.refl ℝ V))) ≪≫ₗ
    BalancedProduct.tangentEquivOfIsCompl F (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
      (fun k ↦ smul_zero k)
      (LinearMap.injective_coprod_subtype_of_leftInverse
      (L := GroupLieAlgebra I G) (P := (P : E →ₗ[ℝ] 𝔪)) hj hP𝔮) hC

omit [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] in
@[simp]
theorem localModelTangentEquiv_apply (x : (𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    localModelTangentEquiv (P := P) F hj hP𝔮 hC x =
      mfderiv (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V))))
        (K.toRightTranslation 1, 0)
        ((j x.1.1 + (x.2.1 : GroupLieAlgebra I G), LinearMap.toContinuousLinearMap x.1.2, x.2.2) :
          TangentSpace (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
            (K.toRightTranslation 1, (0 : StrongDual ℝ 𝔪 × V))) := by
  -- The reassociation and the identification `𝔪* ≃ StrongDual ℝ 𝔪` act by definition.
  exact BalancedProduct.tangentEquivOfIsCompl_apply (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
    (fun k ↦ smul_zero k)
    (LinearMap.injective_coprod_subtype_of_leftInverse
      (L := GroupLieAlgebra I G) (P := (P : E →ₗ[ℝ] 𝔪)) hj hP𝔮) hC
    ((x.1.1, x.2.1), (LinearMap.toContinuousLinearMap x.1.2, x.2.2))

/-- *The form of the local model at its base point is the linear normal form.* Read through
{name}`TauCeti.CotangentBundle.localModelTangentEquiv`, the induced form of
$`G \times_K (\mathfrak{m}^* \times V)` at $`[1, 0, 0]` is

$`((m, a), (q, u)), ((m', b), (q', w)) \mapsto b(m) - a(m') + \nu [q, q'] + \omega(u, w)`,

the sum of the canonical form of $`\mathfrak{m} \times \mathfrak{m}^*`, the Kirillov form of
{lean}`ν` on {lean}`𝔮` and the form of {lean}`V`, when $`j(\mathfrak{m})` lies in the coadjoint
stabilizer $`\mathfrak{g}_{\nu} = \{\xi \mid \nu [\xi, \cdot] = 0\}`. -/
theorem eval₂_balancedProductInducedForm_localModelTangentEquiv
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (x y : (𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V)))
          (K.toRightTranslation 1, 0))
        (localModelTangentEquiv (P := P) F hj hP𝔮 hC x)
        (localModelTangentEquiv (P := P) F hj hP𝔮 hC y) =
      y.1.2 x.1.1 - x.1.2 y.1.1 + ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) +
        ωV x.2.2 y.2.2 := by
  rw [localModelTangentEquiv_apply, localModelTangentEquiv_apply]
  refine (eval₂_balancedProductInducedForm_localModelForm_mfderiv_one_zero ωV ν P R (F := F)
    (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ)
    ((j x.1.1 + (x.2.1 : GroupLieAlgebra I G), LinearMap.toContinuousLinearMap x.1.2, x.2.2) :
      TangentSpace (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
        (K.toRightTranslation 1, (0 : StrongDual ℝ 𝔪 × V)))
    ((j y.1.1 + (y.2.1 : GroupLieAlgebra I G), LinearMap.toContinuousLinearMap y.1.2, y.2.2) :
      TangentSpace (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
        (K.toRightTranslation 1, (0 : StrongDual ℝ 𝔪 × V)))).trans ?_
  -- `P (j m + q) = m`; the addition of `GroupLieAlgebra I G` is that of `E` by definition.
  have hP (z : (𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) :
      P (j z.1.1 + (z.2.1 : GroupLieAlgebra I G)) = z.1.1 := by
    have h := map_add (M := E) P (j z.1.1) (z.2.1 : GroupLieAlgebra I G)
    rw [hj, hP𝔮 _ z.2.1.property, add_zero] at h
    exact h
  -- `j(𝔪)` lies in the kernel of the Kirillov form of `ν`, read on `GroupLieAlgebra I G`.
  have hjB (m : 𝔪) (ζ : GroupLieAlgebra I G) :
      Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (ν : E →ₗ[ℝ] ℝ) (j m) ζ = 0 :=
    (Module.Dual.kirillovForm_apply _ _ _).trans (hjν m ζ)
  have hBj (ζ : GroupLieAlgebra I G) (m : 𝔪) :
      Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (ν : E →ₗ[ℝ] ℝ) ζ (j m) = 0 :=
    ((Module.Dual.isAlt_kirillovForm _).neg_eq (j m) ζ).symm.trans
      (neg_eq_zero.2 (hjB m ζ))
  -- By bilinearity only `ν ⁅q, q'⁆` survives; it is the Kirillov form of `ν` by definition.
  have hν : Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (ν : E →ₗ[ℝ] ℝ)
      (j x.1.1 + (x.2.1 : GroupLieAlgebra I G)) (j y.1.1 + (y.2.1 : GroupLieAlgebra I G)) =
        ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) := by
    rw [LinearMap.map_add₂, hjB, zero_add, map_add, hBj, zero_add]
    exact Module.Dual.kirillovForm_apply _ _ _
  dsimp only
  rw [hP x, hP y, hν, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap']

end Tangent

variable (hPν : ∀ m : 𝔪, ∃ κ : GroupLieAlgebra I G,
    (∀ ζ : GroupLieAlgebra I G, ν (⁅κ, ζ⁆ : GroupLieAlgebra I G) = 0) ∧ P κ = m)
  (hKν : ∀ ξ : GroupLieAlgebra I G,
    (∀ ζ : GroupLieAlgebra I G, ν (⁅ξ, ζ⁆ : GroupLieAlgebra I G) = 0) → P ξ = 0 →
      ∃ κ : GroupLieAlgebra 𝓘(ℝ, F) K, K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = ξ)
include hPν hKν

/-- *The local model is nondegenerate along its zero orbit.* Suppose that {lean}`P` maps the
coadjoint stabilizer $`\mathfrak{g}_{\nu} = \{\xi \mid \nu [\xi, \cdot] = 0\}` onto {lean}`𝔪`, and
that every $`\xi \in \mathfrak{g}_{\nu}` with $`P \xi = 0` lies in $`\mathfrak{k}`; for the model,
where {lean}`P` is the projection onto {lean}`𝔪` along $`\mathfrak{k} \oplus \mathfrak{q}`, this
says $`\mathfrak{g}_{\nu} = \mathfrak{k} \oplus \mathfrak{m}`. Then the induced form of
$`G \times_K (\mathfrak{m}^* \times V)` is nondegenerate at every point $`[g, 0, 0]`. -/
theorem nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm_mk (g : G) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ((balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).bilinFormAt
        (BalancedProduct.mk K (K.toRightTranslation g)
          (0 : StrongDual ℝ 𝔪 × V))).Nondegenerate := by
  -- Identify `T₀(𝔪* × V)` with `𝔪* × V`, read with the algebraic dual of `𝔪`.
  let e : (StrongDual ℝ 𝔪 × V) ≃ₗ[ℝ] Module.Dual ℝ 𝔪 × V :=
    LinearMap.toContinuousLinearMap.symm.prodCongr (LinearEquiv.refl ℝ V)
  have h1 := nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one (hf := hf) (hfK := hfK)
    (hσK := hσK) (hμ := hμ) (n := (0 : StrongDual ℝ 𝔪 × V)) (fun k ↦ smul_zero k) e
    P.toLinearMap ωV.nondegenerate.1
    -- `(a ∘ P) ξ` is the algebraic dual vector of `a` evaluated at `P ξ`, by definition.
    (fun u ξ ↦ by rw [mvfderiv_localModelMap_zero]; rfl)
    (fun u w ↦ eval₂_localModelForm ωV 0 u w) (by rw [localModelMap_zero]; exact hPν)
    (by rw [localModelMap_zero]; exact hKν)
  exact (nondegenerate_bilinFormAt_balancedProductInducedForm_mk_iff g 0).2 h1

/-- *The local model is symplectic near its zero orbit.* Under the hypotheses of
{name}`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm_mk`,
the induced form of $`G \times_K (\mathfrak{m}^* \times V)` is nondegenerate on an open
{lean}`G`-invariant set containing the zero orbit $`\{[g, 0, 0]\}`. -/
theorem exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ∃ U : Set (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)), IsOpen U ∧
      (∀ (g : G) (y : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)),
        y ∈ U → g • y ∈ U) ∧
      (∀ g : G, BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V) ∈ U) ∧
      ∀ y ∈ U, ((balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).bilinFormAt
        y).Nondegenerate :=
  exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm
    (nondegenerate_bilinFormAt_balancedProductInducedForm_localModelForm_mk ωV ν P R hPν hKν 1)

end BalancedProduct

end TauCeti.CotangentBundle

/-! ### The model at a fixed point -/

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section FixedPoint

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) ∞ G V]
  (ωV : SymplecticForm V) (ν : E →L[ℝ] ℝ)

variable (I G) in
/-- *The fibre momentum map of the local model at a fixed point*, $`v \mapsto \nu + \mu_V(v)`, where
$`\mu_V(v)(\xi) = \tfrac{1}{2} \omega_V(\xi_V v, v)` is the quadratic momentum map of a linear
action of {lean}`G` on {lean}`V` ({name}`TauCeti.SymplecticForm.linearActionMomentMap`). At a fixed
point the stabilizer is all of {lean}`G`, $`\mathfrak{m} = 0`, and this is the fibre map of the
model $`G \times_G V`. -/
def fixedPointModelMap (v : V) : E →L[ℝ] ℝ :=
  -- The composite with the identity of `E` reads `μ_V(v)`, a functional on `𝔤 = T_1 G`, on the
  -- model space `E` of `G`.
  ν + LinearMap.toContinuousLinearMap
    ((SymplecticForm.linearActionMomentMap I G ωV v).comp (LinearMap.id : E →ₗ[ℝ] E))

omit [FiniteDimensional ℝ V] in
/-- The fibre momentum map of the local model at a fixed point is $`\nu + \mu_V(v)`. -/
@[simp]
theorem fixedPointModelMap_apply (v : V) (ξ : E) :
    fixedPointModelMap I G ωV ν v ξ = ν ξ + SymplecticForm.linearActionMomentMap I G ωV v ξ :=
  (rfl)

/-- The fibre momentum map of the local model at a fixed point is smooth: it is a constant plus
the quadratic momentum map, for any linear action. -/
theorem contDiff_fixedPointModelMap : ContDiff ℝ ∞ (fixedPointModelMap I G ωV ν) :=
  contDiff_const.add (ωV.contDiff_linearActionMomentMap_comp (ContinuousLinearMap.id ℝ E))

variable [LieGroup I ∞ G] {ωV} (hω : ∀ (g : G) (u w : V), ωV (g • u) (g • w) = ωV u w)

include hω in
/-- *The fibre momentum map at a fixed point is equivariant*:
$`\nu + \mu_V(g \cdot v) = \operatorname{Ad}^*_g (\nu + \mu_V(v))` for every {lean}`g` when
{lean}`ν` is fixed by the coadjoint action. -/
theorem fixedPointModelMap_smul
    (hν : ∀ g : G, ν.comp (Lie.adjointContinuousLinearMap (I := I) g⁻¹) = ν) (g : G) (v : V) :
    fixedPointModelMap I G ωV ν (g • v) =
      (fixedPointModelMap I G ωV ν v).comp (Lie.adjointContinuousLinearMap (I := I) g⁻¹) := by
  ext ξ
  have hμ := (ωV.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).apply_smul g v
  rw [fixedPointModelMap_apply, hμ]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun (hν g) ξ).symm
    (Lie.coadjointRepresentation_apply g _ ξ)

variable {K : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]

include hω in
/-- *The fibre momentum map at a fixed point restricts to the momentum map of {lean}`K`*:
$`v \mapsto (\nu + \mu_V(v)) \circ d\iota` is a momentum map of the action of a Lie subgroup
{lean}`K` on $`(V, \omega_V)`, for the inclusion $`\iota : K \to G`. -/
theorem isMomentMap_fixedPointModelMap :
    ωV.constSmooth.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, V) V)
      fun v ↦ (fixedPointModelMap I G ωV ν v : E →ₗ[ℝ] ℝ) ∘ₗ
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap := by
  have h := ((ωV.isMomentMap_linearActionMomentMap (I := I) (G := G) hω).comp_monoidHom
    K.subtype
    ((SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (n := ∞) K).mdifferentiableAt
      (by simp))
    fun _ _ ↦ rfl).add_const
    ((ν : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
  convert h using 1
  funext v
  ext κ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact add_comm _ _

end FixedPoint

end TauCeti.CotangentBundle
