/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Hamiltonian.Linearization
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Time-dependent contact Hamiltonian flows

Let $`\alpha` be a contact form on a finite-dimensional boundaryless manifold $`M`, with Reeb vector
field $`R_{\alpha}` and contact distribution $`\xi = \ker \alpha`, and let
$`G : \mathbb{R} \to M \to \mathbb{R}` be a time-dependent Hamiltonian, jointly smooth in time and
point. At each time $`u` the contact Hamiltonian vector field $`X_{G_u}`
({name}`TauCeti.SmoothForm.contactHamiltonianVectorField`) is defined by $`\alpha(X_{G_u}) = G_u`
and $`\iota_{X_{G_u}} d\alpha = (R_{\alpha} G_u) \alpha - dG_u`. This file studies the
time-dependent flow $`\varphi_{s,t}` of $`u \mapsto X_{G_u}` ({name}`TauCeti.timeDependentFlowOf`),
wherever it is defined; no completeness is assumed.

* *Regularity.* The field $`(u, x) \mapsto X_{G_u}(x)` is jointly $`C^n` when $`G` is jointly
  $`C^{n+1}`
  ({name}`TauCeti.SmoothForm.IsContactForm.contMDiff_contactHamiltonianVectorField_uncurry`, in
  {module}`TauCeti.Geometry.Contact.Hamiltonian`).
* *Rescaling.* Since $`L_{X_{G_u}} \alpha = (R_{\alpha} G_u) \alpha`, the flow rescales the contact
  form along each trajectory:
  $`(\varphi_{s,t}^* \alpha)_x = \exp\left(\int_s^t (R_{\alpha} G_u)(\varphi_{s,u}(x)) \, du\right) \alpha_x`.
  So each time map pulls $`\alpha` back to a positive multiple of itself wherever it is defined.
* *Second-order zeros.* At a point $`p` where every $`G_u` vanishes together with its differential,
  every $`X_{G_u}` vanishes, so the flow fixes $`p` for all times. The rescaling factor at $`p` is
  $`1`, since $`R_{\alpha} G_u` vanishes there, so the differential of $`\varphi_{s,t}` at $`p`
  preserves $`\alpha_p`, hence the contact hyperplane $`\xi_p`, and it preserves $`d\alpha_p` on
  $`\xi_p`. Near a set $`K` of such points, the time map from $`s` to $`t` is a partial
  diffeomorphism whose source and target are open neighbourhoods of $`K`, fixing $`K` pointwise and
  pulling $`\alpha` back to positive multiples of itself. Neither $`K` nor $`M` need be compact: the
  trajectories through $`K` are stationary and the domain of the flow is open.
* *The linearized flow.* At such a point $`p`, the differentials $`A(u) = d\varphi_{s,u}(p)`,
  operators on $`T_p M`, solve the variational equation $`A'(t) = L_t A(t)` for the linearization
  $`L_t` of $`X_{G_t}` at $`p`
  ({name}`TauCeti.hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero`), and $`L_t` is
  determined by the Hessian of $`G_t` at $`p` ({name}`TauCeti.criticalHessian`): it takes values in
  $`\xi_p`, and $`d\alpha_p(L_t w, v) = -\operatorname{Hess} G_t(p)(w, v)` for every $`v \in \xi_p`
  ({name (full := TauCeti.SmoothForm.IsContactForm.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff)}`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff`,
  in the namespace {name}`TauCeti.SmoothForm.IsContactForm`).

These are the properties of the correcting flow in the isotropic neighbourhood theorem of contact
geometry. There a time-dependent Hamiltonian, quadratic in the normal directions of an isotropic
submanifold $`N` and vanishing to second order along $`N`, is used to realize a prescribed path of
conformally symplectic normal maps: its flow is defined on a neighbourhood of $`N` up to time $`1`,
fixes $`N` and its contact line, and its linearization along $`N` is computed from the Hessian of
the Hamiltonian.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothForm.IsContactForm`.

* {forward (full := TauCeti.SmoothForm.IsContactForm.mpullback_timeDependentFlowOf_contactHamiltonianVectorField)}`mpullback_timeDependentFlowOf_contactHamiltonianVectorField`:
  the flow rescales $`\alpha`.
* {forward (full := TauCeti.SmoothForm.IsContactForm.mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero)}`mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.apply_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField)}`apply_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField`:
  at a second-order zero of the Hamiltonian, the flow preserves $`\alpha`.
* {forward (full := TauCeti.SmoothForm.IsContactForm.mextDeriv_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField)}`mextDeriv_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField`:
  there its differential preserves $`d\alpha` on $`\xi`.
* {forward (full := TauCeti.SmoothForm.IsContactForm.exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero)}`exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero`:
  the time maps near a set of second-order zeros.
* {forward (full := TauCeti.SmoothForm.IsContactForm.hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff)}`hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff`:
  the variational equation at a second-order zero, with its velocity characterized through the
  Hessian.

## References

* Hansjörg Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced
  Mathematics 109 (2008), Sections 2.3 (contact Hamiltonians and their flows) and 2.5 (the
  isotropic neighbourhood theorem).
* Andreas Kriegl and Peter W. Michor, _The Convenient Setting of Global Analysis_, Mathematical
  Surveys and Monographs 53, American Mathematical Society (1997), Section 43.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm.IsContactForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α : SmoothForm I M ℝ 1}

/-! ### The time-dependent flow -/

variable [I.Boundaryless] [T2Space M] {G : ℝ → M → ℝ}

omit [I.Boundaryless] [T2Space M] in
/-- The contact Hamiltonian vector fields of a jointly $`C^n` time-dependent Hamiltonian are jointly
$`C^m` in time and point, for $`m + 1 \le n` and $`m \le \infty`. -/
private theorem contMDiff_timeDependent_contactHamiltonianVectorField (hα : α.IsContactForm)
    {m n : WithTop ℕ∞} (hm : m ≤ ∞) (hmn : m + 1 ≤ n)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry G)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent m fun q : ℝ × M ↦
      (⟨q.2, α.contactHamiltonianVectorField (G q.1) q.2⟩ : TangentBundle I M) :=
  hα.contMDiff_contactHamiltonianVectorField_uncurry hm (hG.of_le hmn)

/-- *A time-dependent contact Hamiltonian flow rescales the contact form.* For a contact form
{lean}`α` and a jointly $`C^2` time-dependent Hamiltonian {lean}`G`, wherever the time-dependent
flow $`\varphi` of the contact Hamiltonian vector fields $`X_{G_u}` is defined from $`(s, x)` up to
time {lean}`t`, it pulls {lean}`α` back at {lean}`x` to
$`\exp\left(\int_s^t (R_{\alpha} G_u)(\varphi_{s,u}(x)) \, du\right) \cdot \alpha_x`. -/
theorem mpullback_timeDependentFlowOf_contactHamiltonianVectorField (hα : α.IsContactForm)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry G)) {s t : ℝ} {x : M}
    (h : ((s, t), x) ∈
      timeDependentFlowDomain fun u ↦ α.contactHamiltonianVectorField (G u)) :
    TauCeti.mpullback I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) α.val x =
      Real.exp (∫ u in s..t, mvfderiv I (G u)
          (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s u x)
          (α.reebVectorField
            (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s u x))) •
        α.val x := by
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX := contMDiff_timeDependent_contactHamiltonianVectorField hα (m := 1) (by simp)
    (by norm_num) hG
  refine mpullback_timeDependentFlowOf_apply_eq_exp_integral_smul hX
    (g := fun u y ↦ mvfderiv I (G u) y (α.reebVectorField y))
    (hα.contMDiff_mvfderiv_reebVectorField_uncurry (G := G) (n := 0) (by simp)
      (hG.of_le (by norm_num))).continuous α.mdifferentiable (fun u _ ↦ ?_) h
  -- At each time, `L_{X_{G_u}} α = (R_α G_u) α` by Cartan's formula.
  exact (hα.isContactHamiltonianVectorField_contactHamiltonianVectorField (G u)).mlieDerivForm_eq
    ((hX.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)).mdifferentiable one_ne_zero)

/-- *A time-dependent contact Hamiltonian flow preserves the contact form at second-order zeros of
the Hamiltonian.* For a contact form {lean}`α` and a jointly $`C^2` time-dependent Hamiltonian
{lean}`G`, let {lean}`p` be a point where every $`G_u` vanishes together with its differential.
Since the flow $`\varphi` of the contact Hamiltonian vector fields is defined at {lean}`p` for all
times and fixes it ({name}`TauCeti.mem_timeDependentFlowDomain_of_forall_eq_zero`,
{name}`TauCeti.timeDependentFlowOf_eq_self_of_forall_eq_zero`),
$`(\varphi_{s,t}^* \alpha)_p = \alpha_p`: the rescaling factor is $`1` at {lean}`p`. -/
theorem mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero
    (hα : α.IsContactForm) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry G)) {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ) :
    TauCeti.mpullback I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) α.val p =
      α.val p := by
  have h0 (u : ℝ) : α.contactHamiltonianVectorField (G u) p = 0 :=
    α.contactHamiltonianVectorField_eq_zero_of_jet_eq_zero (hp u).1 (hp u).2
  rw [hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField hG
    (mem_timeDependentFlowDomain_of_forall_eq_zero h0 s t)]
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX := contMDiff_timeDependent_contactHamiltonianVectorField hα (m := 1) (by simp)
    (by norm_num) hG
  -- The flow fixes `p`, where the rescaling rate `R_α G_u` vanishes.
  have hrate (u : ℝ) : mvfderiv I (G u) (timeDependentFlowOf X s u p)
      (α.reebVectorField (timeDependentFlowOf X s u p)) = 0 := by
    rw [timeDependentFlowOf_eq_self_of_forall_eq_zero hX h0 s u, (hp u).2, zero_apply]
  simp only [hrate, intervalIntegral.integral_zero, Real.exp_zero, one_smul]

/-- *The differential of a time-dependent contact Hamiltonian flow preserves the contact form at
second-order zeros of the Hamiltonian.* For a contact form {lean}`α` and a jointly $`C^2`
time-dependent Hamiltonian {lean}`G`, let {lean}`p` be a point where every $`G_u` vanishes together
with its differential. Then the differential at {lean}`p` of the flow $`\varphi_{s,t}` of the
contact Hamiltonian vector fields preserves $`\alpha_p`:
$`\alpha_p(d\varphi_{s,t}(p) v) = \alpha_p(v)`. In particular it preserves the contact hyperplane
$`\xi_p`, and it induces the identity on the contact line $`T_p M / \xi_p`. -/
theorem apply_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField (hα : α.IsContactForm)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry G)) {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ) (v : TangentSpace I p) :
    α.val p ![mfderiv I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) p v] =
      α.val p ![v] := by
  have h := congrArg (· ![v])
    (hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero hG hp s t)
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX := contMDiff_timeDependent_contactHamiltonianVectorField hα (m := 1) (by simp)
    (by norm_num) hG
  rw [TauCeti.mpullback_apply_one, timeDependentFlowOf_eq_self_of_forall_eq_zero hX
    (fun u ↦ α.contactHamiltonianVectorField_eq_zero_of_jet_eq_zero (hp u).1 (hp u).2) s t] at h
  exact h

/-- *The time map of a time-dependent contact Hamiltonian flow near a set of second-order zeros.*
Let {lean}`α` be a contact form on a boundaryless finite-dimensional manifold, {lean}`G` a jointly
smooth time-dependent Hamiltonian, and {lean}`K` a set of points at each of which every $`G_u`
vanishes together with its differential. Then for all times {lean}`s` and {lean}`t` the time map
$`\varphi_{s,t}` of the flow of the contact Hamiltonian vector fields is a smooth partial
diffeomorphism of {lean}`M` whose source and target are open neighbourhoods of {lean}`K`, which
fixes every point of {lean}`K` and pulls {lean}`α` back to a positive multiple of {lean}`α` on its
source. Neither {lean}`K` nor {lean}`M` need be compact, and {lean}`K` need not be closed. -/
theorem exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero (hα : α.IsContactForm)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (uncurry G)) {K : Set M}
    (hK : ∀ p ∈ K, ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ) :
    ∃ φ : PartialDiffeomorph I I M M ∞,
      ⇑φ = timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t ∧
      K ⊆ φ.source ∧ K ⊆ φ.target ∧ (∀ p ∈ K, φ p = p) ∧
      ∀ x ∈ φ.source, ∃ c : ℝ, 0 < c ∧ TauCeti.mpullback I I φ α.val x = c • α.val x := by
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX := contMDiff_timeDependent_contactHamiltonianVectorField hα le_rfl (by simp) hG
  have hφ : ⇑(timeDependentFlowPartialDiffeomorph le_top hX s t) = timeDependentFlowOf X s t :=
    funext (timeDependentFlowPartialDiffeomorph_apply le_top hX s t)
  have hK' (p : M) (hp : p ∈ K) (u : ℝ) : X u p = 0 :=
    α.contactHamiltonianVectorField_eq_zero_of_jet_eq_zero (hK p hp u).1 (hK p hp u).2
  refine ⟨timeDependentFlowPartialDiffeomorph le_top hX s t, hφ,
    fun p hp ↦ (mem_timeDependentFlowPartialDiffeomorph_source_iff le_top hX).2
      (mem_timeDependentFlowDomain_of_forall_eq_zero (hK' p hp) s t),
    fun p hp ↦ (mem_timeDependentFlowPartialDiffeomorph_target_iff le_top hX).2
      (mem_timeDependentFlowDomain_of_forall_eq_zero (hK' p hp) t s),
    fun p hp ↦ hφ ▸ timeDependentFlowOf_eq_self_of_forall_eq_zero (hX.of_le (by simp))
      (hK' p hp) s t,
    fun x hx ↦ ⟨_, Real.exp_pos _, hφ ▸
      hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField (hG.of_le (by simp))
        ((mem_timeDependentFlowPartialDiffeomorph_source_iff le_top hX).1 hx)⟩⟩

/-- *The differential of a time-dependent contact Hamiltonian flow preserves $`d\alpha` on the
contact hyperplane at second-order zeros of the Hamiltonian.* For a contact form {lean}`α` and a
jointly smooth time-dependent Hamiltonian {lean}`G`, let {lean}`p` be a point where every $`G_u`
vanishes together with its differential. Then the differential at {lean}`p` of the flow
$`\varphi_{s,t}` of the contact Hamiltonian vector fields preserves $`d\alpha_p` on the contact
hyperplane $`\xi_p`: $`d\alpha_p(d\varphi_{s,t}(p) v, d\varphi_{s,t}(p) w) = d\alpha_p(v, w)` for
$`v, w \in \xi_p`. With
{name}`TauCeti.SmoothForm.IsContactForm.apply_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField`,
it restricts to a linear symplectomorphism of $`(\xi_p, d\alpha_p)`. -/
theorem mextDeriv_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField
    (hα : α.IsContactForm) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (uncurry G)) {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ) {v w : TangentSpace I p}
    (hv : v ∈ α.kerDistribution p) (hw : w ∈ α.kerDistribution p) :
    mextDeriv α.val p
        ![mfderiv I I (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) p v,
          mfderiv I I (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) p
            w] =
      mextDeriv α.val p ![v, w] := by
  obtain ⟨φ, hφ, hsource, -, hfix, hpull⟩ :=
    hα.exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero hG
      (K := {p}) (fun _ hq ↦ (Set.mem_singleton_iff.1 hq) ▸ hp) s t
  -- At `p`, the time map pulls `α` back to `1 • α`.
  have h1 : TauCeti.mpullback I I φ α.val p = (1 : ℝ) • α.val p := by
    rw [one_smul, hφ]
    exact hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero
      (hG.of_le (by simp)) hp s t
  have h := φ.mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul
    (fun y hy ↦ (hpull y hy).imp fun _ hc ↦ hc.2) (hsource rfl)
    (isContactForm_iff_forall_isContactFormAt.1 hα p) h1
    (RoughForm.mem_ker.2 (mem_kerDistribution.1 hv))
    (RoughForm.mem_ker.2 (mem_kerDistribution.1 hw))
  rwa [hfix p rfl, one_mul, hφ] at h

/-- *The variational equation of a time-dependent contact Hamiltonian flow at a second-order zero of
the Hamiltonian.* For a contact form {lean}`α` and a jointly $`C^3` time-dependent Hamiltonian
{lean}`G`, let {lean}`p` be a point where every $`G_u` vanishes together with its differential, so
that the flow $`\varphi` of the contact Hamiltonian vector fields fixes {lean}`p` and its
differentials $`A(u) = d\varphi_{s,u}(p)` are operators on $`T_p M`. Then $`A` has derivative
{lean}`B` at time {lean}`t` exactly when, for every $`w`, the vector $`B w` lies in the contact
hyperplane $`\xi_p` and $`d\alpha_p(B w, v) = -\operatorname{Hess} G_t(p)(A(t) w, v)` for every
$`v \in \xi_p`, for the Hessian {name}`TauCeti.criticalHessian` of $`G_t` at its critical point
{lean}`p`. Since $`d\alpha_p` is nondegenerate on $`\xi_p`, these conditions determine {lean}`B`: it
is $`L_t A(t)` for the linearization $`L_t` of the contact Hamiltonian vector field of $`G_t` at
{lean}`p`, which takes values in $`\xi_p` and is computed from the Hessian of $`G_t`. -/
theorem hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff
    (hα : α.IsContactForm)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G)) {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ)
    (B : TangentSpace I p →L[ℝ] TangentSpace I p) :
    HasDerivAt (F := E →L[ℝ] E) (fun u ↦ mfderiv I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s u) p) B t ↔
      ∀ w, B w ∈ α.kerDistribution p ∧ ∀ v ∈ α.kerDistribution p, mextDeriv α.val p ![B w, v] =
        -criticalHessian I (G t) p (mfderiv I I
          (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) p w) v := by
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX := contMDiff_timeDependent_contactHamiltonianVectorField hα (m := 2) (by simp)
    (by norm_num) hG
  -- The linearized flow solves `A' = L_t A`, for the linearization `L_t` of `X_{G_t}` at `p`.
  have hd := hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero hX
    (fun u ↦ α.contactHamiltonianVectorField_eq_zero_of_jet_eq_zero (hp u).1 (hp u).2) s t
  -- The slice `G_t` is `C²`, and `p` is a second-order zero of it.
  have hGt : ContMDiff I 𝓘(ℝ) 2 (G t) :=
    (hG.of_le (by norm_num)).comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  have hL (w : TangentSpace I p) :=
    hα.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff hGt (hp t).1 (hp t).2
      (mfderiv I I (timeDependentFlowOf X s t) p w)
  constructor
  · intro h w
    exact (hL w _).1 (by rw [h.unique hd]; exact ContinuousLinearMap.comp_apply _ _ w)
  · intro h
    exact hd.congr_deriv (ContinuousLinearMap.ext fun w ↦
      (ContinuousLinearMap.comp_apply _ _ w).trans ((hL w (B w)).2 (h w)))

end TauCeti.SmoothForm.IsContactForm
