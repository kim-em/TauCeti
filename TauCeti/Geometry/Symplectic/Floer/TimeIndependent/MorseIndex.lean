/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Symplectic.Complex.ImInner.ConstantOrbit
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Sobolev.TrajectoryIndex
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Index
import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit
import TauCeti.Geometry.Symplectic.Hamiltonian.Hessian
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the linearized Floer operator between critical points

Let $`F` be a finite-dimensional complex inner product space with symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`, and let $`H_-, H_+ : F \to \mathbb{R}`
be autonomous Hamiltonians. A critical point $`p` of a Hamiltonian $`H` is a rest point of $`X_H`,
so the constant loop at $`p` is a one-periodic orbit of $`H`. This file computes the Fredholm index
of the Sobolev realization
$`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)`
({name}`TauCeti.SymplecticForm.floerSobolevOperator`) of the linearized Floer operator along any
cylinder $`u` running from the constant orbit at a critical point $`p_-` of $`H_-` to the constant
orbit at a critical point $`p_+` of $`H_+`, for any Floer data $`(J, K_s, K_t)` with compatible
almost complex structures which equal the Floer data of $`H_-` near $`-\infty` and those of $`H_+`
near $`+\infty`, such as continuation data from $`H_-` to $`H_+`:

$`\operatorname{ind} D_u = \operatorname{ind}_{p_+}(H_+) - \operatorname{ind}_{p_-}(H_-)`

({forward}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_morseIndex_sub_morseIndex`), where
$`\operatorname{ind}_p(H)` is the Morse index ({name}`TauCeti.morseIndex`). The hypotheses are that
the two constant orbits are nondegenerate fixed points of the time-one maps, and that the
Hamiltonians are small at their critical points: $`\| dX_{H_-}(p_-) \| < 2\pi` and
$`\| dX_{H_+}(p_+) \| < 2\pi`. The cylinder $`u` need not solve the Floer equation, and neither $`u`
nor the data need be independent of $`s` or $`t` away from the ends. The case $`H_- = H_+` is a
cylinder of a single autonomous Hamiltonian.

Without the bounds, the index is a difference of Conley–Zehnder indices:

$`\operatorname{ind} D_u = \operatorname{CZ}(p_+) - \operatorname{CZ}(p_-)`

({forward (full := TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_fderiv_eq_zero)}`index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_fderiv_eq_zero`,
in the namespace {name}`TauCeti.SymplecticForm`), the constant-orbit case of the orbit
Conley–Zehnder difference
{name}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`. It is the
Conley–Zehnder index of $`p_+` for $`H_+` minus that of $`p_-` for $`H_-`: in the grading
$`\mu = \operatorname{CZ}` of the generators, the index is $`\mu(p_+) - \mu(p_-)`. Under the bounds
the two formulas agree: on a space of complex dimension $`n`, the constant orbit at a nondegenerate
critical point $`p` of a Hamiltonian $`H` with $`\| dX_H(p) \| < 2\pi` has Conley–Zehnder index
$`\operatorname{CZ}(p) = \operatorname{ind}_p(H) - n`
({name}`TauCeti.SymplecticForm.orbitConleyZehnderIndex_const_eq_morseIndex_sub_finrank`), read in
symplectic bases in which $`\omega` has the matrix $`J`.

The proof of the Morse-index formula compares $`D_u` with the operator along the time-independent
cylinder $`(s, t) \mapsto \gamma(s)` over the path $`\gamma(s) = p_- + \psi(s) (p_+ - p_-)`
({name}`TauCeti.smoothSegmentPath`), where $`\psi` is a smooth transition from $`0` to $`1`, for the
Hamiltonians $`K_s(y) = (1 - \psi(s)) H_-(y + p_- - \gamma(s)) + \psi(s) H_+(y + p_+ - \gamma(s))`,
which are $`H_-` for $`s \le 0` and $`H_+` for $`s \ge 1`.

* The index does not depend on the almost complex structures and the Hamiltonian terms away from the
  ends ({name}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`), nor on
  the map beyond its asymptotic orbits
  ({name}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical`), so $`D_u` has the
  index of the operator of the data $`(i, 0, K)` along $`(s, t) \mapsto \gamma(s)`.
* A translate of a Hamiltonian has the translated vector field
  ({name}`TauCeti.SymplecticForm.hamiltonianVectorField_comp_add_right`), so along $`\gamma` the
  derivative $`dX_{K_s}(\gamma(s)) = (1 - \psi(s))\, dX_{H_-}(p_-) + \psi(s)\, dX_{H_+}(p_+)`
  interpolates between the two ends and has norm less than $`2\pi`. Along a time-independent
  cylinder of Hamiltonians depending on $`s` with $`\| dX_{K_s}(\gamma(s)) \| \le a < 2\pi`, the
  index is that of the Morse operator $`\zeta \mapsto \zeta' - i\, dX_{K_s}(\gamma)\, \zeta`, namely
  $`\dim E^-(H_-, p_-) - \dim E^-(H_+, p_+)`, where $`E^-(G, p)` is the sum of the eigenspaces of
  $`-i\, dX_G(p)` at negative eigenvalues
  ({name (full := TauCeti.SymplecticForm.index_floerSobolevOperator_eq_finrank_pointSpectralSubspace_sub_finrank)}`index_floerSobolevOperator_eq_finrank_pointSpectralSubspace_sub_finrank`,
  in the namespace {name}`TauCeti.SymplecticForm`).
* For the metric $`\operatorname{Re} \langle \cdot, \cdot \rangle`, $`i\, dX_G(p)` is the Hessian of
  $`G` at $`p`
  ({name}`TauCeti.SymplecticForm.apply_fderiv_hamiltonianVectorField_eq_hessianOperator`), so
  $`E^-(G, p)` is the positive spectral subspace of the Hessian, of dimension
  $`2n - \operatorname{ind}_p(G)` at a nondegenerate critical point
  ({name}`TauCeti.SymplecticForm.finrank_pointSpectralSubspace_add_morseIndex`). A nondegenerate
  constant orbit sits at a nondegenerate critical point
  ({name}`TauCeti.SymplecticForm.isNondegenerateCriticalPoint_of_isNondegenerateFixedPt'`).

So the index of a Floer cylinder between the constant orbits of small Hamiltonians is the
difference of the Morse indices; for a single Hamiltonian it is the expected dimension of the
space of gradient lines of $`H` from $`p_-` to $`p_+`: a time-independent solution satisfies
$`\gamma' = \nabla H`, and rises from $`p_-` to $`p_+`.

## References

* A. Floer, _Witten's complex and infinite dimensional Morse theory_, J. Differential Geom.
  *30* (1989), 207–221.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. *45* (1992), 1303–1360.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open Filter Function Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The loops of the cylinder $`(s, t) \mapsto \gamma(s)` over a path {lean}`γ` which is eventually
constant along a filter converge uniformly to the constant loop, and their slice defects for a
vector field {lean}`X` vanishing at the constant converge uniformly to zero. -/
private theorem tendstoUniformlyOn_comp_fst_and_sliceDefect {X : ℝ → E → E} {γ : ℝ → E}
    (hγ : ContDiff ℝ 1 γ) {l : Filter ℝ} {p : E} (hl : γ =ᶠ[l] fun _ ↦ p)
    (hX : ∀ t, X t p = 0) :
    TendstoUniformlyOn (fun s (t : ℝ) ↦ γ (s, t).1) (fun _ ↦ p) l (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect X (fun z : ℝ × ℝ ↦ γ z.1) (s, t)) 0 l
        (Icc 0 1) := by
  refine ⟨(tendstoUniformlyOn_const _ l _).congr (hl.mono fun s hs t _ ↦ hs.symm),
    (tendstoUniformlyOn_const _ l _).congr (hl.mono fun s hs t _ ↦ ?_)⟩
  -- The cylinder does not depend on `t`, so its slice defect is `-X(t, γ(s))`.
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ γ z.1)
      ((fderiv ℝ γ s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, t) :=
    ((hγ.differentiable one_ne_zero s).hasFDerivAt.comp (s, t) (hasFDerivAt_fst (p := (s, t))))
  simp [sliceDefect_def, hd.fderiv, hs, hX]

end Path

section Unitary

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {Hm Hp : F → ℝ} {pm pp : F}

/-- The comparison Hamiltonians
$`K_s(y) = (1 - \psi(s)) H_-(y + p_- - \gamma(s)) + \psi(s) H_+(y + p_+ - \gamma(s))` along the path
$`\gamma = \operatorname{smoothSegmentPath}(p_-, p_+)`, where $`\psi` is the smooth transition. They
are $`H_-` for $`s \le 0` and $`H_+` for $`s \ge 1`, and along $`\gamma` the derivative of their
vector fields interpolates linearly between $`dX_{H_-}(p_-)` and $`dX_{H_+}(p_+)`. -/
private noncomputable def comparisonHamiltonian (Hm Hp : F → ℝ) (pm pp : F) (s : ℝ) (y : F) : ℝ :=
  (1 - Real.smoothTransition s) * Hm (y + (pm - smoothSegmentPath pm pp s)) +
    Real.smoothTransition s * Hp (y + (pp - smoothSegmentPath pm pp s))

omit [FiniteDimensional ℂ F] in
private theorem contDiff_comparisonHamiltonian (hHm : ContDiff ℝ 2 Hm) (hHp : ContDiff ℝ 2 Hp) :
    ContDiff ℝ 2 (uncurry (comparisonHamiltonian Hm Hp pm pp)) := by
  have hψ : ContDiff ℝ 2 fun q : ℝ × F ↦ Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hγ : ContDiff ℝ 2 fun q : ℝ × F ↦ smoothSegmentPath pm pp q.1 :=
    (contDiff_smoothSegmentPath pm pp).comp contDiff_fst
  exact ((contDiff_const.sub hψ).mul (hHm.comp (contDiff_snd.add (contDiff_const.sub hγ)))).add
    (hψ.mul (hHp.comp (contDiff_snd.add (contDiff_const.sub hγ))))

omit [FiniteDimensional ℂ F] in
private theorem comparisonHamiltonian_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    comparisonHamiltonian Hm Hp pm pp s = Hm := by
  funext y
  simp [comparisonHamiltonian, Real.smoothTransition.zero_of_nonpos hs,
    smoothSegmentPath_of_nonpos _ _ hs]

omit [FiniteDimensional ℂ F] in
private theorem comparisonHamiltonian_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    comparisonHamiltonian Hm Hp pm pp s = Hp := by
  funext y
  simp [comparisonHamiltonian, Real.smoothTransition.one_of_one_le hs,
    smoothSegmentPath_of_one_le _ _ hs]

/-- Along $`\gamma = \operatorname{smoothSegmentPath}(p_-, p_+)`, the linearized vector field of the
comparison Hamiltonian is $`(1 - \psi(s))\, dX_{H_-}(p_-) + \psi(s)\, dX_{H_+}(p_+)`. -/
private theorem fderiv_hamiltonianVectorField_comparisonHamiltonian (hHm : ContDiff ℝ 2 Hm)
    (hHp : ContDiff ℝ 2 Hp) (s : ℝ) :
    fderiv ℝ (ω.hamiltonianVectorField (comparisonHamiltonian Hm Hp pm pp s))
        (smoothSegmentPath pm pp s) =
      (1 - Real.smoothTransition s) • fderiv ℝ (ω.hamiltonianVectorField Hm) pm +
        Real.smoothTransition s • fderiv ℝ (ω.hamiltonianVectorField Hp) pp := by
  have hK : comparisonHamiltonian Hm Hp pm pp s = fun y ↦
      (1 - Real.smoothTransition s) * Hm (y + (pm - smoothSegmentPath pm pp s)) +
        Real.smoothTransition s * Hp (y + (pp - smoothSegmentPath pm pp s)) := rfl
  have hHm' : ContDiff ℝ 2 fun y ↦ Hm (y + (pm - smoothSegmentPath pm pp s)) :=
    hHm.comp (contDiff_id.add contDiff_const)
  have hHp' : ContDiff ℝ 2 fun y ↦ Hp (y + (pp - smoothSegmentPath pm pp s)) :=
    hHp.comp (contDiff_id.add contDiff_const)
  rw [hK, ω.fderiv_hamiltonianVectorField_const_mul_add_const_mul hHm' hHp',
    ω.hamiltonianVectorField_comp_add_right, ω.hamiltonianVectorField_comp_add_right,
    fderiv_comp_add_right, fderiv_comp_add_right, add_sub_cancel, add_sub_cancel]

/-- Along the time-independent cylinder $`(s, t) \mapsto \gamma(s)` over the path $`\gamma` from
$`p_-` to $`p_+` along the segment, the operator of the data $`(i, 0, K)` of the comparison
Hamiltonians has index $`\operatorname{ind}_{p_+}(H_+) - \operatorname{ind}_{p_-}(H_-)`, if
$`\| dX_{H_-}(p_-) \| < 2\pi` and $`\| dX_{H_+}(p_+) \| < 2\pi`. -/
private theorem index_floerSobolevOperator_comparisonHamiltonian
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hHm : ContDiff ℝ 2 Hm) (hHp : ContDiff ℝ 2 Hp)
    (ham : ‖fderiv ℝ (ω.hamiltonianVectorField Hm) pm‖ < 2 * Real.pi)
    (hap : ‖fderiv ℝ (ω.hamiltonianVectorField Hp) pp‖ < 2 * Real.pi)
    (hpm : IsNondegenerateCriticalPoint Hm pm) (hpp : IsNondegenerateCriticalPoint Hp pp) :
    (ω.floerSobolevOperator 2
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun z ↦ comparisonHamiltonian Hm Hp pm pp z.1)
        (fun z ↦ smoothSegmentPath pm pp z.1)).index =
      (morseIndex Hp pp : ℤ) - morseIndex Hm pm := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hg := ω.apply_ofComplexModule_eq_inner hω
  set a := max ‖fderiv ℝ (ω.hamiltonianVectorField Hm) pm‖
    ‖fderiv ℝ (ω.hamiltonianVectorField Hp) pp‖
  -- Along `γ` the linearized vector fields are convex combinations of those at `p₋` and `p₊`.
  have haγ (s : ℝ) : ‖fderiv ℝ (ω.hamiltonianVectorField (comparisonHamiltonian Hm Hp pm pp s))
      (smoothSegmentPath pm pp s)‖ ≤ a := by
    rw [fderiv_hamiltonianVectorField_comparisonHamiltonian hHm hHp]
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0]
    nlinarith [le_max_left ‖fderiv ℝ (ω.hamiltonianVectorField Hm) pm‖
      ‖fderiv ℝ (ω.hamiltonianVectorField Hp) pp‖, le_max_right
        ‖fderiv ℝ (ω.hamiltonianVectorField Hm) pm‖ ‖fderiv ℝ (ω.hamiltonianVectorField Hp) pp‖]
  rw [index_floerSobolevOperator_eq_finrank_pointSpectralSubspace_sub_finrank hω
    (contDiff_comparisonHamiltonian hHm hHp) (continuous_smoothSegmentPath pm pp)
    (max_lt ham hap) haγ
    ((eventually_le_atBot 0).mono fun _ hs ↦ comparisonHamiltonian_of_nonpos hs)
    ((eventually_ge_atTop 1).mono fun _ hs ↦ comparisonHamiltonian_of_one_le hs)
    (tendsto_smoothSegmentPath_atBot pm pp) (tendsto_smoothSegmentPath_atTop pm pp)
    (injective_fderiv_hamiltonianVectorField_of_isNondegenerateCriticalPoint hg hpm)
    (injective_fderiv_hamiltonianVectorField_of_isNondegenerateCriticalPoint hg hpp)]
  have hm := finrank_pointSpectralSubspace_add_morseIndex hg hpm
  have hp := finrank_pointSpectralSubspace_add_morseIndex hg hpp
  omega

/-- *The index of the linearized Floer operator between critical points.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, and let $`H_-, H_+ : F \to \mathbb{R}` be $`C^3`
autonomous Hamiltonians whose Hamiltonian vector fields are globally Lipschitz. Let $`p_-` be a
critical point of $`H_-` and $`p_+` one of $`H_+`, whose constant orbits are nondegenerate fixed
points of the time-one maps, and suppose that $`\| dX_{H_-}(p_-) \| < 2\pi` and
$`\| dX_{H_+}(p_+) \| < 2\pi`. Let the Floer data $`(J, K_s, K_t)` be $`C^1` (with $`C^2`
Hamiltonians) on the whole cylinder, compatible with {lean}`ω` and cylindrical near the ends with
the Hamiltonian $`H_-` at $`-\infty` and $`H_+` at $`+\infty`, such as continuation data from $`H_-`
to $`H_+`, and let {lean}`u` be a $`C^1` map whose loops converge uniformly to $`p_-` at $`-\infty`
and to $`p_+` at $`+\infty`, with slice defects $`\partial t u - X_{H\pm}(u)` tending uniformly to
zero there. Then the realization
$`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the linearized Floer
operator has index $`\operatorname{ind}_{p_+}(H_+) - \operatorname{ind}_{p_-}(H_-)`, a difference of
Morse indices. It is Fredholm by
{name}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. -/
theorem index_floerSobolevOperator_eq_morseIndex_sub_morseIndex
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hHm : ContDiff ℝ 3 Hm) (hHp : ContDiff ℝ 3 Hp)
    {Km Kp : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension fun _ ↦ Hm))
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension fun _ ↦ Hp))
    (ham : ‖fderiv ℝ (ω.hamiltonianVectorField Hm) pm‖ < 2 * Real.pi)
    (hap : ‖fderiv ℝ (ω.hamiltonianVectorField Hp) pp‖ < 2 * Real.pi)
    (hpm : fderiv ℝ Hm pm = 0)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (fun _ ↦ Hm) hXm 0 1)
      pm)
    (hpp : fderiv ℝ Hp pp = 0)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (fun _ ↦ Hp) hXp 0 1)
      pp)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp (fun _ ↦ Hm) (fun _ ↦ Hp) R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    (hum : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ pm) atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField Hm) u (s, t)) 0 atBot (Icc 0 1))
    (hup : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ pp) atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField Hp) u (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).index = (morseIndex Hp pp : ℤ) - morseIndex Hm pm := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hHm₂ : ContDiff ℝ 2 Hm := hHm.of_le (by norm_num)
  have hHp₂ : ContDiff ℝ 2 Hp := hHp.of_le (by norm_num)
  have hXz {G : F → ℝ} {p : F} (hp : fderiv ℝ G p = 0) : ω.hamiltonianVectorField G p = 0 :=
    (ω.hamiltonianVectorField_eq_zero_iff G p).2 hp
  have hxm := ω.hasDerivAt_const_hamiltonianVectorField hpm
  have hxp := ω.hasDerivAt_const_hamiltonianVectorField hpp
  set Jc := AlmostComplexStructure.ofComplexModule F
  have hJc₀ (z : ℝ × ℝ) (y : F) : ω.Compatible ((fun _ _ ↦ Jc : ℝ × ℝ → F → _) z y) :=
    ω.compatible_ofComplexModule_of_forall_eq_im_inner hω
  -- The comparison data `(i, 0, K)` are cylindrical near the ends, with `H₋` and `H₊` there.
  set K := comparisonHamiltonian Hm Hp pm pp
  have hKt₀ : ContDiff ℝ 2 (uncurry fun z : ℝ × ℝ ↦ K z.1) :=
    (contDiff_comparisonHamiltonian hHm₂ hHp₂).comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hcyl₀ (v : ℝ × ℝ → F) : Floer.IsCylindricalNearEnds (fun _ _ ↦ Jc) (fun _ _ ↦ 0)
      (fun z ↦ K z.1) (fun _ _ ↦ Jc) (fun _ _ ↦ Jc) (fun _ ↦ Hm) (fun _ ↦ Hp) 1 v :=
    { almostComplex_eq_of_le_neg := fun _ _ ↦ rfl
      almostComplex_eq_of_le := fun _ _ ↦ rfl
      hamiltonianS_eq_zero := fun _ _ ↦ rfl
      hamiltonianT_eq_of_le_neg := fun _ hz ↦ comparisonHamiltonian_of_nonpos (by linarith)
      hamiltonianT_eq_of_le := fun _ hz ↦ comparisonHamiltonian_of_one_le hz
      contDiffAt_almostComplex := fun _ ↦ contDiffAt_const
      contDiffAt_hamiltonianS := fun _ ↦ contDiffAt_const
      contDiffAt_hamiltonianT := fun _ ↦ hKt₀.contDiffAt }
  -- Along `u`, the operator of the comparison data is Fredholm, with the index of `D_u`.
  have h₀ := ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible hω (hcyl₀ u)
    contDiff_const contDiff_const hKt₀ hJc₀ hu hXm (hHm.comp contDiff_snd) (fun _ ↦ rfl) hxm
    (fun _ ↦ rfl) hndm hum hδm hXp (hHp.comp contDiff_snd) (fun _ ↦ rfl) hxp (fun _ ↦ rfl)
    hndp hup hδp
  have hdata := index_floerSobolevOperator_eq_of_cylindrical_data ω (hcyl₀ u) hcyl contDiff_const
    contDiff_const hKt₀ hJ hKs hKt hJc₀ hJc hu hXm hxm hndm hum hδm hXp hxp hndp hup hδp
    h₀
  -- The comparison cylinder over the path `γ` from `pm` to `pp` along the segment.
  have hγ := contDiff_smoothSegmentPath (n := 1) pm pp
  have hγm := tendstoUniformlyOn_comp_fst_and_sliceDefect hγ
    (eventuallyEq_smoothSegmentPath_atBot pm pp) (fun _ ↦ hXz hpm)
  have hγp := tendstoUniformlyOn_comp_fst_and_sliceDefect hγ
    (eventuallyEq_smoothSegmentPath_atTop pm pp) (fun _ ↦ hXz hpp)
  have hγu : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ smoothSegmentPath pm pp z.1 := hγ.comp contDiff_fst
  have hmap := index_floerSobolevOperator_eq_of_cylindrical ω (hcyl₀ u) contDiff_const
    contDiff_const hKt₀ hJc₀ hu hγu hXm hxm hndm hum hδm hγm.1 hγm.2 hXp hxp hndp hup
    hδp hγp.1 hγp.2 h₀
  rw [hdata, ← hmap]
  exact index_floerSobolevOperator_comparisonHamiltonian hω hHm₂ hHp₂ ham hap
    (ω.isNondegenerateCriticalPoint_of_isNondegenerateFixedPt' hHm₂ hpm hXm hndm)
    (ω.isNondegenerateCriticalPoint_of_isNondegenerateFixedPt' hHp₂ hpp hXp hndp)

/-- *The index of the linearized Floer operator between critical points is a difference of
Conley–Zehnder indices.* Let {lean}`F` be a finite-dimensional complex inner product space whose
symplectic form {lean}`ω` is $`\operatorname{Im} \langle \cdot, \cdot \rangle`, and let
$`H_-, H_+ : F \to \mathbb{R}` be $`C^3` autonomous Hamiltonians whose Hamiltonian vector fields are
globally Lipschitz. Let $`p_-` be a critical point of $`H_-` and $`p_+` one of $`H_+`, whose
constant orbits are nondegenerate fixed points of the time-one maps. Let the Floer data
$`(J, K_s, K_t)` be $`C^1` (with $`C^2` Hamiltonians) on the whole cylinder, compatible with
{lean}`ω` and cylindrical near the ends with the Hamiltonian $`H_-` at $`-\infty` and $`H_+` at
$`+\infty`, and let {lean}`u` be a $`C^1` map whose loops converge uniformly to $`p_-` at $`-\infty`
and to $`p_+` at $`+\infty`, with slice defects $`\partial t u - X_{H\pm}(u)` tending uniformly to
zero there. Then the realization
$`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the linearized Floer
operator has index $`\operatorname{CZ}(p_+) - \operatorname{CZ}(p_-)`, the Conley–Zehnder index of
the constant orbit at $`p_+` of $`H_+` minus that of the constant orbit at $`p_-` of $`H_-`, read in
symplectic bases in which {lean}`ω` has the matrix {lean}`J`. This is the case of constant orbits of
{name}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`. -/
theorem index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_fderiv_eq_zero
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hHm : ContDiff ℝ 3 Hm) (hHp : ContDiff ℝ 3 Hp)
    {Km Kp : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension fun _ ↦ Hm))
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension fun _ ↦ Hp))
    (hpm : fderiv ℝ Hm pm = 0)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (fun _ ↦ Hm) hXm 0 1)
      pm)
    (hpp : fderiv ℝ Hp pp = 0)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (fun _ ↦ Hp) hXp 0 1)
      pp)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp (fun _ ↦ Hm) (fun _ ↦ Hp) R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    (hum : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ pm) atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField Hm) u (s, t)) 0 atBot (Icc 0 1))
    (hup : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ pp) atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField Hp) u (s, t)) 0 atTop (Icc 0 1)) :
    ((ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).index : ℝ) =
      ω.orbitConleyZehnderIndex (H := fun _ ↦ Hp) ((hHp.comp contDiff_snd).of_le (by norm_num))
          (continuous_const : Continuous fun _ : ℝ ↦ pp) -
        ω.orbitConleyZehnderIndex (H := fun _ ↦ Hm) ((hHm.comp contDiff_snd).of_le (by norm_num))
          (continuous_const : Continuous fun _ : ℝ ↦ pm) := by
  exact ω.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub hω hcyl hJ hKs hKt hJc hu hXm
    (hHm.comp contDiff_snd) (fun _ ↦ rfl) (ω.hasDerivAt_const_hamiltonianVectorField hpm)
    (fun _ ↦ rfl) hndm hum hδm hXp (hHp.comp contDiff_snd) (fun _ ↦ rfl)
    (ω.hasDerivAt_const_hamiltonianVectorField hpp) (fun _ ↦ rfl) hndp hup hδp

end Unitary

end TauCeti.SymplecticForm
