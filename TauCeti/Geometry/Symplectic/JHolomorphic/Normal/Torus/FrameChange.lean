/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Transport
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of trivialization of the normal operator of a torus

Let $`C = \mathbb{C} / \Lambda` be a torus and let
$`D = \partial\operatorname{bar} + \nu + \mu \operatorname{conj}` be a normal Cauchy–Riemann
operator on the trivial line $`C \times \mathbb{C}` ({name}`TauCeti.torusCauchyRiemannOperator`). A
second trivialization of the normal line differs from the first by multiplication by a smooth
nowhere vanishing function $`e : C \to \mathbb{C}`, and in it the operator reads
$`D' = e^{-1} \circ D \circ e`. By the Leibniz rule
$`\partial\operatorname{bar}(e(w)) = e \partial\operatorname{bar}(w) + w \partial\operatorname{bar}(e)`,

$`D(e w) = e (\partial\operatorname{bar}(w) + (\nu + \partial\operatorname{bar}(e) / e) w + (\mu \operatorname{conj}(e) / e) \operatorname{conj}(w))`

({forward}`TauCeti.torusCauchyRiemannOperator_mul`), so $`D'` is the operator of the same form with
coefficients $`\nu' = \nu + \partial\operatorname{bar}(e) / e` and
$`\mu' = \mu \operatorname{conj}(e) / e`. This is the law of
{name}`TauCeti.mul_mem_cauchyRiemannKernel_iff` for solutions on the plane, now for the operators on
the torus themselves.

*Realizations.* Multiplication by $`e` induces isomorphisms of Banach spaces
$`W^{1,p}(C, \mathbb{C}) \simeq W^{1,p}(C, \mathbb{C})` ({forward}`TauCeti.torusFrameSobolevEquiv`)
and $`L^p(C, \Lambda^{0,1}) \simeq L^p(C, \Lambda^{0,1})`
({forward}`TauCeti.torusFrameZeroOneEquiv`), the general isomorphisms
{name}`TauCeti.SobolevSection.bundleEquivL` and {name}`TauCeti.zeroOneTransportEquivL` of a smooth
bundle isomorphism. For $`1 \le p < \infty` they intertwine the realizations
{name}`TauCeti.torusCauchyRiemannSobolevL` of $`D'` and $`D`
({forward}`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`):

$`D \circ e = e \circ D'` on $`W^{1,p}`.

So $`w` lies in the kernel of the realization of $`D'` exactly when $`e w` lies in that of $`D`
({forward}`TauCeti.comap_ker_torusCauchyRiemannSobolevL`), and multiplication by $`e` carries the
range of the realization of $`D'` onto that of $`D`
({forward}`TauCeti.map_range_torusCauchyRiemannSobolevL`). As the formula for $`\mu'` shows, the
change of trivialization keeps complex-linear operators complex linear: $`\mu' = 0` exactly when
$`\mu = 0`. Both isomorphisms commute with multiplication by $`i`
({forward}`TauCeti.torusFrameSobolevEquiv_almostComplexStructure`,
{forward}`TauCeti.torusFrameZeroOneEquiv_almostComplexStructure`), since multiplication by $`e` is
complex linear.

*Phase frames of a sign character.* A twisted normal operator of $`C`, acting on maps twisted by a
sign character $`\chi : \Lambda \to \operatorname{ZMod}(2)`, is turned into an operator on $`C` by
the phase frame $`e_c(z) = \exp(2\pi i c(z))` of a real linear form $`c` lifting $`\chi`
({name}`TauCeti.phaseKernelEquiv`): its coefficients become $`\nu + \pi i (c(1) + i c(i))` and
$`\mu e_{-2c}`. The lift $`c` is not unique. For two lifts $`c` and $`c'`, the phase $`e_{c' - c}`
is $`\Lambda`-periodic, so it descends to a smooth function {forward}`TauCeti.torusLinearPhase` of
modulus one on $`C`, and the two periodic operators differ by the change of trivialization by it
({forward}`TauCeti.eq_add_dbarFunction_torusLinearPhase_div`,
{forward}`TauCeti.eq_mul_conj_torusLinearPhase_div`). Hence their realizations are conjugate
({forward}`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase`): the
realization of the twisted operator on the torus does not depend on the lift of its sign character,
up to these isomorphisms.

## Main definitions

* {forward}`TauCeti.torusFrameEquiv`: fibrewise multiplication by $`e` on the trivial line.
* {forward}`TauCeti.torusFrameSobolevEquiv`, {forward}`TauCeti.torusFrameZeroOneEquiv`: the induced
  isomorphisms of Sobolev sections and of Sobolev $`(0,1)`-forms.
* {forward}`TauCeti.torusLinearPhase`: the phase $`\exp(2\pi i d(z))` of a real linear form $`d`
  with $`\exp(2\pi i d(\omega)) = 1` on $`\Lambda`, as a function on $`\mathbb{C} / \Lambda`.

## Main results

* {forward}`TauCeti.torusCauchyRiemannOperator_mul`: the operator in a new trivialization.
* {forward}`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`,
  {forward}`TauCeti.torusCauchyRiemannSobolevL_torusFrameSobolevEquiv`: the realizations in the two
  trivializations are conjugate.
* {forward}`TauCeti.comap_ker_torusCauchyRiemannSobolevL`,
  {forward}`TauCeti.map_range_torusCauchyRiemannSobolevL`: the change of trivialization on kernels
  and ranges.
* {forward}`TauCeti.torusFrameSobolevEquiv_almostComplexStructure`,
  {forward}`TauCeti.torusFrameZeroOneEquiv_almostComplexStructure`: the change of trivialization is
  complex linear on Sobolev sections and on $`(0,1)`-forms.
* {forward}`TauCeti.torusFrameSobolevEquiv_const_I`,
  {forward}`TauCeti.torusFrameZeroOneEquiv_const_I`: the change of trivialization by the constant
  $`i` is multiplication by $`i`.
* {forward}`TauCeti.torusFrameZeroOneEquiv_const_one`: the change of trivialization by the constant
  $`1` is the identity on $`(0,1)`-forms.
* {forward}`TauCeti.torusCauchyRiemannSobolevL_almostComplexStructure_eq_almostComplexStructure_neg_coeff`:
  the realization of $`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}` applied to $`i w`
  is $`i` times that of $`\partial\operatorname{bar} + \nu - \mu \operatorname{conj}` applied to
  $`w`.
* {forward}`TauCeti.torusLinearPhase_add_eq_neg`: the phase of a real linear form changes sign under
  translation by a half period.
* {forward}`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase`: the
  phase frames of two lifts of a sign character give conjugate realizations.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix C.1 (real Cauchy–Riemann operators and changes of trivialization).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

open SmoothAlmostComplexStructure ComplexConjugate

/-! ### The operator in a new trivialization -/

section Operator

variable {ν μ ν' μ' e : ℂ ⧸ Λ → ℂ}

/-- *The operator in a new trivialization.* For a differentiable nowhere vanishing {lean}`e` and
coefficients $`\nu' = \nu + \partial\operatorname{bar}(e) / e` and
$`\mu' = \mu \operatorname{conj}(e) / e`, the normal operator $`D` with coefficients {lean}`ν` and
{lean}`μ` satisfies $`D(e w) = e D'(w)` for every differentiable {lean}`w`, where $`D'` has
coefficients {lean}`ν'` and {lean}`μ'`. -/
theorem torusCauchyRiemannOperator_mul (he : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e)
    (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) {w : ℂ ⧸ Λ → ℂ}
    (hw : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w) (x : ℂ ⧸ Λ) :
    torusCauchyRiemannOperator Λ ν μ (fun y ↦ e y * w y) x =
      e x • torusCauchyRiemannOperator Λ ν' μ' w x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- Read both sides on the plane, at the lift `z`.
  refine ContinuousLinearMap.ext fun (v : ℂ) ↦
    (torusCauchyRiemannOperator_quotientMk_apply _ z v).trans
    ((?_ : _ = e z * ((conjWirtingerDeriv (fun y : ℂ ↦ w y) z 1 + ν' z * w z +
      μ' z * conj (w z)) * conj v)).trans
    (congrArg (e z * ·) (torusCauchyRiemannOperator_quotientMk_apply w z v).symm))
  rw [hν', hμ', dbarFunction_ofComplexManifold_quotientMk_apply,
    conjWirtingerDeriv_fun_mul (differentiable_comp_quotientMk_iff.2 he z)
      (differentiable_comp_quotientMk_iff.2 hw z)]
  have hez := he₀ z
  simp only [add_apply, smul_apply, smul_eq_mul, map_mul]
  field_simp
  ring

/-- The operator in a new trivialization, with the inverse frame: $`D(w) = e D'(e^{-1} w)`. -/
private theorem torusCauchyRiemannOperator_eq_smul_inv_mul (he : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e)
    (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) {w : ℂ ⧸ Λ → ℂ}
    (hw : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w) (x : ℂ ⧸ Λ) :
    torusCauchyRiemannOperator Λ ν μ w x =
      e x • torusCauchyRiemannOperator Λ ν' μ' (fun y ↦ (e y)⁻¹ * w y) x := by
  have hinv : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fun y ↦ (e y)⁻¹ * w y :=
    fun y ↦ ((he y).inv (he₀ y)).mul (hw y)
  rw [← torusCauchyRiemannOperator_mul he he₀ hν' hμ' hinv]
  congr 1
  funext y
  rw [← mul_assoc, mul_inv_cancel₀ (he₀ y), one_mul]

end Operator

/-! ### The frame isomorphisms -/

section Frame

variable {e : ℂ ⧸ Λ → ℂ}

/-- *Multiplication by a nowhere vanishing function* {lean}`e` on the fibres of the trivial line
over $`\mathbb{C} / \Lambda`: a change of trivialization. -/
def torusFrameEquiv (he₀ : ∀ x, e x ≠ 0) (x : ℂ ⧸ Λ) :
    Trivial (ℂ ⧸ Λ) ℂ x ≃L[ℂ] Trivial (ℂ ⧸ Λ) ℂ x :=
  ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (e x) (he₀ x))

omit [DiscreteTopology Λ] in
@[simp]
theorem torusFrameEquiv_apply (he₀ : ∀ x, e x ≠ 0) (x : ℂ ⧸ Λ) (v : ℂ) :
    torusFrameEquiv he₀ x v = e x * v := by
  rw [torusFrameEquiv, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, mul_comm]

omit [DiscreteTopology Λ] in
@[simp]
theorem torusFrameEquiv_symm_apply (he₀ : ∀ x, e x ≠ 0) (x : ℂ ⧸ Λ) (v : ℂ) :
    (torusFrameEquiv he₀ x).symm v = (e x)⁻¹ * v := by
  rw [torusFrameEquiv, ContinuousLinearEquiv.unitsEquivAut_apply_symm, Units.val_inv_eq_inv_val,
    Units.val_mk0, mul_comm]

/-- For smooth {lean}`e`, multiplication by {lean}`e` is a smooth section of the bundle of real
linear endomorphisms of the trivial line. -/
theorem contMDiff_torusFrameEquiv (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞ fun x ↦
      TotalSpace.mk' (ℂ →L[ℝ] ℂ)
        (E := fun x ↦ Trivial (ℂ ⧸ Λ) ℂ x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) x
        ((torusFrameEquiv he₀ x).restrictScalars' ℝ :
          Trivial (ℂ ⧸ Λ) ℂ x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) := by
  refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦ Trivial.contMDiff_mk_iff.2
    ⟨contMDiff_id, ?_⟩
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ (s x : ℂ) := (Trivial.contMDiff_mk_iff.1 hs).2
  have hm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ e x * s x :=
    contDiff_mul.comp_contMDiff (he.prodMk_space hs')
  simpa using hm

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- *Multiplication by a smooth nowhere vanishing function on $`W^{1,p}`.* The isomorphism of Banach
spaces $`W^{1,p}(\mathbb{C} / \Lambda, \mathbb{C}) \simeq W^{1,p}(\mathbb{C} / \Lambda, \mathbb{C})`
induced by the change of trivialization {name}`TauCeti.torusFrameEquiv`
({name}`TauCeti.SobolevSection.bundleEquivL`). -/
def torusFrameSobolevEquiv (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0) :
    SobolevSection A volume p 1 ≃L[ℝ] SobolevSection A volume p 1 :=
  SobolevSection.bundleEquivL A (A.closure_dom_subset_baseSet_trivial ℂ) volume p 1
    (contMDiff_torusFrameEquiv he he₀)

/-- *Multiplication by a smooth nowhere vanishing function on $`(0,1)`-forms.* The isomorphism of
Banach spaces
$`L^p(\mathbb{C} / \Lambda, \Lambda^{0,1}) \simeq L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` induced
by the change of trivialization {name}`TauCeti.torusFrameEquiv`
({name}`TauCeti.zeroOneTransportEquivL`). -/
def torusFrameZeroOneEquiv (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0) :
    zeroOneSobolevSections A volume p 0 ≃L[ℝ] zeroOneSobolevSections A volume p 0 :=
  zeroOneTransportEquivL volume p 0 (contMDiff_torusFrameEquiv he he₀) A
    (A.closure_dom_subset_baseSet_trivial ℂ)

/-- On the Sobolev section of a $`C^1` function {lean}`σ`, {name}`TauCeti.torusFrameSobolevEquiv` is
the Sobolev section of $`e \sigma`. -/
theorem torusFrameSobolevEquiv_ofContMDiffSection (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
    torusFrameSobolevEquiv A p he he₀ (SobolevSection.ofContMDiffSection A volume p 1 σ) =
      SobolevSection.ofContMDiffSection A volume p 1
        ⟨fun x ↦ e x * σ x, Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
          contDiff_mul.comp_contMDiff ((he.of_le (by exact_mod_cast le_top)).prodMk_space
            (Trivial.contMDiff_mk_iff.1 σ.contMDiff).2)⟩⟩ := by
  refine (SobolevSection.bundleEquivL_apply A (A.closure_dom_subset_baseSet_trivial ℂ) volume p 1
    (contMDiff_torusFrameEquiv he he₀) _).trans ((SobolevSection.bundleMapL_ofContMDiffSection
      (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀)
      (μ := volume) (p := p) σ).trans
    (congrArg (SobolevSection.ofContMDiffSection A volume p 1) (ContMDiffSection.ext fun x ↦ ?_)))
  simp only [ContMDiffSection.coeFn_mk,
    ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, torusFrameEquiv_apply]

variable {A p} in
/-- The image under {name}`TauCeti.torusFrameSobolevEquiv` of an element with section {lean}`t` has
section $`e t`. -/
theorem chartValueL_torusFrameSobolevEquiv_ae_coord (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) {w : SobolevSection A volume p 1} {t : ∀ x, Trivial (ℂ ⧸ Λ) ℂ x}
    (ht : ∀ i, A.sectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.image i)] A.coord i t) (i : Fin A.n) :
    A.sectionChartData.chartValueL volume p 1 i (torusFrameSobolevEquiv A p he he₀ w)
      =ᵐ[volume.restrict (A.image i)] A.coord i fun x ↦ e x * t x := by
  have h := SobolevSection.chartValueL_bundleMapL_ae_coord
    (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀) ht i
  rw [← SobolevSection.bundleEquivL_apply] at h
  simp only [ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    torusFrameEquiv_apply, FiniteBundleAtlas.image_ofBaseSet] at h
  -- `FiniteBundleAtlas.ofBaseSet_self`: the atlas `A.ofBaseSet _` of the trivial line is `A` by
  -- `rfl`; rewriting with it is blocked by the dependent type of the Sobolev section.
  exact h

variable {A p} in
/-- The image under the inverse of {name}`TauCeti.torusFrameSobolevEquiv` of an element with section
{lean}`t` has section $`e^{-1} t`. -/
theorem chartValueL_torusFrameSobolevEquiv_symm_ae_coord (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) {w : SobolevSection A volume p 1} {t : ∀ x, Trivial (ℂ ⧸ Λ) ℂ x}
    (ht : ∀ i, A.sectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.image i)] A.coord i t) (i : Fin A.n) :
    A.sectionChartData.chartValueL volume p 1 i ((torusFrameSobolevEquiv A p he he₀).symm w)
      =ᵐ[volume.restrict (A.image i)] A.coord i fun x ↦ (e x)⁻¹ * t x := by
  have h := SobolevSection.chartValueL_bundleEquivL_symm_ae_coord
    (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀) ht i
  simp only [ContinuousLinearEquiv.restrictScalars'_symm,
    ContinuousLinearEquiv.coe_restrictScalars', torusFrameEquiv_symm_apply] at h
  -- `FiniteBundleAtlas.ofBaseSet_self`: the atlas `A.ofBaseSet _` of the trivial line is `A` by
  -- `rfl`; rewriting with it is blocked by the dependent type of the Sobolev section.
  exact h

variable {A p} in
/-- The image under {name}`TauCeti.torusFrameZeroOneEquiv` of a $`(0,1)`-form with one-form
{lean}`θ` has one-form $`e \theta`. -/
theorem chartValueL_torusFrameZeroOneEquiv_ae_coord (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) {w : zeroOneSobolevSections A volume p 0}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x}
    (hθ : ∀ i, A.tangentHom.sectionChartData.chartValueL volume p 0 i
      (w : SobolevSection A.tangentHom volume p 0)
        =ᵐ[volume.restrict (A.tangentHom.image i)] A.tangentHom.coord i θ) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume p 0 i
      (torusFrameZeroOneEquiv A p he he₀ w : SobolevSection A.tangentHom volume p 0)
        =ᵐ[volume.restrict (A.tangentHom.image i)] A.tangentHom.coord i fun x ↦
          (e x • θ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) := by
  have h := SobolevSection.chartValueL_tangentHomMapL_ae_coord
    (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀) hθ i
  have hθ' : (fun x ↦ (e x • θ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x)) =
      fun x ↦ ((torusFrameEquiv he₀ x).restrictScalars' ℝ :
        Trivial (ℂ ⧸ Λ) ℂ x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x).comp (θ x) := by
    ext x v
    simp [ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars']
  rw [← SobolevSection.tangentHomEquivL_apply, ← coe_zeroOneTransportEquivL_apply] at h
  rw [hθ']
  -- `FiniteBundleAtlas.ofBaseSet_self`: `(A.ofBaseSet _).tangentHom` is `A.tangentHom` by `rfl`;
  -- rewriting with it is blocked by the dependent type of the Sobolev section.
  exact h

variable {A p} in
/-- The image under the inverse of {name}`TauCeti.torusFrameZeroOneEquiv` of a $`(0,1)`-form with
one-form {lean}`θ` has one-form $`e^{-1} \theta`. -/
theorem chartValueL_torusFrameZeroOneEquiv_symm_ae_coord (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) {w : zeroOneSobolevSections A volume p 0}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x}
    (hθ : ∀ i, A.tangentHom.sectionChartData.chartValueL volume p 0 i
      (w : SobolevSection A.tangentHom volume p 0)
        =ᵐ[volume.restrict (A.tangentHom.image i)] A.tangentHom.coord i θ) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume p 0 i
      ((torusFrameZeroOneEquiv A p he he₀).symm w : SobolevSection A.tangentHom volume p 0)
        =ᵐ[volume.restrict (A.tangentHom.image i)]
          A.tangentHom.coord i fun x ↦
            ((e x)⁻¹ • θ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) := by
  have h := chartValueL_zeroOneTransportEquivL_symm_ae_coord
    (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀) hθ i
  have hθ' : (fun x ↦ ((e x)⁻¹ • θ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x)) =
      fun x ↦ (((torusFrameEquiv he₀ x).symm : Trivial (ℂ ⧸ Λ) ℂ x →L[ℂ] Trivial (ℂ ⧸ Λ) ℂ x)
        |>.restrictScalars ℝ).comp (θ x) := by
    ext x v
    simp
  rw [hθ']
  -- `FiniteBundleAtlas.ofBaseSet_self`: `(A.ofBaseSet _).tangentHom` is `A.tangentHom` by `rfl`;
  -- rewriting with it is blocked by the dependent type of the Sobolev section.
  exact h

variable {A p} in
/-- *Changes of trivialization are complex linear on Sobolev sections.* Multiplication by {lean}`e`
on $`W^{1,p}` ({name}`TauCeti.torusFrameSobolevEquiv`) commutes with multiplication by $`i`: it is
induced by the complex bundle isomorphism {name}`TauCeti.torusFrameEquiv`
({name}`TauCeti.SobolevSection.bundleEquivL_almostComplexStructure`). -/
theorem torusFrameSobolevEquiv_almostComplexStructure (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) (w : SobolevSection A volume p 1) :
    torusFrameSobolevEquiv A p he he₀ (SobolevSection.almostComplexStructure A volume p 1 w) =
      SobolevSection.almostComplexStructure A volume p 1 (torusFrameSobolevEquiv A p he he₀ w) :=
  SobolevSection.bundleEquivL_almostComplexStructure volume p 1 (contMDiff_torusFrameEquiv he he₀)
    A (A.closure_dom_subset_baseSet_trivial ℂ) w

variable {A p} in
/-- *Changes of trivialization are complex linear on $`(0,1)`-forms.* Multiplication by {lean}`e` on
$`L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` ({name}`TauCeti.torusFrameZeroOneEquiv`) commutes with
multiplication by $`i`: it is induced by the complex bundle isomorphism
{name}`TauCeti.torusFrameEquiv` ({name}`TauCeti.zeroOneTransportEquivL_almostComplexStructure`). -/
theorem torusFrameZeroOneEquiv_almostComplexStructure (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) (w : zeroOneSobolevSections A volume p 0) :
    torusFrameZeroOneEquiv A p he he₀
        (zeroOneSobolevSections.almostComplexStructure A volume p 0 w) =
      zeroOneSobolevSections.almostComplexStructure A volume p 0
        (torusFrameZeroOneEquiv A p he he₀ w) :=
  zeroOneTransportEquivL_almostComplexStructure volume p 0 (contMDiff_torusFrameEquiv he he₀) A
    (A.closure_dom_subset_baseSet_trivial ℂ) w

variable {A p} in
/-- *Multiplication by $`i` is a change of trivialization.* On $`W^{1,p}` the multiplication by the
constant function $`i` ({name}`TauCeti.torusFrameSobolevEquiv`) is the complex structure of Sobolev
sections ({name}`TauCeti.SobolevSection.almostComplexStructure`). -/
theorem torusFrameSobolevEquiv_const_I (w : SobolevSection A volume p 1) :
    torusFrameSobolevEquiv A p (e := fun _ ↦ Complex.I) contMDiff_const
        (fun _ ↦ Complex.I_ne_zero) w =
      SobolevSection.almostComplexStructure A volume p 1 w := by
  obtain ⟨s, hs⟩ := w.exists_ae_eq_coord
  rw [SobolevSection.almostComplexStructure_apply]
  exact SobolevSection.eq_of_ae_eq_coord (s := fun x ↦ Complex.I • s x)
    (chartValueL_torusFrameSobolevEquiv_ae_coord contMDiff_const (fun _ ↦ Complex.I_ne_zero) hs)
    fun i ↦ SobolevSection.chartValueL_complexStructureL_ae_coord (hs i)

variable {A p} in
/-- *Multiplication by $`i` on $`(0,1)`-forms is a change of trivialization.* On
$`L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` the multiplication by the constant function $`i`
({name}`TauCeti.torusFrameZeroOneEquiv`) is the complex structure of Sobolev $`(0,1)`-forms
({name}`TauCeti.zeroOneSobolevSections.almostComplexStructure`). -/
theorem torusFrameZeroOneEquiv_const_I (w : zeroOneSobolevSections A volume p 0) :
    torusFrameZeroOneEquiv A p (e := fun _ ↦ Complex.I) contMDiff_const
        (fun _ ↦ Complex.I_ne_zero) w =
      zeroOneSobolevSections.almostComplexStructure A volume p 0 w := by
  obtain ⟨θ, hθ⟩ := (w : SobolevSection A.tangentHom volume p 0).exists_ae_eq_coord
  have h₁ := chartValueL_torusFrameZeroOneEquiv_ae_coord contMDiff_const
    (fun _ ↦ Complex.I_ne_zero) hθ
  have h₂ (i : Fin A.n) := zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ i)
  rw [zeroOneSobolevSections.almostComplexStructure_apply]
  exact Subtype.ext (SobolevSection.eq_of_ae_eq_coord h₁ h₂)

variable {A p} in
/-- *The constant frame $`1` is the trivial change of trivialization.* On
$`L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` the multiplication by the constant function $`1`
({name}`TauCeti.torusFrameZeroOneEquiv`) is the identity. -/
theorem torusFrameZeroOneEquiv_const_one :
    torusFrameZeroOneEquiv A p (e := fun _ ↦ (1 : ℂ)) contMDiff_const (fun _ ↦ one_ne_zero) =
      ContinuousLinearEquiv.refl ℝ (zeroOneSobolevSections A volume p 0) := by
  refine ContinuousLinearEquiv.ext (funext fun w ↦ ?_)
  obtain ⟨θ, hθ⟩ := (w : SobolevSection A.tangentHom volume p 0).exists_ae_eq_coord
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord (fun i ↦ ?_) hθ)
  simpa only [one_smul] using
    chartValueL_torusFrameZeroOneEquiv_ae_coord contMDiff_const (fun _ ↦ one_ne_zero) hθ i

end Frame

/-! ### Conjugate realizations -/

section Realization

variable {ν μ ν' μ' e : ℂ ⧸ Λ → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)

/-- *The realizations in two trivializations are conjugate.* If {lean}`e` is smooth and nowhere
vanishing and $`\nu' = \nu + \partial\operatorname{bar}(e) / e`,
$`\mu' = \mu \operatorname{conj}(e) / e`, then for $`1 \le p < \infty` the realizations
$`W^{1,p} \to L^p` of the normal operators $`D` with coefficients $`\nu, \mu` and $`D'` with
coefficients $`\nu', \mu'` satisfy $`D \circ e = e \circ D'`, where {lean}`e` acts by multiplication
on $`W^{1,p}` ({name}`TauCeti.torusFrameSobolevEquiv`) and on $`(0,1)`-forms
({name}`TauCeti.torusFrameZeroOneEquiv`). -/
theorem torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).comp
        (torusFrameSobolevEquiv A p he he₀ : SobolevSection A volume p 1 →L[ℝ] _) =
      (torusFrameZeroOneEquiv A p he he₀ :
        zeroOneSobolevSections A volume p 0 →L[ℝ] _).comp
        (torusCauchyRiemannSobolevL A hν's hμ's p) := by
  have hT := IsRealCauchyRiemannOperator.zeroOneTransportEquivL_comp_sobolevL volume p
    (contMDiff_torusFrameEquiv he he₀) A (A.closure_dom_subset_baseSet_trivial ℂ)
    (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν' μ')
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν's hμ's) hp
  -- The transport of `D'` along the frame agrees with `D` on `C¹` sections, so it has the same
  -- realization.
  rw [IsRealCauchyRiemannOperator.sobolevL_congr volume p
    (A.ofBaseSet (A.closure_dom_subset_baseSet_trivial ℂ))
    (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ)
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) _ _
    (fun s ↦ ?_) hp] at hT
  · rw [torusCauchyRiemannSobolevL_def, torusCauchyRiemannSobolevL_def]
    -- `FiniteBundleAtlas.ofBaseSet_self`: `hT` is stated over `A.ofBaseSet _`, which is `A` by
    -- `rfl`; rewriting with it is blocked by the dependent types of the Sobolev spaces.
    exact hT.symm
  · funext x
    have hs : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fun y ↦ (s y : ℂ) := fun y ↦
      (((Trivial.contMDiff_mk_iff.1 s.contMDiff).2 y).mdifferentiableAt one_ne_zero)
    rw [sectionTransport_apply,
      torusCauchyRiemannOperator_eq_smul_inv_mul (he.mdifferentiable (by simp)) he₀ hν' hμ' hs x]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, torusFrameEquiv_apply, torusFrameEquiv_symm_apply,
      smul_apply, smul_eq_mul]

/-- *The realizations in two trivializations, pointwise*: $`D(e w) = e (D'(w))` for every {lean}`w`
in $`W^{1,p}`, $`1 \le p < \infty`. -/
theorem torusCauchyRiemannSobolevL_torusFrameSobolevEquiv
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) (w : SobolevSection A volume p 1) :
    torusCauchyRiemannSobolevL A hν hμ p (torusFrameSobolevEquiv A p he he₀ w) =
      torusFrameZeroOneEquiv A p he he₀ (torusCauchyRiemannSobolevL A hν's hμ's p w) := by
  simpa using congrArg (fun T ↦ T w)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ' hp)

/-- *The antilinear term anticommutes with $`i`.* For $`1 \le p < \infty` the realization of
$`D = \partial\operatorname{bar} + \nu + \mu \operatorname{conj}` applied to $`i w` is $`i` times
the realization of $`\partial\operatorname{bar} + \nu - \mu \operatorname{conj}` applied to
{lean}`w`, for every {lean}`w` in $`W^{1,p}`: this is the change of trivialization by the constant
$`i`, which turns {lean}`μ` into $`\mu \operatorname{conj}(i) / i = -\mu`. -/
theorem torusCauchyRiemannSobolevL_almostComplexStructure_eq_almostComplexStructure_neg_coeff
    (hp : p ≠ ⊤) (w : SobolevSection A volume p 1) :
    torusCauchyRiemannSobolevL A hν hμ p (SobolevSection.almostComplexStructure A volume p 1 w) =
      zeroOneSobolevSections.almostComplexStructure A volume p 0
        (torusCauchyRiemannSobolevL A hν hμ.neg p w) := by
  rw [← torusFrameSobolevEquiv_const_I, ← torusFrameZeroOneEquiv_const_I]
  refine torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν hμ.neg contMDiff_const
    (fun _ ↦ Complex.I_ne_zero) (fun x ↦ ?_) (fun x ↦ ?_) hp w
  · simp only [SmoothAlmostComplexStructure.dbarFunction_const]
    -- The zero map is read on the tangent space `ℂ` at `x`.
    exact (add_eq_left.2 (div_eq_zero_iff.2 (.inl rfl))).symm
  · rw [Complex.conj_I, mul_neg, neg_div, mul_div_cancel_right₀ _ Complex.I_ne_zero]

/-- *Kernels in two trivializations.* An element $`w` of $`W^{1,p}` lies in the kernel of the
realization of $`D'` exactly when $`e w` lies in the kernel of the realization of $`D`. -/
theorem comap_ker_torusCauchyRiemannSobolevL
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker.comap
        ((torusFrameSobolevEquiv A p he he₀ :
          SobolevSection A volume p 1 →L[ℝ] SobolevSection A volume p 1) :
            SobolevSection A volume p 1 →ₗ[ℝ] SobolevSection A volume p 1) =
      (torusCauchyRiemannSobolevL A hν's hμ's p).ker := by
  ext w
  simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_coe,
    torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ' hp,
    ContinuousLinearEquiv.map_eq_zero_iff]

/-- *Ranges in two trivializations.* Multiplication by {lean}`e` carries the range of the
realization of $`D'` onto that of $`D`. -/
theorem map_range_torusCauchyRiemannSobolevL
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν's hμ's p).range.map
        ((torusFrameZeroOneEquiv A p he he₀ :
          zeroOneSobolevSections A volume p 0 →L[ℝ] zeroOneSobolevSections A volume p 0) :
            zeroOneSobolevSections A volume p 0 →ₗ[ℝ] zeroOneSobolevSections A volume p 0) =
      (torusCauchyRiemannSobolevL A hν hμ p).range := by
  have hw := torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ' hp
  ext θ
  simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, hw w⟩
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨(torusFrameSobolevEquiv A p he he₀).symm w, rfl⟩, ?_⟩
    rw [← hw, ContinuousLinearEquiv.apply_symm_apply]

end Realization

/-! ### Phase frames of a sign character -/

section Phase

open Complex
open scoped Real

variable {d : ℂ →L[ℝ] ℝ}

variable (Λ d) in
/-- *The phase of a real linear form on the torus.* If $`\exp(2\pi i d(\omega)) = 1` for every
$`\omega \in \Lambda`, the phase $`z \mapsto \exp(2\pi i d(z))` ({name}`TauCeti.linearPhase`) is
{lean}`Λ`-periodic; this is the function it induces on $`\mathbb{C} / \Lambda`. -/
def torusLinearPhase (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) : ℂ ⧸ Λ → ℂ :=
  signTwistedZeroEquivQuotientFun ℝ Λ ⟨linearPhase d, linearPhase_mem_signTwisted d (χ := 0)
    fun g ↦ by simpa [uzpow_zero] using hd g⟩

omit [DiscreteTopology Λ] in
@[simp]
theorem torusLinearPhase_mk (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) (z : ℂ) :
    torusLinearPhase Λ d hd z = linearPhase d z :=
  signTwistedZeroEquivQuotientFun_apply_mk _ z

omit [DiscreteTopology Λ] in
theorem torusLinearPhase_ne_zero (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) (x : ℂ ⧸ Λ) :
    torusLinearPhase Λ d hd x ≠ 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [torusLinearPhase_mk]
  exact linearPhase_ne_zero d z

omit [DiscreteTopology Λ] in
/-- *Translating the phase of a real linear form.* On $`\mathbb{C} / \Lambda`, translating the phase
$`e_d(z) = \exp(2\pi i d(z))` by the class of {lean}`z₀` multiplies it by $`e_d (z_0)`. -/
theorem torusLinearPhase_mk_add (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1)
    (z₀ : ℂ) (x : ℂ ⧸ Λ) :
    torusLinearPhase Λ d hd ((z₀ : ℂ ⧸ Λ) + x) = linearPhase d z₀ * torusLinearPhase Λ d hd x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, torusLinearPhase_mk, torusLinearPhase_mk, linearPhase_add]

omit [DiscreteTopology Λ] in
/-- *The phase of a real linear form is anti-invariant under a half period.* If
$`\exp(2\pi i d(z_0)) = -1`, the phase $`e_d` on $`\mathbb{C} / \Lambda` changes sign under
translation by the class of {lean}`z₀`. On the double cover $`\mathbb{C} / \ker \iota` of a torus,
this is the phase frame of a lift {lean}`d` of $`\iota` under the deck translation. -/
theorem torusLinearPhase_add_eq_neg (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1)
    {z₀ : ℂ} (hz₀ : cexp (2 * π * I * d z₀) = -1) (x : ℂ ⧸ Λ) :
    torusLinearPhase Λ d hd ((z₀ : ℂ ⧸ Λ) + x) = -torusLinearPhase Λ d hd x := by
  rw [torusLinearPhase_mk_add, linearPhase_apply, hz₀, neg_one_mul]

theorem contMDiff_torusLinearPhase (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (torusLinearPhase Λ d hd) := by
  refine (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) _).2 ?_
  have h : torusLinearPhase Λ d hd ∘ ((↑) : ℂ → ℂ ⧸ Λ) = linearPhase d :=
    funext (torusLinearPhase_mk hd)
  rw [h]
  exact contMDiff_iff_contDiff.2 (contDiff_linearPhase d)

/-- *The connection form of the phase on the torus*:
$`\partial\operatorname{bar}(e_d) = \pi(i, d(1) + i(d, i), e_d)`. -/
theorem dbarFunction_torusLinearPhase (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) (x : ℂ ⧸ Λ) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction (torusLinearPhase Λ d hd) x (1 : ℂ) =
      π * I * (d 1 + I * d I) * torusLinearPhase Λ d hd x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : (fun w : ℂ ↦ torusLinearPhase Λ d hd w) = linearPhase d :=
    funext (torusLinearPhase_mk hd)
  rw [dbarFunction_ofComplexManifold_quotientMk_apply, h, conjWirtingerDeriv_linearPhase,
    torusLinearPhase_mk]

omit [DiscreteTopology Λ] in
/-- Two lifts {lean}`c` and {lean}`c'` of the same sign character differ by a real linear form
$`c' - c` whose phase is {lean}`Λ`-periodic. -/
theorem cexp_sub_eq_one_of_signTwisted {χ : Λ →+ ZMod 2} {c c' : ℂ →L[ℝ] ℝ}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (g : Λ) : cexp (2 * π * I * (c' - c) g) = 1 := by
  have h₀ : cexp (2 * π * I * c (Λ.subtype g)) ≠ 0 := Complex.exp_ne_zero _
  have h : cexp (2 * π * I * (c' - c) g) * cexp (2 * π * I * c (Λ.subtype g)) =
      cexp (2 * π * I * c' (Λ.subtype g)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [sub_apply, AddSubgroup.coe_subtype, ofReal_sub]
    ring
  rw [hc', ← hc] at h
  exact (mul_eq_right₀ h₀).1 h

variable {ν μ ν' μ' : ℂ ⧸ Λ → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {χ : Λ →+ ZMod 2} {c c' : ℂ →L[ℝ] ℝ}
  (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
  (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
  {ν₀ μ₀ : ℂ → ℂ}

include hc hc' in
/-- *The first-order coefficients of two phase frames.* If $`\nu = \nu_0 + \pi i (c(1) + i c(i))`
and $`\nu' = \nu_0 + \pi i (c'(1) + i c'(i))` for lifts {lean}`c` and {lean}`c'` of the same sign
character, then {lean}`ν'` is obtained from {lean}`ν` by the change of trivialization by the
periodic phase $`e_{c' - c}`: $`\nu' = \nu + \partial\operatorname{bar}(e_{c' - c}) / e_{c' - c}`.
-/
theorem eq_add_dbarFunction_torusLinearPhase_div
    (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hν₀' : ∀ z : ℂ, ν' z = ν₀ z + π * I * (c' 1 + I * c' I)) (x : ℂ ⧸ Λ) :
    ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction
      (torusLinearPhase Λ (c' - c) (cexp_sub_eq_one_of_signTwisted hc hc')) x (1 : ℂ) /
        torusLinearPhase Λ (c' - c) (cexp_sub_eq_one_of_signTwisted hc hc') x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [dbarFunction_torusLinearPhase,
    mul_div_cancel_right₀ _ (torusLinearPhase_ne_zero (cexp_sub_eq_one_of_signTwisted hc hc') _),
    hν₀, hν₀']
  simp only [sub_apply, ofReal_sub]
  ring

include hc hc' in
omit [DiscreteTopology Λ] in
/-- *The conjugate-linear coefficients of two phase frames.* If $`\mu = \mu_0 e_{-2c}` and
$`\mu' = \mu_0 e_{-2c'}` for lifts {lean}`c` and {lean}`c'` of the same sign character, then
{lean}`μ'` is obtained from {lean}`μ` by the change of trivialization by the periodic phase
$`e_{c' - c}`: $`\mu' = \mu \operatorname{conj}(e_{c' - c}) / e_{c' - c}`. -/
theorem eq_mul_conj_torusLinearPhase_div (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z)
    (hμ₀' : ∀ z : ℂ, μ' z = μ₀ z * linearPhase (-2 • c') z) (x : ℂ ⧸ Λ) :
    μ' x = μ x * conj (torusLinearPhase Λ (c' - c) (cexp_sub_eq_one_of_signTwisted hc hc') x) /
      torusLinearPhase Λ (c' - c) (cexp_sub_eq_one_of_signTwisted hc hc') x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [torusLinearPhase_mk, mul_div_assoc, conj_linearPhase_div, hμ₀, hμ₀', mul_assoc,
    ← linearPhase_add_left, smul_sub, add_sub_cancel]

/-- *The realization of a twisted operator does not depend on the lift of its sign character.* Let
{lean}`c` and {lean}`c'` be real linear forms lifting the same sign character {lean}`χ`, so that
$`\exp (2\pi i c \omega) = \exp (2\pi i c' \omega) = (-1)^{\chi} \omega` on {lean}`Λ`, and let the
coefficients $`\nu, \mu` and $`\nu', \mu'` on $`\mathbb{C} / \Lambda` be those of
$`\partial\operatorname{bar} + \nu_0 + \mu_0 \operatorname{conj}` in the phase frames $`e_c` and
$`e_c'` ({name}`TauCeti.phaseKernelEquiv`): $`\nu = \nu_0 + \pi i (c(1) + i c(i))`,
$`\mu = \mu_0 e_{-2c}` and $`\nu' = \nu_0 + \pi i (c'(1) + i c'(i))`, $`\mu' = \mu_0 e_{-2c'}` on
$`\mathbb{C}`. Then multiplication by the periodic phase $`e_{c' - c}`
({name}`TauCeti.torusLinearPhase`) intertwines the realizations, for $`1 \le p < \infty`. -/
theorem torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase
    (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z)
    (hν₀' : ∀ z : ℂ, ν' z = ν₀ z + π * I * (c' 1 + I * c' I))
    (hμ₀' : ∀ z : ℂ, μ' z = μ₀ z * linearPhase (-2 • c') z) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).comp
        (torusFrameSobolevEquiv A p
          (contMDiff_torusLinearPhase (cexp_sub_eq_one_of_signTwisted hc hc'))
          (torusLinearPhase_ne_zero (cexp_sub_eq_one_of_signTwisted hc hc')) :
          SobolevSection A volume p 1 →L[ℝ] _) =
      (torusFrameZeroOneEquiv A p
          (contMDiff_torusLinearPhase (cexp_sub_eq_one_of_signTwisted hc hc'))
          (torusLinearPhase_ne_zero (cexp_sub_eq_one_of_signTwisted hc hc')) :
          zeroOneSobolevSections A volume p 0 →L[ℝ] _).comp
        (torusCauchyRiemannSobolevL A hν's hμ's p) :=
  torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν hμ hν's hμ's _ _
    (eq_add_dbarFunction_torusLinearPhase_div hc hc' hν₀ hν₀')
    (eq_mul_conj_torusLinearPhase_div hc hc' hμ₀ hμ₀') hp

end Phase

end TauCeti
