/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.CellResolution
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Splitting
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.ZeroAction
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation.TrivialAction
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wang sequence of a cell attached along a cycle of the loops

Let $`x` be an $`n`-cycle of the chains $`C_*(\Omega_b B; R)` on the Moore loops, and let $`K` =
{name}`TauCeti.cycleCellCocycle` applied to $`R`, $`n` and $`x` be the cocycle of one
$`(n + 1)`-cell $`e_1` attached along $`x` to one $`0`-cell $`e_0`, so that $`D e_1 = x e_0`. For
the sphere $`S^{n+1}` and the cycle swept out by the boundary of its top cell, $`K` is Brown's
semi-free resolution of $`R`
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.SphereResolution")}`TauCeti.exists_sphereCellCocycle_differential_eq_of_loopCellAugmentation_eq_zero`),
so the twisted complex $`\mathcal{F} \otimes K` with coefficients in a DG local system
$`\mathcal{F}` computes the homology of the sphere with coefficients in $`\mathcal{F}`.

This file computes that twisted complex for an arbitrary DG local system $`\mathcal{F}`, with no
hypothesis on its degrees. Its terms are the pairs $`\alpha e_0 + \beta e_1`, and its differential
is

$`D(\alpha e_0) = (d\alpha) e_0`,  $`D(\beta e_1) = (d\beta) e_1 + (-1)^q (\beta x) e_0`

for $`\beta` of degree $`q` ({forward}`TauCeti.cycleCellCocycle_coefficientDifferential_single_inl`,
{forward}`TauCeti.cycleCellCocycle_coefficientDifferential_single_inr`). So the vectors
$`\alpha e_0` form a subcomplex, a copy of $`\mathcal{F}`
({forward}`TauCeti.cycleCellCocycleCoefficientInl`), and the coefficient of $`e_1` is a morphism of
complexes onto a copy of $`\mathcal{F}` shifted by the index $`n + 1` of $`e_1`
({forward}`TauCeti.cycleCellCocycleCoefficientSnd`). Together they form a short exact sequence of
complexes ({forward}`TauCeti.cycleCellCocycleCoefficientShortComplex_shortExact`)

$`0 \longrightarrow \mathcal{F} \longrightarrow \mathcal{F} \otimes K \longrightarrow \mathcal{F}[n + 1] \longrightarrow 0`.

Its connecting morphism is right multiplication by the class of $`x`, up to the Koszul sign: in the
identifications of the cohomology of the outer terms with the cohomology $`H(\mathcal{F})` of
$`\mathcal{F}` ({name}`TauCeti.shiftedModuleComplexHomologyEquiv`), it sends the class of a cycle
$`\beta` of degree $`t + n + 1` to $`(-1)^{t + n + 1} [\beta] [x]`, of degree $`t + 1`
({forward}`TauCeti.cycleCellCocycleCoefficientShortComplex_δ_apply`). The long exact cohomology
sequence of this short exact sequence
({name}`CategoryTheory.ShortComplex.ShortExact.homology_exact₁` and its two siblings) is therefore
the *Wang sequence*

$`\cdots \longrightarrow H^t(\mathcal{F}) \longrightarrow H^t(\mathcal{F} \otimes K) \longrightarrow H^{t+n+1}(\mathcal{F}) \longrightarrow H^{t+1}(\mathcal{F}) \longrightarrow \cdots`,

whose connecting map is multiplication by the attaching class. For a fibration $`E \to S^{n+1}` with
fibre $`F` and $`\mathcal{F} = C_*(F)`, the fibration theorem, which is not proved here, identifies
the twisted homology with $`H_*(E)`; through the grading $`C^{-q} = C_q` the sequence then becomes
the classical Wang sequence
$`\cdots \to H_q(F) \to H_q(E) \to H_{q-n-1}(F) \to H_{q-1}(F) \to \cdots`.

Consequently the twisted complex is acyclic exactly when right multiplication by $`[x]` is a
bijection from $`H^{t+n}(\mathcal{F})` onto $`H^t(\mathcal{F})` for every $`t`
({forward}`TauCeti.cycleCellCocycle_coefficientCochainComplex_acyclic_iff`), since the connecting
morphism in each degree is bijective exactly when that multiplication is
({forward}`TauCeti.bijective_cycleCellCocycleCoefficientShortComplex_δ_iff`).

## Coefficients with the homology of a sphere

Suppose that the cohomology of $`\mathcal{F}` is concentrated in the degrees $`0` and $`-n`, as for
the chains on a fibre with the homology of $`S^n`, and that right multiplication by $`[x]` is a
bijection from $`H^0(\mathcal{F})` onto $`H^{-n}(\mathcal{F})`. Then the only connecting morphism
between nonzero groups, from $`H^{-(n + 1)}(\mathcal{F}[n + 1]) = H^0(\mathcal{F})` to
$`H^{-n}(\mathcal{F})`, is an isomorphism, and the Wang sequence leaves cohomology only in the
degrees $`0` and $`-(2n + 1)`
({forward}`TauCeti.isZero_cycleCellCocycle_coefficientCochainComplex_homology_of_bijOn`). For
$`n \ne 0` it is $`H^0(\mathcal{F})` in degree $`0`, through the inclusion of the bottom cell
({forward}`TauCeti.isIso_homologyMap_cycleCellCocycleCoefficientInl_zero`), and
$`H^{-n}(\mathcal{F})` in degree $`-(2n + 1)`, through the coefficient of the top cell
({forward}`TauCeti.isIso_homologyMap_cycleCellCocycleCoefficientSnd_neg_two_mul_add_one`). These two
need no hypothesis on the action; together with the vanishing they give, for $`n \ne 0`, the
homology of $`S^{2n+1}`. For the Hopf fibration $`S^3 \to S^2` this is the computation of
$`H_*(S^3)`.

## Coefficients with zero or trivial action

Let $`K = C_*(\Omega_b B; R) e_0 \oplus C_*(\Omega_b B; R) e_1` with $`D e_1 = x e_0` be the free
module of the cocycle {name}`TauCeti.cycleCellCocycle` applied to $`R`, $`n` and $`x` of one
$`(n + 1)`-cell attached along an $`n`-cycle $`x` of the chains on the Moore loops, and let $`M` be
a DG right module over $`C_*(\Omega_b B; R)`. If $`x` acts by zero on $`M`, the twisted complex
$`M \otimes K = M e_0 \oplus M e_1` has the differential of $`M` on each summand, so its cohomology
is

$`H^k(M \otimes K) \cong H^k(M) \times H^{k + n + 1}(M)`

({forward}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero`), in homological terms the homology
of the cell complex with one cell in each of the degrees $`0` and $`n + 1`, tensored with the
homology of $`M`. The attaching cycle is invisible.

This happens for the coefficients on which the loops act *trivially*, through the augmentation: $`M`
restricted along the composite $`C_*(\Omega_b B; R) \to R \to C_*(\Omega_b B; R)` of the
augmentation $`\varepsilon` and the unit ({name}`TauCeti.DGAlgAugmentation.trivialAction` of
{name}`TauCeti.loopChainAugmentation`). A chain $`x` with $`\varepsilon(x) = 0`, such as a cycle of
positive dimension, acts by zero on any such module
({name}`TauCeti.DGAlgAugmentation.op_smul_eq_zero_of_eq_zero`). For the chains on the loops
themselves with the trivial action, the twisted homology is
$`H^k(\Omega_b B) \times H^{k + n + 1}(\Omega_b B)`
({forward}`TauCeti.cycleCellCocycleTrivialActionHomologyEquiv`). By contrast, the free module $`K`
is a resolution of $`R` when $`K` is Brown's model of $`B`, as it is for the spheres
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.SphereResolution")}`TauCeti.exists_sphereCellCocycle_differential_eq_of_loopCellAugmentation_eq_zero`),
and $`K` is the twisted complex for the action of the loops on their chains by multiplication
({name}`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule`), whose homology
is then that of a point
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.PathLoop")}`TauCeti.BrownModel.isZero_coefficientCochainComplex_loopChain_homology`):
the difference between the two actions is the content of the fibration theorem for the path-loop
fibration.

## Main definitions

* {forward}`TauCeti.cycleCellCocycleCoefficientInl`: the inclusion
  $`\mathcal{F} \longrightarrow \mathcal{F} \otimes K` of the vectors $`\alpha e_0`.
* {forward}`TauCeti.cycleCellCocycleCoefficientSnd`: the coefficient of $`e_1`,
  $`\mathcal{F} \otimes K \longrightarrow \mathcal{F}[n + 1]`.
* {forward}`TauCeti.cycleCellCocycleCoefficientShortComplex`: the short complex they form.
* {forward}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero`: the cohomology splitting when the
  attaching cycle acts by zero.
* {forward}`TauCeti.cycleCellCocycleTrivialActionHomologyEquiv`: the splitting for coefficients in
  the chains on the loops, acted on trivially.

## Main results

* {forward}`TauCeti.cycleCellCocycleCoefficientShortComplex_shortExact`: it is a short exact
  sequence of complexes.
* {forward}`TauCeti.cycleCellCocycleCoefficientShortComplex_δ_apply`: its connecting morphism is
  right multiplication by the class of the attaching cycle, with the sign $`(-1)^{t + n + 1}`.
* {forward}`TauCeti.bijective_cycleCellCocycleCoefficientShortComplex_δ_iff`: it is bijective
  exactly when that multiplication is.
* {forward}`TauCeti.cycleCellCocycle_coefficientCochainComplex_acyclic_iff`: the twisted complex is
  acyclic exactly when right multiplication by the attaching class is bijective on
  $`H(\mathcal{F})`.
* {forward}`TauCeti.isZero_cycleCellCocycle_coefficientCochainComplex_homology_of_bijOn`: for
  coefficients with cohomology only in the degrees $`0` and $`-n`, on which the attaching class acts
  as a bijection $`H^0(\mathcal{F}) \to H^{-n}(\mathcal{F})`, the twisted complex has no cohomology
  outside the degrees $`0` and $`-(2n + 1)`.
* {forward}`TauCeti.isIso_homologyMap_cycleCellCocycleCoefficientInl_zero`,
  {forward}`TauCeti.isIso_homologyMap_cycleCellCocycleCoefficientSnd_neg_two_mul_add_one`: for
  $`n \ne 0` and such coefficients, its cohomology is $`H^0(\mathcal{F})` in degree $`0` and
  $`H^{-n}(\mathcal{F})` in degree $`-(2n + 1)`; with the vanishing, the twisted complex has the
  cohomology of $`S^{2n+1}`.
* {forward}`TauCeti.cycleCellCocycle_m_op_smul_eq_zero`: the cocycle entries act by zero when the
  attaching cycle does.
* {forward}`TauCeti.coe_cycleCellCocycleHomologyEquivOfOpSmulEqZero_apply_fst`,
  {forward}`TauCeti.coe_cycleCellCocycleHomologyEquivOfOpSmulEqZero_apply_snd`: the components of
  the splitting are the classes of the evaluations at the two cells.

## References

* H.-C. Wang, _The homology groups of the fibre bundles over a sphere_, Duke Math. J. 16 (1949),
  33–38.
* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 7.
-/

public noncomputable section

open CategoryTheory MulOpposite

universe u v w

namespace TauCeti

section WangSequence

variable {R : Type u} [CommRing R] {B : Type v} [TopologicalSpace B] {b : B}
  (𝓕 : DGLocalSystem.{w} B b R) {n : ℕ} {x : loopChainAlgebra B b R}
  (hx : x ∈ cubicalChainGrading (MooreLoopSpace B b) R (-(n : ℤ)))
  (hdx : cubicalChainDifferential (MooreLoopSpace B b) R x = 0)

/-! ### The differential -/

section Differential

/-- The differential of the twisted complex of {lean}`TauCeti.cycleCellCocycle R n x` with
coefficients in {lean}`𝓕` acts on the vectors $`\alpha e_0` through the differential of {lean}`𝓕`.
-/
@[simp]
theorem cycleCellCocycle_coefficientDifferential_single_inl (α : 𝓕) :
    (cycleCellCocycle R n x hx hdx).coefficientDifferential 𝓕.isDGRightModule
        (Finsupp.single (Sum.inl ()) α) =
      Finsupp.single (Sum.inl ()) (𝓕.differential α) := by
  ext z
  rw [← sub_eq_zero, ← sub_apply]
  exact (cycleCellCocycle R n x hx hdx).coefficientDifferential_single_sub_apply_of_m_eq_zero
    𝓕.isDGRightModule _ α (by simp)

/-- The differential of the twisted complex of {lean}`TauCeti.cycleCellCocycle R n x` with
coefficients in {lean}`𝓕` sends $`\beta e_1`, for {lean}`β` of degree {lean}`q`, to
$`(d\beta) e_1 + (-1)^q (\beta x) e_0`. -/
theorem cycleCellCocycle_coefficientDifferential_single_inr {q : ℤ} {β : 𝓕}
    (hβ : β ∈ 𝓕.grading q) :
    (cycleCellCocycle R n x hx hdx).coefficientDifferential 𝓕.isDGRightModule
        (Finsupp.single (Sum.inr ()) β) =
      Finsupp.single (Sum.inr ()) (𝓕.differential β) +
        q.negOnePow • Finsupp.single (Sum.inl ()) (op x • β) := by
  rw [(cycleCellCocycle R n x hx hdx).coefficientDifferential_single _ _ hβ,
    cycleCellCocycle_m_inr, Finsupp.sum_single_index (by simp)]

end Differential

/-! ### The short exact sequence -/

section Sequence

/-- The indices of the generators `e₀` and `e₁`. -/
local notation "ι" => (Sum.elim (fun _ ↦ 0) (fun _ ↦ (n : ℤ) + 1) : Unit ⊕ Unit → ℤ)

/-- The twisted complex of the cell with coefficients in `𝓕`. -/
local notation "𝒦" => RowFiniteTwistingCocycle.coefficientCochainComplex
  (cycleCellCocycle R n x hx hdx) (DGRightModuleCat.isDGRightModule 𝓕)

/-- The identification of the terms of the twisted complex with coefficient vectors. -/
local notation "𝒦e" => RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv
  (cycleCellCocycle R n x hx hdx) (DGRightModuleCat.isDGRightModule 𝓕)

/-- The vector $`\alpha e_0` has total degree {lean}`t` when {lean}`α` has degree $`t + 0`. -/
private theorem single_inl_mem {t : ℤ} {α : 𝓕} (hα : α ∈ 𝓕.grading (t + 0)) :
    Finsupp.single (Sum.inl ()) α ∈ rowFiniteTotalGrading 𝓕.grading ι t :=
  (mem_rowFiniteTotalGrading_iff _ _).2 fun y ↦ by
    rcases y with ⟨⟩ | ⟨⟩
    · simpa using hα
    · simp

/-- The vector $`\beta e_1` has total degree {lean}`t` when {lean}`β` has degree $`t + (n + 1)`. -/
private theorem single_inr_mem {t : ℤ} {β : 𝓕} (hβ : β ∈ 𝓕.grading (t + ((n : ℤ) + 1))) :
    Finsupp.single (Sum.inr ()) β ∈ rowFiniteTotalGrading 𝓕.grading ι t :=
  (mem_rowFiniteTotalGrading_iff _ _).2 fun y ↦ by
    rcases y with ⟨⟩ | ⟨⟩
    · simp
    · simpa using hβ

/-- The coefficient of $`e_0` of a vector of total degree {lean}`t` has degree $`t + 0`. -/
private theorem apply_inl_mem {t : ℤ} {f : Unit ⊕ Unit →₀ 𝓕}
    (hf : f ∈ rowFiniteTotalGrading 𝓕.grading ι t) : f (Sum.inl ()) ∈ 𝓕.grading (t + 0) :=
  (mem_rowFiniteTotalGrading_iff _ _).1 hf (Sum.inl ())

/-- The coefficient of $`e_1` of a vector of total degree {lean}`t` has degree $`t + (n + 1)`. -/
private theorem apply_inr_mem {t : ℤ} {f : Unit ⊕ Unit →₀ 𝓕}
    (hf : f ∈ rowFiniteTotalGrading 𝓕.grading ι t) :
    f (Sum.inr ()) ∈ 𝓕.grading (t + ((n : ℤ) + 1)) :=
  (mem_rowFiniteTotalGrading_iff _ _).1 hf (Sum.inr ())

/-- The inclusion of the vectors $`\alpha e_0` in degree {lean}`t`. -/
private def inlX (t : ℤ) :
    (shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule 0).X t →ₗ[R] (𝒦).X t :=
  (𝒦e t).symm.toLinearMap ∘ₗ
    ((Finsupp.lsingle (R := R) (M := 𝓕) (Sum.inl ()) ∘ₗ (𝓕.grading (t + 0)).subtype).codRestrict
      _ fun α ↦ by rw [LinearMap.comp_apply]; exact single_inl_mem 𝓕 α.property) ∘ₗ
    (shiftedModuleComplexXEquiv 𝓕.isDGRightModule 0 t).toLinearMap

private theorem coefficientCochainComplexXEquiv_inlX (t : ℤ)
    (α : (shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule 0).X t) :
    (𝒦e t (inlX 𝓕 hx hdx t α) : Unit ⊕ Unit →₀ 𝓕) =
      Finsupp.single (Sum.inl ()) (shiftedModuleComplexXEquiv 𝓕.isDGRightModule 0 t α : 𝓕) := by
  simp only [inlX, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.codRestrict_apply, Finsupp.lsingle_apply,
    Submodule.coe_subtype]

/-- The coefficient of $`e_1` in degree {lean}`t`. -/
private def sndX (t : ℤ) :
    (𝒦).X t →ₗ[R] (shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule ((n : ℤ) + 1)).X t :=
  (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t).symm.toLinearMap ∘ₗ
    ((({ toFun f := f (Sum.inr ()), map_add' _ _ := rfl, map_smul' _ _ := rfl } :
        (Unit ⊕ Unit →₀ 𝓕) →ₗ[R] 𝓕) ∘ₗ
      (rowFiniteTotalGrading 𝓕.grading ι t).subtype).codRestrict
        _ fun f ↦ by rw [LinearMap.comp_apply]; exact apply_inr_mem 𝓕 f.property) ∘ₗ
    (𝒦e t).toLinearMap

private theorem shiftedModuleComplexXEquiv_sndX (t : ℤ) (f : (𝒦).X t) :
    (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t (sndX 𝓕 hx hdx t f) : 𝓕) =
      (𝒦e t f : Unit ⊕ Unit →₀ 𝓕) (Sum.inr ()) := by
  simp only [sndX, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype]
  rfl

/-- *The inclusion of the $`0`-cell*: the morphism of complexes from {lean}`𝓕` to the twisted
complex of {lean}`TauCeti.cycleCellCocycle R n x` with coefficients in {lean}`𝓕` sending $`\alpha`
to $`\alpha e_0`. -/
def cycleCellCocycleCoefficientInl :
    shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule 0 ⟶ 𝒦 where
  f t := ModuleCat.ofHom (inlX 𝓕 hx hdx t)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ (𝒦e (i + 1)).injective (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv_d,
      coefficientCochainComplexXEquiv_inlX, coefficientCochainComplexXEquiv_inlX,
      shiftedModuleComplexXEquiv_d, cycleCellCocycle_coefficientDifferential_single_inl]

/-- {name}`TauCeti.cycleCellCocycleCoefficientInl` sends {lean}`α` to $`\alpha e_0`. -/
@[simp]
theorem coefficientCochainComplexXEquiv_cycleCellCocycleCoefficientInl_f (t : ℤ)
    (α : (shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule 0).X t) :
    (𝒦e t (((cycleCellCocycleCoefficientInl 𝓕 hx hdx).f t).hom α) : Unit ⊕ Unit →₀ 𝓕) =
      Finsupp.single (Sum.inl ()) (shiftedModuleComplexXEquiv 𝓕.isDGRightModule 0 t α : 𝓕) :=
  coefficientCochainComplexXEquiv_inlX 𝓕 hx hdx t α

/-- *The coefficient of the top cell*: the morphism of complexes from the twisted complex of
{lean}`TauCeti.cycleCellCocycle R n x` with coefficients in {lean}`𝓕` to {lean}`𝓕` shifted by
$`n + 1`, sending $`\alpha e_0 + \beta e_1` to $`\beta`. -/
def cycleCellCocycleCoefficientSnd :
    𝒦 ⟶ shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule ((n : ℤ) + 1) where
  f t := ModuleCat.ofHom (sndX 𝓕 hx hdx t)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦
      (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) (i + 1)).injective
        (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [shiftedModuleComplexXEquiv_sndX, shiftedModuleComplexXEquiv_d,
      shiftedModuleComplexXEquiv_sndX,
      RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv_d]
    -- No generator has `e₁` in its row, so the coefficient of `e₁` of `D f` is `d` of that of `f`.
    exact ((cycleCellCocycle R n x hx hdx).coefficientDifferential_apply_of_forall_m_eq_zero
      𝓕.isDGRightModule (f := (𝒦e i f : Unit ⊕ Unit →₀ 𝓕)) (x := Sum.inr ())
      fun y _ ↦ by rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp).symm

/-- {name}`TauCeti.cycleCellCocycleCoefficientSnd` reads off the coefficient of $`e_1`. -/
@[simp]
theorem shiftedModuleComplexXEquiv_cycleCellCocycleCoefficientSnd_f (t : ℤ) (f : (𝒦).X t) :
    (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t
        (((cycleCellCocycleCoefficientSnd 𝓕 hx hdx).f t).hom f) : 𝓕) =
      (𝒦e t f : Unit ⊕ Unit →₀ 𝓕) (Sum.inr ()) :=
  shiftedModuleComplexXEquiv_sndX 𝓕 hx hdx t f

/-- The coefficient of $`e_1` of a vector $`\alpha e_0` vanishes. -/
@[reassoc (attr := simp)]
theorem cycleCellCocycleCoefficientInl_comp_cycleCellCocycleCoefficientSnd :
    cycleCellCocycleCoefficientInl 𝓕 hx hdx ≫ cycleCellCocycleCoefficientSnd 𝓕 hx hdx = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun t ↦ ModuleCat.hom_ext (LinearMap.ext fun α ↦
    (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t).injective (Subtype.ext ?_))
  simp

/-- *The short complex of a cell*
$`\mathcal{F} \longrightarrow \mathcal{F} \otimes K \longrightarrow \mathcal{F}[n + 1]`, from the
inclusion of the vectors $`\alpha e_0` and the coefficient of $`e_1`. -/
abbrev cycleCellCocycleCoefficientShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{w} R) ℤ) :=
  ShortComplex.mk (cycleCellCocycleCoefficientInl 𝓕 hx hdx)
    (cycleCellCocycleCoefficientSnd 𝓕 hx hdx)
    (cycleCellCocycleCoefficientInl_comp_cycleCellCocycleCoefficientSnd 𝓕 hx hdx)

/-- The inclusion of the vectors $`\alpha e_0` is injective in every degree. -/
theorem injective_cycleCellCocycleCoefficientInl_f (t : ℤ) :
    Function.Injective ((cycleCellCocycleCoefficientInl 𝓕 hx hdx).f t).hom := fun α α' h ↦ by
  have h' := congrArg (fun g ↦ (𝒦e t g : Unit ⊕ Unit →₀ 𝓕) (Sum.inl ())) h
  simp only [coefficientCochainComplexXEquiv_cycleCellCocycleCoefficientInl_f,
    Finsupp.single_eq_same] at h'
  exact (shiftedModuleComplexXEquiv 𝓕.isDGRightModule 0 t).injective (Subtype.ext h')

/-- The coefficient of $`e_1` is surjective in every degree: $`\beta` is the coefficient of
$`\beta e_1`. -/
theorem surjective_cycleCellCocycleCoefficientSnd_f (t : ℤ) :
    Function.Surjective ((cycleCellCocycleCoefficientSnd 𝓕 hx hdx).f t).hom := fun β ↦
  ⟨(𝒦e t).symm ⟨_, single_inr_mem 𝓕
      (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t β).property⟩,
    (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t).injective
      (Subtype.ext (by simp))⟩

/-- A vector with no coefficient on $`e_1` is the vector $`\alpha e_0` of its coefficient $`\alpha`
on $`e_0`. -/
theorem exists_cycleCellCocycleCoefficientInl_f_eq {t : ℤ} (f : (𝒦).X t)
    (hf : ((cycleCellCocycleCoefficientSnd 𝓕 hx hdx).f t).hom f = 0) :
    ∃ α, ((cycleCellCocycleCoefficientInl 𝓕 hx hdx).f t).hom α = f := by
  have hf' : (𝒦e t f : Unit ⊕ Unit →₀ 𝓕) (Sum.inr ()) = 0 := by
    simpa using congrArg (fun g ↦
      (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t g : 𝓕)) hf
  refine ⟨(shiftedModuleComplexXEquiv 𝓕.isDGRightModule 0 t).symm
    ⟨_, apply_inl_mem 𝓕 (𝒦e t f).property⟩, (𝒦e t).injective (Subtype.ext ?_)⟩
  ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [hf']

/-- *The short exact sequence of a cell*:
$`0 \longrightarrow \mathcal{F} \longrightarrow \mathcal{F} \otimes K \longrightarrow \mathcal{F}[n + 1] \longrightarrow 0`
is a short exact sequence of complexes, where $`K` is the cocycle
{lean}`TauCeti.cycleCellCocycle R n x` of an $`(n + 1)`-cell attached along {lean}`x` to a
$`0`-cell. -/
theorem cycleCellCocycleCoefficientShortComplex_shortExact :
    (cycleCellCocycleCoefficientShortComplex 𝓕 hx hdx).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun t ↦
    ShortComplex.ShortExact.mk'
      ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).2 fun f hf ↦
        exists_cycleCellCocycleCoefficientInl_f_eq 𝓕 hx hdx f hf)
      ((ModuleCat.mono_iff_injective _).2 (injective_cycleCellCocycleCoefficientInl_f 𝓕 hx hdx t))
      ((ModuleCat.epi_iff_surjective _).2 (surjective_cycleCellCocycleCoefficientSnd_f 𝓕 hx hdx t))

/-! ### The connecting morphism -/

/-- The attaching cycle, as a cycle of the loop chain algebra. -/
local notation "xc" =>
  (Subtype.mk x (Iff.mpr (IsDGAlgebra.mem_cycles (loopChain_isDGAlgebra B b R)) hdx) :
    IsDGAlgebra.cycles (loopChain_isDGAlgebra B b R))

include hx in
/-- The product $`(-1)^q \beta x` of a cycle {lean}`β` of degree $`t + (n + 1)` with the attaching
cycle has degree $`t + 1`. -/
private theorem negOnePow_smul_op_smul_mem {t : ℤ} (q : ℤ) {β : 𝓕}
    (hβ : β ∈ 𝓕.grading (t + ((n : ℤ) + 1))) :
    q.negOnePow • (op x • β) ∈ 𝓕.grading (t + 1 + 0) := by
  have h := op_smul_mem_of_mem_graded hx hβ
  rw [show t + ((n : ℤ) + 1) + -(n : ℤ) = t + 1 + 0 by ring] at h
  rw [Units.smul_def]
  exact zsmul_mem h _

include hdx in
/-- The product $`(-1)^q \beta x` of a cycle {lean}`β` with the attaching cycle is a cycle. -/
private theorem differential_negOnePow_smul_op_smul (q : ℤ) {β : 𝓕}
    (hβ : 𝓕.differential β = 0) : 𝓕.differential (q.negOnePow • (op x • β)) = 0 := by
  rw [Units.smul_def, map_zsmul,
    𝓕.isDGRightModule.map_op_smul_eq_zero_of_map_eq_zero hdx hβ, smul_zero]

/-- *The connecting morphism of the short exact sequence of a cell is right multiplication by the
attaching class.* Through the identifications of the cohomology of {lean}`𝓕` and of
$`\mathcal{F}[n + 1]` with $`H(\mathcal{F})` ({name}`TauCeti.shiftedModuleComplexHomologyEquiv`),
the connecting morphism $`H^t(\mathcal{F}[n + 1]) \longrightarrow H^{t+1}(\mathcal{F})` of
{name}`TauCeti.cycleCellCocycleCoefficientShortComplex_shortExact` sends the class of a cycle
{lean}`β` of degree $`t + n + 1` to $`(-1)^{t + n + 1} [\beta] [x]`. -/
theorem cycleCellCocycleCoefficientShortComplex_δ_apply (t : ℤ) (β : 𝓕.isDGRightModule.cycles)
    (hβ : (β : 𝓕) ∈ 𝓕.grading (t + ((n : ℤ) + 1))) :
    (shiftedModuleComplexHomologyEquiv.{u, _, w, 0} 𝓕.isDGRightModule 0 (t + 1)
        (((cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx).δ t (t + 1) rfl).hom
          ((shiftedModuleComplexHomologyEquiv.{u, _, w, 0} 𝓕.isDGRightModule ((n : ℤ) + 1) t).symm
            ⟨Submodule.Quotient.mk β, 𝓕.isDGRightModule.quotientMk_mem_cohomologyGrading hβ⟩)) :
        𝓕.isDGRightModule.Cohomology) =
      (t + ((n : ℤ) + 1)).negOnePow •
        (op xc • Submodule.Quotient.mk β) := by
  have hdβ : 𝓕.differential β = 0 := 𝓕.isDGRightModule.mem_cycles.mp β.property
  -- The cycle `β` of `𝓕[n + 1]`, its lift `β e₁` to the twisted complex, and the cycle
  -- `(-1)^(t + n + 1) β x` of `𝓕` whose image is the differential of the lift.
  set z₃ := (shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule ((n : ℤ) + 1)).moduleCatCyclesMk
    ((shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t).symm ⟨β, hβ⟩) (t + 1)
    (by simp) (by
      rw [shiftedModuleComplexXEquiv_d_eq_zero_iff, LinearEquiv.apply_symm_apply]
      exact hdβ)
  set x₂ := (𝒦e t).symm ⟨_, single_inr_mem 𝓕 hβ⟩
  set z₁ := (shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule 0).moduleCatCyclesMk
    ((shiftedModuleComplexXEquiv 𝓕.isDGRightModule 0 (t + 1)).symm
      ⟨_, negOnePow_smul_op_smul_mem 𝓕 hx (t + ((n : ℤ) + 1)) hβ⟩) (t + 1 + 1) (by simp) (by
      rw [shiftedModuleComplexXEquiv_d_eq_zero_iff, LinearEquiv.apply_symm_apply]
      exact differential_negOnePow_smul_op_smul 𝓕 hdx _ hdβ)
  have hx₂ : ((cycleCellCocycleCoefficientSnd 𝓕 hx hdx).f t).hom x₂ =
      ((shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule ((n : ℤ) + 1)).iCycles t).hom z₃ :=
    (shiftedModuleComplexXEquiv 𝓕.isDGRightModule ((n : ℤ) + 1) t).injective
      (Subtype.ext (by simp [x₂, z₃]))
  have hz₁ : ((cycleCellCocycleCoefficientInl 𝓕 hx hdx).f (t + 1)).hom
      (((shiftedModuleComplex.{u, _, w, 0} 𝓕.isDGRightModule 0).iCycles (t + 1)).hom z₁) =
        ((𝒦).d t (t + 1)).hom x₂ := by
    refine (𝒦e (t + 1)).injective (Subtype.ext ?_)
    rw [RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv_d,
      coefficientCochainComplexXEquiv_cycleCellCocycleCoefficientInl_f]
    simp [x₂, z₁, cycleCellCocycle_coefficientDifferential_single_inr 𝓕 hx hdx hβ, hdβ,
      Finsupp.smul_single]
  rw [shiftedModuleComplexHomologyEquiv_symm_mk _ _ _ β hβ,
    (cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx).moduleCat_δ_homologyπ t (t + 1)
      rfl z₃ x₂ hx₂ z₁ hz₁,
    shiftedModuleComplexHomologyEquiv_homologyπ]
  conv_rhs => rw [← Submodule.Quotient.mk_smul, Units.smul_def, ← Submodule.mkQ_apply,
    ← map_zsmul, Submodule.mkQ_apply]
  congr 1
  ext
  simp [IsDGAlgebra.cycles_op_smul_def, Units.smul_def]

/-- *The connecting morphism of the short exact sequence of a cell is bijective exactly when the
attaching class acts bijectively*: the connecting morphism
$`H^i(\mathcal{F}[n + 1]) \longrightarrow H^{i+1}(\mathcal{F})` of
{name}`TauCeti.cycleCellCocycleCoefficientShortComplex_shortExact` is bijective exactly when right
multiplication by the class of {lean}`x` is a bijection from $`H^{i+n+1}(\mathcal{F})` onto
$`H^{i+1}(\mathcal{F})`. -/
theorem bijective_cycleCellCocycleCoefficientShortComplex_δ_iff (i : ℤ) :
    Function.Bijective
        ((cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx).δ i (i + 1) rfl).hom ↔
      Set.BijOn (fun c : 𝓕.isDGRightModule.Cohomology ↦ op xc • c)
        (𝓕.isDGRightModule.cohomologyGrading (i + ((n : ℤ) + 1)))
        (𝓕.isDGRightModule.cohomologyGrading (i + 1 + 0)) := by
  set e₃ := shiftedModuleComplexHomologyEquiv.{u, _, w, 0} 𝓕.isDGRightModule ((n : ℤ) + 1) i
  set e₁ := shiftedModuleComplexHomologyEquiv.{u, _, w, 0} 𝓕.isDGRightModule 0 (i + 1)
  set δ := (cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx).δ i (i + 1) rfl
  set ε := (i + ((n : ℤ) + 1)).negOnePow
  -- Read through `e₃` and `e₁`, the connecting morphism is `c ↦ ε • c x`.
  have hF (c : 𝓕.isDGRightModule.cohomologyGrading (i + ((n : ℤ) + 1))) :
      (e₁ (δ.hom (e₃.symm c)) : 𝓕.isDGRightModule.Cohomology) = ε • (op xc • (c : _)) := by
    obtain ⟨β, hβ, hc⟩ := 𝓕.isDGRightModule.mem_cohomologyGrading.mp c.property
    obtain rfl : c = ⟨Submodule.Quotient.mk β,
        𝓕.isDGRightModule.quotientMk_mem_cohomologyGrading hβ⟩ := Subtype.ext hc.symm
    exact cycleCellCocycleCoefficientShortComplex_δ_apply 𝓕 hx hdx i β hβ
  have hεε (c : 𝓕.isDGRightModule.Cohomology) : ε • ε • c = c := by
    rw [smul_smul, Int.units_mul_self, one_smul]
  have hεmem {p : ℤ} {c : 𝓕.isDGRightModule.Cohomology}
      (hc : c ∈ 𝓕.isDGRightModule.cohomologyGrading p) :
      ε • c ∈ 𝓕.isDGRightModule.cohomologyGrading p := by
    rw [Units.smul_def]
    exact zsmul_mem hc _
  have hmaps : Set.MapsTo (fun c : 𝓕.isDGRightModule.Cohomology ↦ op xc • c)
      (𝓕.isDGRightModule.cohomologyGrading (i + ((n : ℤ) + 1)))
      (𝓕.isDGRightModule.cohomologyGrading (i + 1 + 0)) := fun c hc ↦ by
    -- `c x = ε • (ε • c x)`, and `ε • c x` is the image of `c`.
    dsimp only
    rw [← hεε (op xc • c), ← hF ⟨c, hc⟩]
    exact hεmem (Subtype.property _)
  -- `ε • ·` is an involution of the target graded piece.
  let σ : Equiv.Perm (𝓕.isDGRightModule.cohomologyGrading (i + 1 + 0)) :=
    Function.Involutive.toPerm (fun d ↦ ⟨ε • (d : _), hεmem d.property⟩)
      fun d ↦ Subtype.ext (hεε d)
  have hcomp : (⇑e₁.toEquiv ∘ δ.hom) ∘ ⇑e₃.symm.toEquiv = σ ∘ hmaps.restrict _ _ _ :=
    funext fun c ↦ Subtype.ext (hF c)
  rw [← Equiv.comp_bijective _ e₁.toEquiv, ← Equiv.bijective_comp e₃.symm.toEquiv, hcomp,
    Equiv.comp_bijective]
  exact ⟨fun h ↦ ⟨hmaps, hmaps.restrict_inj.1 h.1, hmaps.restrict_surjective_iff.1 h.2⟩,
    fun h ↦ h.bijective⟩

/-- *The twisted complex of a cell is acyclic exactly when right multiplication by the attaching
class is bijective*: the twisted complex of {lean}`TauCeti.cycleCellCocycle R n x` with coefficients
in {lean}`𝓕` is acyclic if and only if $`c \mapsto c [x]` is a bijection from
$`H^{t+n}(\mathcal{F})` onto $`H^t(\mathcal{F})` for every $`t`. -/
theorem cycleCellCocycle_coefficientCochainComplex_acyclic_iff :
    (𝒦).Acyclic ↔ ∀ t : ℤ, Set.BijOn (fun c : 𝓕.isDGRightModule.Cohomology ↦ op xc • c)
      (𝓕.isDGRightModule.cohomologyGrading (t + n)) (𝓕.isDGRightModule.cohomologyGrading t) := by
  rw [(cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx).acyclic_X₂_iff_forall_isIso_δ
    (fun i ↦ ⟨i + 1, rfl⟩) (fun j ↦ ⟨j - 1, by simp⟩)]
  refine ⟨fun h t ↦ ?_, fun h i j hij ↦ ?_⟩
  · have := (bijective_cycleCellCocycleCoefficientShortComplex_δ_iff 𝓕 hx hdx (t - 1)).1
      ((ConcreteCategory.isIso_iff_bijective _).1 (h (t - 1) (t - 1 + 1) rfl))
    rwa [show t - 1 + ((n : ℤ) + 1) = t + n by ring, show t - 1 + 1 + 0 = t by ring] at this
  · obtain rfl : i + 1 = j := hij
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ((bijective_cycleCellCocycleCoefficientShortComplex_δ_iff 𝓕 hx hdx i).2 ?_)
    have := h (i + 1)
    rwa [show i + 1 + (n : ℤ) = i + ((n : ℤ) + 1) by ring, ← add_zero (i + 1)] at this

/-! ### Coefficients with the homology of a sphere -/

/-- The term {lean}`𝓕` of the short exact sequence of a cell has no cohomology in degree {lean}`t`
when {lean}`𝓕` has none. -/
private theorem isZero_homology_X₁ {t : ℤ} (h : 𝓕.isDGRightModule.cohomologyGrading t = ⊥) :
    Limits.IsZero ((cycleCellCocycleCoefficientShortComplex 𝓕 hx hdx).X₁.homology t) :=
  (isZero_shiftedModuleComplex_homology_iff.{u, _, w, 0} 𝓕.isDGRightModule 0 t).2
    (by rwa [add_zero])

/-- The term $`\mathcal{F}[n + 1]` of the short exact sequence of a cell has no cohomology in degree
{lean}`t` when {lean}`𝓕` has none in degree $`t + n + 1`. -/
private theorem isZero_homology_X₃ {t : ℤ}
    (h : 𝓕.isDGRightModule.cohomologyGrading (t + ((n : ℤ) + 1)) = ⊥) :
    Limits.IsZero ((cycleCellCocycleCoefficientShortComplex 𝓕 hx hdx).X₃.homology t) :=
  (isZero_shiftedModuleComplex_homology_iff.{u, _, w, 0} 𝓕.isDGRightModule ((n : ℤ) + 1) t).2 h

/-- When the attaching class acts bijectively from $`H^0(\mathcal{F})` onto $`H^{-n}(\mathcal{F})`,
the connecting morphism $`H^{-(n + 1)}(\mathcal{F}[n + 1]) \longrightarrow H^{-n}(\mathcal{F})` of
the short exact sequence of a cell is an isomorphism. -/
private theorem isIso_δ_of_bijOn
    (hbij : Set.BijOn (fun c : 𝓕.isDGRightModule.Cohomology ↦ op xc • c)
      (𝓕.isDGRightModule.cohomologyGrading 0)
      (𝓕.isDGRightModule.cohomologyGrading (-(n : ℤ)))) :
    IsIso ((cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx).δ
      (-((n : ℤ) + 1)) (-((n : ℤ) + 1) + 1) rfl) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ((bijective_cycleCellCocycleCoefficientShortComplex_δ_iff 𝓕 hx hdx _).2 ?_)
  rwa [neg_add_cancel, show -((n : ℤ) + 1) + 1 + 0 = -(n : ℤ) by ring]

/-- *The twisted complex of a cell with coefficients having the homology of a sphere.* Suppose that
the cohomology of {lean}`𝓕` is concentrated in the degrees $`0` and $`-n`, and that right
multiplication by the class of the attaching cycle {lean}`x` is a bijection from $`H^0(\mathcal{F})`
onto $`H^{-n}(\mathcal{F})`. Then the twisted complex of {lean}`TauCeti.cycleCellCocycle R n x` with
coefficients in {lean}`𝓕` has no cohomology outside the degrees $`0` and $`-(2n + 1)`. -/
theorem isZero_cycleCellCocycle_coefficientCochainComplex_homology_of_bijOn
    (hconc : ∀ p : ℤ, p ≠ 0 → p ≠ -(n : ℤ) → 𝓕.isDGRightModule.cohomologyGrading p = ⊥)
    (hbij : Set.BijOn (fun c : 𝓕.isDGRightModule.Cohomology ↦ op xc • c)
      (𝓕.isDGRightModule.cohomologyGrading 0)
      (𝓕.isDGRightModule.cohomologyGrading (-(n : ℤ))))
    {t : ℤ} (h0 : t ≠ 0) (h1 : t ≠ -(2 * (n : ℤ) + 1)) : Limits.IsZero ((𝒦).homology t) := by
  have hS := cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx
  by_cases htn : t = -(n : ℤ)
  · -- The connecting morphism into degree `-n` is onto, and `𝓕[n + 1]` has no cohomology there.
    obtain rfl : t = -((n : ℤ) + 1) + 1 := by omega
    have := isIso_δ_of_bijOn 𝓕 hx hdx hbij
    exact (hS.homology_exact₂ _).isZero_X₂
      ((hS.homology_exact₁ _ _ rfl).epi_f_iff.1 inferInstance)
      ((isZero_homology_X₃ 𝓕 hx hdx (hconc _ (by omega) (by omega))).eq_of_tgt _ _)
  by_cases htn' : t = -((n : ℤ) + 1)
  · -- `𝓕` has no cohomology in degree `-(n + 1)`, and the connecting morphism out of it is one to
    -- one.
    subst htn'
    have := isIso_δ_of_bijOn 𝓕 hx hdx hbij
    exact (hS.homology_exact₂ _).isZero_X₂
      ((isZero_homology_X₁ 𝓕 hx hdx (hconc _ (by omega) (by omega))).eq_of_src _ _)
      ((hS.homology_exact₃ _ _ rfl).mono_g_iff.1 inferInstance)
  -- Otherwise both outer terms have no cohomology in degree `t`.
  exact (hS.homology_exact₂ t).isZero_X₂
    ((isZero_homology_X₁ 𝓕 hx hdx (hconc _ h0 htn)).eq_of_src _ _)
    ((isZero_homology_X₃ 𝓕 hx hdx (hconc _ (by omega) (by omega))).eq_of_tgt _ _)

/-- *The bottom cell carries the cohomology of degree $`0`.* If $`n \ne 0` and the cohomology of
{lean}`𝓕` is concentrated in the degrees $`0` and $`-n`, the inclusion $`\alpha \mapsto \alpha e_0`
of {lean}`𝓕` into the twisted complex of {lean}`TauCeti.cycleCellCocycle R n x` induces an
isomorphism on cohomology in degree $`0`. -/
theorem isIso_homologyMap_cycleCellCocycleCoefficientInl_zero (hn : n ≠ 0)
    (hconc : ∀ p : ℤ, p ≠ 0 → p ≠ -(n : ℤ) → 𝓕.isDGRightModule.cohomologyGrading p = ⊥) :
    IsIso (HomologicalComplex.homologyMap (cycleCellCocycleCoefficientInl 𝓕 hx hdx) 0) := by
  have hS := cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx
  have : Mono (HomologicalComplex.homologyMap (cycleCellCocycleCoefficientInl 𝓕 hx hdx) 0) :=
    (hS.homology_exact₁ (-1) 0 (by norm_num)).mono_g
      ((isZero_homology_X₃ 𝓕 hx hdx (hconc _ (by omega) (by omega))).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap (cycleCellCocycleCoefficientInl 𝓕 hx hdx) 0) :=
    (hS.homology_exact₂ 0).epi_f
      ((isZero_homology_X₃ 𝓕 hx hdx (hconc _ (by omega) (by omega))).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- *The top cell carries the cohomology of degree $`-(2n + 1)`.* If $`n \ne 0` and the cohomology
of {lean}`𝓕` is concentrated in the degrees $`0` and $`-n`, the coefficient of $`e_1`, from the
twisted complex of {lean}`TauCeti.cycleCellCocycle R n x` to $`\mathcal{F}[n + 1]`, induces an
isomorphism on cohomology in degree $`-(2n + 1)`, onto $`H^{-n}(\mathcal{F})`. -/
theorem isIso_homologyMap_cycleCellCocycleCoefficientSnd_neg_two_mul_add_one (hn : n ≠ 0)
    (hconc : ∀ p : ℤ, p ≠ 0 → p ≠ -(n : ℤ) → 𝓕.isDGRightModule.cohomologyGrading p = ⊥) :
    IsIso (HomologicalComplex.homologyMap (cycleCellCocycleCoefficientSnd 𝓕 hx hdx)
      (-(2 * (n : ℤ) + 1))) := by
  have hS := cycleCellCocycleCoefficientShortComplex_shortExact 𝓕 hx hdx
  have : Mono (HomologicalComplex.homologyMap (cycleCellCocycleCoefficientSnd 𝓕 hx hdx)
      (-(2 * (n : ℤ) + 1))) :=
    (hS.homology_exact₂ _).mono_g
      ((isZero_homology_X₁ 𝓕 hx hdx (hconc _ (by omega) (by omega))).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap (cycleCellCocycleCoefficientSnd 𝓕 hx hdx)
      (-(2 * (n : ℤ) + 1))) :=
    (hS.homology_exact₃ _ _ rfl).epi_f
      ((isZero_homology_X₁ 𝓕 hx hdx (hconc _ (by omega) (by omega))).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Sequence

end WangSequence

variable {B : Type*} [TopologicalSpace B] {b : B} {R : Type*} [CommRing R]

/-! ### A cell attached along a cycle acting by zero -/

section ZeroAction

variable {n : ℕ} {x : loopChainAlgebra B b R}
  (hx : x ∈ cubicalChainGrading (MooreLoopSpace B b) R (-(n : ℤ)))
  (hdx : cubicalChainDifferential (MooreLoopSpace B b) R x = 0)
  {M : Type*} [AddCommGroup M] [Module R M] [Module (loopChainAlgebra B b R)ᵐᵒᵖ M]
  [IsScalarTower R (loopChainAlgebra B b R)ᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece
    ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM)

omit [Module R M] [IsScalarTower R (loopChainAlgebra B b R)ᵐᵒᵖ M] in
/-- If the attaching cycle {lean}`x` acts by zero on {lean}`M`, so does every entry of the cocycle
{lean}`TauCeti.cycleCellCocycle R n x`. -/
theorem cycleCellCocycle_m_op_smul_eq_zero (h : ∀ α : M, op x • α = 0) (y z : Unit ⊕ Unit)
    (α : M) : op ((cycleCellCocycle R n x hx hdx).m y z) • α = 0 := by
  rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · simp
  · rcases z with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [h]

/-- *The twisted complex of a cell attached along a cycle acting by zero.* If the attaching cycle
{lean}`x` of {lean}`TauCeti.cycleCellCocycle R n x` acts by zero on {lean}`M`, the cohomology of the
twisted complex $`M e_0 \oplus M e_1` in degree {lean}`k` is $`H^k(M) \times H^{k + n + 1}(M)`: the
component of $`e_0` gives the first factor and the component of $`e_1`, a generator of index
$`n + 1`, the second. -/
def cycleCellCocycleHomologyEquivOfOpSmulEqZero (h : ∀ α : M, op x • α = 0) (k : ℤ) :
    ((cycleCellCocycle R n x hx hdx).coefficientCochainComplex hM).homology k ≃ₗ[R]
      hM.cohomologyGrading k × hM.cohomologyGrading (k + ((n : ℤ) + 1)) :=
  RowFiniteTwistingCocycle.coefficientHomologyEquivOfForallOpSmulEqZero hM
      (cycleCellCocycle_m_op_smul_eq_zero hx hdx h) k ≪≫ₗ
    LinearEquiv.sumPiEquivProdPi R Unit Unit _ ≪≫ₗ
    ((LinearEquiv.piUnique R _).trans
        (LinearEquiv.ofEq _ _ (by rw [Sum.elim_inl, add_zero]))).prodCongr
      ((LinearEquiv.piUnique R _).trans (LinearEquiv.ofEq _ _ (by rw [Sum.elim_inr])))

/-- The $`e_0`-component of {name}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero` of a class
is the class in $`H(M)` of its image under the evaluation at $`e_0`. -/
@[simp]
theorem coe_cycleCellCocycleHomologyEquivOfOpSmulEqZero_apply_fst (h : ∀ α : M, op x • α = 0)
    (k : ℤ) (c : ((cycleCellCocycle R n x hx hdx).coefficientCochainComplex hM).homology k) :
    ((cycleCellCocycleHomologyEquivOfOpSmulEqZero hx hdx hM h k c).1 : hM.Cohomology) =
      shiftedModuleComplexHomologyEquiv hM _ k ((HomologicalComplex.homologyMap
        (RowFiniteTwistingCocycle.coefficientEval hM (cycleCellCocycle_m_op_smul_eq_zero hx hdx h)
          (Sum.inl ())) k).hom c) := by
  -- `Sum.elim_inl` and `Sum.elim_inr` would rewrite the factor types of the product equivalence
  -- but not the fibres of `LinearEquiv.sumPiEquivProdPi`, so the application lemmas would no
  -- longer match.
  simp [cycleCellCocycleHomologyEquivOfOpSmulEqZero, -Sum.elim_inl, -Sum.elim_inr]

/-- The $`e_1`-component of {name}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero` of a class
is the class in $`H(M)` of its image under the evaluation at $`e_1`. -/
@[simp]
theorem coe_cycleCellCocycleHomologyEquivOfOpSmulEqZero_apply_snd (h : ∀ α : M, op x • α = 0)
    (k : ℤ) (c : ((cycleCellCocycle R n x hx hdx).coefficientCochainComplex hM).homology k) :
    ((cycleCellCocycleHomologyEquivOfOpSmulEqZero hx hdx hM h k c).2 : hM.Cohomology) =
      shiftedModuleComplexHomologyEquiv hM _ k ((HomologicalComplex.homologyMap
        (RowFiniteTwistingCocycle.coefficientEval hM (cycleCellCocycle_m_op_smul_eq_zero hx hdx h)
          (Sum.inr ())) k).hom c) := by
  -- As above, keep `Sum.elim` unreduced so the application lemmas match.
  simp [cycleCellCocycleHomologyEquivOfOpSmulEqZero, -Sum.elim_inl, -Sum.elim_inr]

end ZeroAction

/-! ### The trivial action of the chains on the loops -/

section TrivialAction

variable {n : ℕ} {x : loopChainAlgebra B b R}
  (hx : x ∈ cubicalChainGrading (MooreLoopSpace B b) R (-(n : ℤ)))
  (hdx : cubicalChainDifferential (MooreLoopSpace B b) R x = 0)

/-- *The twisted complex with coefficients in the chains on the loops, acted on trivially.* If the
attaching cycle {lean}`x` has augmentation zero, as every cycle of positive dimension does, the
cohomology of the twisted complex of {lean}`TauCeti.cycleCellCocycle R n x` with coefficients in the
chains $`C_*(\Omega_b B; R)` restricted along the trivial action is
$`H^k(\Omega_b B) \times H^{k + n + 1}(\Omega_b B)`, in the cohomological grading $`C^{-q} = C_q`.
-/
def cycleCellCocycleTrivialActionHomologyEquiv (hε : loopChainAugmentation B b R x = 0) (k : ℤ) :
    ((cycleCellCocycle R n x hx hdx).coefficientCochainComplex
        ((loopChain_isDGAlgebra B b R).isDGRightModule.restrictScalars
          (loopChainAugmentation B b R).trivialAction)).homology k ≃ₗ[R]
      (loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyGrading k ×
        (loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyGrading (k + ((n : ℤ) + 1)) :=
  cycleCellCocycleHomologyEquivOfOpSmulEqZero hx hdx _
      ((loopChainAugmentation B b R).op_smul_eq_zero_of_eq_zero hε) k ≪≫ₗ
    ((loopChain_isDGAlgebra B b R).isDGRightModule.restrictScalarsCohomologyGradingEquiv
        (loopChainAugmentation B b R).trivialAction k).prodCongr
      ((loopChain_isDGAlgebra B b R).isDGRightModule.restrictScalarsCohomologyGradingEquiv
        (loopChainAugmentation B b R).trivialAction _)

/-- The $`e_0`-component of {name}`TauCeti.cycleCellCocycleTrivialActionHomologyEquiv` of a class is
that of {name}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero`, read in $`H(\Omega_b B)`. -/
@[simp]
theorem coe_cycleCellCocycleTrivialActionHomologyEquiv_apply_fst
    (hε : loopChainAugmentation B b R x = 0) (k : ℤ)
    (c : ((cycleCellCocycle R n x hx hdx).coefficientCochainComplex
        ((loopChain_isDGAlgebra B b R).isDGRightModule.restrictScalars
          (loopChainAugmentation B b R).trivialAction)).homology k) :
    ((cycleCellCocycleTrivialActionHomologyEquiv hx hdx hε k c).1 :
        (loopChain_isDGAlgebra B b R).isDGRightModule.Cohomology) =
      (loopChain_isDGAlgebra B b R).isDGRightModule.restrictScalarsCohomologyEquiv
        (loopChainAugmentation B b R).trivialAction
        (cycleCellCocycleHomologyEquivOfOpSmulEqZero hx hdx _
          ((loopChainAugmentation B b R).op_smul_eq_zero_of_eq_zero hε) k c).1 := by
  rw [cycleCellCocycleTrivialActionHomologyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, IsDGRightModule.coe_restrictScalarsCohomologyGradingEquiv_apply]

/-- The $`e_1`-component of {name}`TauCeti.cycleCellCocycleTrivialActionHomologyEquiv` of a class is
that of {name}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero`, read in $`H(\Omega_b B)`. -/
@[simp]
theorem coe_cycleCellCocycleTrivialActionHomologyEquiv_apply_snd
    (hε : loopChainAugmentation B b R x = 0) (k : ℤ)
    (c : ((cycleCellCocycle R n x hx hdx).coefficientCochainComplex
        ((loopChain_isDGAlgebra B b R).isDGRightModule.restrictScalars
          (loopChainAugmentation B b R).trivialAction)).homology k) :
    ((cycleCellCocycleTrivialActionHomologyEquiv hx hdx hε k c).2 :
        (loopChain_isDGAlgebra B b R).isDGRightModule.Cohomology) =
      (loopChain_isDGAlgebra B b R).isDGRightModule.restrictScalarsCohomologyEquiv
        (loopChainAugmentation B b R).trivialAction
        (cycleCellCocycleHomologyEquivOfOpSmulEqZero hx hdx _
          ((loopChainAugmentation B b R).op_smul_eq_zero_of_eq_zero hε) k c).2 := by
  rw [cycleCellCocycleTrivialActionHomologyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, IsDGRightModule.coe_restrictScalarsCohomologyGradingEquiv_apply]

end TrivialAction

end TauCeti
