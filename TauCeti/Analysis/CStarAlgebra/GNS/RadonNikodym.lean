/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.VectorFunctional
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import scripts.DocRoles

set_option doc.verso true

/-!
# The GNS commutant Radon–Nikodym theorem

Let $`f` and $`g` be positive linear functionals on a possibly nonunital C⋆-algebra $`A` such that
$`g` is dominated by a scalar multiple of $`f`: $`g(a) \le C \cdot f(a)` for all $`0 \le a`. Then
the map $`[a]_f \mapsto [a]_g` between GNS classes is bounded by $`\sqrt{C}` and extends uniquely to
a bounded intertwiner $`V` from the GNS space of $`f` to that of $`g`. The positive operator
$`T = V^\dagger \circ V` on {name}`PositiveLinearMap.GNS` of $`f`, defined here as
{forward}`PositiveLinearMap.gnsRadonNikodym` applied to $`f` and $`g`, lies in the commutant of the
GNS representation of $`f`, satisfies
$`0 \le T \le C \cdot 1` and $`\|T\| \le C`, and represents $`g` by
$`\langle [a]_f, T [b]_f \rangle = g(a^\star b)`. It is uniquely determined by this inner-product
identity.

For a unital C⋆-algebra $`B`, positive operators $`T` in the commutant of $`\pi_f(B)` induce
positive vector functionals {name}`PositiveLinearMap.gnsVectorPositiveFunctional`
({module}`TauCeti.Analysis.CStarAlgebra.GNS.VectorFunctional`), and the two constructions are
inverse to each other ({forward}`PositiveLinearMap.gnsVectorFunctional_gnsRadonNikodym`,
{forward}`PositiveLinearMap.gnsRadonNikodym_gnsVectorPositiveFunctional`). This establishes the
order bijection between dominated positive functionals and positive operators in the GNS commutant.

## Main definitions

* {forward}`PositiveLinearMap.gnsDominationMap`: the bounded intertwiner from the GNS space of $`f`
  to that of $`g` extending $`[a]_f \mapsto [a]_g` when $`g` is dominated by a scalar multiple of
  $`f`.
* {forward}`PositiveLinearMap.gnsRadonNikodym`: the Radon–Nikodym operator $`T` on the GNS space
  of $`f` associated to a positive functional $`g` relative to $`f`.

## Main statements

* {forward}`PositiveLinearMap.gnsDominationMap_apply_toGNS`,
  {forward (full := PositiveLinearMap.eq_gnsDominationMap_of_apply_toGNS)}`eq_gnsDominationMap_of_apply_toGNS`,
  {forward (full := PositiveLinearMap.denseRange_gnsDominationMap)}`denseRange_gnsDominationMap`,
  {forward (full := PositiveLinearMap.opNorm_gnsDominationMap_le)}`opNorm_gnsDominationMap_le`,
  {forward (full := PositiveLinearMap.gnsDominationMap_intertwines)}`gnsDominationMap_intertwines`:
  evaluation, uniqueness, dense range, norm bound, and intertwining for
  {forward (full := PositiveLinearMap.gnsDominationMap)}`gnsDominationMap`.
* {forward}`PositiveLinearMap.gnsRadonNikodym_def`:
  $`\operatorname{gnsRadonNikodym}(f, g) = V^\dagger \circ V`.
* {forward}`PositiveLinearMap.inner_gnsRadonNikodym_toGNS`:
  $`\langle [a]_f, T [b]_f \rangle = g(a^\star b)`.
* {forward}`PositiveLinearMap.gnsRadonNikodym_mem_centralizer`: $`T` lies in the commutant of the
  GNS representation of $`f`.
* {forward}`PositiveLinearMap.existsUnique_gnsRadonNikodym`: existence and uniqueness of the
  positive commutant operator representing a dominated positive functional.
* {forward}`PositiveLinearMap.gnsRadonNikodym_le_gnsRadonNikodym_iff`: order equivalence between
  dominated positive functionals and their GNS Radon–Nikodym operators.
* {forward}`PositiveLinearMap.gnsVectorFunctional_gnsRadonNikodym` and
  {forward}`PositiveLinearMap.gnsRadonNikodym_gnsVectorPositiveFunctional`: inverse laws for unital
  algebras.

## References

* O. Bratteli and D. W. Robinson, _Operator Algebras and Quantum Statistical Mechanics 1_,
  second edition, Theorem 2.3.19.
-/

public section

noncomputable section

open ContinuousLinearMap UniformSpace
open scoped ComplexOrder InnerProductSpace

namespace PositiveLinearMap

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The bounded intertwiner {lean}`f.GNS →L[ℂ] g.GNS` extending $`[a]_f \mapsto [a]_g` whenever
{lean}`g` is dominated by a scalar multiple of {lean}`f`. -/
def gnsDominationMap (f g : A →ₚ[ℂ] ℂ) : f.GNS →L[ℂ] g.GNS :=
  g.toGNS.toLinearMap.extendOfNorm f.toGNS.toLinearMap

/-- Domination $`g \le C \cdot f` yields the GNS class-norm bound
$`\|[a]_g\| \le \sqrt{\max C 0} \cdot \|[a]_f\|`. -/
private theorem norm_toGNS_le_of_dominated {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : A) :
    ‖g.toGNS a‖ ≤ Real.sqrt (max C 0) * ‖f.toGNS a‖ := by
  have hf_re : 0 ≤ (f (star a * a)).re :=
    (Complex.le_def.mp (f.map_nonneg (star_mul_self_nonneg a))).1
  have h1 := (Complex.le_def.mp (hfg (star a * a) (star_mul_self_nonneg a))).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
  calc ‖g.toGNS a‖ = Real.sqrt (g (star a * a)).re := by simp [toGNS_apply, preGNS_norm_def]
    _ ≤ Real.sqrt (max C 0 * (f (star a * a)).re) :=
        Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hf_re))
    _ = Real.sqrt (max C 0) * ‖f.toGNS a‖ := by
        rw [Real.sqrt_mul (le_max_right C 0)]; simp [toGNS_apply, preGNS_norm_def]

/-- Under domination $`g \le C \cdot f`, the domination map sends $`[a]_f` to $`[a]_g`. -/
theorem gnsDominationMap_apply_toGNS {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : A) :
    f.gnsDominationMap g (f.toGNS a) = g.toGNS a :=
  LinearMap.extendOfNorm_eq f.denseRange_toGNS
    ⟨Real.sqrt (max C 0), norm_toGNS_le_of_dominated hfg⟩ a

/-- *Uniqueness of {name}`gnsDominationMap`:* any bounded linear map from {lean}`f.GNS` to
{lean}`g.GNS` sending $`[a]_f` to $`[a]_g` for all $`a : A` equals {lean}`f.gnsDominationMap g`. -/
theorem eq_gnsDominationMap_of_apply_toGNS {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) {V : f.GNS →L[ℂ] g.GNS}
    (hV : ∀ a, V (f.toGNS a) = g.toGNS a) : V = f.gnsDominationMap g := by
  ext v
  refine f.denseRange_toGNS.induction_on v (isClosed_eq V.continuous (by fun_prop)) fun a => ?_
  rw [hV a, gnsDominationMap_apply_toGNS hfg a]

/-- Under domination $`g \le C \cdot f`, the domination map has dense range in {lean}`g.GNS`. -/
theorem denseRange_gnsDominationMap {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    DenseRange (f.gnsDominationMap g) :=
  Dense.mono (by rintro _ ⟨a, rfl⟩; exact ⟨f.toGNS a, gnsDominationMap_apply_toGNS hfg a⟩)
    g.denseRange_toGNS

/-- Under domination $`g \le C \cdot f` with $`0 \le C`, the domination map has norm at most
$`\sqrt{C}`. -/
theorem opNorm_gnsDominationMap_le {f g : A →ₚ[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    ‖f.gnsDominationMap g‖ ≤ Real.sqrt C :=
  LinearMap.opNorm_extendOfNorm_le f.denseRange_toGNS (Real.sqrt_nonneg C) fun a => by
    simpa [max_eq_left hC] using norm_toGNS_le_of_dominated hfg a

/-- The domination map intertwines the GNS representations of {lean}`f` and {lean}`g`. -/
theorem gnsDominationMap_intertwines {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : A) :
    (f.gnsDominationMap g).comp (f.gnsNonUnitalStarAlgHom a) =
      (g.gnsNonUnitalStarAlgHom a).comp (f.gnsDominationMap g) := by
  ext v
  refine f.denseRange_toGNS.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    f.gnsNonUnitalStarAlgHom_apply_toGNS, gnsDominationMap_apply_toGNS hfg,
    g.gnsNonUnitalStarAlgHom_apply_toGNS]

/-- The *GNS Radon–Nikodym operator* of a positive functional {lean}`g` relative to {lean}`f`: the
positive operator $`V^\dagger \circ V` on {lean}`f.GNS`, where $`V` (a continuous
$`\mathbb{C}`-linear map from the GNS space of $`f` to that of $`g`) extends $`[a]_f \mapsto [a]_g`.
When {lean}`g` is dominated by $`C \cdot f`, it is the unique operator in the commutant of
{lean}`f.gnsNonUnitalStarAlgHom` satisfying $`\langle [a]_f, T [b]_f \rangle = g(a^\star b)`. -/
def gnsRadonNikodym (f g : A →ₚ[ℂ] ℂ) : f.GNS →L[ℂ] f.GNS :=
  (f.gnsDominationMap g).adjoint.comp (f.gnsDominationMap g)

/-- Defining factorization of the GNS Radon–Nikodym operator as $`V^\dagger \circ V`. -/
theorem gnsRadonNikodym_def (f g : A →ₚ[ℂ] ℂ) :
    f.gnsRadonNikodym g = (f.gnsDominationMap g).adjoint.comp (f.gnsDominationMap g) :=
  (rfl)

/-- The GNS Radon–Nikodym operator is positive. -/
theorem isPositive_gnsRadonNikodym (f g : A →ₚ[ℂ] ℂ) : (f.gnsRadonNikodym g).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (f.gnsDominationMap g)

/-- The GNS Radon–Nikodym operator is self-adjoint. -/
theorem isSelfAdjoint_gnsRadonNikodym (f g : A →ₚ[ℂ] ℂ) : IsSelfAdjoint (f.gnsRadonNikodym g) :=
  (f.isPositive_gnsRadonNikodym g).isSelfAdjoint

/-- *Representing identity of the GNS Radon–Nikodym operator.* If {lean}`g` is dominated by a scalar
multiple of {lean}`f`, then $`\langle [a]_f, T [b]_f \rangle = g(a^\star b)` for all $`a, b : A`. -/
theorem inner_gnsRadonNikodym_toGNS {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a b : A) :
    ⟪f.toGNS a, f.gnsRadonNikodym g (f.toGNS b)⟫_ℂ = g (star a * b) := by
  rw [gnsRadonNikodym, ContinuousLinearMap.coe_comp, Function.comp_apply, adjoint_inner_right,
    gnsDominationMap_apply_toGNS hfg, gnsDominationMap_apply_toGNS hfg]
  simp [toGNS_apply, Completion.inner_coe, preGNS_inner_def]

/-- If $`g \le C \cdot f` with $`0 \le C`, then the GNS Radon–Nikodym operator has norm at most
{lean}`C`. -/
theorem opNorm_gnsRadonNikodym_le {f g : A →ₚ[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) : ‖f.gnsRadonNikodym g‖ ≤ C := by
  rw [gnsRadonNikodym, norm_adjoint_comp_self]
  have h := opNorm_gnsDominationMap_le hC hfg
  exact (mul_le_mul h h (norm_nonneg (f.gnsDominationMap g))
    (Real.sqrt_nonneg C)).trans_eq (Real.mul_self_sqrt hC)

/-- If $`g \le C \cdot f` with $`0 \le C`, then $`C \cdot 1 - T` is positive. -/
theorem isPositive_smul_one_sub_gnsRadonNikodym {f g : A →ₚ[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    ((C : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) - f.gnsRadonNikodym g).IsPositive := by
  rw [Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← ContinuousLinearMap.le_def]
  refine (IsSelfAdjoint.le_algebraMap_norm_self (f.gnsRadonNikodym g)
    (f.isSelfAdjoint_gnsRadonNikodym g)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right (opNorm_gnsRadonNikodym_le hC hfg)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)

/-- *Commutant membership.* If {lean}`g` is dominated by a scalar multiple of {lean}`f`, then its
GNS Radon–Nikodym operator commutes with the GNS representation of {lean}`f`. -/
theorem gnsRadonNikodym_mem_centralizer {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    f.gnsRadonNikodym g ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) := by
  rintro _ ⟨a, rfl⟩
  have h1 : f.gnsNonUnitalStarAlgHom a ∘L (f.gnsDominationMap g).adjoint =
      (f.gnsDominationMap g).adjoint ∘L g.gnsNonUnitalStarAlgHom a := by
    simpa only [adjoint_comp, ← star_eq_adjoint, ← map_star, star_star] using
      congrArg ContinuousLinearMap.adjoint (gnsDominationMap_intertwines hfg (star a))
  ext v; simp only [mul_apply_eq_comp, gnsRadonNikodym, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  have h1' := DFunLike.congr_fun h1 (f.gnsDominationMap g v)
  have h2' := DFunLike.congr_fun (gnsDominationMap_intertwines hfg a) v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1' h2'
  rw [h1', ← h2']

/-- *Uniqueness of the GNS Radon–Nikodym operator.* Any bounded operator on {lean}`f.GNS` satisfying
$`\langle [a]_f, T [b]_f \rangle = g(a^\star b)` for all $`a, b : A` equals
{lean}`f.gnsRadonNikodym g`. -/
theorem eq_gnsRadonNikodym_of_inner_eq {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) {T : f.GNS →L[ℂ] f.GNS}
    (hT : ∀ a b, ⟪f.toGNS a, T (f.toGNS b)⟫_ℂ = g (star a * b)) :
    T = f.gnsRadonNikodym g :=
  f.eq_of_inner_toGNS_eq fun a b => by rw [hT a b, inner_gnsRadonNikodym_toGNS hfg a b]

/-- *GNS commutant Radon–Nikodym theorem.* If {lean}`g` is a positive linear functional dominated by
$`C \cdot f` with $`0 \le C`, there is a unique bounded operator $`T` in the commutant of the GNS
representation of {lean}`f` such that $`T` is positive, $`\|T\| \le C`, and
$`\langle [a]_f, T [b]_f \rangle = g(a^\star b)` for all $`a, b : A`. -/
theorem existsUnique_gnsRadonNikodym {f g : A →ₚ[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    ∃! T : f.GNS →L[ℂ] f.GNS,
      T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) ∧ T.IsPositive ∧ ‖T‖ ≤ C ∧
        ∀ a b, ⟪f.toGNS a, T (f.toGNS b)⟫_ℂ = g (star a * b) :=
  ⟨f.gnsRadonNikodym g,
    ⟨gnsRadonNikodym_mem_centralizer hfg, f.isPositive_gnsRadonNikodym g,
      opNorm_gnsRadonNikodym_le hC hfg, inner_gnsRadonNikodym_toGNS hfg⟩,
    fun _ ⟨_, _, _, hinner⟩ => eq_gnsRadonNikodym_of_inner_eq hfg hinner⟩

/-- *Order correspondence for GNS Radon–Nikodym operators.* For two positive functionals dominated
by {lean}`f`, {lean}`f.gnsRadonNikodym g₁ ≤ f.gnsRadonNikodym g₂` in the Loewner order if and only
if $`g_1 a \le g_2 a` for all nonnegative $`a`. -/
theorem gnsRadonNikodym_le_gnsRadonNikodym_iff {f g₁ g₂ : A →ₚ[ℂ] ℂ} {C₁ C₂ : ℝ}
    (h₁ : ∀ a, 0 ≤ a → g₁ a ≤ (C₁ : ℂ) * f a)
    (h₂ : ∀ a, 0 ≤ a → g₂ a ≤ (C₂ : ℂ) * f a) :
    f.gnsRadonNikodym g₁ ≤ f.gnsRadonNikodym g₂ ↔ ∀ a, 0 ≤ a → g₁ a ≤ g₂ a := by
  refine ⟨fun hle a ha => ?_, fun hle => ?_⟩
  · rw [StarOrderedRing.nonneg_iff] at ha
    refine AddSubmonoid.closure_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add, map_add]; exact add_le_add hx hy) ha
    rintro _ ⟨x, rfl⟩
    rw [← inner_gnsRadonNikodym_toGNS h₁ x x, ← inner_gnsRadonNikodym_toGNS h₂ x x, ← sub_nonneg,
      ← inner_sub_right, ← sub_apply]
    exact (ContinuousLinearMap.le_def.mp hle).inner_nonneg_right (f.toGNS x)
  · have hsymm : (f.gnsRadonNikodym g₂ - f.gnsRadonNikodym g₁).toLinearMap.IsSymmetric :=
      ((f.isSelfAdjoint_gnsRadonNikodym g₂).sub
        (f.isSelfAdjoint_gnsRadonNikodym g₁)).isSymmetric
    refine ContinuousLinearMap.le_def.mpr ⟨hsymm, fun v => ?_⟩
    refine f.denseRange_toGNS.induction_on v
      (isClosed_le continuous_const
        (Complex.continuous_re.comp ((map_continuous _).inner continuous_id))) fun a => ?_
    have hsymm_apply :
        ⟪(f.gnsRadonNikodym g₂ - f.gnsRadonNikodym g₁) (f.toGNS a), f.toGNS a⟫_ℂ =
          ⟪f.toGNS a, (f.gnsRadonNikodym g₂ - f.gnsRadonNikodym g₁) (f.toGNS a)⟫_ℂ :=
      hsymm (f.toGNS a) (f.toGNS a)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsymm_apply, sub_apply,
      inner_sub_right, inner_gnsRadonNikodym_toGNS h₂ a a, inner_gnsRadonNikodym_toGNS h₁ a a]
    exact (Complex.le_def.mp (sub_nonneg.mpr (hle (star a * a) (star_mul_self_nonneg a)))).1

end NonUnital

section Unital

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- For a unital C⋆-algebra, evaluating the vector functional of the GNS Radon–Nikodym operator on
{lean}`a` recovers {lean}`g a`. -/
theorem inner_gnsVector_gnsRadonNikodym {f g : B →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : B) :
    ⟪f.gnsVector, f.gnsRadonNikodym g (f.gnsStarAlgHom a f.gnsVector)⟫_ℂ = g a := by
  simpa [gnsVector_def, toGNS_apply] using inner_gnsRadonNikodym_toGNS hfg 1 a

/-- The vector functional of the GNS Radon–Nikodym operator of {lean}`g` recovers {lean}`g`. -/
theorem gnsVectorFunctional_gnsRadonNikodym {f g : B →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : B) :
    f.gnsVectorFunctional (f.gnsRadonNikodym g) a = g a :=
  (gnsVectorFunctional_apply f _ a).trans (inner_gnsVector_gnsRadonNikodym hfg a)

/-- The GNS Radon–Nikodym operator of the positive vector functional of a positive commutant
operator {lean}`T` recovers {lean}`T`. -/
theorem gnsRadonNikodym_gnsVectorPositiveFunctional (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    f.gnsRadonNikodym (f.gnsVectorPositiveFunctional hT hTpos) = T :=
  (eq_gnsRadonNikodym_of_inner_eq (C := ‖T‖)
    (fun _ ha => by
      simpa only [PositiveContinuousLinearMap.coe_toPositiveLinearMap,
        gnsVectorPositiveFunctional_apply] using
        gnsVectorFunctional_le_opNorm_mul f hT hTpos.isSelfAdjoint ha)
    fun a b => by
      simpa only [PositiveContinuousLinearMap.coe_toPositiveLinearMap,
        gnsVectorPositiveFunctional_apply] using
        (gnsVectorFunctional_star_mul f hT a b).symm).symm

end Unital

end PositiveLinearMap
