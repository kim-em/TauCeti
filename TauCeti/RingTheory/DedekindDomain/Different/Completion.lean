/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Multiplicity
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
public import TauCeti.RingTheory.DedekindDomain.Different.Discriminant
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.DedekindDomain.Different.DualFamily
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.NormTrace.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace-dual different under adic completion

Let $`R \subseteq B` be Dedekind domains with fraction fields $`K \subseteq L`, with $`B` the
integral closure of $`R` in the finite separable extension $`L / K`, and $`w \mid v` height-one
primes. With no finiteness or separability hypothesis on residue fields, the complementary module,
different ideal and exponent, complementary-module length, and discriminant valuation all commute
with passing to $`\mathcal{O}_w / \mathcal{O}_v` in $`L_w / K_v`. All
{forward_lean (ns := IsDedekindDomain.HeightOneSpectrum)}`HeightOneSpectrum` declarations use
{lit}`open scoped AdicCompletionExtension`, which
provides the completed algebra structures and scoped finiteness,
integral-closure, and separability instances.

## Main results

* {forward (full := IsDedekindDomain.HeightOneSpectrum.sum_trace_adicCompletion_mul_smul_eq)}`sum_trace_adicCompletion_mul_smul_eq`,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.traceDual_one_adicCompletionIntegers_eq_span)}`traceDual_one_adicCompletionIntegers_eq_span`,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.dual_one_adicCompletionIntegers_eq_extended)}`dual_one_adicCompletionIntegers_eq_extended`:
  trace-dual expansions and complementary module.
* {forward (full := IsDedekindDomain.HeightOneSpectrum.differentIdeal_adicCompletionIntegers_eq_map)}`differentIdeal_adicCompletionIntegers_eq_map`,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.differentIdeal_adicCompletionIntegersSemilocal)}`differentIdeal_adicCompletionIntegersSemilocal`,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.multiplicity_differentIdeal_adicCompletionIntegers)}`multiplicity_differentIdeal_adicCompletionIntegers`,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.differentIdeal_adicCompletionIntegers_eq_maximalIdeal_pow)}`differentIdeal_adicCompletionIntegers_eq_maximalIdeal_pow`:
  completed different ideal & exponent.
* {forward (full := IsDedekindDomain.HeightOneSpectrum.length_traceDual_adicCompletionIntegers_quotient)}`length_traceDual_adicCompletionIntegers_quotient`,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.ord_discr_adicCompletionIntegers)}`ord_discr_adicCompletionIntegers`,
  {forward}`TauCeti.length_traceDual_adicCompletionIntegers_quotient_eq`,
  {forward}`Module.Basis.ord_discr_adicCompletionIntegers_eq`: length and discriminant invariance.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter III, §§3–4.
* J. Neukirch, _Algebraic Number Theory_, Chapter III, Proposition (2.2).
-/

public section
noncomputable section

open TauCeti IsDedekindDomain TensorProduct
open scoped AdicCompletionExtension nonZeroDivisors

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  [IsIntegralClosure B R L] [Module.IsTorsionFree R B]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

private abbrev primeAbove : {u : HeightOneSpectrum B // u.asIdeal.LiesOver v.asIdeal} :=
  ⟨w, inferInstance⟩

omit [Module.IsTorsionFree R B] in
/-- *Trace-dual expansions pass to completions.* If $`x = \sum_i \operatorname{Tr}_{L/K}(x b_i) y_i`
for every $`x \in L`, then $`z = \sum_i \operatorname{Tr}_{L_w/K_v}(z b_i) y_i` for every
$`z \in L_w`. -/
theorem sum_trace_adicCompletion_mul_smul_eq {ι : Type*} [Fintype ι] (b y : ι → L)
    (h : ∀ x : L, ∑ i, Algebra.trace K L (x * b i) • y i = x) (z : w.adicCompletion L) :
    ∑ i, Algebra.trace (v.adicCompletion K) (w.adicCompletion L)
        (z * algebraMap L (w.adicCompletion L) (b i)) • algebraMap L (w.adicCompletion L) (y i) =
      z := by
  classical
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  have hF (ξ : v.adicCompletion K ⊗[K] L) :
      ∑ i, Algebra.trace (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) (ξ * (1 ⊗ₜ b i)) •
        ((1 : v.adicCompletion K) ⊗ₜ[K] y i) = ξ := by
    induction ξ using TensorProduct.inductionOn with
    | add _ _ hξ hη =>
      conv_rhs => rw [← hξ, ← hη]
      simp only [add_mul, map_add, add_smul, Finset.sum_add_distrib]
    | tmul a x =>
      conv_rhs => rw [← h x, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have ha : a ⊗ₜ[K] (x * b i) = a • ((1 : v.adicCompletion K) ⊗ₜ[K] (x * b i)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ha, map_smul, Algebra.trace_baseChange_tmul]
      simp only [smul_eq_mul, TensorProduct.smul_tmul', mul_one, mul_comm a,
        ← Algebra.smul_def, TensorProduct.smul_tmul]
  simpa [adicCompletionSemilocalEquiv_tmul, trace_adicCompletionSemilocalEquiv_symm_single_mul]
    using congrArg (fun ξ ↦ v.adicCompletionSemilocalEquiv K B L ξ (primeAbove v w))
      (hF ((v.adicCompletionSemilocalEquiv K B L).symm (Pi.single (primeAbove v w) z)))

omit [Module.IsTorsionFree R B] in
private theorem algebraMap_mem_traceDual_adicCompletionIntegers {d : L}
    (hd : d ∈ Submodule.traceDual R K (1 : Submodule B L)) :
    algebraMap L (w.adicCompletion L) d ∈
      Submodule.traceDual (v.adicCompletionIntegers K) (v.adicCompletion K)
        (1 : Submodule (w.adicCompletionIntegers L) (w.adicCompletion L)) := by
  classical
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  rw [Submodule.mem_traceDual]; rintro _ hz
  obtain ⟨z, rfl⟩ := Submodule.mem_one.mp hz
  obtain ⟨t, ht⟩ :=
    (v.adicCompletionIntegersSemilocalEquiv K B L).surjective (Pi.single (primeAbove v w) z)
  have hξ : v.adicCompletionIntegersSemilocalToField K B L t =
      (v.adicCompletionSemilocalEquiv K B L).symm (Pi.single (primeAbove v w)
        (algebraMap (w.adicCompletionIntegers L) (w.adicCompletion L) z)) := by
    rw [AlgEquiv.eq_symm_apply, adicCompletionIntegersSemilocalEquiv_fieldCompatibility, ht]
    funext w'; obtain rfl | hw' := eq_or_ne w' (primeAbove v w) <;> simp [Pi.single_eq_of_ne, *]
  rw [Algebra.traceForm_apply, mul_comm,
    ← v.trace_adicCompletionSemilocalEquiv_symm_single_mul (B := B) w, ← hξ]
  clear ht hξ
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, add_mul, map_add]; exact add_mem hx hy
  | tmul a x =>
    obtain ⟨r, hr⟩ := Submodule.mem_traceDual.mp hd _ (Submodule.mem_one.mpr ⟨x, rfl⟩)
    refine ⟨a * algebraMap R (v.adicCompletionIntegers K) r, ?_⟩
    rw [trace_adicCompletionIntegersSemilocalToField_tmul_mul, mul_comm (algebraMap B L x),
      ← Algebra.traceForm_apply, ← hr]
    simp [ValuationSubring.algebraMap_apply, algebraMap_adicCompletionIntegers_apply]

omit [Module.IsTorsionFree R B] in
/-- *The completed complementary module is spanned by the global one* (with arbitrary residue
fields): the {name}`Submodule.traceDual` of $`1` over $`\mathcal{O}_v \subseteq K_v` is the
$`\mathcal{O}_w`-span of {lean}`Submodule.traceDual R K (1 : Submodule B L)`. -/
theorem traceDual_one_adicCompletionIntegers_eq_span :
    Submodule.traceDual (v.adicCompletionIntegers K) (v.adicCompletion K)
        (1 : Submodule (w.adicCompletionIntegers L) (w.adicCompletion L)) =
      Submodule.span (w.adicCompletionIntegers L)
        (algebraMap L (w.adicCompletion L) '' Submodule.traceDual R K (1 : Submodule B L)) := by
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  have : Module.IsTorsionFree R B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective R B)
  have := Module.finitePresentation_of_finite R B
  have : Module.Projective R B := Module.Flat.projective_of_finitePresentation
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.mpr fun _ ⟨d, hd, h⟩ ↦
    h ▸ algebraMap_mem_traceDual_adicCompletionIntegers v w hd)
  obtain ⟨n, b, y, hy, hb⟩ := exists_sum_trace_mul_smul_eq R K (L := L) (B := B)
  rw [← sum_trace_adicCompletion_mul_smul_eq v w (fun i ↦ algebraMap B L (b i)) y hb z]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨c, hc⟩ := Submodule.mem_traceDual.mp hz _ (Submodule.mem_one.mpr
    ⟨_, (w.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (b i)).symm⟩)
  rw [Algebra.traceForm_apply] at hc; rw [← hc, algebraMap_smul]
  exact Submodule.smul_of_tower_mem _ c (Submodule.subset_span ⟨y i, hy i, rfl⟩)

omit [Module.IsTorsionFree R B] in
/-- *The fractional-ideal trace dual of the ring of integers commutes with adic completion*: the
trace dual of {lean}`B` over {lean}`R` ($`1`) extends to the trace dual of $`\mathcal{O}_w` over
$`\mathcal{O}_v`. -/
theorem dual_one_adicCompletionIntegers_eq_extended :
    haveI : Module.Finite R B := IsIntegralClosure.finite R K L B
    FractionalIdeal.dual (v.adicCompletionIntegers K) (v.adicCompletion K)
        (1 : FractionalIdeal (w.adicCompletionIntegers L)⁰ (w.adicCompletion L)) =
      (FractionalIdeal.dual R K (1 : FractionalIdeal B⁰ L)).extended (w.adicCompletion L)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (FaithfulSMul.algebraMap_injective B (w.adicCompletionIntegers L))) := by
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  symm
  exact RingHom.extended_dual_one_eq_dual_one_of_span_traceDual_one
    (R := R) (S := B) (K := K) (L := L)
    (R' := v.adicCompletionIntegers K) (S' := w.adicCompletionIntegers L)
    (K' := v.adicCompletion K) (L' := w.adicCompletion L)
    (algebraMap L (w.adicCompletion L))
    (fun s ↦ (w.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers s).symm)
    (traceDual_one_adicCompletionIntegers_eq_span v w).symm

include K L in
/-- *The different ideal commutes with adic completion* (with arbitrary residue fields):
$`\mathfrak{D}(\mathcal{O}_w / \mathcal{O}_v) = \mathfrak{D}(B / R) \cdot \mathcal{O}_w`. -/
theorem differentIdeal_adicCompletionIntegers_eq_map :
    differentIdeal (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) =
      (differentIdeal R B).map (algebraMap B (w.adicCompletionIntegers L)) := by
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  symm
  exact TauCeti.map_differentIdeal_eq_differentIdeal_of_extended_dual_one
    (K := K) (L := L) (K' := v.adicCompletion K) (L' := w.adicCompletion L)
    (dual_one_adicCompletionIntegers_eq_extended v w).symm

/-- *The different of the integral semilocal algebra, read componentwise.* Extending
{lean}`differentIdeal R B` to $`\mathcal{O}_v \otimes_{R} B` and transporting along
{name}`adicCompletionIntegersSemilocalEquiv` yields the product of the completed different ideals
above {lean}`v`. -/
theorem differentIdeal_adicCompletionIntegersSemilocal :
    haveI : Module.Finite R B := IsIntegralClosure.finite R K L B
    ((differentIdeal R B).map
        (Algebra.TensorProduct.includeRight :
          B →ₐ[R] v.adicCompletionIntegers K ⊗[R] B).toRingHom).map
        (v.adicCompletionIntegersSemilocalEquiv K B L).toRingEquiv.toRingHom =
      Ideal.pi fun u ↦
        differentIdeal (v.adicCompletionIntegers K) (u.val.adicCompletionIntegers L) := by
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  let f : B →+* ∀ u : {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal},
      u.val.adicCompletionIntegers L :=
    (v.adicCompletionIntegersSemilocalEquiv K B L).toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[R] _).toRingHom
  have hf : ((differentIdeal R B).map
      (Algebra.TensorProduct.includeRight :
        B →ₐ[R] v.adicCompletionIntegers K ⊗[R] B).toRingHom).map
      (v.adicCompletionIntegersSemilocalEquiv K B L).toRingEquiv.toRingHom =
        (differentIdeal R B).map f :=
    Ideal.map_map (Algebra.TensorProduct.includeRight : B →ₐ[R] _).toRingHom
      (v.adicCompletionIntegersSemilocalEquiv K B L).toRingEquiv.toRingHom
  rw [hf]
  refine Ideal.map_eq_pi_of_map_evalRingHom (differentIdeal R B) f _ fun u ↦ ?_
  rw [differentIdeal_adicCompletionIntegers_eq_map (K := K) (L := L) v u.val]
  congr 1; ext x; simp [f]

include K L in
/-- *Completion preserves the different exponent*: the multiplicity of the maximal ideal of
$`\mathcal{O}_w` in $`\mathfrak{D}(\mathcal{O}_w / \mathcal{O}_v)` equals the multiplicity of
{lean}`w` in $`\mathfrak{D}(B / R)`. -/
@[simp]
theorem multiplicity_differentIdeal_adicCompletionIntegers :
    multiplicity (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L))
        (differentIdeal (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)) =
      multiplicity w.asIdeal (differentIdeal R B) := by
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  rw [differentIdeal_adicCompletionIntegers_eq_map (K := K) (L := L) v w]
  exact w.multiplicity_map_adicCompletionIntegers (differentIdeal R B)
    (differentIdeal_ne_bot_of_isSeparable (K := K) (L := L))

include K L in
/-- *The completed different ideal as a power of the maximal ideal.* -/
theorem differentIdeal_adicCompletionIntegers_eq_maximalIdeal_pow :
    differentIdeal (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) =
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers L) ^
        multiplicity w.asIdeal (differentIdeal R B) := by
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers L)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (differentIdeal_ne_bot_of_isSeparable (R := v.adicCompletionIntegers K)
      (K := v.adicCompletion K) (L := w.adicCompletion L)) hϖ
  rw [← multiplicity_differentIdeal_adicCompletionIntegers (K := K) (L := L) v w, hn,
    ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq, multiplicity_pow_self_of_prime
      (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field _) inferInstance)]

/-- *Completed complementary-module length formula*:
$`\operatorname{length}_{\mathcal{O}_v}(C_w / \mathcal{O}_w) = d(w \mid v) \cdot f`. -/
theorem length_traceDual_adicCompletionIntegers_quotient :
    Module.length (v.adicCompletionIntegers K)
        ((Submodule.traceDual (v.adicCompletionIntegers K) (v.adicCompletion K)
            (1 : Submodule (w.adicCompletionIntegers L) (w.adicCompletion L))) ⧸
          (1 : Submodule (w.adicCompletionIntegers L) (w.adicCompletion L)).comap
            (Submodule.traceDual (v.adicCompletionIntegers K) (v.adicCompletion K)
              (1 : Submodule (w.adicCompletionIntegers L) (w.adicCompletion L))).subtype) =
      (multiplicity w.asIdeal (differentIdeal R B) : ℕ∞) * w.asIdeal.inertiaDeg R := by
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  rw [length_traceDual_quotient_eq_multiplicity_mul_finrank,
    multiplicity_differentIdeal_adicCompletionIntegers (K := K) (L := L) v w,
    finrank_residueField_adicCompletionIntegers (K := K) (L := L) v w]

include K L in
/-- *Completed discriminant valuation formula*:
$`\operatorname{ord}_{\mathcal{O}_v}(\operatorname{discr}_{\mathcal{O}_v}(b)) = d(w \mid v) \cdot f`
(with {name}`Ring.ord` and {name}`Algebra.discr`). -/
theorem ord_discr_adicCompletionIntegers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)) :
    Ring.ord (v.adicCompletionIntegers K) (Algebra.discr (v.adicCompletionIntegers K) b) =
      (multiplicity w.asIdeal (differentIdeal R B) : ℕ∞) * w.asIdeal.inertiaDeg R := by
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  rw [ord_discr_eq_multiplicity_mul_finrank (v.adicCompletion K) (w.adicCompletion L) b,
    multiplicity_differentIdeal_adicCompletionIntegers (K := K) (L := L) v w,
    finrank_residueField_adicCompletionIntegers (K := K) (L := L) v w]

end IsDedekindDomain.HeightOneSpectrum

section DiscreteValuationRing

open IsDiscreteValuationRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
  {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
  [IsIntegralClosure B A L] [Module.IsTorsionFree A B] [IsLocalHom (algebraMap A B)]
  [Algebra.IsSeparable K L]

/-- *Completing a DVR extension preserves the complementary-module length.* -/
theorem TauCeti.length_traceDual_adicCompletionIntegers_quotient_eq [FiniteDimensional K L] :
    Module.length ((maximalIdeal A).adicCompletionIntegers K)
        ((Submodule.traceDual ((maximalIdeal A).adicCompletionIntegers K)
            ((maximalIdeal A).adicCompletion K)
            (1 : Submodule ((maximalIdeal B).adicCompletionIntegers L)
              ((maximalIdeal B).adicCompletion L))) ⧸
          (1 : Submodule ((maximalIdeal B).adicCompletionIntegers L)
              ((maximalIdeal B).adicCompletion L)).comap
            (Submodule.traceDual ((maximalIdeal A).adicCompletionIntegers K)
              ((maximalIdeal A).adicCompletion K)
              (1 : Submodule ((maximalIdeal B).adicCompletionIntegers L)
                ((maximalIdeal B).adicCompletion L))).subtype) =
      Module.length A ((Submodule.traceDual A K (1 : Submodule B L)) ⧸
        (1 : Submodule B L).comap (Submodule.traceDual A K (1 : Submodule B L)).subtype) := by
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  rw [(maximalIdeal A).length_traceDual_adicCompletionIntegers_quotient (K := K) (L := L)
      (maximalIdeal B), length_traceDual_quotient_eq_multiplicity_mul_finrank,
    TauCeti.IsDiscreteValuationRing.asIdeal_maximalIdeal,
    TauCeti.IsLocalRing.inertiaDeg_maximalIdeal]

include K L in
/-- *Completing a DVR extension preserves the discriminant valuation.* -/
theorem _root_.Module.Basis.ord_discr_adicCompletionIntegers_eq {ι ι' : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (b : Module.Basis ι A B)
    (b' : Module.Basis ι' ((maximalIdeal A).adicCompletionIntegers K)
      ((maximalIdeal B).adicCompletionIntegers L)) :
    Ring.ord ((maximalIdeal A).adicCompletionIntegers K)
        (Algebra.discr ((maximalIdeal A).adicCompletionIntegers K) b') =
      Ring.ord A (Algebra.discr A b) := by
  have : Module.Finite A B := .of_basis b
  have := IsIntegralClosure.isLocalization A K L B
  have : FiniteDimensional K L := .of_basis (b.localizationLocalization K A⁰ L)
  rw [(maximalIdeal A).ord_discr_adicCompletionIntegers (K := K) (L := L) (maximalIdeal B) b',
    ord_discr_eq_multiplicity_mul_finrank K L b,
    TauCeti.IsDiscreteValuationRing.asIdeal_maximalIdeal,
    TauCeti.IsLocalRing.inertiaDeg_maximalIdeal]

end DiscreteValuationRing

end
