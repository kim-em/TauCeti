/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.LinearAlgebra.SelmerData.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the local conditions of Selmer data

Let $`D` be Selmer data with local conditions $`L_v`, and let $`L'_v` be other local conditions on
the same localisation diagram. Localising a class of $`\operatorname{Sel}_{L'}` at $`v` gives an
element of $`L'_v`, and reducing it modulo $`L_v` gives the *change-of-conditions map*

```
Sel_{L'} → ∏_v L'_v ⧸ L_v,
```

where $`L'_v / L_v` means $`L'_v` modulo $`L_v \cap L'_v`. Its kernel consists of the classes that
also satisfy the conditions $`L_v`, so when $`L_v \le L'_v` at every place the sequence

```
0 → Sel_L → Sel_{L'} → ∏_v L'_v ⧸ L_v
```

is exact. The last map need not be onto; controlling its cokernel is the job of global duality.

Two modifications of a single set of places are used constantly, and are stated with their
natural targets. Relaxing the conditions on $`B` gives the exact sequence

```
0 → Sel(D) → Sel(D.relax B) → ∏_{v ∈ B} Hloc v ⧸ L_v,
```

and imposing the strict condition on $`A` gives the exact sequence

```
0 → Sel(D.strict A) → Sel(D) → ∏_{v ∈ A} L_v.
```

## Main definitions

* {forward}`TauCeti.SelmerData.localConditionComparison`: the map
  $`\operatorname{Sel}_{L'} \to \prod_v L'_v / L_v`.
* {forward}`TauCeti.SelmerData.relaxSingularLocalization`: the map
  $`\operatorname{Sel}(\operatorname{relax}(D, B)) \to \prod_{v \in B} \operatorname{Hloc}(v) / L_v`.
* {forward}`TauCeti.SelmerData.strictLocalization`: the map
  $`\operatorname{Sel}(D) \to \prod_{v \in A} L_v`.

## Main results

* {forward}`TauCeti.SelmerData.ker_localConditionComparison`,
  {forward}`TauCeti.SelmerData.exact_inclusion_localConditionComparison`: the kernel of the
  change-of-conditions map is $`\operatorname{Sel}_L \cap \operatorname{Sel}_{L'}`, and
  $`\operatorname{Sel}_L \to \operatorname{Sel}_{L'} \to \prod_v L'_v / L_v` is exact when
  $`L \le L'`.
* {forward}`TauCeti.SelmerData.exact_inclusion_relaxSingularLocalization`,
  {forward}`TauCeti.SelmerData.exact_inclusion_strictLocalization`: the relaxed and strict exact
  sequences.

Injectivity of the first maps is {name}`Submodule.inclusion_injective`.

These are $`R`-linear statements about {name}`TauCeti.SelmerData`, so they apply to the compact
lattice and rational Selmer modules of
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Continuous.Basic")}`TauCeti.ContinuousCohomology.TopSelmerStructure.toSelmerData`
over their coefficient ring. For discrete Selmer groups as abelian groups, the same sequence is
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison")}`TauCeti.ContCohomology.SelmerStructure.exact_inclusion_localConditionComparison`.

## References

* B. Mazur and K. Rubin, _Kolyvagin systems_, Mem. Amer. Math. Soc. 168 (2004), arXiv v1, §2,
  Definition 2.3 and display (2.4), pp. 6–7.
-/

public section

namespace TauCeti.SelmerData

section Semiring

variable {R : Type*} [Semiring R] {ι : Type*} {H : Type*} [AddCommMonoid H] [Module R H]
  {Hloc : ι → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
  (D : SelmerData R ι H Hloc)

/-! ### Strict conditions on a set of places -/

/-- *Localisation at the strict places*: a Selmer class of {lean}`D` localised at every place $`v`
of {lean}`A`, as an element of the local condition $`L_v`. Its kernel is the Selmer module of
{lean}`D.strict A`. -/
def strictLocalization (A : Set ι) : D.selmerModule →ₗ[R] ∀ v : A, D.localCondition v :=
  LinearMap.pi fun v => (D.localization v).restrict fun _ hc => D.mem_selmerModule_iff.mp hc v

/-- The component at $`v \in A` of the localisation at the strict places is
$`\operatorname{res}_v(c)`. -/
@[simp]
theorem coe_strictLocalization_apply (A : Set ι) (c : D.selmerModule) (v : A) :
    (D.strictLocalization A c v : Hloc v) = D.localization v c :=
  (rfl)

/-- *The kernel of the localisation at the strict places* is the Selmer module of
{lean}`D.strict A`, viewed inside the Selmer module of {lean}`D`. -/
@[simp]
theorem ker_strictLocalization (A : Set ι) :
    LinearMap.ker (D.strictLocalization A) =
      (D.strict A).selmerModule.comap D.selmerModule.subtype := by
  ext c
  rw [Submodule.mem_comap, Submodule.subtype_apply, mem_selmerModule_strict_iff]
  simp [funext_iff, c.property, ← Submodule.coe_eq_zero]

/-- *The strict exact sequence*
$`\operatorname{Sel}(D') \to \operatorname{Sel}(D) \to \prod_{v \in A} L_v`, where $`D'` is
{lean}`D.strict A`: a Selmer class of {lean}`D` satisfies the strict condition on {lean}`A` exactly
when its localisations at {lean}`A` vanish. -/
theorem exact_inclusion_strictLocalization (A : Set ι) :
    Function.Exact (Submodule.inclusion (D.selmerModule_strict_le A)) (D.strictLocalization A) :=
  LinearMap.exact_iff.mpr <| by
    rw [ker_strictLocalization, Submodule.range_inclusion]

end Semiring

section Ring

variable {R : Type*} [Ring R] {ι : Type*} {H : Type*} [AddCommGroup H] [Module R H]
  {Hloc : ι → Type*} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  (D : SelmerData R ι H Hloc)

/-! ### The change-of-conditions map -/

/-- *The change-of-conditions map* $`\operatorname{Sel}_{L'} \to \prod_v L'_v / L_v`: a class
satisfying the conditions {lean}`L'` is localised at every place, which lands in $`L'_v`, and
reduced modulo the condition $`L_v` of {lean}`D`. Its kernel consists of the classes that also
satisfy the conditions of {lean}`D`. -/
def localConditionComparison (L' : ∀ v, Submodule R (Hloc v)) :
    (D.withLocalConditions L').selmerModule →ₗ[R]
      ∀ v, L' v ⧸ (D.localCondition v).comap (L' v).subtype :=
  LinearMap.pi fun v => ((D.localCondition v).comap (L' v).subtype).mkQ ∘ₗ
    (D.localization v).restrict fun c hc => by
      simpa using (D.withLocalConditions L').localization_mem ⟨c, hc⟩ v

/-- The component at {lean}`v` of the change-of-conditions map is $`\operatorname{res}_v(c)` modulo
$`L_v`. -/
@[simp]
theorem localConditionComparison_apply (L' : ∀ v, Submodule R (Hloc v))
    (c : (D.withLocalConditions L').selmerModule) (v : ι) :
    D.localConditionComparison L' c v =
      Submodule.Quotient.mk
        ⟨D.localization v c, by simpa using (D.withLocalConditions L').localization_mem c v⟩ :=
  (rfl)

/-- *The kernel of the change-of-conditions map* consists of the classes satisfying both the
conditions {lean}`L'` and those of {lean}`D`. -/
@[simp]
theorem ker_localConditionComparison (L' : ∀ v, Submodule R (Hloc v)) :
    LinearMap.ker (D.localConditionComparison L') =
      D.selmerModule.comap (D.withLocalConditions L').selmerModule.subtype := by
  ext c
  simp [funext_iff, Submodule.Quotient.mk_eq_zero]

/-- *The change-of-conditions exact sequence.* If $`L_v \le L'_v` at every place, then
$`\operatorname{Sel}_L \to \operatorname{Sel}_{L'} \to \prod_v L'_v / L_v` is exact: a class of
$`\operatorname{Sel}_{L'}` lies in $`\operatorname{Sel}_L` exactly when its image in every
$`L'_v / L_v` vanishes. -/
theorem exact_inclusion_localConditionComparison {L' : ∀ v, Submodule R (Hloc v)}
    (h : ∀ v, D.localCondition v ≤ L' v) :
    Function.Exact (Submodule.inclusion (D.selmerModule_le_withLocalConditions h))
      (D.localConditionComparison L') :=
  LinearMap.exact_iff.mpr <| by
    rw [ker_localConditionComparison, Submodule.range_inclusion]

/-! ### Relaxed conditions on a set of places -/

/-- *The singular localisation at the relaxed places*: a class of the Selmer module
{lean}`(D.relax B).selmerModule` localised at every place $`v` of {lean}`B` and reduced modulo the
original condition $`L_v`. Its kernel is the Selmer module of {lean}`D`. -/
def relaxSingularLocalization (B : Set ι) :
    (D.relax B).selmerModule →ₗ[R] ∀ v : B, Hloc v ⧸ D.localCondition v :=
  LinearMap.pi fun v => (D.localCondition v).mkQ ∘ₗ D.localization v ∘ₗ
    (D.relax B).selmerModule.subtype

/-- The component at $`v \in B` of the singular localisation at the relaxed places is
$`\operatorname{res}_v(c)` modulo $`L_v`. -/
@[simp]
theorem relaxSingularLocalization_apply (B : Set ι) (c : (D.relax B).selmerModule) (v : B) :
    D.relaxSingularLocalization B c v = Submodule.Quotient.mk (D.localization v c) :=
  (rfl)

/-- *The kernel of the singular localisation at the relaxed places* is the Selmer module of
{lean}`D`, viewed inside the Selmer module of {lean}`D.relax B`. -/
@[simp]
theorem ker_relaxSingularLocalization (B : Set ι) :
    LinearMap.ker (D.relaxSingularLocalization B) =
      D.selmerModule.comap (D.relax B).selmerModule.subtype := by
  ext c
  simp only [LinearMap.mem_ker, funext_iff, Subtype.forall, Pi.zero_apply, Submodule.mem_comap,
    Submodule.subtype_apply, relaxSingularLocalization_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun h => D.mem_selmerModule_iff.mpr fun v => ?_,
    fun h v _ => D.mem_selmerModule_iff.mp h v⟩
  by_cases hv : v ∈ B
  · exact h v hv
  · exact D.mem_selmerModule_relax_iff.mp c.property v hv

/-- *The relaxed exact sequence*
$`\operatorname{Sel}(D) \to \operatorname{Sel}(D') \to \prod_{v \in B} \operatorname{Hloc}(v) / L_v`,
where $`D'` is {lean}`D.relax B`: a class satisfying the conditions of {lean}`D` away from {lean}`B`
satisfies them everywhere exactly when its localisations at {lean}`B` satisfy them. -/
theorem exact_inclusion_relaxSingularLocalization (B : Set ι) :
    Function.Exact (Submodule.inclusion (D.le_selmerModule_relax B))
      (D.relaxSingularLocalization B) :=
  LinearMap.exact_iff.mpr <| by
    rw [ker_relaxSingularLocalization, Submodule.range_inclusion]

end Ring

end TauCeti.SelmerData
