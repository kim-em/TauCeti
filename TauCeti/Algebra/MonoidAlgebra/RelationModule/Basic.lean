/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.LinearAlgebra.FreeModule.PID
import scripts.DocRoles

set_option doc.verso true

/-!
# The relation module of a family of group elements

For a family $`g : \iota \to G` of elements of a group, indexed by a finite type, the left
$`R[G]`-linear map $`R[G]^{\iota} \to R[G]`, $`e_i \mapsto g_i - 1`, lands in the augmentation ideal
$`I_G`, the kernel of {name}`MonoidAlgebra.augmentation`. Its kernel is the *relation module* of the
family. When the $`g_i` generate $`G`, the map is onto $`I_G`, giving Lyndon's exact sequence
$`0 \to \operatorname{relationModule}(R, G, g) \to R[G]^{\iota} \to I_G \to 0`.

When $`G` is a group, the $`g_i` generate $`G` and $`R = \mathbb{Z}`, the relation module is the
abelianised relation group $`N^{ab}` of the presentation $`1 \to N \to F \to G \to 1` of $`G` by the
free group $`F` on the $`g_i`, with its conjugation action of $`G` (Lyndon's identification, NSW
(5.6.6)). Since $`\mathbb{Z}[G]^{\iota}` and $`I_G` are free abelian groups, for a general ring $`R`
it is the scalar extension $`R \otimes_{\mathbb{Z}} N^{ab}`. Here the kernel is taken as the
definition, so no group-theoretic carrier is needed. The module $`R^{ab}(p)` compared with the
$`p`-completed units of a local field in the computation of the generator rank of its absolute
Galois group (NSW (7.4.1)) is its analogue over $`R = \mathbb{Z}_p`.

## Main definitions

* {forward}`TauCeti.MonoidAlgebra.relationModule`: the kernel of $`R[G]^{\iota} \to R[G]`,
  $`e_i \mapsto g_i - 1`.

## Main statements

* {forward}`TauCeti.MonoidAlgebra.relationModule_def`: the relation module as the kernel of
  $`e_i \mapsto g_i - 1`.
* {forward}`TauCeti.MonoidAlgebra.mem_relationModule_iff`: membership as the relation
  $`\sum c_i (g_i - 1) = 0`.
* {forward}`TauCeti.MonoidAlgebra.range_linearCombination_le_ker_augmentation`: the map lands in
  $`I_G`.
* {forward}`TauCeti.MonoidAlgebra.mapRingHom_linearCombination`: the map commutes with changing
  coefficients along a ring homomorphism.
* {forward}`TauCeti.MonoidAlgebra.range_linearCombination_eq_ker_augmentation`: the map is onto
  $`I_G` when the $`g_i` generate $`G`, and
  {forward (full := TauCeti.MonoidAlgebra.range_linearCombination_eq_ker_augmentation_iff)}`range_linearCombination_eq_ker_augmentation_iff`
  is the converse over a nontrivial ring.
* {forward}`TauCeti.MonoidAlgebra.free_of_submodule_relationModule`: every $`R[G]`-submodule of a
  relation module over a principal ideal domain $`R` is a free $`R`-module.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, (5.6.6) and (7.4.1).
* R. C. Lyndon, _Cohomology theory of groups with a single defining relation_, Ann. of Math. 52
  (1950).
-/

public section

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

universe u v w

variable (R : Type u) [Ring R] (G : Type v) {ι : Type w} [Fintype ι]

section Monoid

variable [Monoid G]

/-- The *relation module* of a family $`g : \iota \to G`: the kernel of the left $`R[G]`-linear map
$`R[G]^{\iota} \to R[G]` sending the $`i`-th basis vector to $`g_i - 1`. For a generating family of
a group it is $`R \otimes_{\mathbb{Z}} N^{ab}`, for $`N^{ab}` the relation module of the
presentation of {lean}`G` on the $`g_i` (NSW (5.6.6)); for $`R = \mathbb{Z}` it is $`N^{ab}` itself.
-/
noncomputable def relationModule (g : ι → G) :
    Submodule (MonoidAlgebra R G) (ι → MonoidAlgebra R G) :=
  LinearMap.ker (Fintype.linearCombination (MonoidAlgebra R G) fun i ↦ single (g i) (1 : R) - 1)

variable {R G}

/-- The relation module of {lean}`g` is the kernel of the map $`R[G]^{\iota} \to R[G]`,
$`e_i \mapsto g_i - 1`. -/
theorem relationModule_def (g : ι → G) :
    relationModule R G g =
      LinearMap.ker (Fintype.linearCombination (MonoidAlgebra R G)
        fun i ↦ single (g i) (1 : R) - 1) := by
  rw [relationModule]

/-- A family of coefficients lies in the relation module of {lean}`g` exactly when
$`\sum c_i (g_i - 1) = 0`. -/
@[simp]
theorem mem_relationModule_iff {g : ι → G} {c : ι → MonoidAlgebra R G} :
    c ∈ relationModule R G g ↔ ∑ i, c i * (single (g i) (1 : R) - 1) = 0 := by
  simp [relationModule_def, Fintype.linearCombination_apply]

/-- The map $`e_i \mapsto g_i - 1` lands in the augmentation ideal. -/
theorem range_linearCombination_le_ker_augmentation (g : ι → G) :
    LinearMap.range (Fintype.linearCombination (MonoidAlgebra R G)
        fun i ↦ single (g i) (1 : R) - 1) ≤
      RingHom.ker (augmentation R G) := by
  rw [Fintype.range_linearCombination, ker_augmentation_eq_span]
  exact Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ ⟨g i, rfl⟩)

/-- Changing coefficients along a ring homomorphism {lean}`f : R →+* S` commutes with the map
$`e_i \mapsto g_i - 1`. -/
@[simp]
theorem mapRingHom_linearCombination {S : Type*} [Ring S] (f : R →+* S) (g : ι → G)
    (c : ι → MonoidAlgebra R G) :
    mapRingHom G f
        (Fintype.linearCombination (MonoidAlgebra R G) (fun i ↦ single (g i) (1 : R) - 1) c) =
      Fintype.linearCombination (MonoidAlgebra S G) (fun i ↦ single (g i) (1 : S) - 1)
        fun i ↦ mapRingHom G f (c i) := by
  simp [Fintype.linearCombination_apply, mapRingHom_single]

end Monoid

section Group

variable [Group G] {R G}

/-- *Lyndon's sequence is exact at $`I_G`.* When the $`g_i` generate {lean}`G`, the map
$`e_i \mapsto g_i - 1` is onto the augmentation ideal, so
$`0 \to \operatorname{relationModule}(R, G, g) \to R[G]^{\iota} \to I_G \to 0` is exact. -/
theorem range_linearCombination_eq_ker_augmentation {g : ι → G}
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    LinearMap.range (Fintype.linearCombination (MonoidAlgebra R G)
        fun i ↦ single (g i) (1 : R) - 1) =
      RingHom.ker (augmentation R G) := by
  rw [Fintype.range_linearCombination, ker_augmentation_eq_span_of_closure_eq_top R hg,
    ← Set.range_comp, Ideal.submodule_span_eq, Function.comp_def]

/-- Over a nontrivial ring, the map $`e_i \mapsto g_i - 1` is onto the augmentation ideal exactly
when the $`g_i` generate {lean}`G`. -/
theorem range_linearCombination_eq_ker_augmentation_iff [Nontrivial R] {g : ι → G} :
    LinearMap.range (Fintype.linearCombination (MonoidAlgebra R G)
        fun i ↦ single (g i) (1 : R) - 1) =
      RingHom.ker (augmentation R G) ↔
      Subgroup.closure (Set.range g) = ⊤ := by
  rw [← ker_augmentation_eq_span_iff R, Fintype.range_linearCombination, ← Set.range_comp,
    Ideal.submodule_span_eq, eq_comm, Function.comp_def]

end Group

section PID

/-- Every $`R[G]`-submodule of the relation module of a family in a monoid {lean}`G` is a free
{lean}`R`-module over a principal ideal domain {lean}`R`, as a submodule of the free
{lean}`R`-module $`R[G]^{\iota}`. -/
theorem free_of_submodule_relationModule {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {G : Type*} [Monoid G] {ι : Type*} [Fintype ι] {g : ι → G}
    (N : Submodule (_root_.MonoidAlgebra R G) (relationModule R G g)) : Module.Free R N :=
  Module.Free.of_injective_of_projective_of_isPrincipalIdealRing (R := R)
    (M := ι → _root_.MonoidAlgebra R G) (N := N)
    (((relationModule R G g).subtype ∘ₗ N.subtype).restrictScalars R)
    (Subtype.val_injective.comp Subtype.val_injective)

end PID

end TauCeti.MonoidAlgebra
