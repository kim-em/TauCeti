/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Verma.Induced
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Character
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
import scripts.DocRoles

set_option doc.verso true

/-!
# The Verma module of a Kac–Moody algebra is free over $`U(n^-)`

Let $`R` be a realization of an integer matrix $`A` over a field $`K`, with Cartan space $`H`, and
let $`\mathfrak{g} =` {name}`TauCeti.KacMoody.PresentedLieAlgebra` $`R` be the Lie algebra it
presents, with triangular decomposition $`\mathfrak{g} = n^- \oplus \mathfrak{h} \oplus n^+` and
positive Borel subalgebra $`\mathfrak{b}^+ = \mathfrak{h} \oplus n^+`. Assume that the weight
$`\lambda` vanishes on the kernel of $`H \to \mathfrak{g}`, as every weight does for a generalized
Cartan matrix by {name}`TauCeti.KacMoody.cartanElement_injective`. This file shows that the Verma
module $`M(\lambda)` is a free $`U(n^-)`-module of rank one on its generator $`v_\lambda`: the map
$`U(n^-) \to M(\lambda)`, $`y \mapsto y \cdot v_\lambda`, is a linear equivalence (Kac, §9.2).

Any basis of $`U(n^-)` can be transferred along the equivalence to a basis of $`M(\lambda)`.
The equivalence also detects when an element of $`U(n^-)` kills the
generator and shows that every power of a nonzero lowering element acts nontrivially on it.

The argument is that of the finite-type
{name (scope := "TauCeti.Algebra.Lie.HighestWeight.Verma")}`TauCeti.universalEnvelopingEquivVermaModule`
in {module -checked}`TauCeti.Algebra.Lie.HighestWeight.Verma`, with the Kac–Moody triangular
decomposition in place of the root-space decomposition of a semisimple Lie algebra.

## Main definitions

* {forward}`TauCeti.KacMoody.universalEnvelopingEquivVermaModule`: the linear equivalence
  $`U(n^-) \simeq M(\lambda)`, $`y \mapsto y \cdot v_\lambda`.

## Main results

* {forward}`TauCeti.KacMoody.universalEnvelopingEquivVermaModule_apply` and
  {forward}`TauCeti.KacMoody.universalEnvelopingEquivVermaModule_mul`: the equivalence sends $`y` to
  $`y \cdot v_\lambda` and is $`U(n^-)`-linear.
* {forward}`TauCeti.KacMoody.vermaGenerator_ne_zero_iff`: for any integer matrix, $`v_\lambda \ne 0`
  exactly when $`\lambda` vanishes on the kernel of {name}`TauCeti.KacMoody.cartanElement`, so the
  hypothesis of the equivalence is sharp.
* {forward}`TauCeti.KacMoody.map_incl_smul_vermaGenerator_eq_zero_iff`: $`y \cdot v_\lambda = 0`
  only for $`y = 0`.
* {forward}`TauCeti.KacMoody.pow_toEnd_vermaGenerator_ne_zero`: $`f^k \cdot v_\lambda \ne 0` for
  every nonzero $`f \in n^-`; in particular $`f_i^k \cdot v_\lambda \ne 0` whenever $`f_i \ne 0`
  ({forward}`TauCeti.KacMoody.pow_toEnd_negativeGenerator_vermaGenerator_ne_zero`). For a
  generalized Cartan matrix every $`f_i` is nonzero, by
  {name}`TauCeti.KacMoody.negativeGenerator_ne_zero`.

## References

* V. G. Kac, _Infinite-dimensional Lie algebras_, third edition, §9.2.
-/

public section

open LieAlgebra LieModule UniversalEnvelopingAlgebra

namespace TauCeti

namespace KacMoody

open TauCeti.UniversalEnvelopingAlgebra

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (lam : Module.Dual K H)

variable {R} (hker : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam)
include hker

/-- *The Verma module is a free $`U(n^-)`-module of rank one on its generator*: the map
$`U(n^-) \to M(\lambda)`, $`y \mapsto y \cdot v_\lambda`, is a linear equivalence, where $`U(n^-)`
acts on $`M(\lambda)` through the map $`U(n^-) \to U(\mathfrak{g})` induced by the inclusion of the
negative subalgebra. Its value is
{forward}`TauCeti.KacMoody.universalEnvelopingEquivVermaModule_apply`, and it intertwines left
multiplication on $`U(n^-)` with the action on $`M(\lambda)`
({forward}`TauCeti.KacMoody.universalEnvelopingEquivVermaModule_mul`). -/
noncomputable def universalEnvelopingEquivVermaModule :
    _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)
      ≃ₗ[_root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)] VermaModule R lam :=
  LieAlgebra.LieCharacter.cyclicEquivOfIsCompl (borelCharacter lam hker)
    (isCompl_negativeSubalgebra_borelSubalgebra R) _
    (vermaIdeal_eq_span_range_ι_sub_algebraMap lam hker)

/-- The equivalence $`U(n^-) \simeq M(\lambda)` sends {lean}`y` to $`y \cdot v_\lambda`. -/
@[simp]
theorem universalEnvelopingEquivVermaModule_apply
    (y : _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)) :
    universalEnvelopingEquivVermaModule lam hker y =
      UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl y • vermaGenerator R lam := by
  rw [universalEnvelopingEquivVermaModule, LieAlgebra.LieCharacter.cyclicEquivOfIsCompl_apply]

/-- The equivalence $`U(n^-) \simeq M(\lambda)` sends $`1` to the generator $`v_\lambda`. -/
theorem universalEnvelopingEquivVermaModule_one :
    universalEnvelopingEquivVermaModule lam hker 1 = vermaGenerator R lam := by
  simp

variable {lam} in
omit hker in
/-- *Nonvanishing of Verma modules, for any integer matrix*: the canonical generator of
$`M(\mathrm{lam})` is nonzero exactly when {lean}`lam` vanishes on the kernel of
{name}`TauCeti.KacMoody.cartanElement`. For a generalized Cartan matrix that kernel is zero
({name}`TauCeti.KacMoody.cartanElement_injective`), so every Verma module is nonzero, as
{name}`TauCeti.KacMoody.vermaGenerator_ne_zero` also shows. -/
theorem vermaGenerator_ne_zero_iff :
    vermaGenerator R lam ≠ 0 ↔ LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam := by
  refine ⟨fun h x hx => LinearMap.mem_ker.mpr ?_, fun hlam => ?_⟩
  · have hx' := lie_cartanElement_vermaGenerator R lam x
    rw [LinearMap.mem_ker.mp hx, zero_lie] at hx'
    exact (smul_eq_zero.mp hx'.symm).resolve_right h
  · rw [← universalEnvelopingEquivVermaModule_one lam hlam, LinearEquiv.map_ne_zero_iff]
    -- `U(n⁻)` is nontrivial: its augmentation maps `1` to `1`.
    have := (UniversalEnvelopingAlgebra.lift K
      (0 : LieCharacter K (negativeSubalgebra R))).toRingHom.domain_nontrivial
    exact one_ne_zero

/-- *The equivalence $`U(n^-) \simeq M(\lambda)` is $`U(n^-)`-linear*: it carries left
multiplication by {lean}`y` on $`U(n^-)` to the action of {lean}`y` on $`M(\lambda)`. -/
theorem universalEnvelopingEquivVermaModule_mul
    (y z : _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)) :
    universalEnvelopingEquivVermaModule lam hker (y * z) =
      UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl y •
        universalEnvelopingEquivVermaModule lam hker z := by
  simp [mul_smul]

/-- *An element of $`U(n^-)` kills the generator only if it is zero*: $`y \cdot v_\lambda = 0` in
$`M(\lambda)` exactly when $`y = 0`. -/
theorem map_incl_smul_vermaGenerator_eq_zero_iff
    {y : _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)} :
    UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl y • vermaGenerator R lam = 0 ↔
      y = 0 := by
  rw [← universalEnvelopingEquivVermaModule_apply lam hker, LinearEquiv.map_eq_zero_iff]

/-- *Lowering the generator never gives zero*: for a nonzero {lean}`f` in the negative subalgebra,
$`f^k \cdot v_\lambda \ne 0` in $`M(\lambda)` for every {lean}`k`. -/
theorem pow_toEnd_vermaGenerator_ne_zero {f : PresentedLieAlgebra R}
    (hf : f ∈ negativeSubalgebra R) (hf0 : f ≠ 0) (k : ℕ) :
    ((toEnd K (PresentedLieAlgebra R) (VermaModule R lam) f) ^ k) (vermaGenerator R lam) ≠ 0 :=
  (borelCharacter lam hker).pow_toEnd_cyclicGenerator_ne_zero_of_isCompl
    (isCompl_negativeSubalgebra_borelSubalgebra R) _
    (vermaIdeal_eq_span_range_ι_sub_algebraMap lam hker) hf hf0 k

/-- *Lowering the generator by $`f_i` never gives zero*: $`f_i^k \cdot v_\lambda \ne 0` in
$`M(\lambda)` for every {lean}`k`, whenever $`f_i` is nonzero and the weight vanishes on the kernel
of the Cartan map. -/
theorem pow_toEnd_negativeGenerator_vermaGenerator_ne_zero (i : I)
    (hi : negativeGenerator R i ≠ 0) (k : ℕ) :
    ((toEnd K (PresentedLieAlgebra R) (VermaModule R lam) (negativeGenerator R i)) ^ k)
      (vermaGenerator R lam) ≠ 0 :=
  pow_toEnd_vermaGenerator_ne_zero lam hker (negativeGenerator_mem_negativeSubalgebra R i)
    hi k

end KacMoody

end TauCeti
