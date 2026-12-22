/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Ideal
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
-- Private: the dual numbers appear only in the construction below, never in a statement.
import Mathlib.Algebra.DualNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting a Lie derivation to the enveloping algebra

A derivation $`D` of a Lie algebra $`L` extends uniquely to a derivation $`D^{U}` of the associative
algebra $`U(L)`, characterised by $`D^{U}(\iota(x)) = \iota(D(x))` on the canonical Lie generators.
This file constructs that extension and identifies the assignment $`D \mapsto D^{U}` as a
homomorphism of Lie algebras into the derivation algebra of $`U(L)`.

## The construction

Nothing but the universal property of $`U(L)` is used. Write
$`A[\varepsilon] = A \oplus A\varepsilon` for the dual numbers over an algebra $`A` (Mathlib's
{name}`DualNumber`, the square-zero extension of $`A` by itself), and send

$`x \mapsto \iota(x) + \varepsilon \cdot \iota(D(x)) : L \to U(L)[\varepsilon]`.

The Leibniz rule $`D([x, y]) = [x, D(y)] + [D(x), y]` says exactly that this map is a homomorphism
of Lie algebras, because the $`\varepsilon`-component of a commutator in $`A[\varepsilon]` is the
sum of the two commutators obtained by differentiating one factor at a time. So it lifts to an
algebra homomorphism $`F : U(L) \to U(L)[\varepsilon]`; its $`1`-component is an algebra
endomorphism of $`U(L)` fixing the generators, hence the identity, and multiplicativity of $`F` then
reads, on $`\varepsilon`-components, as the associative Leibniz rule for the map sending $`a` to the
second component of $`F(a)`. That map is $`D^{U}`.

The extension is unique because the canonical generators generate $`U(L)` as an _algebra_
({name}`TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι`) and the elements on which two
derivations agree are closed under products and contain the scalars; this is
{forward}`TauCeti.UniversalEnvelopingAlgebra.derivation_ext`, and it is what makes
$`D \mapsto D^{U}` additive, $`R`-linear and bracket-preserving without any further computation.

## Main definitions

* {forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation`: the derivation $`D^{U}` of
  $`U(L)` extending a Lie derivation $`D` of $`L`, as an element of the derivation Lie algebra
  {name}`TauCeti.derivationLieAlgebra` of $`R` and $`U(L)` (written with $`U L`).
* {forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom`: the assignment
  $`D \mapsto D^{U}`, as a homomorphism of Lie algebras over $`R` from
  {name}`LieDerivation`$`(R, L, L)` to $`\operatorname{Der}(U(L))`.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.derivation_ext`: *two derivations of $`U(L)` agreeing
  on the canonical Lie generators are equal.*
* {forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι`: *the extension property*
  $`D^{U}(\iota(x)) = \iota(D(x))`, with
  {forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι'` its {tactic}`simp`-normal
  form.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mul`: *the associative Leibniz
  rule* $`D^{U}(a \cdot b) = D^{U}(a) \cdot b + a \cdot D^{U}(b)`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.map_envelopingDerivation`: *naturality*, that a Lie
  homomorphism $`f : L \to L'` intertwining $`D` with $`E` intertwines $`D^{U}` with $`E^{U}`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_inner`: the extension of the
  inner derivation $`y \mapsto [y, x]` of $`L` is $`-\operatorname{innerDerivation}(R, \iota(x))`,
  the derivation $`a \mapsto [a, \iota(x)]` of $`U(L)`; so the construction carries the adjoint
  action of $`L` on itself to the adjoint action of $`U(L)` on itself, up to the sign by which the
  two conventions differ.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.derivation_range_le_iff`: a derivation has range in a
  two-sided ideal exactly when its values on the canonical generators lie there, with
  {forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_range_le_iff` as the
  specialization to lifted derivations.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mem_stableDerivations_pow`:
  under the same generator condition, every power of the ideal is stable under the lifted
  derivation.

## Implementation notes

{forward (full := TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation)}`envelopingDerivation` is
valued in the bundled derivation algebra
{name}`TauCeti.derivationLieAlgebra` of $`U(L)` from
{module}`TauCeti.Algebra.Lie.Derivation.Basic` rather than in the bare space of $`R`-linear maps
from $`U(L)` to $`U(L)`: that is the noncommutative derivation API this construction is meant to be
read in (Mathlib's {name}`Derivation` needs a commutative algebra, and {name}`LieDerivation` needs a
Lie bracket, so neither applies to $`U(L)`). The bundling is also what lets $`D \mapsto D^{U}` be a
{name}`LieHom`, since the target is a Lie algebra on the nose.

The canonical {tactic}`simp` rule for $`D^{U}(a \cdot b)` is the generic
{name}`TauCeti.derivationLieAlgebra.leibniz`, which holds of every bundled derivation;
{forward}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mul` is its specialisation to
$`D^{U}`, stated under a name a reader of this file will look for because the Leibniz rule is the
defining property of the extension, and carrying no {tactic}`simp` tag of its own.

No lemma with {name}`UniversalEnvelopingAlgebra.ι` on the left-hand side is a {tactic}`simp` lemma
here, for the reason recorded in {module}`TauCeti.Algebra.Lie.UniversalEnveloping.Basic`:
{tactic}`simp` rewrites $`\iota` through Mathlib's {name}`UniversalEnvelopingAlgebra.ι_apply`, so
such a left-hand side is not in simp-normal form. The primed variants are the simp-normal ones.

## References

* N. Jacobson, _Lie Algebras_ (1962), Chapter V, §4.
* J. Dixmier, _Enveloping Algebras_, North-Holland (1977), §2.4.
-/

public section

namespace TauCeti

-- Mathlib does not register the Lie ring of an associative ring as a global instance; the
-- commutator of two elements of an enveloping algebra and of its dual numbers is written with it.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

universe u v w

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-! ### Uniqueness of an extension -/

/-- *A derivation of $`U(L)` is determined by its values on the canonical Lie generators.* -/
@[ext]
theorem derivation_ext {D E : derivationLieAlgebra R U}
    (h : ∀ x : L, (D : Module.End R U) (_root_.UniversalEnvelopingAlgebra.ι R x)
      = (E : Module.End R U) (_root_.UniversalEnvelopingAlgebra.ι R x)) : D = E := by
  -- The elements on which `D` and `E` agree contain the scalars (a derivation of a unital algebra
  -- kills the unit) and are closed under sums and products (by the Leibniz rule), so they form a
  -- subalgebra; the canonical generators generate `U(L)` as an algebra.
  refine derivationLieAlgebra.ext fun a => ?_
  induction a using induction_ι R L with
  | ι x => exact h x
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      derivationLieAlgebra.apply_one_eq_zero, derivationLieAlgebra.apply_one_eq_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb =>
    rw [derivationLieAlgebra.leibniz, derivationLieAlgebra.leibniz, ha, hb]

/-! ### The extension -/

/-- The {lean}`R`-linear map $`x \mapsto \iota(x) + \varepsilon \cdot \iota(D(x))` from {lean}`L` to
the dual numbers over $`U(L)`. -/
private def dualMap (D : LieDerivation R L L) : L →ₗ[R] DualNumber U where
  toFun x := TrivSqZeroExt.inl (_root_.UniversalEnvelopingAlgebra.ι R x)
    + TrivSqZeroExt.inr (_root_.UniversalEnvelopingAlgebra.ι R (D x))
  map_add' x y := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_smul' r x := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp

@[simp]
private theorem fst_dualMap (D : LieDerivation R L L) (x : L) :
    (dualMap R L D x).fst = _root_.UniversalEnvelopingAlgebra.ι R x := by
  simp [dualMap]

@[simp]
private theorem snd_dualMap (D : LieDerivation R L L) (x : L) :
    (dualMap R L D x).snd = _root_.UniversalEnvelopingAlgebra.ι R (D x) := by
  simp [dualMap]

/-- The map $`x \mapsto \iota(x) + \varepsilon \cdot \iota(D(x))` preserves the bracket: on
$`\varepsilon`-components the bracket of two such elements differentiates one factor at a time,
which is the Leibniz rule for {lean}`D`.
-/
private theorem dualMap_lie (D : LieDerivation R L L) (x y : L) :
    dualMap R L D ⁅x, y⁆ = ⁅dualMap R L D x, dualMap R L D y⁆ := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [Ring.lie_def]
    simp only [fst_dualMap, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul]
    rw [LieHom.map_lie, Ring.lie_def]
  · rw [Ring.lie_def]
    simp only [snd_dualMap, TrivSqZeroExt.snd_sub, DualNumber.snd_mul, fst_dualMap]
    rw [LieDerivation.apply_lie_eq_add, map_add, LieHom.map_lie, LieHom.map_lie, Ring.lie_def,
      Ring.lie_def]
    abel

/-- The map $`x \mapsto \iota(x) + \varepsilon \cdot \iota(D(x))` as a homomorphism of Lie algebras.
-/
private def dualLieHom (D : LieDerivation R L L) : L →ₗ⁅R⁆ DualNumber U :=
  { dualMap R L D with map_lie' := fun {x y} => dualMap_lie R L D x y }

/-- The algebra homomorphism $`U(L) \to U(L)[\varepsilon]` lifting
$`x \mapsto \iota(x) + \varepsilon \cdot \iota(D(x))`. Its first component is the identity and its
second is the derivation extending {lean}`D`. -/
private noncomputable def dualAlgHom (D : LieDerivation R L L) : U →ₐ[R] DualNumber U :=
  _root_.UniversalEnvelopingAlgebra.lift R (dualLieHom R L D)

/-- The first component of {name}`dualAlgHom` is the identity: both
$`\operatorname{fst} \circ \operatorname{dualAlgHom}(R, L, D)` and the identity {name}`AlgHom.id` of
$`U(L)` send $`\iota x` to $`\iota x`, so Mathlib's
{name}`UniversalEnvelopingAlgebra.hom_ext` identifies them. -/
@[simp]
private theorem fst_dualAlgHom (D : LieDerivation R L L) (a : U) :
    (dualAlgHom R L D a).fst = a := by
  have h : (TrivSqZeroExt.fstHom R U U).comp (dualAlgHom R L D) = AlgHom.id R U := by
    apply _root_.UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun x => ?_
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      TrivSqZeroExt.fstHom_apply, AlgHom.id_apply]
    rw [dualAlgHom, _root_.UniversalEnvelopingAlgebra.lift_ι_apply]
    exact fst_dualMap R L D x
  exact congrArg (fun g : U →ₐ[R] U => g a) h

private theorem snd_dualAlgHom_ι (D : LieDerivation R L L) (x : L) :
    (dualAlgHom R L D (_root_.UniversalEnvelopingAlgebra.ι R x)).snd
      = _root_.UniversalEnvelopingAlgebra.ι R (D x) := by
  rw [dualAlgHom, _root_.UniversalEnvelopingAlgebra.lift_ι_apply]
  exact snd_dualMap R L D x

/-- The second component of {name}`dualAlgHom`, as an endomorphism of $`U(L)`. -/
private noncomputable def dualEnd (D : LieDerivation R L L) : Module.End R U where
  toFun a := (dualAlgHom R L D a).snd
  map_add' a b := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' r a := by rw [RingHom.id_apply, map_smul, TrivSqZeroExt.snd_smul]

private theorem dualEnd_apply (D : LieDerivation R L L) (a : U) :
    dualEnd R L D a = (dualAlgHom R L D a).snd := rfl

-- The extension is the `ε`-component of the algebra homomorphism `U(L) → U(L)[ε]` lifting
-- `x ↦ ι x + ε · ι (D x)`; the associative Leibniz rule is multiplicativity of that homomorphism,
-- given that its `1`-component is the identity.
/-- *The extension of a Lie derivation to the enveloping algebra*: the derivation $`D^{U}` of the
associative algebra $`U(L)` with $`D^{U}(\iota(x)) = \iota(D(x))`, the unique such derivation by
{name}`TauCeti.UniversalEnvelopingAlgebra.derivation_ext`. -/
noncomputable def envelopingDerivation (D : LieDerivation R L L) : derivationLieAlgebra R U :=
  ⟨dualEnd R L D, mem_derivationLieAlgebra.2 fun a b => by
    rw [dualEnd_apply, dualEnd_apply, dualEnd_apply, map_mul, DualNumber.snd_mul,
      fst_dualAlgHom, fst_dualAlgHom, add_comm]⟩

-- Not a `simp` lemma: `derivationLieAlgebra.leibniz` is the general one; see the implementation
-- notes.
/-- *The associative Leibniz rule for the extension*:
$`D^{U}(a \cdot b) = D^{U}(a) \cdot b + a \cdot D^{U}(b)`. -/
theorem envelopingDerivation_mul (D : LieDerivation R L L) (a b : U) :
    (envelopingDerivation R L D : Module.End R U) (a * b)
      = (envelopingDerivation R L D : Module.End R U) a * b
        + a * (envelopingDerivation R L D : Module.End R U) b :=
  derivationLieAlgebra.leibniz (envelopingDerivation R L D) a b

-- The underlying linear map of the extension, spelled out so that the lemmas below rewrite with
-- `dualEnd_apply` rather than relying on `envelopingDerivation` and its subtype coercion to unfold.
private theorem coe_envelopingDerivation (D : LieDerivation R L L) :
    (envelopingDerivation R L D : Module.End R U) = dualEnd R L D :=
  (rfl)

/-- *The extension property*: $`D^{U}` agrees with {lean}`D` on the canonical Lie generators. This
is what pins down which derivation of $`U(L)` the extension is, by
{name}`TauCeti.UniversalEnvelopingAlgebra.derivation_ext`. -/
theorem envelopingDerivation_ι (D : LieDerivation R L L) (x : L) :
    (envelopingDerivation R L D : Module.End R U) (_root_.UniversalEnvelopingAlgebra.ι R x)
      = _root_.UniversalEnvelopingAlgebra.ι R (D x) := by
  rw [coe_envelopingDerivation, dualEnd_apply, snd_dualAlgHom_ι]

/-- The {tactic}`simp`-normal form of
{name}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι`, stated for the canonical
generators as {tactic}`simp` writes them. -/
@[simp]
theorem envelopingDerivation_ι' (D : LieDerivation R L L) (x : L) :
    (envelopingDerivation R L D : Module.End R U)
        (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x))
      = _root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R (D x)) := by
  simpa only [_root_.UniversalEnvelopingAlgebra.ι_apply] using
    envelopingDerivation_ι R L D x

/-! ### Ideals containing the range -/

/-- *A derivation of $`U(L)` has range in a two-sided ideal exactly when its values on the
canonical generators do.* -/
theorem derivation_range_le_iff (D : derivationLieAlgebra R U) (I : Ideal U) [I.IsTwoSided] :
    LinearMap.range (D : Module.End R U) ≤ I.restrictScalars R ↔
      ∀ x : L, (D : Module.End R U) (_root_.UniversalEnvelopingAlgebra.ι R x) ∈ I := by
  constructor
  · intro h x
    exact h (LinearMap.mem_range_self (D : Module.End R U)
      (_root_.UniversalEnvelopingAlgebra.ι R x))
  · intro h _ ha
    obtain ⟨a, rfl⟩ := ha
    rw [Submodule.restrictScalars_mem]
    induction a using induction_ι R L with
    | ι x => exact h x
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul,
        derivationLieAlgebra.apply_one_eq_zero, smul_zero]
      exact I.zero_mem
    | add a b ha hb =>
      rw [map_add]
      exact I.add_mem ha hb
    | mul a b ha hb =>
      rw [derivationLieAlgebra.leibniz]
      exact I.add_mem (I.mul_mem_right b ha) (I.mul_mem_left a hb)

/-- *The range of a lifted derivation lies in a two-sided ideal exactly when its values on the
canonical generators do.* This reduces a range containment in $`U(L)` to a condition checked on
{lean}`L` alone. -/
@[simp]
theorem envelopingDerivation_range_le_iff (D : LieDerivation R L L) (I : Ideal U)
    [I.IsTwoSided] :
    LinearMap.range (envelopingDerivation R L D : Module.End R U) ≤ I.restrictScalars R ↔
      ∀ x : L, _root_.UniversalEnvelopingAlgebra.ι R (D x) ∈ I := by
  rw [derivation_range_le_iff]
  simp only [envelopingDerivation_ι]

/-- If a two-sided ideal contains the values of a Lie derivation on the canonical enveloping
generators, every power of that ideal is stable under the lifted derivation -- so the lift descends
to each quotient $`U(L) / I^n` along
{name (scope := "TauCeti.Algebra.Lie.Derivation.Quotient")}`TauCeti.derivationQuotientHom`. -/
theorem envelopingDerivation_mem_stableDerivations_pow (D : LieDerivation R L L) (I : Ideal U)
    [I.IsTwoSided] (h : ∀ x : L, _root_.UniversalEnvelopingAlgebra.ι R (D x) ∈ I) (n : ℕ) :
    envelopingDerivation R L D ∈ stableDerivations R ((I ^ n).restrictScalars R) :=
  mem_stableDerivations_pow_of_range_le R
    ((envelopingDerivation_range_le_iff R L D I).2 h) n

/-! ### Functoriality in the derivation -/

-- Each of the three identities is an equality of derivations of `U(L)`, so `derivation_ext`
-- reduces it to the corresponding identity of Lie derivations of `L`, read off the extension
-- property.
/-- *Lifting a Lie derivation to the enveloping algebra is a homomorphism of Lie algebras.* -/
noncomputable def envelopingDerivationHom :
    LieDerivation R L L →ₗ⁅R⁆ derivationLieAlgebra R U where
  toFun := envelopingDerivation R L
  map_add' D E := by
    refine derivation_ext R L fun x => ?_
    rw [envelopingDerivation_ι, AddMemClass.coe_add, LinearMap.add_apply,
      envelopingDerivation_ι, envelopingDerivation_ι, LieDerivation.add_apply, map_add]
  map_smul' r D := by
    refine derivation_ext R L fun x => ?_
    rw [RingHom.id_apply, envelopingDerivation_ι, SetLike.val_smul_of_tower,
      LinearMap.smul_apply, envelopingDerivation_ι, LieDerivation.smul_apply, map_smul]
  map_lie' := by
    intro D E
    refine derivation_ext R L fun x => ?_
    rw [envelopingDerivation_ι, LieSubalgebra.coe_bracket, Ring.lie_def,
      LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      envelopingDerivation_ι, envelopingDerivation_ι, envelopingDerivation_ι,
      envelopingDerivation_ι, LieDerivation.lie_apply, map_sub]

@[simp]
theorem envelopingDerivationHom_apply (D : LieDerivation R L L) :
    envelopingDerivationHom R L D = envelopingDerivation R L D :=
  (rfl)

/-! ### Naturality -/

/-- *Naturality of the extension*: a homomorphism of Lie algebras $`f : L \to L'` intertwining
{lean}`D` with {lean}`E` induces an algebra homomorphism $`U(L) \to U(L')` intertwining $`D^{U}`
with $`E^{U}`. Both sides are additive and multiplicative in the same way, so the identity is read
off the extension property on the canonical generators. -/
theorem map_envelopingDerivation {L' : Type w} [LieRing L'] [LieAlgebra R L']
    (f : L →ₗ⁅R⁆ L') (D : LieDerivation R L L) (E : LieDerivation R L' L')
    (hf : ∀ x : L, f (D x) = E (f x)) (a : U) :
    map R f ((envelopingDerivation R L D : Module.End R U) a)
      = (envelopingDerivation R L' E :
          Module.End R (_root_.UniversalEnvelopingAlgebra R L')) (map R f a) := by
  induction a using induction_ι R L with
  | ι x => rw [envelopingDerivation_ι, map_ι, map_ι, envelopingDerivation_ι, hf]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, derivationLieAlgebra.apply_one_eq_zero,
      smul_zero, map_zero, map_smul, map_one, map_smul,
      derivationLieAlgebra.apply_one_eq_zero, smul_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul a b ha hb =>
    rw [derivationLieAlgebra.leibniz, map_add, map_mul, map_mul, ha, hb, map_mul,
      derivationLieAlgebra.leibniz]

/-! ### Inner derivations -/

/-- *The extension of an inner derivation is inner*: the derivation of $`U(L)` extending
$`y \mapsto [y, x]` is the negative of the inner derivation of $`U(L)` at the corresponding
canonical generator. The sign is the one by which the two conventions differ: Mathlib's
{name}`LieDerivation.inner` is the right commutator $`[-, x]` and {name}`TauCeti.innerDerivation` is
the left commutator $`[\iota(x), -]`. So the adjoint action of {lean}`L` on itself is carried to the
adjoint action of $`U(L)` on itself, and the extension is not merely some derivation agreeing with
$`D` on the generators. -/
theorem envelopingDerivation_inner (x : L) :
    envelopingDerivation R L (LieDerivation.inner R L L x)
      = -innerDerivation R (_root_.UniversalEnvelopingAlgebra.ι R x) := by
  refine derivation_ext R L fun y => ?_
  rw [envelopingDerivation_ι, NegMemClass.coe_neg, LinearMap.neg_apply,
    coe_innerDerivation, LieAlgebra.ad_apply, LieDerivation.inner_apply_apply, LieHom.map_lie]
  exact (lie_skew _ _).symm

/-- The pointwise form of {name}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_inner`: the
derivation of $`U(L)` extending $`y \mapsto [y, x]` is $`a \mapsto [a, \iota(x)]`. -/
theorem envelopingDerivation_inner_apply (x : L) (a : U) :
    (envelopingDerivation R L (LieDerivation.inner R L L x) : Module.End R U) a
      = ⁅a, _root_.UniversalEnvelopingAlgebra.ι R x⁆ := by
  rw [envelopingDerivation_inner, NegMemClass.coe_neg, LinearMap.neg_apply, coe_innerDerivation,
    LieAlgebra.ad_apply]
  exact lie_skew a (_root_.UniversalEnvelopingAlgebra.ι R x)

end UniversalEnvelopingAlgebra

end TauCeti
