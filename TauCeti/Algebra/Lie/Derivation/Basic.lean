/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.RingTheory.Derivation.Lie
import TauCeti.Algebra.Lie.AdjointAction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations of a non-associative algebra

A *derivation* of an algebra $`A` is a linear map $`D` obeying the Leibniz rule
$`D(x \cdot y) = D(x) \cdot y + x \cdot D(y)`. Nothing in that rule asks the multiplication to be
associative, commutative or unital, and the derivations of any algebra are closed under the
commutator $`[D, E] = D \circ E - E \circ D`, so they always form a Lie algebra
$`\operatorname{Der} A`. Mathlib has this construction twice over, but only in special cases:
{name}`Derivation` (over $`R`, from $`A` to $`M`) needs $`A` commutative and associative, and
{name}`LieDerivation` (over $`R`, from $`L` to $`M`) needs the multiplication to be a Lie bracket.
Two of the exceptional Lie algebras are derivation algebras of algebras of neither kind --
$`G_2 = \operatorname{Der} \mathbb{O}` for the octonions
({name (scope := "TauCeti.Algebra.Octonion.Basic")}`TauCeti.Octonion`) and
$`F_4 = \operatorname{Der} H_3(\mathbb{O})` for the Albert algebra -- so this file builds
$`\operatorname{Der} A` for an arbitrary non-unital non-associative algebra, and records that both
Mathlib constructions are instances of it.

## Main definitions

* {forward}`TauCeti.derivationLieAlgebra` (for $`R` and $`A`): the derivations of $`A`, as a Lie
  subalgebra of $`\operatorname{End}_R(A)`.
* {forward}`TauCeti.innerDerivation`: for an associative algebra, the inner derivations
  $`z \mapsto [z, -]`, as a homomorphism of Lie algebras over $`R` from $`A` to
  $`\operatorname{Der} A`.
* {forward}`TauCeti.stableDerivations`: the Lie subalgebra of derivations preserving a fixed
  submodule.
* {forward}`TauCeti.stableDerivations.lieSubmodule`: that submodule, as a Lie module over the
  derivations preserving it.
* {forward}`TauCeti.derivationLieAlgebraCongr`: an isomorphism of algebras induces an isomorphism of
  their derivation Lie algebras, by conjugation.

## Main results

* {forward}`TauCeti.derivationLieAlgebra.leibniz`: the Leibniz rule, and its operator form
  {forward}`TauCeti.derivationLieAlgebra.lie_mulLeft`: $`[D, L_a] = L_{D(a)}`;
  {forward}`TauCeti.derivationLieAlgebra.apply_one_eq_zero`: a derivation of a unital algebra kills
  the unit; and {forward}`TauCeti.derivationLieAlgebra.apply_mul_eq_zero`: its constants are closed
  under multiplication.
* {forward}`TauCeti.ad_mem_derivationLieAlgebra_commutatorRing`: the adjoint action of a Lie algebra
  is by derivations -- the Jacobi identity in Leibniz form; and
  {forward}`TauCeti.ad_mem_derivationLieAlgebra`: the same for the commutator of an associative
  algebra.
* {forward}`TauCeti.lie_innerDerivation`: the bracket $`[D, \operatorname{ad}(z)]` of a derivation
  with an inner derivation is the inner derivation $`\operatorname{ad}(D(z))`.
* {forward}`TauCeti.derivationEquivDerivationLieAlgebra`: for a commutative associative algebra,
  $`\operatorname{Der} A` is Mathlib's {name}`Derivation` over $`R` from $`A` to $`A` with its Lie
  structure.
* {forward}`TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation`: for a Lie algebra $`L`,
  the derivations of the underlying non-associative algebra {forward_lean}`CommutatorRing L` are
  Mathlib's {name}`LieDerivation` over $`R` from $`L` to $`L`.

## Implementation notes

$`\operatorname{Der} A` is a _bundled Lie subalgebra_ of $`\operatorname{End}_R(A)` rather than a
fresh carrier type with hand-built instances: the {name}`LieRing` and {forward_lean}`LieAlgebra R`
structures, the {forward_lean}`Module R`-structure, the action of $`\operatorname{Der} A` on $`A` as
a Lie module, and the lattice API then all come from Mathlib's {name}`LieSubalgebra`, and the only
thing left to prove is that the commutator of two derivations is a derivation. This is also why the
base is a {name}`CommRing` and $`A` a {name}`NonUnitalNonAssocRing`: a Lie ring is an additive
_group_, so the semiring-level hypotheses under which the Leibniz rule still makes sense do not
suffice to make $`\operatorname{Der} A` one.

The Leibniz rule is preserved by sums and by scalar multiples because the multiplication of $`A` is
$`R`-bilinear, and by the commutator because the mixed terms $`D(x) \cdot E(y)` and
$`E(x) \cdot D(y)` occur in the expansions of both $`D(E(x \cdot y))` and $`E(D(x \cdot y))` and
cancel on subtraction. The remaining terms give the Leibniz rule for $`[D, E]`.

The Lie bracket of $`\operatorname{End}_R(A)` is the ring commutator, which Mathlib deliberately
keeps out of the global instance set ({name}`LieRing.ofAssociativeRing`) because it clashes with the
module action; it is a local instance here, exactly as in
{module}`Mathlib.Algebra.Lie.OfAssociative`. A file consuming
{forward (full := TauCeti.derivationLieAlgebra)}`derivationLieAlgebra` needs the same
{lit}`attribute [local instance 100] LieRing.ofAssociativeRing` line in order to _state_ facts about
{name}`Module.End` of $`A` over $`R` as a Lie algebra, but not in order to use the carrier type of
{forward (full := TauCeti.derivationLieAlgebra)}`derivationLieAlgebra` for $`R` and $`A`, whose own
Lie structure is carried by the subalgebra.

The simp-normal form of the action of a derivation is the application $`D(x)` of the underlying
linear map: Mathlib's {name}`LieSubalgebra.coe_bracket_of_module` and {name}`Module.End.lie_apply`
already rewrite the Lie bracket $`[D, x]` into it, and those two lemmas together with
{name}`LieHom.lie_apply` likewise evaluate the commutator $`[D, E]` of two derivations, so no lemma
of this file needs to say so.

The lemmas
{forward (full := TauCeti.derivationEquivDerivationLieAlgebra_apply)}`derivationEquivDerivationLieAlgebra_apply`,
{forward (full := TauCeti.derivationEquivDerivationLieAlgebra_symm_apply)}`derivationEquivDerivationLieAlgebra_symm_apply`,
{forward (full := TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation_apply)}`derivationLieAlgebraCommutatorRingEquivLieDerivation_apply`
and
{forward (full := TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation_symm_apply)}`derivationLieAlgebraCommutatorRingEquivLieDerivation_symm_apply`
about
{forward (full := TauCeti.derivationEquivDerivationLieAlgebra)}`derivationEquivDerivationLieAlgebra`
and
{forward (full := TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation)}`derivationLieAlgebraCommutatorRingEquivLieDerivation`
are proved by {name}`rfl`, and no rewriting lemma could replace it: those two equivalences are
_defined_ to be the identity on the underlying linear map, so the right-hand side of each lemma is
literally the {name (full := AddHom.toFun)}`toFun`/{name (full := LieEquiv.invFun)}`invFun` field of
the structure instance just above it. Mathlib proves the same shape the same way
({name}`LieEquiv.ofSubalgebras_apply`, {name}`LinearEquiv.lieConj_apply`). The point of stating them
is precisely that no _consumer_ then has to unfold the definition. The parentheses in {lean}`(rfl)`
are the module system's: the definitions' bodies are not {attr}`@[expose]`d, so a bare {name}`rfl`
-- whose proof term is exported -- fails with "not a definitional equality", while the parenthesised
form elaborates inside this module, where the bodies are visible. By contrast
{forward (full := TauCeti.derivationLieAlgebraCongr)}`derivationLieAlgebraCongr` is _not_ the
identity but a composite of {name}`LieEquiv.ofSubalgebras` and {name}`LinearEquiv.lieConj`, so its
two lemmas are proved from those constructions' own lemmas ({name}`LieEquiv.ofSubalgebras_apply`,
{name}`LieEquiv.ofSubalgebras_symm_apply` and {name}`LinearEquiv.lieConj_apply`) rather than by
unfolding.

## References

* N. Jacobson, _Lie Algebras_ (1962), Chapter I, §2, and Chapter VII.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section Defs

variable (R : Type u) (A : Type v) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- *The derivation Lie algebra* $`\operatorname{Der} A` of a non-unital non-associative
{lean}`R`-algebra {lean}`A`: the {lean}`R`-linear maps $`D : A \to A` satisfying the Leibniz rule
$`D(x \cdot y) = D(x) \cdot y + x \cdot D(y)`, a Lie subalgebra of {lean}`Module.End R A` under the
commutator bracket. -/
def derivationLieAlgebra : LieSubalgebra R (Module.End R A) where
  carrier := {D | ∀ x y : A, D (x * y) = D x * y + x * D y}
  add_mem' hD hE x y := by
    simp only [LinearMap.add_apply, hD x y, hE x y, add_mul, mul_add]
    abel
  zero_mem' x y := by simp
  smul_mem' r _ hD x y := by
    simp only [LinearMap.smul_apply, hD x y, smul_add, smul_mul_assoc, mul_smul_comm]
  lie_mem' hD hE x y := by
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, hE x y, hD x y, map_add,
      hD _ y, hD x _, hE _ y, hE x _, sub_mul, mul_sub]
    abel

variable {R A}

@[simp]
theorem mem_derivationLieAlgebra {D : Module.End R A} :
    D ∈ derivationLieAlgebra R A ↔ ∀ x y : A, D (x * y) = D x * y + x * D y :=
  Iff.rfl

namespace derivationLieAlgebra

/-- *The Leibniz rule*: a derivation differentiates each factor of a product. -/
@[simp]
theorem leibniz (D : derivationLieAlgebra R A) (x y : A) :
    (D : Module.End R A) (x * y)
      = (D : Module.End R A) x * y + x * (D : Module.End R A) y :=
  D.property x y

/-- The commutator of a derivation with left multiplication is left multiplication by its value. -/
theorem lie_mulLeft (D : derivationLieAlgebra R A) (a : A) :
    ⁅(D : Module.End R A), LinearMap.mulLeft R a⁆ =
      LinearMap.mulLeft R ((D : Module.End R A) a) := by
  ext b
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply, leibniz, add_sub_cancel_right]

/-- *The constants of a derivation are closed under multiplication*: if {lean}`D` kills {lean}`x`
and {lean}`y` then it kills $`x \cdot y`. Together with linearity this says that the kernel of a
derivation is an {lean}`R`-submodule of {lean}`A` closed under multiplication -- a subalgebra where
{lean}`A` is unital and associative enough for {name}`Subalgebra` to be available. -/
theorem apply_mul_eq_zero {D : derivationLieAlgebra R A} {x y : A}
    (hx : (D : Module.End R A) x = 0) (hy : (D : Module.End R A) y = 0) :
    (D : Module.End R A) (x * y) = 0 := by
  rw [leibniz, hx, hy, zero_mul, mul_zero, add_zero]

/-- A derivation is determined by its values. -/
@[ext]
theorem ext {D E : derivationLieAlgebra R A}
    (h : ∀ x : A, (D : Module.End R A) x = (E : Module.End R A) x) : D = E :=
  Subtype.ext (LinearMap.ext h)

end derivationLieAlgebra

end Defs

section Stabilizer

variable (R : Type u) {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The derivations of {lean}`A` that preserve the submodule {lean}`S`, as a Lie subalgebra of
$`\operatorname{Der}(A)`. -/
-- Closure under the Lie bracket holds because the commutator of two endomorphisms preserving a
-- submodule again preserves that submodule.
def stableDerivations (S : Submodule R A) : LieSubalgebra R (derivationLieAlgebra R A) where
  carrier := {D | ∀ x ∈ S, (D : Module.End R A) x ∈ S}
  zero_mem' _ _ := S.zero_mem
  add_mem' hD hE x hx := S.add_mem (hD x hx) (hE x hx)
  smul_mem' r D hD x hx := S.smul_mem r (hD x hx)
  lie_mem' := by
    intro D E hD hE x hx
    -- The nested Lie-subalgebra coercions hide that this bracket is the commutator of
    -- endomorphisms.
    change (D : Module.End R A) ((E : Module.End R A) x) -
      (E : Module.End R A) ((D : Module.End R A) x) ∈ S
    exact S.sub_mem (hD _ (hE x hx)) (hE _ (hD x hx))

/-- Membership in {lean}`stableDerivations R S` means pointwise preservation of {lean}`S`. -/
@[simp]
theorem mem_stableDerivations (S : Submodule R A) (D : derivationLieAlgebra R A) :
    D ∈ stableDerivations R S ↔ ∀ x ∈ S, (D : Module.End R A) x ∈ S :=
  Iff.rfl

/-- The submodule {lean}`S`, as a Lie submodule of {lean}`A` over the derivations preserving it.
Through this Lie submodule, Mathlib equips the quotient $`A / S` with its action by stable
derivations. -/
-- `@[expose]` is mandated by the compiler, not an optional leak of the body: the quotient type
-- `A ⧸ lieSubmodule R S` is the type `A ⧸ S` only after the `toSubmodule` field is unfolded, and
-- an exported statement may unfold only exposed definitions.  Without it, any downstream statement
-- reading the quotient action as an endomorphism of `A ⧸ S` -- `TauCeti.derivationQuotientHom`,
-- say -- fails to elaborate.
@[expose]
def stableDerivations.lieSubmodule (S : Submodule R A) :
    LieSubmodule R (stableDerivations R S) A where
  toSubmodule := S
  lie_mem {D x} hx := (mem_stableDerivations R S D).mp D.property x hx

/-- The underlying submodule of {lean}`stableDerivations.lieSubmodule R S` is {lean}`S`. -/
@[simp]
theorem stableDerivations.coe_lieSubmodule (S : Submodule R A) :
    (stableDerivations.lieSubmodule R S : Submodule R A) = S :=
  rfl

/-- Membership in {lean}`stableDerivations.lieSubmodule R S` is membership in {lean}`S`. -/
@[simp]
theorem stableDerivations.mem_lieSubmodule (S : Submodule R A) (x : A) :
    x ∈ stableDerivations.lieSubmodule R S ↔ x ∈ S :=
  Iff.rfl

/-- A derivation preserving two submodules preserves their intersection. -/
theorem mem_stableDerivations_inf {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (S T : Submodule R A) (D : TauCeti.derivationLieAlgebra R A)
    (hS : D ∈ TauCeti.stableDerivations R S) (hT : D ∈ TauCeti.stableDerivations R T) :
    D ∈ TauCeti.stableDerivations R (S ⊓ T) := by
  rw [TauCeti.mem_stableDerivations]
  intro x hx
  rw [Submodule.mem_inf] at hx ⊢
  exact ⟨hS x hx.1, hT x hx.2⟩

/-- A derivation preserving every submodule in a family preserves their intersection. -/
theorem mem_stableDerivations_iInf {R A ι : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (S : ι → Submodule R A) (D : TauCeti.derivationLieAlgebra R A)
    (hS : ∀ i, D ∈ TauCeti.stableDerivations R (S i)) :
    D ∈ TauCeti.stableDerivations R (⨅ i, S i) := by
  rw [mem_stableDerivations]
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro i
  exact (mem_stableDerivations R (S i) D).1 (hS i) x (hx i)

end Stabilizer

section Unital

variable {R : Type u} {A : Type v} [CommRing R] [NonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- *A derivation of a unital algebra kills the unit*: $`1 = 1 \cdot 1` forces
$`D(1) = D(1) + D(1)`. Only unitality is used, not associativity. -/
@[simp]
theorem derivationLieAlgebra.apply_one_eq_zero (D : derivationLieAlgebra R A) :
    (D : Module.End R A) 1 = 0 := by
  simpa using derivationLieAlgebra.leibniz D 1 1

end Unital

section Associative

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- *The commutator of an associative algebra acts by derivations*:
$`\operatorname{ad}(z) : a \mapsto [z, a]` obeys the Leibniz rule, which for the commutator bracket
is the associativity of the multiplication. -/
theorem ad_mem_derivationLieAlgebra (z : A) :
    LieAlgebra.ad R A z ∈ derivationLieAlgebra R A := by
  refine mem_derivationLieAlgebra.2 fun a b => ?_
  simp only [LieAlgebra.ad_apply, Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

/-- *The inner derivations* of an associative algebra {lean}`A`: the assignment $`z \mapsto [z, -]`,
as a homomorphism of Lie algebras from {lean}`A` under its commutator bracket to
$`\operatorname{Der} A`. It is the adjoint action {name}`LieAlgebra.ad` with its codomain cut down
to the derivations. -/
def innerDerivation : A →ₗ⁅R⁆ derivationLieAlgebra R A where
  toFun z := ⟨LieAlgebra.ad R A z, ad_mem_derivationLieAlgebra R z⟩
  map_add' z w := Subtype.ext (map_add (LieAlgebra.ad R A) z w)
  map_smul' r z := Subtype.ext (map_smul (LieAlgebra.ad R A) r z)
  map_lie' {z w} := Subtype.ext <| by
    rw [LieSubalgebra.coe_bracket]
    exact LieHom.map_lie (LieAlgebra.ad R A) z w

@[simp]
theorem coe_innerDerivation (z : A) :
    (innerDerivation R z : Module.End R A) = LieAlgebra.ad R A z :=
  (rfl)

/-- A central element induces the zero inner derivation. -/
theorem innerDerivation_eq_zero_of_mem_center {z : A} (hz : z ∈ Subalgebra.center R A) :
    innerDerivation R z = 0 := by
  ext a
  simp [coe_innerDerivation, (TauCeti.LieAlgebra.ad_eq_zero_iff_mem_center (R := R) z).mpr hz]

/-- *The bracket of a derivation with an inner derivation is inner*:
$`[D, \operatorname{ad}(z)] = \operatorname{ad}(D(z))`. This is the identity making the image of
{name}`innerDerivation` an ideal of $`\operatorname{Der} A`. It is the associative-algebra analogue
of Mathlib's
{name (scope := "Mathlib.Algebra.Lie.AdjointAction.Derivation")}`LieDerivation.lie_der_ad_eq_ad_der`.
-/
theorem lie_innerDerivation (D : derivationLieAlgebra R A) (z : A) :
    ⁅D, innerDerivation R z⁆ = innerDerivation R ((D : Module.End R A) z) := by
  ext a
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    coe_innerDerivation, LieAlgebra.ad_apply, map_sub, derivationLieAlgebra.leibniz]
  abel

variable {R} in
/-- *A derivation kills the scalars*: it vanishes on the image of {name}`algebraMap`. This is the
analogue of Mathlib's {name}`Derivation.map_algebraMap`. -/
@[simp]
theorem derivationLieAlgebra.map_algebraMap (D : derivationLieAlgebra R A) (r : R) :
    (D : Module.End R A) (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, derivationLieAlgebra.apply_one_eq_zero, smul_zero]

end Associative

section Congr

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- Conjugation by a multiplicative linear equivalence preserves and reflects the derivation
property. The multiplicativity condition is unbundled because Mathlib has no equivalence type for
non-unital non-associative algebras. -/
theorem lieConj_mem_derivationLieAlgebra_iff {e : A ≃ₗ[R] B}
    (he : ∀ x y : A, e (x * y) = e x * e y) {D : Module.End R A} :
    e.lieConj D ∈ derivationLieAlgebra R B ↔ D ∈ derivationLieAlgebra R A := by
  rw [mem_derivationLieAlgebra, mem_derivationLieAlgebra, e.surjective.forall₂]
  simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, ← he,
    LinearEquiv.symm_apply_apply, ← map_add, e.injective.eq_iff]

/-- *Derivation algebras are transported along isomorphisms of algebras.* A multiplicative
{lean}`R`-linear equivalence {lean}`e : A ≃ₗ[R] B` conjugates derivations of {lean}`A` to
derivations of {lean}`B`, and the resulting map is an isomorphism of Lie algebras. This is the tool
that transports $`\operatorname{Der}` between two models of the same algebra -- two constructions of
the split octonions, say. -/
def derivationLieAlgebraCongr (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) :
    derivationLieAlgebra R A ≃ₗ⁅R⁆ derivationLieAlgebra R B :=
  LieEquiv.ofSubalgebras _ _ e.lieConj <| by
    refine SetLike.ext fun D => ?_
    obtain ⟨D, rfl⟩ := e.lieConj.surjective D
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EquivLike.apply_eq_iff_eq,
      exists_eq_right, lieConj_mem_derivationLieAlgebra_iff he]

@[simp]
theorem derivationLieAlgebraCongr_apply (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y)
    (D : derivationLieAlgebra R A) (x : B) :
    (derivationLieAlgebraCongr e he D : Module.End R B) x
      = e ((D : Module.End R A) (e.symm x)) := by
  simp only [derivationLieAlgebraCongr, LieEquiv.ofSubalgebras_apply, LinearEquiv.lieConj_apply,
    LinearEquiv.conj_apply_apply]

@[simp]
theorem derivationLieAlgebraCongr_symm_apply (e : A ≃ₗ[R] B)
    (he : ∀ x y : A, e (x * y) = e x * e y) (D : derivationLieAlgebra R B) (x : A) :
    ((derivationLieAlgebraCongr e he).symm D : Module.End R A) x
      = e.symm ((D : Module.End R B) (e x)) := by
  simp only [derivationLieAlgebraCongr, LieEquiv.ofSubalgebras_symm_apply,
    LinearEquiv.lieConj_symm, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm]

end Congr

section Commutative

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- *Mathlib's {lean}`Derivation R A A` is $`\operatorname{Der} A`.* For a commutative associative
algebra the two Leibniz rules $`D(x \cdot y) = D(x) \cdot y + x \cdot D(y)` and
$`D(x \cdot y) = x \cdot D(y) + y \cdot D(x)` say the same thing, and both Lie structures are the
commutator of {lean}`Module.End R A`, so the identity on underlying linear maps is an isomorphism of
Lie algebras. -/
def derivationEquivDerivationLieAlgebra : Derivation R A A ≃ₗ⁅R⁆ derivationLieAlgebra R A where
  toFun D := ⟨(D : A →ₗ[R] A), fun x y => by
    simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
    ring⟩
  invFun D := Derivation.mk' (D : Module.End R A) fun x y => by
    rw [D.property x y]
    simp only [smul_eq_mul]
    ring
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

-- `(rfl)` here and below is the whole content of the lemma: `derivationEquivDerivationLieAlgebra`
-- keeps the underlying linear map, so the right-hand side *is* its `toFun`/`invFun` field.  See the
-- implementation notes for why the parentheses are needed.
@[simp]
theorem derivationEquivDerivationLieAlgebra_apply (D : Derivation R A A) (x : A) :
    (derivationEquivDerivationLieAlgebra D : Module.End R A) x = D x :=
  (rfl)

@[simp]
theorem derivationEquivDerivationLieAlgebra_symm_apply (D : derivationLieAlgebra R A) (x : A) :
    derivationEquivDerivationLieAlgebra.symm D x = (D : Module.End R A) x :=
  (rfl)

end Commutative

section Lie

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The two spellings of the Leibniz rule on a Lie ring agree: the symmetric form
$`[D(x), y] + [x, D(y)]` that {name}`derivationLieAlgebra` inherits from the multiplication of
{lean}`CommutatorRing L`, and the form $`[x, D(y)] - [y, D(x)]` that {name}`LieDerivation` is stated
with because a Lie algebra carries no right action. They differ by skew symmetry alone, so neither
linearity of {lean}`D` nor the base ring plays any part. -/
theorem leibniz_add_iff_leibniz_sub {D : L → L} :
    (∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) ↔
      ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆ := by
  have key : ∀ x y : L, ⁅D x, y⁆ = -⁅y, D x⁆ := fun x y => (lie_skew (D x) y).symm
  constructor <;> intro h x y <;> rw [h x y, key x y] <;> abel

/-- *Membership in $`\operatorname{Der}(\operatorname{CommutatorRing}(L))` is exactly the defining
condition of a {lean}`LieDerivation R L L`.* Regarding a Lie algebra as a non-associative algebra
with $`x * y = [x, y]` turns the defining condition of {name}`derivationLieAlgebra` into
$`D([x, y]) = [D(x), y] + [x, D(y)]`, which {name}`TauCeti.leibniz_add_iff_leibniz_sub` rewrites
into the skew form. -/
@[simp]
theorem mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub {D : Module.End R L} :
    D ∈ derivationLieAlgebra R (CommutatorRing L) ↔
      ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆ :=
  mem_derivationLieAlgebra.trans leibniz_add_iff_leibniz_sub

/-- *The adjoint action is by derivations*: $`\operatorname{ad}(x)` lies in
$`\operatorname{Der}(\operatorname{CommutatorRing}(L))`, which is exactly the Jacobi identity in
Leibniz form. -/
theorem ad_mem_derivationLieAlgebra_commutatorRing (x : L) :
    LieAlgebra.ad R L x ∈ derivationLieAlgebra R (CommutatorRing L) :=
  mem_derivationLieAlgebra.mpr fun (y z : L) => leibniz_lie x y z

/-- *Mathlib's {lean}`LieDerivation R L L` is
$`\operatorname{Der}(\operatorname{CommutatorRing}(L))`.* For the non-associative algebra underlying
a Lie algebra the two Leibniz rules agree by
{name}`TauCeti.mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub`, and both Lie
structures are the commutator of the endomorphism ring, so the identity on underlying linear maps is
an isomorphism of Lie algebras. -/
def derivationLieAlgebraCommutatorRingEquivLieDerivation :
    derivationLieAlgebra R (CommutatorRing L) ≃ₗ⁅R⁆ LieDerivation R L L where
  toFun D := ⟨D.val, mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub.mp D.property⟩
  invFun D := ⟨(D : L →ₗ[R] L),
    mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub.mpr fun x y =>
      D.apply_lie_eq_sub x y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

-- As above, `(rfl)` is the whole content: this equivalence too keeps the underlying linear map.
@[simp]
theorem derivationLieAlgebraCommutatorRingEquivLieDerivation_apply
    (D : derivationLieAlgebra R (CommutatorRing L)) (x : L) :
    derivationLieAlgebraCommutatorRingEquivLieDerivation D x = D.val x :=
  (rfl)

@[simp]
theorem derivationLieAlgebraCommutatorRingEquivLieDerivation_symm_apply
    (D : LieDerivation R L L) (x : L) :
    (derivationLieAlgebraCommutatorRingEquivLieDerivation.symm D).val x = D x :=
  (rfl)

end Lie

end TauCeti
