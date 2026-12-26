/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.TensorProduct.Free
-- Public, because the compiled definition `Representation.periodAction` uses
-- `LinearMap.baseChangeₛₗ`.
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import TauCeti.RepresentationTheory.PeriodRing.Regular
public import TauCeti.RepresentationTheory.RestrictScalars
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.TensorProduct.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Fontaine's period invariants and the comparison map

Let $`\rho` be a representation of a group $`G` on a vector space $`V` over a field $`F`, and let
$`G` act on a commutative $`F`-algebra $`B` by $`F`-algebra automorphisms. Then $`G` acts diagonally
on $`B \otimes_{F} V`, by $`b \otimes v \mapsto (g \cdot b) \otimes \rho g v`; this action is
semilinear over $`B`. Its invariants

$`D_B(V) = (B \otimes_{F} V)^G`

form a module over every ring $`E` of $`G`-invariant scalars of $`B`, and there is a natural
$`B`-linear comparison map

$`\alpha_V : B \otimes_{E} D_B(V) \to B \otimes_{F} V, b \otimes x \mapsto b \cdot x`.

When $`B` is a regular period ring with field of invariants $`E`, Fontaine's basic theorem says that
$`\alpha_V` is injective and $`\dim_E D_B(V) \le \dim_F V`, with equality exactly when $`\alpha_V`
is an isomorphism. The representations for which equality holds are the $`B`-admissible ones: for
$`B = B_{\mathrm{dR}}`, $`B_{\mathrm{cris}}`, $`B_{\mathrm{st}}` and $`B_{\mathrm{HT}}` these are
the de Rham, crystalline, semistable and Hodge–Tate representations.

Injectivity uses only that the invariants of the fraction field of $`B` are $`E`
({name}`LinearIndependent.of_invariant`). The converse direction of the dimension criterion uses the
second condition of regularity: the determinant of the matrix of $`\alpha_V` in bases of $`D_B(V)`
and $`V` spans a $`G`-stable $`F`-line, since $`g` multiplies it by the inverse determinant of
$`\rho g`. It is nonzero because $`\alpha_V` is injective, so it is a unit, and $`\alpha_V` is
bijective.

## Main definitions

* {forward}`Representation.periodAction` applied to $`B`, $`\rho` and $`g`: the diagonal action of
  $`g` on $`B \otimes_{F} V`, a $`B`-semilinear map.
* {forward}`Representation.periodRepresentation` applied to $`B` and $`\rho`: the diagonal action on
  $`B \otimes_{F} V`, packaged as an $`F`-linear representation of $`G`.
* {forward}`Representation.periodInvariants` applied to $`B`, $`E` and $`\rho`: Fontaine's
  $`D_B(V) = (B \otimes_{F} V)^G`, as an $`E`-module.
* {forward}`Representation.periodInvariants.map` applied to $`B`, $`E` and $`f`: functoriality of
  $`D_B` along an intertwining map.
* {forward}`Representation.periodInvariantsLsmul` applied to $`B`, $`E` and $`\rho`: commuting
  coefficient action a ring homomorphism from $`R` to the $`E`-linear endomorphisms of $`D_B(\rho)`
  for an $`R`-representation $`\rho`.
* {forward}`Representation.periodComparison` applied to $`B`, $`E` and $`\rho`: the comparison map
  $`B \otimes_{E} D_B(V) \to B \otimes_{F} V`.

## Main results

* {forward}`Representation.range_periodComparison`,
  {forward}`Representation.periodComparison_surjective_iff_span_eq_top`: the range of the comparison
  map is the $`B`-span of $`D_B(V)`.
* {forward}`Representation.periodComparison_surjective_trivial`: the comparison map is surjective
  for the trivial representation.
* {forward}`Representation.periodAction_smul`: the diagonal action is $`B`-semilinear along the
  action of $`G` on $`B`; in particular ({forward}`Representation.periodAction_smul_of_smul_eq`) the
  diagonal action {forward}`Representation.periodAction` of $`g` for $`\rho` over $`B` commutes with
  multiplication by an element of $`B` fixed by $`g`.
* {forward}`Representation.periodAction_baseChange` and
  {forward}`Representation.periodAction_liftBaseChange`: base change of an intertwining map or
  equivariant bilinear map commutes with {forward}`Representation.periodAction`.
* {forward}`Representation.periodAction_eq_baseChange_of_smul_eq`,
  {forward}`Representation.baseChange_eq_id_of_periodAction_eq_on_spanning`: an element acting
  trivially on $`B` acts by the base change {name}`LinearMap.baseChange` of $`\rho(g)` to $`B`,
  which equals {name}`LinearMap.id` when it fixes a $`B`-spanning set.
* {forward}`Representation.periodInvariants.map_injective`: $`D_B` preserves injectivity of
  intertwining maps.
* {forward}`Representation.linearIndependent_coe_periodInvariants`: elements of $`D_B(V)` that are
  independent over $`E` are independent over $`B` in $`B \otimes_{F} V`.
* {forward}`Representation.periodComparison_injective`: the comparison map is injective.
* {forward}`Representation.rank_periodInvariants_le`,
  {forward}`Representation.finrank_periodInvariants_le`,
  {forward}`Representation.finrank_periodInvariants_eq_of_periodComparison_bijective`:
  $`\dim_E D_B(V) \le \dim_F V`, with equality whenever the comparison map is bijective.
* {forward}`Representation.periodComparison_bijective_iff`: for finite-dimensional $`V`, the
  comparison map is bijective if and only if $`\dim_E D_B(V) = \dim_F V`.
* {forward}`Representation.baseChange_comp_periodComparison`: naturality of
  {forward (full := Representation.periodComparison)}`periodComparison` with respect to intertwining
  maps.
* {forward}`Representation.periodComparison_surjective_of_span_eq_top`,
  {forward}`Representation.periodComparison_surjective_of_surjective`: spanning families of
  equivariant maps, in particular equivariant surjections, preserve surjectivity of
  {forward (full := Representation.periodComparison)}`periodComparison`.
* {forward}`Representation.periodComparison_injective_of_retract`,
  {forward}`Representation.periodComparison_bijective_of_retract`: descent of injectivity and
  bijectivity of {forward (full := Representation.periodComparison)}`periodComparison` along
  equivariant retractions.

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009),
  Theorem 5.2.1.
* J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois representations_, Theorem 2.13.

## Provenance

{forward}`Representation.periodAction_liftBaseChange` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicHodge/Crystalline/Basic.lean][Basic] (the source's auxiliary lemma).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Basic.lean
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

universe uB uV

section Monoid

variable {F G : Type*} (B : Type uB) {V : Type uV} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [AddCommMonoid V] [Module F V]

variable [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]

/-- The diagonal action $`b \otimes v \mapsto (g \cdot b) \otimes \rho g v` of {lean}`g` on
$`B \otimes_{F} V`. It is semilinear over {lean}`B` along the action of {lean}`g` on {lean}`B`. -/
def periodAction (ρ : Representation F G V) (g : G) :
    B ⊗[F] V →ₛₗ[MulSemiringAction.toRingHom G B g] B ⊗[F] V :=
  (ρ g).baseChangeₛₗ (τ := MulSemiringAction.toRingHom G B g) fun r ↦ smul_algebraMap g r

variable {B} (ρ : Representation F G V)

/-- The diagonal action on pure tensors. -/
@[simp]
theorem periodAction_tmul (g : G) (b : B) (v : V) :
    ρ.periodAction B g (b ⊗ₜ v) = (g • b) ⊗ₜ ρ g v :=
  LinearMap.baseChangeₛₗ_tmul ..

-- Not `@[simp]`: `simp` already proves it from `map_smulₛₗ` and
-- `MulSemiringAction.toRingHom_apply`.
/-- The diagonal action is {lean}`B`-semilinear along the action of {lean}`g` on {lean}`B`. -/
theorem periodAction_smul (g : G) (b : B) (x : B ⊗[F] V) :
    ρ.periodAction B g (b • x) = (g • b) • ρ.periodAction B g x :=
  map_smulₛₗ _ b x

/-- Applying {name}`periodAction` is {name}`TensorProduct.map` of the action on {lean}`B` and
{lean}`ρ g`. -/
theorem periodAction_apply (g : G) (x : B ⊗[F] V) :
    ρ.periodAction B g x =
      TensorProduct.map (MulSemiringAction.toAlgHom F B g).toLinearMap (ρ g) x :=
  congrFun (LinearMap.coe_baseChangeₛₗ (τ := MulSemiringAction.toRingHom G B g)
    (MulSemiringAction.toAlgHom F B g).toLinearMap (fun _ ↦ rfl) (ρ g)
    fun r ↦ smul_algebraMap g r) x

/-- The identity acts trivially on $`B \otimes_{F} V`. -/
@[simp]
theorem periodAction_one_apply (x : B ⊗[F] V) : ρ.periodAction B 1 x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp
  | add x y hx hy => simp_all

/-- The diagonal action is an action: $`g \cdot h` acts as {lean}`g` after {lean}`h`. -/
theorem periodAction_mul_apply (g h : G) (x : B ⊗[F] V) :
    ρ.periodAction B (g * h) x = ρ.periodAction B g (ρ.periodAction B h x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [mul_smul]
  | add x y hx hy => simp_all

/-- Base change of an intertwining map commutes with the diagonal period action. -/
theorem periodAction_baseChange {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module F V₁]
    [AddCommMonoid V₂] [Module F V₂] {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (f : ρ₁.IntertwiningMap ρ₂) (g : G) (x : B ⊗[F] V₁) :
    ρ₂.periodAction B g (f.toLinearMap.baseChange B x) =
      f.toLinearMap.baseChange B (ρ₁.periodAction B g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [f.isIntertwining]
  | add x y hx hy => simp [hx, hy]

/-- The {lean}`B`-bilinear scalar extension of a {lean}`G`-equivariant {lean}`F`-bilinear map
{lean}`Φ` is equivariant for the diagonal action {name}`periodAction` over {lean}`B`. -/
theorem periodAction_liftBaseChange {V₁ V₂ V₃ : Type*} [AddCommMonoid V₁] [Module F V₁]
    [AddCommMonoid V₂] [Module F V₂] [AddCommMonoid V₃] [Module F V₃]
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (g : G) (x : B ⊗[F] V₁) (y : B ⊗[F] V₂) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
        (ρ₁.periodAction B g x) (ρ₂.periodAction B g y) =
      ρ₃.periodAction B g ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x y) := by
  simpa only [periodAction_apply] using
    Φ.liftBaseChange_tensorMap (MulSemiringAction.toAlgHom F B g) (ρ₁ g) (ρ₂ g) (ρ₃ g) (hΦ g) x y

/-- If $`g : G` acts trivially on {lean}`B`, then {lean}`ρ.periodAction B g` coincides with the
{lean}`B`-linear base change {lean}`(ρ g).baseChange B`. -/
theorem periodAction_eq_baseChange_of_smul_eq {g : G} (hg : ∀ b : B, g • b = b)
    (x : B ⊗[F] V) :
    ρ.periodAction B g x = (ρ g).baseChange B x := by
  have hid : (MulSemiringAction.toAlgHom F B g).toLinearMap = LinearMap.id :=
    LinearMap.ext hg
  rw [periodAction_apply, hid, LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_def]

/-- {lean}`ρ.periodAction B g` commutes with multiplication by an element $`u : B` fixed by
{lean}`g`. -/
theorem periodAction_smul_of_smul_eq {g : G} {u : B} (hu : g • u = u) (x : B ⊗[F] V) :
    ρ.periodAction B g (u • x) = u • ρ.periodAction B g x := by
  rw [periodAction_smul, hu]

/-- If $`g : G` acts trivially on {lean}`B` and fixes a {lean}`B`-spanning subset {lean}`S` of
$`B \otimes_{F} V`, then {lean}`(ρ g).baseChange B = LinearMap.id`. -/
theorem baseChange_eq_id_of_periodAction_eq_on_spanning {g : G} (hg : ∀ b : B, g • b = b)
    {S : Set (B ⊗[F] V)} (hspan : Submodule.span B S = ⊤)
    (hfix : ∀ x ∈ S, ρ.periodAction B g x = x) :
    (ρ g).baseChange B = LinearMap.id := by
  refine LinearMap.ext_on hspan fun x hx ↦ ?_
  rw [← periodAction_eq_baseChange_of_smul_eq ρ hg, hfix x hx, LinearMap.id_apply]

/-- Base change along a representation equivalence {lean}`e : ρ₁.Equiv ρ₂` preserves and reflects
eigenvectors of the diagonal {lean}`G`-action {name}`periodAction` over {lean}`B`. -/
theorem periodAction_eq_smul_iff_of_equiv {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module F V₁]
    [AddCommMonoid V₂] [Module F V₂] {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (e : ρ₁.Equiv ρ₂) (g : G) (c : B) (v : B ⊗[F] V₁) :
    ρ₂.periodAction B g (e.toLinearEquiv.toLinearMap.baseChange B v) =
        c • e.toLinearEquiv.toLinearMap.baseChange B v ↔
      ρ₁.periodAction B g v = c • v := by
  have hact : ρ₂.periodAction B g (e.toLinearEquiv.toLinearMap.baseChange B v) =
      e.toLinearEquiv.toLinearMap.baseChange B (ρ₁.periodAction B g v) :=
    periodAction_baseChange e.toIntertwiningMap g v
  rw [hact, ← map_smul, ← LinearEquiv.coe_baseChange]
  exact (e.toLinearEquiv.baseChange F B V₁ V₂).injective.eq_iff

variable (B) in
/-- The diagonal period action on $`B \otimes_{F} V`, packaged as an {lean}`F`-linear representation
of {lean}`G`. -/
noncomputable def periodRepresentation : Representation F G (B ⊗[F] V) :=
  (Representation.ofDistribMulAction F G B).tprod ρ

/-- The underlying action of {name}`periodRepresentation` is {name}`periodAction`. -/
@[simp]
theorem periodRepresentation_apply (g : G) (x : B ⊗[F] V) :
    ρ.periodRepresentation B g x = ρ.periodAction B g x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [periodRepresentation, periodAction_tmul]
  | add x y hx hy => simp [hx, hy]

/-- {name}`periodRepresentation` is {lean}`B`-semilinear along the action of {lean}`G` on {lean}`B`.
-/
theorem periodRepresentation_smul (g : G) (b : B) (x : B ⊗[F] V) :
    ρ.periodRepresentation B g (b • x) = (g • b) • ρ.periodRepresentation B g x := by
  simp only [periodRepresentation_apply]
  exact (ρ.periodAction B g).map_smulₛₗ b x

section Invariants

variable (B) (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B]
  [SMulCommClass G E B]

/-- *Fontaine's period invariants* $`D_B(V) = (B \otimes_{F} V)^G` of a representation {lean}`V`,
for the diagonal action of {lean}`G` on $`B \otimes_{F} V`. They form a module over every ring
{lean}`E` of {lean}`G`-invariant scalars of {lean}`B`; for a regular period ring, {lean}`E` is its
field of invariants. -/
def periodInvariants : Submodule E (B ⊗[F] V) where
  carrier := {x | ∀ g, ρ.periodAction B g x = x}
  add_mem' hx hy g := by simp [hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' e x hx g := by
    rw [← algebraMap_smul B e x, map_smulₛₗ, MulSemiringAction.toRingHom_apply, smul_algebraMap,
      hx g]

variable {B E} in
/-- A tensor lies in $`D_B(V)` exactly when every $`g` fixes it. -/
@[simp]
theorem mem_periodInvariants_iff {x : B ⊗[F] V} :
    x ∈ ρ.periodInvariants B E ↔ ∀ g, ρ.periodAction B g x = x :=
  Iff.rfl

section Functoriality

variable {V₁ V₂ V₃ : Type*} [AddCommMonoid V₁] [Module F V₁] [AddCommMonoid V₂] [Module F V₂]
  [AddCommMonoid V₃] [Module F V₃] {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
  {ρ₃ : Representation F G V₃}

variable {B E} in
/-- Base change along an intertwining map $`f : \rho_1 \to \rho_2` sends $`D_B(V_1)` into
$`D_B(V_2)`. -/
theorem periodInvariants.baseChange_mem (f : ρ₁.IntertwiningMap ρ₂)
    (x : ρ₁.periodInvariants B E) :
    f.toLinearMap.baseChange B x ∈ ρ₂.periodInvariants B E :=
  (mem_periodInvariants_iff ρ₂).mpr fun g ↦ by
    rw [periodAction_baseChange f, (mem_periodInvariants_iff ρ₁).mp x.prop g]

/-- An intertwining map $`f : \rho_1 \to \rho_2` induces an {lean}`E`-linear map on period
invariants from $`D_B(V_1)` to $`D_B(V_2)` by restricting {lean}`f.toLinearMap.baseChange B`. -/
def periodInvariants.map (f : ρ₁.IntertwiningMap ρ₂) :
    ρ₁.periodInvariants B E →ₗ[E] ρ₂.periodInvariants B E where
  toFun x := ⟨f.toLinearMap.baseChange B x, periodInvariants.baseChange_mem f x⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' e _ := Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← algebraMap_smul B e, map_smul])

variable {B E} in
/-- The coercion of {name}`periodInvariants.map` to $`B \otimes_{F} V_2` is base change along
{lean}`f`. -/
@[simp]
theorem periodInvariants.coe_map (f : ρ₁.IntertwiningMap ρ₂) (x : ρ₁.periodInvariants B E) :
    (periodInvariants.map B E f x : B ⊗[F] V₂) = f.toLinearMap.baseChange B x := by rfl

/-- $`D_B` sends the identity intertwining map to the identity linear map. -/
@[simp]
theorem periodInvariants.map_id :
    periodInvariants.map B E (IntertwiningMap.id ρ) = LinearMap.id := by
  ext x
  simp

/-- $`D_B` preserves composition of intertwining maps. -/
theorem periodInvariants.map_comp (g : ρ₂.IntertwiningMap ρ₃) (f : ρ₁.IntertwiningMap ρ₂) :
    periodInvariants.map B E (g.comp f) =
      (periodInvariants.map B E g).comp (periodInvariants.map B E f) := by
  ext x
  simp [LinearMap.baseChange_comp]

/-- The commuting coefficient action a ring homomorphism from $`R` to the $`E`-linear endomorphisms
of $`D_B(\rho)` obtained by applying {name}`periodInvariants.map` to the scalar multiplication
intertwining maps of an {lean}`R`-representation {lean}`ρ`. -/
def periodInvariantsLsmul {R : Type*} [CommSemiring R] [Algebra F R] [Module R V]
    [IsScalarTower F R V] (ρ : Representation R G V) :
    R →+* Module.End E ((ρ.restrictScalars F).periodInvariants B E) where
  toFun r := periodInvariants.map B E (ρ₁ := ρ.restrictScalars F) (ρ₂ := ρ.restrictScalars F)
    ⟨Algebra.lsmul F F V r, fun g ↦ LinearMap.ext fun v ↦ by simp⟩
  map_one' := LinearMap.ext fun x ↦ Subtype.ext <| by simp [Module.End.one_eq_id]
  map_mul' r₁ r₂ := LinearMap.ext fun x ↦ Subtype.ext <| by
    simp [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_mul]
  map_zero' := LinearMap.ext fun x ↦ Subtype.ext <| by simp
  map_add' r₁ r₂ := LinearMap.ext fun x ↦ Subtype.ext <| by simp

/-- Evaluation of {name}`periodInvariantsLsmul` as an element of $`B \otimes_{F} V`. -/
@[simp]
theorem coe_periodInvariantsLsmul_apply {R : Type*} [CommSemiring R] [Algebra F R] [Module R V]
    [IsScalarTower F R V] (ρ : Representation R G V) (r : R)
    (x : (ρ.restrictScalars F).periodInvariants B E) :
    (ρ.periodInvariantsLsmul B E r x : B ⊗[F] V) = (Algebra.lsmul F F V r).baseChange B x :=
  periodInvariants.coe_map _ x

/-- A representation equivalence {lean}`e : ρ₁.Equiv ρ₂` induces an {lean}`E`-linear equivalence
between the period invariants {lean}`ρ₁.periodInvariants B E` and {lean}`ρ₂.periodInvariants B E`.
-/
def periodInvariantsEquiv (e : ρ₁.Equiv ρ₂) :
    ρ₁.periodInvariants B E ≃ₗ[E] ρ₂.periodInvariants B E :=
  LinearEquiv.ofLinearMap (periodInvariants.map B E e.toIntertwiningMap)
    (periodInvariants.map B E e.symm.toIntertwiningMap)
    (by
      rw [← periodInvariants.map_comp, ← periodInvariants.map_id B E (ρ := ρ₂)]
      congr 1; ext; simp)
    (by
      rw [← periodInvariants.map_comp, ← periodInvariants.map_id B E (ρ := ρ₁)]
      congr 1; ext; simp)

/-- Applying {name}`periodInvariantsEquiv` agrees with {lean}`e.toLinearMap.baseChange B` on
underlying elements of $`B \otimes_{F} V_1`. -/
@[simp]
theorem periodInvariantsEquiv_apply_coe (e : ρ₁.Equiv ρ₂) (x : ρ₁.periodInvariants B E) :
    (periodInvariantsEquiv B E e x : B ⊗[F] V₂) = e.toLinearMap.baseChange B x := by
  simp [periodInvariantsEquiv, periodInvariants.coe_map]

/-- Applying the inverse of {name}`periodInvariantsEquiv` agrees with
{lean}`e.symm.toLinearMap.baseChange B` on underlying elements of $`B \otimes_{F} V_2`. -/
@[simp]
theorem periodInvariantsEquiv_symm_apply_coe (e : ρ₁.Equiv ρ₂) (y : ρ₂.periodInvariants B E) :
    ((periodInvariantsEquiv B E e).symm y : B ⊗[F] V₁) = e.symm.toLinearMap.baseChange B y := by
  simp [periodInvariantsEquiv, periodInvariants.coe_map]

end Functoriality

/-- *Fontaine's comparison map* $`B \otimes_{E} D_B(V) \to B \otimes_{F} V`,
$`b \otimes x \mapsto b \cdot x`. -/
def periodComparison : B ⊗[E] ρ.periodInvariants B E →ₗ[B] B ⊗[F] V :=
  (ρ.periodInvariants B E).subtype.liftBaseChange B

/-- Explicit formula for {name}`periodComparison` as {name}`LinearMap.liftBaseChange` of the
{name}`periodInvariants` inclusion (exported as a theorem because {name}`periodComparison` is not
{attr}`@[expose]` across {tactic}`module` boundaries, so {tactic}`rw [periodComparison]` and
{name}`Representation.periodComparison.eq_1` are unavailable in downstream modules).
-/
theorem periodComparison_def :
    ρ.periodComparison B E = (ρ.periodInvariants B E).subtype.liftBaseChange B := by rfl

variable {B E} in
/-- The comparison map on pure tensors. -/
@[simp]
theorem periodComparison_tmul (b : B) (x : ρ.periodInvariants B E) :
    ρ.periodComparison B E (b ⊗ₜ x) = b • (x : B ⊗[F] V) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

variable {B E} in
/-- The range of {lean}`ρ.periodComparison B E` is the {lean}`B`-span of the period invariants. -/
theorem range_periodComparison :
    LinearMap.range (ρ.periodComparison B E) =
      Submodule.span B (ρ.periodInvariants B E : Set (B ⊗[F] V)) := by
  rw [periodComparison, LinearMap.range_liftBaseChange, Submodule.range_subtype]

/-- Fontaine's comparison map is surjective iff the {lean}`B`-span of $`D_B(V)` is
{lean}`(⊤ : Submodule B (B ⊗[F] V))`. -/
theorem periodComparison_surjective_iff_span_eq_top :
    Function.Surjective (ρ.periodComparison B E) ↔
      Submodule.span B (ρ.periodInvariants B E : Set (B ⊗[F] V)) = ⊤ := by
  rw [← LinearMap.range_eq_top, range_periodComparison]

/-- The trivial representation has surjective period comparison map {name}`periodComparison` over
{lean}`B` and {lean}`E`. -/
theorem periodComparison_surjective_trivial :
    Function.Surjective ((Representation.trivial F G V).periodComparison B E) :=
  LinearMap.surjective_of_one_tmul_mem_range ((Representation.trivial F G V).periodComparison B E)
    fun v ↦ by
    have hv : (1 : B) ⊗ₜ[F] v ∈ (Representation.trivial F G V).periodInvariants B E :=
      (Representation.trivial F G V).mem_periodInvariants_iff.mpr fun g ↦ by simp
    exact ⟨(1 : B) ⊗ₜ ⟨(1 : B) ⊗ₜ v, hv⟩, by simp⟩

variable {B E} in
/-- If Fontaine's comparison map {lean}`ρ.periodComparison B E` is surjective, then any two
{lean}`B`-linear maps out of $`B \otimes_{F} V` that agree on {lean}`ρ.periodInvariants B E` are
equal. -/
theorem ext_of_periodComparison_surjective {W : Type*} [AddCommMonoid W] [Module B W]
    (hsurj : Function.Surjective (ρ.periodComparison B E)) {ψ₁ ψ₂ : B ⊗[F] V →ₗ[B] W}
    (heq : ∀ x : ρ.periodInvariants B E, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := hsurj y
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp [heq x]
  | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]

variable {B E} in
/-- If {lean}`ρ` is globally {lean}`B`-admissible, then any {lean}`B`-linear endomorphism of
$`B \otimes_{F} V` agreeing with {lean}`ρ.periodAction B s` on $`D_B(V)` is the identity. -/
theorem eq_one_of_periodComparison_surjective (s : G)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) {β : Module.End B (B ⊗[F] V)}
    (hβ : ∀ x ∈ ρ.periodInvariants B E, β x = ρ.periodAction B s x) : β = 1 :=
  ρ.ext_of_periodComparison_surjective hsurj fun x ↦ by
    rw [hβ x x.property, (mem_periodInvariants_iff ρ).mp x.property s, one_apply_eq_self]

end Invariants

section ComparisonFunctoriality

variable (B) (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass G E B]
  {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module F V₁] [AddCommMonoid V₂] [Module F V₂]
  {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}

/-- Naturality of {name}`periodComparison` on elements: applying {lean}`f.toLinearMap.baseChange B`
after {name}`periodComparison` equals applying {name}`periodComparison` after
{lean}`(periodInvariants.map B E f).baseChange B`. -/
@[simp]
theorem baseChange_periodComparison_apply (f : ρ₁.IntertwiningMap ρ₂)
    (a : B ⊗[E] ρ₁.periodInvariants B E) :
    f.toLinearMap.baseChange B (ρ₁.periodComparison B E a) =
      ρ₂.periodComparison B E ((periodInvariants.map B E f).baseChange B a) := by
  induction a using TensorProduct.inductionOn with
  | tmul b x => simp [periodComparison_tmul]
  | add x y hx hy => simp [hx, hy]

/-- Naturality of {name}`periodComparison` as a commutative square of {lean}`B`-linear maps. -/
theorem baseChange_comp_periodComparison (f : ρ₁.IntertwiningMap ρ₂) :
    (f.toLinearMap.baseChange B).comp (ρ₁.periodComparison B E) =
      (ρ₂.periodComparison B E).comp ((periodInvariants.map B E f).baseChange B) :=
  LinearMap.ext (baseChange_periodComparison_apply B E f)

/-- If equivariant maps $`f j : V j \to W` from representations $`\rho j` to {lean}`σ` have images
spanning {lean}`W`, and every comparison map {name}`periodComparison` over {lean}`B` and {lean}`E`
of $`\rho j` is surjective, then {lean}`σ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_span_eq_top {ι : Type*} {V : ι → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ j, Module F (V j)] {ρ : ∀ j, Representation F G (V j)}
    {W : Type*} [AddCommMonoid W] [Module F W] {σ : Representation F G W}
    (f : ∀ j, V j →ₗ[F] W) (hf : ∀ j g v, f j (ρ j g v) = σ g (f j v))
    (hspan : Submodule.span F (⋃ j, Set.range (f j)) = ⊤)
    (h : ∀ j, Function.Surjective ((ρ j).periodComparison B E)) :
    Function.Surjective (σ.periodComparison B E) := by
  -- The vectors `w` with `1 ⊗ w` in the range of the comparison map form an `F`-submodule.
  let S : Submodule F W :=
    ((LinearMap.range (σ.periodComparison B E)).restrictScalars F).comap
      (TensorProduct.mk F B W 1)
  have hS : ⊤ ≤ S := by
    rw [← hspan, Submodule.span_le]
    intro w hw
    obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.1 hw
    let p : (ρ j).IntertwiningMap σ :=
      LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (f j) (hf j)
    obtain ⟨z, hz⟩ := h j ((1 : B) ⊗ₜ[F] v)
    refine ⟨(periodInvariants.map B E p).baseChange B z, ?_⟩
    rw [← baseChange_periodComparison_apply, hz]
    simp [LinearMap.baseChange_tmul, p]
  exact LinearMap.surjective_of_one_tmul_mem_range (σ.periodComparison B E)
    fun w ↦ hS Submodule.mem_top

/-- Injectivity of {name}`periodComparison` descends along an equivariant retraction
$`r \circ s = id`. -/
theorem periodComparison_injective_of_retract (r : ρ₁.IntertwiningMap ρ₂)
    (s : ρ₂.IntertwiningMap ρ₁) (hrs : r.comp s = IntertwiningMap.id ρ₂)
    (hinj : Function.Injective (ρ₁.periodComparison B E)) :
    Function.Injective (ρ₂.periodComparison B E) := by
  have hs_inj : Function.Injective ((periodInvariants.map B E s).baseChange B) :=
    Function.LeftInverse.injective (g := (periodInvariants.map B E r).baseChange B) fun x ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← periodInvariants.map_comp,
        hrs, periodInvariants.map_id, LinearMap.baseChange_id, LinearMap.id_apply]
  refine Function.Injective.of_comp (f := s.toLinearMap.baseChange B) ?_
  rw [← LinearMap.coe_comp, baseChange_comp_periodComparison B E s, LinearMap.coe_comp]
  exact hinj.comp hs_inj

/-- Equivariant quotients preserve surjectivity of {name}`periodComparison` over {lean}`B` and
{lean}`E`. -/
theorem periodComparison_surjective_of_surjective (f : V₁ →ₗ[F] V₂)
    (hf : ∀ g v, f (ρ₁ g v) = ρ₂ g (f v)) (hsurj : Function.Surjective f)
    (h₁ : Function.Surjective (ρ₁.periodComparison B E)) :
    Function.Surjective (ρ₂.periodComparison B E) :=
  periodComparison_surjective_of_span_eq_top B E (ι := Unit) (ρ := fun _ ↦ ρ₁) (fun _ ↦ f)
    (fun _ ↦ hf) (by rw [Set.iUnion_const, Set.range_eq_univ.2 hsurj, Submodule.span_univ])
    fun _ ↦ h₁

/-- Bijectivity ({lean}`B`-admissibility) of {name}`periodComparison` descends along an equivariant
retraction $`r \circ s = id`. -/
theorem periodComparison_bijective_of_retract (r : ρ₁.IntertwiningMap ρ₂)
    (s : ρ₂.IntertwiningMap ρ₁) (hrs : r.comp s = IntertwiningMap.id ρ₂)
    (hbij : Function.Bijective (ρ₁.periodComparison B E)) :
    Function.Bijective (ρ₂.periodComparison B E) :=
  ⟨periodComparison_injective_of_retract B E r s hrs hbij.1,
    periodComparison_surjective_of_surjective B E r.toLinearMap r.isIntertwining
      (Function.RightInverse.surjective (g := s.toLinearMap) fun y ↦
        congrArg (fun φ : ρ₂.IntertwiningMap ρ₂ ↦ φ y) hrs) hbij.2⟩

/-- Bijectivity ({lean}`B`-admissibility) of Fontaine's comparison map is invariant under
representation equivalences. -/
theorem periodComparison_bijective_iff_of_equiv (e : ρ₁.Equiv ρ₂) :
    Function.Bijective (ρ₁.periodComparison B E) ↔
      Function.Bijective (ρ₂.periodComparison B E) :=
  ⟨periodComparison_bijective_of_retract B E e.toIntertwiningMap e.symm.toIntertwiningMap
      (by ext; simp),
    periodComparison_bijective_of_retract B E e.symm.toIntertwiningMap e.toIntertwiningMap
      (by ext; simp)⟩

end ComparisonFunctoriality

end Monoid

section FieldMonoid

variable {F G : Type*} (B : Type uB) {V : Type uV} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]

/-- $`D_B` preserves injectivity of intertwining maps. -/
theorem periodInvariants.map_injective (E : Type*) [CommSemiring E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (f : ρ₁.IntertwiningMap ρ₂) (hinj : Function.Injective f) :
    Function.Injective (periodInvariants.map B E f) := fun _ _ hxy ↦
  Subtype.ext <| Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hinj
    (congrArg Subtype.val hxy)

variable {B} (ρ : Representation F G V)
variable {E : Type*} [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- Elements of $`D_B(V)` that are linearly independent over the field of invariants {lean}`E` of a
regular period ring {lean}`B` are linearly independent over {lean}`B` in $`B \otimes_{F} V`. -/
theorem linearIndependent_coe_periodInvariants
    (h : TauCeti.IsRegularPeriodRing F E G B) {ι : Type*} {x : ι → ρ.periodInvariants B E}
    (hx : LinearIndependent E x) : LinearIndependent B fun i ↦ (x i : B ⊗[F] V) := by
  have := h.isDomain
  have hx' : LinearIndependent E ((ρ.periodInvariants B E).subtype ∘ x) :=
    hx.map_injOn _ (Submodule.injective_subtype _).injOn
  exact hx'.of_invariant (ρ.periodAction B) (fun g i ↦ (x i).prop g) h.exists_algebraMap_mul_eq

/-- *Fontaine's comparison map is injective* for a regular period ring {lean}`B` with field of
invariants {lean}`E`. -/
theorem periodComparison_injective
    (h : TauCeti.IsRegularPeriodRing F E G B) : Function.Injective (ρ.periodComparison B E) := by
  have : Module.Free E (ρ.periodInvariants B E) :=
    .of_divisionRing E (ρ.periodInvariants B E)
  let b := Module.Free.chooseBasis E (ρ.periodInvariants B E)
  refine LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis B b).span_eq ?_
  convert ρ.linearIndependent_coe_periodInvariants h b.linearIndependent with i
  simp

/-- The period invariants of a regular period ring have dimension at most $`\dim_F V`. -/
theorem rank_periodInvariants_le (h : TauCeti.IsRegularPeriodRing F E G B) :
    Module.rank E (ρ.periodInvariants B E) ≤ Cardinal.lift.{uB} (Module.rank F V) := by
  have := h.isDomain
  have : Module.Free E (ρ.periodInvariants B E) :=
    .of_divisionRing E (ρ.periodInvariants B E)
  rw [Module.Free.rank_eq_card_chooseBasisIndex, ← Module.rank_baseChange (R := B)]
  exact (ρ.linearIndependent_coe_periodInvariants h
    (Module.Free.chooseBasis E (ρ.periodInvariants B E)).linearIndependent).cardinal_le_rank

/-- The period invariants of a finite-dimensional representation for a regular period ring are
finite-dimensional. -/
theorem finiteDimensional_periodInvariants [FiniteDimensional F V]
    (h : TauCeti.IsRegularPeriodRing F E G B) : FiniteDimensional E (ρ.periodInvariants B E) :=
  have : Module.Free E (ρ.periodInvariants B E) := .of_divisionRing E (ρ.periodInvariants B E)
  Module.rank_lt_aleph0_iff.1 <| (ρ.rank_periodInvariants_le h).trans_lt <|
    Cardinal.lift_lt_aleph0.2 <| Module.rank_lt_aleph0_iff.2 inferInstance

/-- The period invariants of a finite-dimensional representation for a regular period ring have
dimension at most $`\dim_F V`. -/
theorem finrank_periodInvariants_le [FiniteDimensional F V]
    (h : TauCeti.IsRegularPeriodRing F E G B) :
    finrank E (ρ.periodInvariants B E) ≤ finrank F V := by
  have := h.isDomain
  have : Module.Free E (ρ.periodInvariants B E) := .of_divisionRing E (ρ.periodInvariants B E)
  have := ρ.finiteDimensional_periodInvariants h
  have := Module.Finite.of_basis (Algebra.TensorProduct.basis B (Module.finBasis F V))
  simpa using (ρ.linearIndependent_coe_periodInvariants h
    (Module.finBasis E (ρ.periodInvariants B E)).linearIndependent).fintype_card_le_finrank

/-- If Fontaine's comparison map is bijective over a ring {lean}`B` with the strong rank condition,
then $`\dim_E D_B(V) = \dim_F V`. -/
theorem finrank_periodInvariants_eq_of_periodComparison_bijective [StrongRankCondition B]
    (hbij : Function.Bijective (ρ.periodComparison B E)) :
    finrank E (ρ.periodInvariants B E) = finrank F V := by
  have : Module.Free E (ρ.periodInvariants B E) := .of_divisionRing E (ρ.periodInvariants B E)
  simpa using (LinearEquiv.ofBijective _ hbij).finrank_eq

end FieldMonoid

section Group

variable {F G : Type*} {B : Type uB} {V : Type uV} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Group G] [MulSemiringAction G B] [SMulCommClass G F B]
  (ρ : Representation F G V)

section GroupInvariants

variable {E : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- The invariants of {lean}`ρ.periodRepresentation B` coincide with {lean}`ρ.periodInvariants B E`.
-/
theorem mem_invariants_periodRepresentation_iff {x : B ⊗[F] V} :
    x ∈ (ρ.periodRepresentation B).invariants ↔ x ∈ ρ.periodInvariants B E := by
  simp [Representation.mem_invariants]

variable (B E) in
/-- The underlying set of {lean}`(ρ.periodRepresentation B).invariants` is
{lean}`ρ.periodInvariants B E`. -/
theorem coe_invariants_periodRepresentation :
    ((ρ.periodRepresentation B).invariants : Set (B ⊗[F] V)) =
      (ρ.periodInvariants B E : Set (B ⊗[F] V)) :=
  Set.ext fun _ ↦ mem_invariants_periodRepresentation_iff ρ

end GroupInvariants

variable {E : Type*} [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- The determinant of the matrix of the comparison map, in bases of $`D_B(V)` and {lean}`V` of the
same size, is multiplied by {lean}`g` by the inverse of the determinant of {lean}`ρ g`. -/
private theorem det_toMatrix_periodComparison {n : ℕ} (b : Basis (Fin n) E (ρ.periodInvariants B E))
    (b' : Basis (Fin n) F V) (g : G) :
    (LinearMap.toMatrix (Algebra.TensorProduct.basis B b) (Algebra.TensorProduct.basis B b')
      (ρ.periodComparison B E)).det =
      algebraMap F B (LinearMap.det (ρ g)) *
        g • (LinearMap.toMatrix (Algebra.TensorProduct.basis B b)
          (Algebra.TensorProduct.basis B b') (ρ.periodComparison B E)).det := by
  set cV := Algebra.TensorProduct.basis B b'
  set M := LinearMap.toMatrix (Algebra.TensorProduct.basis B b) cV (ρ.periodComparison B E)
  have hcV : cV = b'.baseChange B := Basis.eq_of_apply_eq fun i ↦ by simp [cV]
  have hcol (j : Fin n) : M.col j = (b'.baseChange B).equivFun (b j) := by
    ext i
    simp [M, hcV, LinearMap.toMatrix_apply]
  -- Each column of `M` is the coordinate vector of an invariant tensor.
  have hM : M = (LinearMap.toMatrix b' b' (ρ g)).map (algebraMap F B) *
      (MulSemiringAction.toRingHom G B g).mapMatrix M := by
    ext i j
    have hfix := congrFun (congrArg (b'.baseChange B).equivFun ((b j).prop g)) i
    rw [periodAction_apply, b'.baseChange_equivFun_map] at hfix
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← hcol j] using hfix.symm
  conv_lhs => rw [hM]
  rw [Matrix.det_mul, ← RingHom.map_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    LinearMap.det_toMatrix, MulSemiringAction.toRingHom_apply]

/-- *Fontaine's dimension criterion.* For a finite-dimensional representation {lean}`V` and a
regular period ring {lean}`B` with field of invariants {lean}`E`, the comparison map
$`B \otimes_{E} D_B(V) \to B \otimes_{F} V` is bijective if and only if $`\dim_E D_B(V) = \dim_F V`.
-/
theorem periodComparison_bijective_iff [FiniteDimensional F V]
    (h : TauCeti.IsRegularPeriodRing F E G B) :
    Function.Bijective (ρ.periodComparison B E) ↔
      finrank E (ρ.periodInvariants B E) = finrank F V := by
  have := h.isDomain
  have : Module.Free E (ρ.periodInvariants B E) := .of_divisionRing E (ρ.periodInvariants B E)
  have := ρ.finiteDimensional_periodInvariants h
  refine ⟨fun hbij ↦ ?_, fun hdim ↦ ⟨ρ.periodComparison_injective h, ?_⟩⟩
  · simpa using (LinearEquiv.ofBijective _ hbij).finrank_eq
  let b := Module.finBasisOfFinrankEq E (ρ.periodInvariants B E) hdim
  let b' := Module.finBasis F V
  set cD := Algebra.TensorProduct.basis B b
  set cV := Algebra.TensorProduct.basis B b'
  set M := LinearMap.toMatrix cD cV (ρ.periodComparison B E)
  -- The determinant of `M` is nonzero: its columns, the coordinates of a basis of `D_B(V)`, are
  -- independent over `B`.
  have hne : M.det ≠ 0 := by
    have hinj : Function.Injective M.mulVec := by
      rw [Matrix.mulVec_injective_iff]
      convert (ρ.linearIndependent_coe_periodInvariants h b.linearIndependent).map'
        cV.equivFun.toLinearMap cV.equivFun.ker
      ext i
      simp [M, cD, LinearMap.toMatrix_apply]
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv, hMv⟩
    exact hv (hinj (hMv.trans M.mulVec_zero.symm))
  -- It spans a `G`-stable line, so it is a unit.
  have hunit : IsUnit M.det := h.isUnit hne fun g ↦ by
    refine Submodule.mem_span_singleton.2 ⟨LinearMap.det (ρ g⁻¹), ?_⟩
    rw [Algebra.smul_def]
    conv_rhs => rw [ρ.det_toMatrix_periodComparison b b' g⁻¹, smul_mul', smul_algebraMap,
      smul_inv_smul]
  intro y
  refine ⟨Matrix.toLin cV cD M⁻¹ y, ?_⟩
  rw [← Matrix.toLin_toMatrix cD cV (ρ.periodComparison B E), ← LinearMap.comp_apply,
    ← Matrix.toLin_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.toLin_one, LinearMap.id_apply]

end Group

end Representation
