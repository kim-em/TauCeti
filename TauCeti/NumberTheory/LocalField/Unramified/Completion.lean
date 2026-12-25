/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Algebra.ValuativeRel.Completion
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.LocalField.Unramified.ZHat
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
public import TauCeti.Topology.Algebra.UniformRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed maximal unramified extension $`\operatorname{Breve}(E)`

Let $`E` be a nonarchimedean local field with residue field of cardinality $`q`. This file
constructs the completion $`\operatorname{Breve}(E)` of the maximal unramified extension $`E^{ur}`
of $`E`, together with its arithmetic Frobenius $`\sigma`.

The maximal unramified extension is taken inside the algebraic closure:
{forward}`TauCeti.MaxUnramifiedCompletion.Unramified` of $`E` is
{name}`TauCeti.maximalUnramifiedExtension` of $`E` inside {name}`AlgebraicClosure` of $`E`.
As an algebraic extension of $`E` it carries the spectral norm, the unique absolute value extending
the normalized absolute value of $`E`, and the corresponding valuative relation and topology
({name}`TauCeti.algebraicExtensionNormedField`). These are installed here as instances, so that
{forward}`TauCeti.MaxUnramifiedCompletion.Breve` of $`E` is simply the uniform completion
{name}`UniformSpace.Completion` of
{forward_lean (ns := TauCeti.MaxUnramifiedCompletion)}`Unramified E`. It is a complete field with a
valuative relation extending those of $`E^{ur}` and of $`E`, and its valuative topology is its own
topology; all of this comes from Mathlib's theory of valuative completions.

Every automorphism of $`E^{ur}/E` preserves the valuation, so it is uniformly continuous and extends
uniquely to a continuous $`E`-algebra automorphism of $`\operatorname{Breve}(E)`. This gives the
action {forward}`TauCeti.MaxUnramifiedCompletion.galAction` of $`\operatorname{Gal}(E^{ur}/E)` on
{forward}`TauCeti.MaxUnramifiedCompletion.Breve` of $`E`, and its Frobenius $`\sigma` is the
extension {forward}`TauCeti.MaxUnramifiedCompletion.frobenius` of the arithmetic Frobenius of
$`E^{ur}`, which raises every root of every polynomial $`X^{q^n} - X` with $`n \ne 0` to the
$`q`-th power. The field {forward}`TauCeti.MaxUnramifiedCompletion.Breve` of $`E` with its
Frobenius is the base over which the structure theory of reductive groups over a local field
(Bruhat–Tits theory, the Kottwitz homomorphism, isocrystals) is developed.

## Main definitions

* {forward}`TauCeti.MaxUnramifiedCompletion.Unramified` of $`E`: the maximal unramified extension
  $`E^{ur}` of $`E` inside its algebraic closure.
* {forward}`TauCeti.MaxUnramifiedCompletion.unramifiedFrobenius` of $`E`: the arithmetic Frobenius
  of $`E^{ur}/E`.
* {forward}`TauCeti.MaxUnramifiedCompletion.Breve` of $`E`: the completion of $`E^{ur}`.
* {forward}`TauCeti.MaxUnramifiedCompletion.galAction`: the action of
  $`\operatorname{Gal}(E^{ur}/E)` on {forward}`TauCeti.MaxUnramifiedCompletion.Breve` of $`E` by
  continuous extension.
* {forward}`TauCeti.MaxUnramifiedCompletion.frobenius` of $`E`: the arithmetic Frobenius $`\sigma`
  of {forward}`TauCeti.MaxUnramifiedCompletion.Breve` of $`E`.

## Main results

* {forward}`TauCeti.MaxUnramifiedCompletion.galAction_coe`,
  {forward (full := TauCeti.MaxUnramifiedCompletion.continuous_galAction)}`continuous_galAction`:
  the action of $`\tau` extends $`\tau` and is continuous;
  {forward (full := TauCeti.MaxUnramifiedCompletion.galAction_injective)}`galAction_injective`: the
  action is faithful.
* {forward}`TauCeti.MaxUnramifiedCompletion.frobenius_coe`,
  {forward (full := TauCeti.MaxUnramifiedCompletion.continuous_frobenius)}`continuous_frobenius`:
  $`\sigma` extends the Frobenius of $`E^{ur}` and is continuous;
  {forward (full := TauCeti.MaxUnramifiedCompletion.eq_galAction_of_continuous)}`eq_galAction_of_continuous`
  makes it the unique such continuous map.
* {forward}`TauCeti.MaxUnramifiedCompletion.frobenius_coe_of_pow_natCard_pow_eq_self`:
  $`\sigma(\zeta) = \zeta^q` for every root $`\zeta \in E^{ur}` of a polynomial $`X^{q^n} - X` with
  $`n \ne 0`; this is the arithmetic, not the geometric, normalization.
  {forward (full := TauCeti.MaxUnramifiedCompletion.frobenius_symm_coe_pow_natCard_of_pow_natCard_pow_eq_self)}`frobenius_symm_coe_pow_natCard_of_pow_natCard_pow_eq_self`
  gives $`\sigma^{-1}(\zeta^q) = \zeta`.
* {forward}`TauCeti.MaxUnramifiedCompletion.frobenius_ne_one`: $`\sigma` is not the identity.
* {forward}`TauCeti.MaxUnramifiedCompletion.breveValuativeExtension`,
  {forward}`TauCeti.MaxUnramifiedCompletion.breveIsNontrivial`: the valuation of
  {forward}`TauCeti.MaxUnramifiedCompletion.Breve` of $`E` extends that of $`E` and is
  nontrivial.

## References

* X. He, _Some results on affine Deligne–Lusztig varieties_, Proc. ICM 2018, §4.3.
* R. E. Kottwitz, _Isocrystals with additional structure. II_, Compositio Math. 109 (1997),
  §1.1.
* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter III, §5.
-/

public section
noncomputable section

open ValuativeRel UniformSpace

namespace TauCeti.MaxUnramifiedCompletion

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### The maximal unramified extension and its valuation -/

/-- *The maximal unramified extension* $`E^{ur}` of a nonarchimedean local field {lean}`E`, taken
inside the algebraic closure of {lean}`E`: the union of the unramified extensions of all finite
degrees, generated by the roots of the polynomials $`X^{q^n} - X`. -/
abbrev Unramified : IntermediateField E (AlgebraicClosure E) :=
  maximalUnramifiedExtension E (AlgebraicClosure E)

/-- The normed-field structure on $`E^{ur}` given by the spectral norm, the unique absolute value
extending the normalized absolute value of {lean}`E`. -/
instance unramifiedNormedField : NormedField (Unramified E) :=
  algebraicExtensionNormedField E (Unramified E)

/-- The spectral norm of $`E^{ur}` is ultrametric. -/
instance unramifiedIsUltrametricDist : IsUltrametricDist (Unramified E) :=
  algebraicExtensionNormedField_isUltrametricDist E (Unramified E)

/-- The valuative relation of $`E^{ur}`, comparing spectral norms. By
{name}`TauCeti.algebraicExtensionValuativeRel_eq` it is the only valuative relation on $`E^{ur}`
extending that of {lean}`E`. -/
instance unramifiedValuativeRel : ValuativeRel (Unramified E) :=
  algebraicExtensionValuativeRel E (Unramified E)

/-- The valuative relation of $`E^{ur}` extends that of {lean}`E`. -/
instance unramifiedValuativeExtension : ValuativeExtension E (Unramified E) :=
  algebraicExtension_valuativeExtension E (Unramified E)

/-- The topology of the spectral norm of $`E^{ur}` is its valuative topology. -/
instance unramifiedIsValuativeTopology : IsValuativeTopology (Unramified E) :=
  algebraicExtension_isValuativeTopology E (Unramified E)

/-- Multiplication by a scalar of {lean}`E` is uniformly continuous on $`E^{ur}`; this is what makes
the completion of $`E^{ur}` an {lean}`E`-algebra. -/
instance unramifiedUniformContinuousConstSMul : UniformContinuousConstSMul E (Unramified E) :=
  haveI := IsScalarTower.continuousConstSMul E (Unramified E) (Unramified E)
  uniformContinuousConstSMul_of_continuousConstSMul E (Unramified E)

/-- *The arithmetic Frobenius of $`E^{ur}/E`*: the automorphism raising every root of every
polynomial $`X^{q^n} - X`, $`n \ne 0`, to the $`q`-th power (see
{name}`TauCeti.maximalUnramifiedFrobenius_apply_of_pow_natCard_pow_eq_self`). -/
abbrev unramifiedFrobenius : Gal(Unramified E/E) :=
  maximalUnramifiedFrobenius E (AlgebraicClosure E)

/-! ### The completion {lean}`TauCeti.MaxUnramifiedCompletion.Breve E` -/

/-- *The completed maximal unramified extension* {lean}`Breve E` of a nonarchimedean local field
{lean}`E`: the uniform completion of $`E^{ur}` for its spectral norm. It is a complete valued field
({name}`UniformSpace.Completion.valuativeRel`, {name}`UniformSpace.Completion.isValuativeTopology`)
and an algebra over {lean}`E` and over $`E^{ur}`, the latter embedding densely
({name}`UniformSpace.Completion.denseRange_coe`). -/
abbrev Breve : Type _ :=
  Completion (Unramified E)

/-- The valuative relation of {lean}`Breve E` extends that of {lean}`E`. -/
instance breveValuativeExtension : ValuativeExtension E (Breve E) :=
  ValuativeExtension.trans E (Unramified E) (Breve E)

/-- The valuation of {lean}`Breve E` is nontrivial. -/
instance breveIsNontrivial : IsNontrivial (Breve E) :=
  .of_valuativeExtension E

/-! ### The Galois action on {lean}`TauCeti.MaxUnramifiedCompletion.Breve E` -/

variable {E}

/-- *The action of $`\operatorname{Gal}(E^{ur}/E)` on {lean}`Breve E`.* Every automorphism $`\tau`
of $`E^{ur}/E` preserves the valuation, hence is uniformly continuous, and
{forward}`galAction` sends it to its unique extension to a continuous {lean}`E`-algebra automorphism
of the completion {lean}`Breve E` ({forward}`galAction_coe`, {forward}`continuous_galAction`). -/
def galAction : Gal(Unramified E/E) →* (Breve E ≃ₐ[E] Breve E) where
  toFun τ := Completion.mapAlgEquiv τ τ.continuous_of_valuativeExtension
    τ.symm.continuous_of_valuativeExtension
  map_one' := Completion.mapAlgEquiv_refl
  map_mul' τ τ' := Completion.mapAlgEquiv_trans τ' τ _ _ _ _

/-- The action of {lean}`τ` on {lean}`Breve E` is the extension of {lean}`τ` to the completion. -/
theorem galAction_apply (τ : Gal(Unramified E/E)) :
    galAction τ = Completion.mapAlgEquiv τ τ.continuous_of_valuativeExtension
      τ.symm.continuous_of_valuativeExtension :=
  (rfl)

/-- The action of a Galois automorphism {lean}`τ` on {lean}`Breve E` extends {lean}`τ`. -/
@[simp]
theorem galAction_coe (τ : Gal(Unramified E/E)) (x : Unramified E) :
    galAction τ (x : Breve E) = (τ x : Breve E) := by
  rw [galAction_apply, Completion.mapAlgEquiv_coe]

/-- The action of a Galois automorphism on {lean}`Breve E` is continuous. -/
@[fun_prop, continuity]
theorem continuous_galAction (τ : Gal(Unramified E/E)) : Continuous (galAction τ) := by
  rw [galAction_apply]
  exact Completion.continuous_mapAlgEquiv _ _ _

/-- The inverse of the action of {lean}`τ` on {lean}`Breve E` is the action of $`\tau^{-1}`. This is
not a simp lemma: its right side {lean}`galAction τ⁻¹` is rewritten by {name}`map_inv` to
{lean}`(galAction τ)⁻¹`, which simp leaves stuck, whereas {forward}`galAction_symm_coe` evaluates
{lean}`(galAction τ).symm` on $`E^{ur}`. -/
theorem galAction_symm (τ : Gal(Unramified E/E)) : (galAction τ).symm = galAction τ⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

/-- The inverse of the action of a Galois automorphism {lean}`τ` on {lean}`Breve E` extends
$`\tau^{-1}`. -/
@[simp]
theorem galAction_symm_coe (τ : Gal(Unramified E/E)) (x : Unramified E) :
    (galAction τ).symm (x : Breve E) = (τ.symm x : Breve E) := by
  rw [galAction_symm, galAction_coe, AlgEquiv.aut_inv]

/-- *Uniqueness of the extension.* A continuous map {lean}`Breve E → Breve E` which agrees with a
Galois automorphism {lean}`τ` on $`E^{ur}` is the action of {lean}`τ`. -/
theorem eq_galAction_of_continuous (τ : Gal(Unramified E/E)) {f : Breve E → Breve E}
    (hf : Continuous f) (h : ∀ x : Unramified E, f x = (τ x : Breve E)) : f = galAction τ :=
  Completion.ext hf (continuous_galAction τ) fun x ↦ by rw [h, galAction_coe]

/-- *The Galois action on {lean}`Breve E` is faithful.* -/
theorem galAction_injective : Function.Injective (galAction (E := E)) := by
  refine (injective_iff_map_eq_one _).2 fun τ hτ ↦ AlgEquiv.ext fun x ↦ ?_
  simpa using congr($hτ (x : Breve E))

/-! ### Frobenius -/

variable (E) in
/-- *The arithmetic Frobenius $`\sigma` of {lean}`Breve E`*: the continuous extension to
{lean}`Breve E` of the arithmetic Frobenius of $`E^{ur}/E`. It raises every root of every polynomial
$`X^{q^n} - X` with $`n \ne 0` to the $`q`-th power
({forward}`frobenius_coe_of_pow_natCard_pow_eq_self`). -/
def frobenius : Breve E ≃ₐ[E] Breve E :=
  galAction (unramifiedFrobenius E)

variable (E) in
/-- Frobenius on {lean}`Breve E` is the action of the arithmetic Frobenius of $`E^{ur}`. -/
theorem frobenius_eq_galAction : frobenius E = galAction (unramifiedFrobenius E) :=
  (rfl)

/-- Frobenius on {lean}`Breve E` extends the arithmetic Frobenius of $`E^{ur}`. -/
@[simp]
theorem frobenius_coe (x : Unramified E) :
    frobenius E (x : Breve E) = (unramifiedFrobenius E x : Breve E) :=
  galAction_coe _ x

/-- Frobenius on {lean}`Breve E` is continuous. -/
@[fun_prop, continuity]
theorem continuous_frobenius : Continuous (frobenius E) :=
  continuous_galAction _

/-- The inverse of Frobenius on {lean}`Breve E` extends the inverse of the arithmetic Frobenius of
$`E^{ur}`. -/
@[simp]
theorem frobenius_symm_coe (x : Unramified E) :
    (frobenius E).symm (x : Breve E) = ((unramifiedFrobenius E).symm x : Breve E) :=
  galAction_symm_coe _ x

/-- *The equation of Frobenius on {lean}`Breve E`.* Frobenius raises every root $`\zeta \in E^{ur}`
of $`X^{q^n} - X`, for $`n \ne 0`, to the $`q`-th power, where $`q` is the cardinality of the
residue field of {lean}`E`. This pins the arithmetic normalization: geometric Frobenius would send
{lean}`ζ` to $`\zeta^{q^{n-1}}` instead. -/
theorem frobenius_coe_of_pow_natCard_pow_eq_self {ζ : Unramified E} {n : ℕ} (hn : n ≠ 0)
    (hζ : ζ ^ Nat.card 𝓀[E] ^ n = ζ) :
    frobenius E (ζ : Breve E) = (ζ : Breve E) ^ Nat.card 𝓀[E] := by
  rw [frobenius_coe, maximalUnramifiedFrobenius_apply_of_pow_natCard_pow_eq_self hn hζ]
  -- `Completion.coeRingHom` is the coercion `E^{ur} → Breve E` bundled as a ring homomorphism.
  exact map_pow Completion.coeRingHom ζ _

/-- *The equation of inverse Frobenius on {lean}`Breve E`.* For every root $`\zeta \in E^{ur}` of
$`X^{q^n} - X`, $`n \ne 0`, the inverse of Frobenius sends $`\zeta^q` back to {lean}`ζ`. -/
theorem frobenius_symm_coe_pow_natCard_of_pow_natCard_pow_eq_self {ζ : Unramified E} {n : ℕ}
    (hn : n ≠ 0) (hζ : ζ ^ Nat.card 𝓀[E] ^ n = ζ) :
    (frobenius E).symm ((ζ : Breve E) ^ Nat.card 𝓀[E]) = ζ := by
  rw [← frobenius_coe_of_pow_natCard_pow_eq_self hn hζ, AlgEquiv.symm_apply_apply]

variable (E) in
/-- *Frobenius on {lean}`Breve E` is not the identity*, since the arithmetic Frobenius of $`E^{ur}`
has infinite order and the Galois action on {lean}`Breve E` is faithful. -/
theorem frobenius_ne_one : frobenius E ≠ 1 := by
  rw [frobenius_eq_galAction, ← map_one galAction, galAction_injective.ne_iff]
  exact fun h ↦ not_isOfFinOrder_maximalUnramifiedFrobenius E (AlgebraicClosure E)
    (h ▸ .one : IsOfFinOrder (unramifiedFrobenius E))

end TauCeti.MaxUnramifiedCompletion
