/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.FunctionField.Different.Complementary
public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Repartition.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace of repartitions along an extension of function fields

Let $`F' / k'` be a finite extension of the algebraic function field $`F / k`. Stichtenoth builds
the cotrace of Weil differentials (Section III.4) from the repartitions of $`F'` that are *constant
on the fibres* of the restriction map, that is, whose entries at two places $`P', Q'` of $`F'` agree
whenever $`P'` and $`Q'` lie over the same place of $`F`. Such a repartition is a family indexed by
the places of $`F` itself, and its trace is taken entrywise:

$`(\operatorname{Tr} \alpha)_P = \operatorname{Tr}_{F'/F} (\alpha_P)`.

This file sets up that construction. The *relative repartitions* are the families
$`\beta : \operatorname{Place}(k, F) \to F'` whose entries are integral over $`\mathcal{O}_P` at
almost every place $`P`; they are exactly the families whose pullback
$`P' \mapsto \beta(\operatorname{restrict}_{k,F}(P'))` is a repartition of $`F' / k'`
({forward}`TauCeti.comp_restrict_mem_repartitionSpace_iff`), so they are Stichtenoth's
fibre-constant repartitions, with the entries read at the places of $`F`. The entrywise trace
carries them to repartitions of $`F / k`, and the main theorem is the estimate that makes the
divisor of the cotrace computable:

$`\beta \circ \operatorname{restrict} \in A_{F'}(\operatorname{Con} D + \operatorname{Diff}(F'/F)) \to \operatorname{Tr} \beta \in A_F(D)`,

obtained place by place from the valuation criterion for the complementary module,
{name}`TauCeti.Place.valuation_trace_le_exp`. The trace is compatible with the diagonal embeddings
and with multiplication by functions of $`F`.

## Main definitions

* {forward}`TauCeti.relativeRepartitionSpace`: the relative repartitions of $`F' / F`.
* {forward}`TauCeti.relativeRepartitionPullback`: the pullback identifying relative repartitions
  with the fibre-constant repartitions of $`F' / k'`.
* {forward}`TauCeti.repartitionTrace`: the entrywise trace $`\operatorname{Tr}_{F'/F}`, an
  $`F`-linear map from the relative repartitions to $`A_F`.

## Main results

* {forward}`TauCeti.comp_restrict_mem_repartitionSpace` and
  {forward}`TauCeti.comp_restrict_mem_repartitionSpace_iff`: the pullback of a relative repartition
  is a repartition of $`F' / k'`.
* {forward}`TauCeti.relativeRepartitionPullback_injective`: pullback faithfully identifies relative
  repartitions with its range.
* {forward}`TauCeti.mem_range_relativeRepartitionPullback_iff`: the range of pullback is exactly the
  fibre-constant repartitions; they form a $`k'`-subspace containing the constants
  ({forward}`TauCeti.smul_mem_range_relativeRepartitionPullback`,
  {forward}`TauCeti.const_mem_range_relativeRepartitionPullback`).
* {forward}`TauCeti.exists_sub_relativeRepartitionPullback_mem_adeleFiltration`: every repartition
  of $`F'` is fibre-constant modulo $`A_{F'}(B')`, for any divisor $`B'` of $`F'`.
* {forward}`TauCeti.repartitionTrace_mem_adeleFiltration`: *the trace estimate*
  $`\operatorname{Tr}(A_{F'/F} \cap A_{F'}(\operatorname{Con} D + \operatorname{Diff}(F'/F))) \subseteq A_F(D)`.
* {forward}`TauCeti.repartitionTrace_const` and {forward}`TauCeti.repartitionTrace_smul`: the trace
  of a diagonal repartition is diagonal, and the trace is $`F`-linear.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Section III.4, Definition 3.4.5 and the proof of Theorem 3.4.6.
-/

public section

namespace TauCeti

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k F] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']

attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

/-! ### Relative repartitions -/

variable (k F F') in
/-- The *relative repartitions* of $`F' / F`: the families
$`\beta : \operatorname{Place}(k, F) \to F'` whose entry at $`P` is integral over the valuation ring
$`\mathcal{O}_P` for all but finitely many places $`P` of $`F / k`.

Pulled back along the restriction of places, these are the repartitions of {lean}`F'` that are
constant on the fibres over the places of {lean}`F`, the space written $`A_{F'/F}` by Stichtenoth
(Section III.4); see {forward}`TauCeti.comp_restrict_mem_repartitionSpace_iff`. -/
noncomputable def relativeRepartitionSpace : Submodule k (Place k F → F') where
  carrier := {β | ∀ᶠ (P : Place k F) in Filter.cofinite, IsIntegral P.integers (β P)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact (ha.and hb).mono fun _ h ↦ by simpa using h.1.add h.2
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Filter.Eventually.of_forall fun _ ↦ by simpa using isIntegral_zero
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    refine ha.mono fun P h ↦ ?_
    rw [Pi.smul_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply k F F']
    exact (isIntegral_algebraMap (x := (⟨_, P.algebraMap_mem_integers c⟩ : P.integers))).mul h

/-- Membership in the relative repartitions, unfolded. -/
@[simp]
theorem mem_relativeRepartitionSpace_iff {β : Place k F → F'} :
    β ∈ relativeRepartitionSpace k F F' ↔
      ∀ᶠ (P : Place k F) in Filter.cofinite, IsIntegral P.integers (β P) :=
  (Iff.rfl)

/-- The relative repartitions are stable under multiplication by a function of {lean}`F`, which has
only finitely many poles. -/
theorem smul_mem_relativeRepartitionSpace (hF : IsFunctionField k F) (f : F)
    {β : Place k F → F'} (hβ : β ∈ relativeRepartitionSpace k F F') :
    f • β ∈ relativeRepartitionSpace k F F' := by
  have hf := (mem_repartitionSpace_iff_integers.mp (const_mem_repartitionSpace hF f))
  refine (hf.and hβ).mono fun P h ↦ ?_
  rw [Pi.smul_apply, Algebra.smul_def]
  exact (isIntegral_algebraMap (x := (⟨f, h.1⟩ : P.integers))).mul h.2

/-- The constant families are relative repartitions: a function of {lean}`F'`, which is integral
over {lean}`F`, is integral over $`\mathcal{O}_P` at almost every place $`P`. -/
theorem const_mem_relativeRepartitionSpace [Algebra.IsIntegral F F'] (hF : IsFunctionField k F)
    (x : F') : Function.const (Place k F) x ∈ relativeRepartitionSpace k F F' :=
  Filter.eventually_cofinite.mpr
    (Place.finite_setOf_not_isIntegral hF x (Algebra.IsIntegral.isIntegral x))

open scoped Classical in
/-- The family that is {lean}`z` at {lean}`P` and $`0` elsewhere is a relative repartition: its
entries are $`0`, hence integral, at every place other than {lean}`P`. -/
theorem single_mem_relativeRepartitionSpace (P : Place k F) (z : F') :
    Pi.single P z ∈ relativeRepartitionSpace k F F' :=
  mem_relativeRepartitionSpace_iff.mpr <| Filter.eventually_cofinite.mpr <|
    (Set.finite_singleton P).subset fun Q hQ ↦ by
      by_contra hQP
      exact hQ (by simp [Pi.single_eq_of_ne hQP, isIntegral_zero])

/-! ### Pulling relative repartitions back to $`F'` -/

section Pullback

variable [Algebra k k'] [Algebra k' F'] [IsScalarTower k k' F'] [FiniteDimensional F F']

/-- *The pullback of a relative repartition is a repartition of $`F' / k'`*: at a place $`P'` over a
place $`P` at which $`\beta P` is integral over $`\mathcal{O}_P`, the entry $`\beta P` is regular at
$`P'`, and only finitely many places lie over the finitely many exceptional $`P`. -/
theorem comp_restrict_mem_repartitionSpace {β : Place k F → F'}
    (hβ : β ∈ relativeRepartitionSpace k F F') :
    (fun P' : Place k' F' ↦ β (P'.restrict k F)) ∈ repartitionSpace k' F' := by
  rw [mem_repartitionSpace_iff_finite]
  have hbad : {P : Place k F | ¬ IsIntegral P.integers (β P)}.Finite :=
    Filter.eventually_cofinite.mp hβ
  refine (hbad.biUnion fun P _ ↦ Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).subset
    fun P' hP' ↦ Set.mem_iUnion₂.mpr ⟨P'.restrict k F, fun hint ↦ hP' ?_, rfl⟩
  refine P'.mem_integers_iff.mp (P'.mem_integers_of_isIntegral (fun a ↦ ?_) hint)
  exact (Place.mem_integers_restrict_iff k F P' (a : F)).mp a.property

variable (k k' F F') in
/-- Pullback of relative repartitions along restriction of places, as a {lean}`k`-linear map. -/
noncomputable def relativeRepartitionPullback :
    ↥(relativeRepartitionSpace k F F') →ₗ[k] ↥(repartitionSpace k' F') where
  toFun β := ⟨fun P' ↦ (β : Place k F → F') (P'.restrict k F),
    comp_restrict_mem_repartitionSpace β.property⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ rfl

/-- Pullback evaluates a relative repartition at the restricted place. -/
@[simp]
theorem relativeRepartitionPullback_apply (β : ↥(relativeRepartitionSpace k F F'))
    (P' : Place k' F') :
    (((relativeRepartitionPullback k k' F F' β : ↥(repartitionSpace k' F')) :
      Place k' F' → F') P') = (β : Place k F → F') (P'.restrict k F) :=
  by simp [relativeRepartitionPullback]

/-- Pullback along restriction of places is injective: every place downstairs has a place above
it, so the pullback determines every entry of a relative repartition. -/
theorem relativeRepartitionPullback_injective [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') :
    Function.Injective (relativeRepartitionPullback k k' F F') := by
  intro β γ h
  apply Subtype.ext
  funext P
  obtain ⟨P', hP'⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  have hentry := congrArg
    (fun a : ↥(repartitionSpace k' F') ↦ (a : Place k' F' → F') P') h
  simpa only [relativeRepartitionPullback_apply, hP'] using hentry

/-- *The relative repartitions are the fibre-constant repartitions of {lean}`F'`*: a family indexed
by the places of {lean}`F` is a relative repartition exactly when its pullback to the places of
{lean}`F'` is a repartition. The converse direction needs every place of {lean}`F` to have a place
above it and $`\mathcal{O}'_P` to be the intersection of the valuation rings above $`P`, hence the
hypotheses on {lean}`F'` and on the constant fields. -/
theorem comp_restrict_mem_repartitionSpace_iff [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') {β : Place k F → F'} :
    (fun P' : Place k' F' ↦ β (P'.restrict k F)) ∈ repartitionSpace k' F' ↔
      β ∈ relativeRepartitionSpace k F F' := by
  refine ⟨fun h ↦ ?_, comp_restrict_mem_repartitionSpace⟩
  rw [mem_repartitionSpace_iff_finite] at h
  rw [mem_relativeRepartitionSpace_iff, Filter.eventually_cofinite]
  refine (h.image fun P' ↦ P'.restrict k F).subset fun P hP ↦ ?_
  by_contra hnot
  refine hP ((Place.isIntegral_iff_forall_restrict_eq_mem_integers hF' P).mpr fun P' hP' ↦ ?_)
  subst hP'
  exact P'.mem_integers_iff.mpr (not_not.mp fun h' ↦ hnot ⟨P', h', rfl⟩)

/-- The range of pullback is exactly the fibre-constant repartitions: an upstairs repartition
comes from a relative repartition precisely when its values agree at places restricting to the
same downstairs place. -/
theorem mem_range_relativeRepartitionPullback_iff [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') (a : ↥(repartitionSpace k' F')) :
    a ∈ LinearMap.range (relativeRepartitionPullback k k' F F') ↔
      ∀ P' Q' : Place k' F', P'.restrict k F = Q'.restrict k F →
        (a : Place k' F' → F') P' = (a : Place k' F' → F') Q' := by
  constructor
  · rintro ⟨β, rfl⟩ P' Q' h
    exact congrArg (β : Place k F → F') h
  · intro h
    choose lift hlift using Place.restrict_surjective (k := k) (F := F) hF'
    let β : Place k F → F' := fun P ↦ (a : Place k' F' → F') (lift P)
    have hpull : (fun P' : Place k' F' ↦ β (P'.restrict k F)) = (a : Place k' F' → F') := by
      funext P'
      exact h _ _ (hlift _)
    have hβ : β ∈ relativeRepartitionSpace k F F' :=
      (comp_restrict_mem_repartitionSpace_iff hF').mp (hpull ▸ a.property)
    exact ⟨⟨β, hβ⟩, Subtype.ext hpull⟩

/-- *Every repartition of {lean}`F'` is fibre-constant modulo $`A_{F'}(B')`* (Stichtenoth, proof of
Theorem 3.4.6): for a repartition {lean}`a` of $`F' / k'` and a divisor {lean}`B'` of {lean}`F'`,
some relative repartition $`\beta` of $`F' / F` has
$`a - \beta \circ \operatorname{restrict} \in A_{F'}(B')`.

Only finitely many fibres contain a place where {lean}`a` is not bounded by {lean}`B'`; on each of
them weak approximation provides one function of {lean}`F'` close enough to {lean}`a` at all the
places of the fibre. -/
theorem exists_sub_relativeRepartitionPullback_mem_adeleFiltration
    (a : ↥(repartitionSpace k' F')) (B' : Divisor k' F') :
    ∃ β : ↥(relativeRepartitionSpace k F F'),
      (a : Place k' F' → F') -
          ((relativeRepartitionPullback k k' F F' β : ↥(repartitionSpace k' F')) :
            Place k' F' → F') ∈ adeleFiltration B' := by
  classical
  -- the places where `a` is not bounded by `B'`, and the places of `F` below them
  set T : Set (Place k' F') :=
    {P' | ¬ P'.valuation ((a : Place k' F' → F') P') ≤ WithZero.exp (B'.coeff P')} with hT
  have hTfin : T.Finite := by
    refine ((mem_repartitionSpace_iff_finite.mp a.property).union B'.support.finite_toSet).subset
      fun P' hP' ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe,
      AlgebraicGeometry.WeilDivisor.mem_support_iff, not_or, not_not] at hnot
    exact hP' (by rw [hnot.2, WithZero.exp_zero]; exact hnot.1)
  set S : Set (Place k F) := (fun P' : Place k' F' ↦ P'.restrict k F) '' T
  have hSfin : S.Finite := hTfin.image _
  -- on the fibre over each place of `F`, one function of `F'` approximates `a`
  have happrox (P : Place k F) : ∃ z : F', ∀ P' ∈ (Place.finite_setOf_restrict_eq
      (k' := k') (F' := F') k F P).toFinset,
      P'.valuation (z - (a : Place k' F' → F') P') ≤ WithZero.exp (B'.coeff P') :=
    Place.exists_forall_mem_valuation_sub_le _ _ _
  choose z hz using happrox
  let β : Place k F → F' := fun P ↦ if P ∈ S then z P else 0
  have hβ : β ∈ relativeRepartitionSpace k F F' := by
    refine mem_relativeRepartitionSpace_iff.mpr <|
      Filter.eventually_cofinite.mpr (hSfin.subset fun P hP ↦ ?_)
    by_contra hPS
    exact hP (by simp [β, hPS, isIntegral_zero])
  refine ⟨⟨β, hβ⟩, mem_adeleFiltration_iff.mpr fun P' ↦ ?_⟩
  rw [Pi.sub_apply, relativeRepartitionPullback_apply]
  by_cases hP' : P'.restrict k F ∈ S
  · simp only [β, hP', ite_true]
    rw [Valuation.map_sub_swap]
    exact hz _ P' (by simp)
  · have hPT : P' ∉ T := fun h ↦ hP' ⟨P', h, rfl⟩
    simp only [β, hP', ite_false, sub_zero]
    simpa [hT] using hPT

/-- The fibre-constant repartitions of {lean}`F'` form a {lean}`k'`-subspace: multiplying a
fibre-constant repartition by a constant of {lean}`F'` keeps it fibre-constant. -/
theorem smul_mem_range_relativeRepartitionPullback [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') (c : k') {a : ↥(repartitionSpace k' F')}
    (ha : a ∈ LinearMap.range (relativeRepartitionPullback k k' F F')) :
    c • a ∈ LinearMap.range (relativeRepartitionPullback k k' F F') := by
  rw [mem_range_relativeRepartitionPullback_iff hF'] at ha ⊢
  intro P' Q' h
  simp [ha P' Q' h]

/-- The constant repartitions of {lean}`F'` are fibre-constant. -/
theorem const_mem_range_relativeRepartitionPullback [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') {a : ↥(repartitionSpace k' F')}
    (ha : (a : Place k' F' → F') ∈ diagonalRepartitions k' F') :
    a ∈ LinearMap.range (relativeRepartitionPullback k k' F F') := by
  obtain ⟨x, hx⟩ := mem_diagonalRepartitions_iff.mp ha
  rw [mem_range_relativeRepartitionPullback_iff hF']
  intro P' Q' _
  simp [← hx]

end Pullback

/-! ### The trace -/

section Trace

variable (k F F') in
/-- Multiplication by functions of {lean}`F` on relative repartitions. -/
noncomputable def relativeRepartitionMul (hF : IsFunctionField k F) :
    F →ₐ[k] Module.End k ↥(relativeRepartitionSpace k F F') where
  toFun f :=
    { toFun β := ⟨f • (β : Place k F → F'), smul_mem_relativeRepartitionSpace hF f β.property⟩
      map_add' β γ := Subtype.ext (by simp [smul_add])
      map_smul' c β := Subtype.ext (by simp [smul_comm f c]) }
  map_one' := LinearMap.ext fun β ↦ Subtype.ext (by simp)
  map_mul' f g := LinearMap.ext fun β ↦ Subtype.ext (by simp [mul_smul])
  map_zero' := LinearMap.ext fun β ↦ Subtype.ext (by simp)
  map_add' f g := LinearMap.ext fun β ↦ Subtype.ext (by simp [add_smul])
  commutes' c := LinearMap.ext fun β ↦ Subtype.ext (by simp [algebraMap_smul])

/-- The natural {lean}`F`-module structure on relative repartitions. It is a definition rather than
a global instance because it depends on the explicit function-field hypothesis. -/
@[instance_reducible]
noncomputable def relativeRepartitionSpaceModule (hF : IsFunctionField k F) :
    Module F ↥(relativeRepartitionSpace k F F') :=
  Module.compHom _ (relativeRepartitionMul k F F' hF).toRingHom

/-- The natural {lean}`F`-module structure on repartitions. It is a definition rather than a global
instance because it depends on the explicit function-field hypothesis. -/
@[instance_reducible]
noncomputable def repartitionSpaceModule (hF : IsFunctionField k F) :
    Module F ↥(repartitionSpace k F) :=
  Module.compHom _ (repartitionMul hF).toRingHom

/-- Scalar multiplication for the natural {lean}`F`-module structure on relative repartitions is
entrywise multiplication. -/
@[simp]
theorem coe_relativeRepartitionSpaceModule_smul (hF : IsFunctionField k F) (f : F)
    (β : ↥(relativeRepartitionSpace k F F')) :
    letI := relativeRepartitionSpaceModule (F' := F') hF
    ((f • β : ↥(relativeRepartitionSpace k F F')) : Place k F → F') =
      f • (β : Place k F → F') :=
  (rfl)

/-- Scalar multiplication for the natural {lean}`F`-module structure on repartitions is entrywise
multiplication. -/
@[simp]
theorem coe_repartitionSpaceModule_smul (hF : IsFunctionField k F) (f : F)
    (a : ↥(repartitionSpace k F)) :
    letI := repartitionSpaceModule hF
    ((f • a : ↥(repartitionSpace k F)) : Place k F → F) =
      f • (a : Place k F → F) :=
  by
    -- `Module.compHom` hides the scalar action behind the locally installed module instance.
    -- Expose it as `repartitionMul` so its coercion lemma can identify the underlying function.
    change ((repartitionMul hF f a : ↥(repartitionSpace k F)) : Place k F → F) = _
    exact coe_repartitionMul_apply hF f a

variable [FiniteDimensional F F']

/-- The entrywise trace of a relative repartition is a repartition of $`F / k`: the trace of an
element integral over the integrally closed ring $`\mathcal{O}_P` lies in $`\mathcal{O}_P`. -/
theorem trace_comp_mem_repartitionSpace {β : Place k F → F'}
    (hβ : β ∈ relativeRepartitionSpace k F F') :
    (fun P ↦ Algebra.trace F F' (β P)) ∈ repartitionSpace k F :=
  mem_repartitionSpace_iff_integers.mpr <| (mem_relativeRepartitionSpace_iff.mp hβ).mono fun P h ↦
    P.mem_integers_of_isIntegral (R := P.integers) (fun a ↦ a.property) (Algebra.isIntegral_trace h)

variable (k F F') in
/-- *The trace of relative repartitions* $`\operatorname{Tr}_{F'/F}`, taken entrywise (Stichtenoth,
Section III.4): the {lean}`F`-linear map carrying a relative repartition $`\beta` of $`F' / F` to
the repartition $`P \mapsto \operatorname{Tr}_{F'/F} (\beta P)` of $`F / k`. -/
noncomputable def repartitionTrace (hF : IsFunctionField k F) :
    letI := relativeRepartitionSpaceModule (F' := F') hF
    letI := repartitionSpaceModule hF
    ↥(relativeRepartitionSpace k F F') →ₗ[F] ↥(repartitionSpace k F) := by
  letI := relativeRepartitionSpaceModule (F' := F') hF
  letI := repartitionSpaceModule hF
  exact
    { toFun β := ⟨fun P ↦ Algebra.trace F F' ((β : Place k F → F') P),
        trace_comp_mem_repartitionSpace β.property⟩
      map_add' β γ := Subtype.ext <| funext fun _ ↦ by simp
      map_smul' f β := Subtype.ext <| funext fun P ↦ by
        -- Both scalar actions come from `Module.compHom`; expose their defining multiplication
        -- maps so the entrywise lemma below and linearity of the field trace apply.
        change Algebra.trace F F' (f • (β : Place k F → F') P) =
          (((repartitionMul hF f)
            ⟨fun Q ↦ Algebra.trace F F' ((β : Place k F → F') Q),
              trace_comp_mem_repartitionSpace β.property⟩ : ↥(repartitionSpace k F)) :
                Place k F → F) P
        rw [congrFun (coe_repartitionMul_apply hF f _) P, Pi.smul_apply,
          LinearMap.map_smul] }

/-- The entries of the trace of a relative repartition are the traces of its entries. -/
@[simp]
theorem repartitionTrace_apply (hF : IsFunctionField k F)
    (β : ↥(relativeRepartitionSpace k F F')) (P : Place k F) :
    ((repartitionTrace k F F' hF β : ↥(repartitionSpace k F)) : Place k F → F) P =
      Algebra.trace F F' ((β : Place k F → F') P) :=
  (rfl)

/-- *The trace of a diagonal repartition is diagonal*: the trace of the constant family at {lean}`x`
is the constant family at $`\operatorname{Tr}_{F'/F} x`. -/
theorem repartitionTrace_const (hF : IsFunctionField k F)
    (β : ↥(relativeRepartitionSpace k F F')) {x : F'}
    (hβ : (β : Place k F → F') = Function.const (Place k F) x) :
    ((repartitionTrace k F F' hF β : ↥(repartitionSpace k F)) : Place k F → F) =
      Function.const (Place k F) (Algebra.trace F F' x) :=
  funext fun P ↦ by rw [repartitionTrace_apply, hβ, Function.const_apply, Function.const_apply]

/-- *The trace of repartitions is {lean}`F`-linear*: the trace of $`f \cdot \beta` is {lean}`f`
times the trace of {lean}`β`. -/
theorem repartitionTrace_smul (hF : IsFunctionField k F) (f : F)
    (β : ↥(relativeRepartitionSpace k F F')) :
    repartitionTrace k F F' hF
        ⟨f • (β : Place k F → F'), smul_mem_relativeRepartitionSpace hF f β.property⟩ =
      repartitionMul hF f (repartitionTrace k F F' hF β) :=
  by
    let _ := relativeRepartitionSpaceModule (F' := F') hF
    let _ := repartitionSpaceModule hF
    exact map_smul (repartitionTrace k F F' hF) f β

open scoped Classical in
/-- The trace of the fibre-constant repartition {lean}`z` over {lean}`P` is $`\operatorname{Tr} z`
at {lean}`P`. -/
@[simp]
theorem repartitionTrace_single (hF : IsFunctionField k F) (P : Place k F) (z : F') :
    repartitionTrace k F F' hF ⟨_, single_mem_relativeRepartitionSpace P z⟩ =
      singleRepartition P (Algebra.trace F F' z) :=
  Subtype.ext <| funext fun Q ↦ by
    rw [repartitionTrace_apply]
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · simp [hQ, singleRepartition_of_ne hQ]

/-- *The trace estimate* (Stichtenoth, proof of Theorem 3.4.6): if the pullback of a relative
repartition {lean}`β` to {lean}`F'` lies in
$`A_{F'}(\operatorname{Con} D + \operatorname{Diff}(F'/F))`, then its trace lies in $`A_F(D)`. At
each place {lean}`P` of {lean}`F` this is {name}`TauCeti.Place.valuation_trace_le_exp`: the
coefficient of $`\operatorname{Con} D + \operatorname{Diff}(F'/F)` at a place $`P'` over {lean}`P`
is $`e(P' \mid P) \cdot D(P) + d(P' \mid P)`. -/
theorem repartitionTrace_mem_adeleFiltration [Algebra k k'] [Algebra k' F']
    [IsScalarTower k k' F'] [Algebra.IsIntegral k k'] [Algebra.IsSeparable F F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') {D : Divisor k F}
    (β : ↥(relativeRepartitionSpace k F F'))
    (hβ : ((relativeRepartitionPullback k k' F F' β : ↥(repartitionSpace k' F')) :
      Place k' F' → F') ∈
        adeleFiltration (Divisor.conorm k' F' D + Divisor.different k' F' hF)) :
    ((repartitionTrace k F F' hF β : ↥(repartitionSpace k F)) : Place k F → F) ∈
      adeleFiltration D := by
  rw [mem_adeleFiltration_iff] at hβ ⊢
  intro P
  rw [repartitionTrace_apply]
  refine Place.valuation_trace_le_exp k F hF' P (D.coeff P) fun P' hP' ↦ ?_
  have h := hβ P'
  rw [relativeRepartitionPullback_apply] at h
  rwa [AlgebraicGeometry.WeilDivisor.coeff_add, Divisor.coeff_conorm, Divisor.coeff_different,
    hP'] at h

end Trace

end TauCeti

end
