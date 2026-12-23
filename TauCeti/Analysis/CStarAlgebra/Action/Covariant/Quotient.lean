/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Action.Ideal

set_option doc.verso true

/-!
# Quotient descent of covariant representations and multiplier homomorphisms

Let $`q` be a surjective equivariant $`\star`-homomorphism ({name}`TauCeti.CStarAction.Hom`
$`\alpha \to \beta`) from $`(A, G, \alpha)` onto $`(B, G, \beta)` (for instance, the canonical
quotient projection {name}`TauCeti.CStarAction.quotientMkHom` $`\alpha \to \alpha/I` modulo a closed
$`\alpha`-invariant two-sided ideal $`I`).

* Every covariant representation $`P` of $`\alpha` on $`H`
  ({name}`TauCeti.CStarAction.CovariantRepresentation`) whose coefficient representation
  annihilates $`\ker q` descends uniquely to a covariant representation
  ({forward}`TauCeti.CStarAction.CovariantRepresentation.descend`) of $`\beta` on the same
  Hilbert space $`H`, keeping the group representation
  ({name}`TauCeti.CStarAction.CovariantRepresentation.group`) unchanged, whose pullback
  ({name}`TauCeti.CStarAction.CovariantRepresentation.comap`) along $`q` is $`P`.
* Every multiplier-valued covariant homomorphism $`M` of $`\alpha` into
  $`\mathcal{M}(\mathbb{C}, C)` ({name}`TauCeti.CStarAction.CovariantMultiplierHom`) whose
  coefficient map annihilates $`\ker q` descends uniquely to a multiplier-valued covariant
  homomorphism ({forward}`TauCeti.CStarAction.CovariantMultiplierHom.descend`) of $`\beta` into
  $`\mathcal{M}(\mathbb{C}, C)` whose pullback
  ({name}`TauCeti.CStarAction.CovariantMultiplierHom.comap`) along $`q` is $`M`, preserving
  multiplier nondegeneracy, pushforwards along nondegenerate multiplier homomorphisms,
  Hilbert-space extensions, and Bochner integration on $`C_c(G, A)`.

Specializing $`q` to {name}`TauCeti.CStarAction.quotientMkHom` gives
{forward}`TauCeti.CStarAction.CovariantRepresentation.quotientLift` and
{forward}`TauCeti.CStarAction.CovariantMultiplierHom.quotientLift` on concrete quotient actions
{name}`TauCeti.CStarAction.quotient` $`\alpha/I`, characterizing Hilbert-space and
multiplier-valued covariant pairs of $`\alpha` whose coefficient map vanishes on $`I` (with no
universe restriction on $`H` or $`C`) and supplying the representation-level input for exactness
in the middle of the full crossed-product sequence.

## Main declarations

* {forward}`TauCeti.CStarAction.CovariantRepresentation.descend` and
  {forward}`TauCeti.CStarAction.CovariantRepresentation.quotientLift`: descent of Hilbert-space
  covariant representations along surjective equivariant homomorphisms and C⋆-quotients, with
  uniqueness ({forward}`TauCeti.CStarAction.CovariantRepresentation.eq_descend_iff`,
  {forward}`TauCeti.CStarAction.CovariantRepresentation.exists_comap_eq_iff`,
  {forward}`TauCeti.CStarAction.CovariantRepresentation.eq_quotientLift_iff`,
  {forward}`TauCeti.CStarAction.CovariantRepresentation.exists_comap_quotientMkHom_eq_iff`) and
  integration compatibility.
* {forward}`TauCeti.CStarAction.CovariantMultiplierHom.descend` and
  {forward}`TauCeti.CStarAction.CovariantMultiplierHom.quotientLift`: descent of
  multiplier-valued covariant homomorphisms into $`\mathcal{M}(\mathbb{C}, C)`, with uniqueness
  ({forward}`TauCeti.CStarAction.CovariantMultiplierHom.eq_descend_iff`,
  {forward}`TauCeti.CStarAction.CovariantMultiplierHom.exists_comap_eq_iff`,
  {forward}`TauCeti.CStarAction.CovariantMultiplierHom.eq_quotientLift_iff`,
  {forward}`TauCeti.CStarAction.CovariantMultiplierHom.exists_comap_quotientMkHom_eq_iff`),
  pushforward compatibility ({forward}`TauCeti.CStarAction.CovariantMultiplierHom.map_descend`,
  {forward}`TauCeti.CStarAction.CovariantMultiplierHom.toCovariantRepresentation_descend`,
  {forward}`TauCeti.CStarAction.CovariantMultiplierHom.map_quotientLift`,
  {forward}`TauCeti.CStarAction.CovariantMultiplierHom.toCovariantRepresentation_quotientLift`),
  and strict Bochner integration compatibility.

## References

* Dana Williams, _Crossed Products of C⋆-Algebras_, Proposition 3.19.
* Iain Raeburn, _On crossed products and Takai duality_, Proc. Edinburgh Math. Soc. 31 (1988),
  321–330.
-/

public section

noncomputable section

open MeasureTheory UniformSpace
open scoped CStarAlgebra MultiplierAlgebra

namespace TauCeti.CStarAction

/-! # Descent of Hilbert-space covariant representations -/

namespace CovariantRepresentation

section Basic

variable {G A B H : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : CStarAction G A} {β : CStarAction G B} (P : CovariantRepresentation α H)

/-- Descend a covariant representation {lean}`P` along a surjective equivariant homomorphism
{lean}`q` whose kernel is annihilated by {lean}`P.coefficient` to a covariant representation of
{lean}`β` on {lean}`H`. -/
def descend (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → P.coefficient a = 0) : CovariantRepresentation β H where
  coefficient := q.toNonUnitalStarAlgHom.liftOfSurjective hq P.coefficient hker
  group := P.group
  isUnitary := P.isUnitary
  continuous_orbit := P.continuous_orbit
  covariance r b ξ := by
    obtain ⟨a, rfl⟩ := hq b
    rw [← q.map_action r a, ← q.coe_toNonUnitalStarAlgHom,
      NonUnitalStarAlgHom.liftOfSurjective_apply, NonUnitalStarAlgHom.liftOfSurjective_apply]
    exact P.covariance r a ξ

theorem descend_coefficient (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → P.coefficient a = 0) :
    (P.descend q hq hker).coefficient =
      q.toNonUnitalStarAlgHom.liftOfSurjective hq P.coefficient hker :=
  (rfl)

/-- The descended coefficient representation sends {lean}`q a` to {lean}`P.coefficient a`. -/
@[simp]
theorem descend_coefficient_apply (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → P.coefficient a = 0) (a : A) :
    (P.descend q hq hker).coefficient (q a) = P.coefficient a :=
  q.toNonUnitalStarAlgHom.liftOfSurjective_apply hq P.coefficient hker a

/-- Composing the descended coefficient representation with {lean}`q` recovers
{lean}`P.coefficient`. -/
@[simp]
theorem descend_coefficient_comp (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → P.coefficient a = 0) :
    (P.descend q hq hker).coefficient.comp q.toNonUnitalStarAlgHom = P.coefficient :=
  NonUnitalStarAlgHom.ext (P.descend_coefficient_apply q hq hker)

/-- Descent preserves the unitary group representation identically. -/
@[simp]
theorem descend_group (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → P.coefficient a = 0) :
    (P.descend q hq hker).group = P.group :=
  (rfl)

/-- Pulling back {lean}`P.descend q hq hker` along {lean}`q` recovers {lean}`P`. -/
@[simp]
theorem comap_descend (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → P.coefficient a = 0) :
    (P.descend q hq hker).comap q = P :=
  CovariantRepresentation.ext
    ((comap_coefficient _ q).trans (P.descend_coefficient_comp q hq hker)) (comap_group _ q)

/-- Uniqueness of descent: {lean}`Q = P.descend q hq hker` if and only if {lean}`Q.comap q = P`. -/
theorem eq_descend_iff (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → P.coefficient a = 0) {Q : CovariantRepresentation β H} :
    Q = P.descend q hq hker ↔ Q.comap q = P := by
  refine ⟨fun h => h ▸ P.comap_descend q hq hker, fun hQ => ?_⟩
  refine CovariantRepresentation.ext (NonUnitalStarAlgHom.ext fun b => ?_)
    (by simpa using congrArg group hQ)
  obtain ⟨a, rfl⟩ := hq b
  simpa using DFunLike.congr_fun (congrArg coefficient hQ) a

@[simp]
theorem descend_comap {Q : CovariantRepresentation β H} (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → (Q.comap q).coefficient a = 0) :
    (Q.comap q).descend q hq hker = Q :=
  (((Q.comap q).eq_descend_iff q hq hker).mpr rfl).symm

/-- A covariant representation {lean}`P` of {lean}`α` is the pullback along a surjective
{lean}`q : Hom α β` of some covariant representation of {lean}`β` precisely when
{lean}`P.coefficient` vanishes on $`\ker q`. -/
theorem exists_comap_eq_iff (q : Hom α β) (hq : Function.Surjective q) :
    (∃ Q : CovariantRepresentation β H, Q.comap q = P) ↔
      ∀ a, q a = 0 → P.coefficient a = 0 :=
  ⟨fun ⟨Q, hQ⟩ a ha => by
      have := DFunLike.congr_fun (congrArg coefficient hQ) a
      simpa [ha] using this.symm,
    fun hker => ⟨P.descend q hq hker, P.comap_descend q hq hker⟩⟩

/-- Descent along a surjective equivariant map preserves and reflects coefficient nondegeneracy. -/
@[simp]
theorem isNondegenerate_descend_coefficient_iff (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → P.coefficient a = 0) :
    (P.descend q hq hker).coefficient.IsNondegenerate ↔ P.coefficient.IsNondegenerate := by
  simp only [NonUnitalStarAlgHom.isNondegenerate_iff_dense,
    ← hq.iUnion_comp (fun b => Set.range ((P.descend q hq hker).coefficient b)),
    descend_coefficient_apply]

/-- Descend a covariant representation {lean}`P` vanishing on a closed {lean}`α`-invariant two-sided
ideal {lean}`I` to a covariant representation of the concrete quotient action
{lean}`α.quotient I hI`. -/
def quotientLift (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) :
    CovariantRepresentation (α.quotient I hI) H :=
  P.descend (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) fun a ha =>
    hP a (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ((α.quotientMkHom_apply I hI a).symm.trans ha))

theorem quotientLift_def (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) :
    P.quotientLift I hI hP =
      P.descend (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) (fun a ha =>
        hP a (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
          ((α.quotientMkHom_apply I hI a).symm.trans ha))) :=
  (rfl)

@[simp]
theorem quotientLift_coefficient_mk (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) (a : A) :
    (P.quotientLift I hI hP).coefficient (TwoSidedIdeal.Quotient.mk I a) = P.coefficient a := by
  rw [quotientLift, ← α.quotientMkHom_apply I hI, descend_coefficient_apply]

theorem quotientLift_coefficient (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) :
    (P.quotientLift I hI hP).coefficient =
      TwoSidedIdeal.Quotient.liftStarAlgHom I P.coefficient hP :=
  TwoSidedIdeal.Quotient.nonUnitalStarAlgHom_ext <|
    NonUnitalStarAlgHom.ext fun a => by simp

@[simp]
theorem quotientLift_coefficient_comp (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) :
    (P.quotientLift I hI hP).coefficient.comp (TwoSidedIdeal.Quotient.mkStarAlgHom I) =
      P.coefficient :=
  NonUnitalStarAlgHom.ext fun a => by
    simp [NonUnitalStarAlgHom.comp_apply, P.quotientLift_coefficient_mk I hI hP]

@[simp]
theorem quotientLift_group (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) :
    (P.quotientLift I hI hP).group = P.group :=
  (rfl)

@[simp]
theorem comap_quotientLift_quotientMkHom (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) :
    (P.quotientLift I hI hP).comap (α.quotientMkHom I hI) = P :=
  P.comap_descend (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) _

/-- {lean}`Q = P.quotientLift I hI hP` if and only if pulling {lean}`Q` back along
{lean}`α.quotientMkHom I hI` recovers {lean}`P`. -/
theorem eq_quotientLift_iff (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) {Q : CovariantRepresentation (α.quotient I hI) H} :
    Q = P.quotientLift I hI hP ↔ Q.comap (α.quotientMkHom I hI) = P :=
  P.eq_descend_iff (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) _

@[simp]
theorem quotientLift_comap_quotientMkHom (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    {Q : CovariantRepresentation (α.quotient I hI) H}
    (hQ : ∀ a ∈ I, (Q.comap (α.quotientMkHom I hI)).coefficient a = 0) :
    (Q.comap (α.quotientMkHom I hI)).quotientLift I hI hQ = Q :=
  (((Q.comap (α.quotientMkHom I hI)).eq_quotientLift_iff I hI hQ).mpr rfl).symm

/-- {lean}`P` factors through {lean}`α.quotient I hI` precisely when {lean}`P.coefficient` vanishes
on {lean}`I`. -/
theorem exists_comap_quotientMkHom_eq_iff (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A)) :
    (∃ Q : CovariantRepresentation (α.quotient I hI) H, Q.comap (α.quotientMkHom I hI) = P) ↔
      ∀ a ∈ I, P.coefficient a = 0 := by
  rw [P.exists_comap_eq_iff (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI)]
  simp only [α.quotientMkHom_apply I hI, TwoSidedIdeal.Quotient.eq_zero_iff_mem]

@[simp]
theorem isNondegenerate_quotientLift_coefficient_iff (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) :
    (P.quotientLift I hI hP).coefficient.IsNondegenerate ↔ P.coefficient.IsNondegenerate :=
  P.isNondegenerate_descend_coefficient_iff (α.quotientMkHom I hI)
    (α.quotientMkHom_surjective I hI) _

end Basic

section Integration

variable {G A B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : CStarAction G A} {β : CStarAction G B}
  (P : CovariantRepresentation α H) (q : Hom α β) (hq : Function.Surjective q)
  (hker : ∀ a, q a = 0 → P.coefficient a = 0) (μ : Measure G)

/-- Integrating {lean}`P.descend q hq hker` against {lean}`q.convolutionMap μ f` agrees with
integrating {lean}`P`. -/
@[simp]
theorem integratedOperator_descend_convolutionMap
    [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ] (f : ConvolutionAlgebra α μ) :
    (P.descend q hq hker).integratedOperator μ (q.convolutionMap μ f).ofConv =
      P.integratedOperator μ f.ofConv := by
  rw [← (P.descend q hq hker).integratedOperator_comap q μ f, P.comap_descend q hq hker]

/-- Integrating {lean}`P.descend q hq hker` on the twisted L¹ completion agrees with integrating
{lean}`P` along {lean}`q.convolutionMapL1 μ`. -/
@[simp]
theorem integratedOperatorL1_descend_convolutionMapL1
    [BorelSpace G] [MeasurableMul G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (x : Completion (ConvolutionAlgebra α μ)) :
    (P.descend q hq hker).integratedOperatorL1 μ (q.convolutionMapL1 μ x) =
      P.integratedOperatorL1 μ x := by
  rw [← (P.descend q hq hker).integratedOperatorL1_comap q μ x, P.comap_descend q hq hker]

/-- Under a left Haar measure, {lean}`(P.descend q hq hker).integratedStarAlgHom μ` factors
{lean}`P.integratedStarAlgHom μ` through {lean}`q.convolutionMap μ`. -/
@[simp]
theorem integratedStarAlgHom_descend_comp_convolutionMap [BorelSpace G] [μ.IsHaarMeasure] :
    ((P.descend q hq hker).integratedStarAlgHom μ).comp (q.convolutionMap μ) =
      P.integratedStarAlgHom μ :=
  NonUnitalStarAlgHom.ext fun _ => by simp

@[simp]
theorem integratedOperator_quotientLift_convolutionMap
    [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) (f : ConvolutionAlgebra α μ) :
    (P.quotientLift I hI hP).integratedOperator μ
        ((α.quotientMkHom I hI).convolutionMap μ f).ofConv =
      P.integratedOperator μ f.ofConv :=
  P.integratedOperator_descend_convolutionMap (α.quotientMkHom I hI)
    (α.quotientMkHom_surjective I hI) _ μ f

@[simp]
theorem integratedOperatorL1_quotientLift_convolutionMapL1
    [BorelSpace G] [MeasurableMul G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) (x : Completion (ConvolutionAlgebra α μ)) :
    (P.quotientLift I hI hP).integratedOperatorL1 μ
        ((α.quotientMkHom I hI).convolutionMapL1 μ x) =
      P.integratedOperatorL1 μ x :=
  P.integratedOperatorL1_descend_convolutionMapL1 (α.quotientMkHom I hI)
    (α.quotientMkHom_surjective I hI) _ μ x

@[simp]
theorem integratedStarAlgHom_quotientLift_comp_convolutionMap [BorelSpace G] [μ.IsHaarMeasure]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hP : ∀ a ∈ I, P.coefficient a = 0) :
    ((P.quotientLift I hI hP).integratedStarAlgHom μ).comp
        ((α.quotientMkHom I hI).convolutionMap μ) =
      P.integratedStarAlgHom μ :=
  P.integratedStarAlgHom_descend_comp_convolutionMap (α.quotientMkHom I hI)
    (α.quotientMkHom_surjective I hI) _ μ

end Integration

end CovariantRepresentation

/-! # Descent of multiplier-valued covariant homomorphisms -/

namespace CovariantMultiplierHom

section Basic

variable {G A B C D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
  {α : CStarAction G A} {β : CStarAction G B} (M : CovariantMultiplierHom α C)

/-- Descend a multiplier-valued covariant homomorphism {lean}`M` along a surjective equivariant
homomorphism {lean}`q` whose kernel is annihilated by {lean}`M.coefficient`. -/
def descend (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) : CovariantMultiplierHom β C where
  coefficient := q.toNonUnitalStarAlgHom.liftOfSurjective hq M.coefficient hker
  group := M.group
  continuous_group_fst := M.continuous_group_fst
  covariance r b := by
    obtain ⟨a, rfl⟩ := hq b
    rw [← q.map_action r a, ← q.coe_toNonUnitalStarAlgHom,
      NonUnitalStarAlgHom.liftOfSurjective_apply, NonUnitalStarAlgHom.liftOfSurjective_apply]
    exact M.covariance r a

theorem descend_coefficient (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) :
    (M.descend q hq hker).coefficient =
      q.toNonUnitalStarAlgHom.liftOfSurjective hq M.coefficient hker :=
  (rfl)

/-- The descended coefficient map sends {lean}`q a` to {lean}`M.coefficient a`. -/
@[simp]
theorem descend_coefficient_apply (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) (a : A) :
    (M.descend q hq hker).coefficient (q a) = M.coefficient a :=
  q.toNonUnitalStarAlgHom.liftOfSurjective_apply hq M.coefficient hker a

/-- Composing {lean}`(M.descend q hq hker).coefficient` with {lean}`q` recovers
{lean}`M.coefficient`. -/
@[simp]
theorem descend_coefficient_comp (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) :
    (M.descend q hq hker).coefficient.comp q.toNonUnitalStarAlgHom = M.coefficient :=
  NonUnitalStarAlgHom.ext (M.descend_coefficient_apply q hq hker)

/-- Descent preserves the unitary multiplier group homomorphism identically. -/
@[simp]
theorem descend_group (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) :
    (M.descend q hq hker).group = M.group :=
  (rfl)

/-- Pulling back {lean}`M.descend q hq hker` along {lean}`q` recovers {lean}`M`. -/
@[simp]
theorem comap_descend (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) :
    (M.descend q hq hker).comap q = M :=
  ext ((comap_coefficient _ q).trans (M.descend_coefficient_comp q hq hker)) (comap_group _ q)

/-- Uniqueness of descent: {lean}`N = M.descend q hq hker` if and only if {lean}`N.comap q = M`. -/
theorem eq_descend_iff (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) {N : CovariantMultiplierHom β C} :
    N = M.descend q hq hker ↔ N.comap q = M := by
  refine ⟨fun h => h ▸ M.comap_descend q hq hker, fun hN => ?_⟩
  refine ext (NonUnitalStarAlgHom.ext fun b => ?_) (by simpa using congrArg group hN)
  obtain ⟨a, rfl⟩ := hq b
  simpa using DFunLike.congr_fun (congrArg coefficient hN) a

@[simp]
theorem descend_comap {N : CovariantMultiplierHom β C} (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → (N.comap q).coefficient a = 0) :
    (N.comap q).descend q hq hker = N :=
  (((N.comap q).eq_descend_iff q hq hker).mpr rfl).symm

/-- A covariant multiplier homomorphism {lean}`M` of {lean}`α` factors through a surjective
{lean}`q : Hom α β` precisely when {lean}`M.coefficient` vanishes on $`\ker q`. -/
theorem exists_comap_eq_iff (q : Hom α β) (hq : Function.Surjective q) :
    (∃ N : CovariantMultiplierHom β C, N.comap q = M) ↔
      ∀ a, q a = 0 → M.coefficient a = 0 :=
  ⟨fun ⟨N, hN⟩ a ha => by
      have := DFunLike.congr_fun (congrArg coefficient hN) a
      simpa [ha] using this.symm,
    fun hker => ⟨M.descend q hq hker, M.comap_descend q hq hker⟩⟩

/-- Descent along a surjective equivariant map preserves and reflects multiplier nondegeneracy. -/
@[simp]
theorem isMultiplierNondegenerate_descend_coefficient_iff (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) :
    (M.descend q hq hker).coefficient.IsMultiplierNondegenerate ↔
      M.coefficient.IsMultiplierNondegenerate := by
  rw [NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense_span_comp hq.denseRange]
  simp_rw [descend_coefficient_apply]
  exact NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.symm

/-- Pushing forward along a nondegenerate multiplier homomorphism commutes with {name}`descend`. -/
theorem map_descend (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0)
    {ψ : C →⋆ₙₐ[ℂ] 𝓜(ℂ, D)} (hψ : ψ.IsMultiplierNondegenerate) :
    (M.descend q hq hker).map hψ =
      (M.map hψ).descend q hq (fun a ha => by simp [hker a ha]) :=
  ((M.map hψ).eq_descend_iff q hq _).mpr <| by rw [← map_comap, M.comap_descend]

/-- Extending to a Hilbert space via a nondegenerate representation commutes with {name}`descend`.
-/
@[simp]
theorem toCovariantRepresentation_descend (q : Hom α β) (hq : Function.Surjective q)
    (hker : ∀ a, q a = 0 → M.coefficient a = 0) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : C →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hρ : ρ.IsNondegenerate) :
    (M.descend q hq hker).toCovariantRepresentation hρ =
      (M.toCovariantRepresentation hρ).descend q hq (fun a ha => by simp [hker a ha]) :=
  ((M.toCovariantRepresentation hρ).eq_descend_iff q hq _).mpr <| by
    rw [← toCovariantRepresentation_comap, M.comap_descend]

/-- Descend a covariant multiplier homomorphism {lean}`M` vanishing on a closed {lean}`α`-invariant
two-sided ideal {lean}`I` to the concrete quotient action {lean}`α.quotient I hI`. -/
def quotientLift (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) :
    CovariantMultiplierHom (α.quotient I hI) C :=
  M.descend (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) fun a ha =>
    hM a (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ((α.quotientMkHom_apply I hI a).symm.trans ha))

theorem quotientLift_def (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) :
    M.quotientLift I hI hM =
      M.descend (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) (fun a ha =>
        hM a (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
          ((α.quotientMkHom_apply I hI a).symm.trans ha))) :=
  (rfl)

@[simp]
theorem quotientLift_coefficient_mk (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) (a : A) :
    (M.quotientLift I hI hM).coefficient (TwoSidedIdeal.Quotient.mk I a) = M.coefficient a := by
  rw [quotientLift, ← α.quotientMkHom_apply I hI, descend_coefficient_apply]

theorem quotientLift_coefficient (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) :
    (M.quotientLift I hI hM).coefficient =
      TwoSidedIdeal.Quotient.liftStarAlgHom I M.coefficient hM :=
  TwoSidedIdeal.Quotient.nonUnitalStarAlgHom_ext <|
    NonUnitalStarAlgHom.ext fun a => by simp

@[simp]
theorem quotientLift_coefficient_comp (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) :
    (M.quotientLift I hI hM).coefficient.comp (TwoSidedIdeal.Quotient.mkStarAlgHom I) =
      M.coefficient :=
  NonUnitalStarAlgHom.ext fun a => by
    simp [NonUnitalStarAlgHom.comp_apply, M.quotientLift_coefficient_mk I hI hM]

@[simp]
theorem quotientLift_group (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) :
    (M.quotientLift I hI hM).group = M.group :=
  (rfl)

@[simp]
theorem comap_quotientLift_quotientMkHom (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) :
    (M.quotientLift I hI hM).comap (α.quotientMkHom I hI) = M :=
  M.comap_descend (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) _

/-- {lean}`N = M.quotientLift I hI hM` if and only if pulling {lean}`N` back along
{lean}`α.quotientMkHom I hI` recovers {lean}`M`. -/
theorem eq_quotientLift_iff (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) {N : CovariantMultiplierHom (α.quotient I hI) C} :
    N = M.quotientLift I hI hM ↔ N.comap (α.quotientMkHom I hI) = M :=
  M.eq_descend_iff (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) _

@[simp]
theorem quotientLift_comap_quotientMkHom (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    {N : CovariantMultiplierHom (α.quotient I hI) C}
    (hN : ∀ a ∈ I, (N.comap (α.quotientMkHom I hI)).coefficient a = 0) :
    (N.comap (α.quotientMkHom I hI)).quotientLift I hI hN = N :=
  (((N.comap (α.quotientMkHom I hI)).eq_quotientLift_iff I hI hN).mpr rfl).symm

/-- {lean}`M` factors through {lean}`α.quotient I hI` precisely when {lean}`M.coefficient` vanishes
on {lean}`I`. -/
theorem exists_comap_quotientMkHom_eq_iff (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A)) :
    (∃ N : CovariantMultiplierHom (α.quotient I hI) C, N.comap (α.quotientMkHom I hI) = M) ↔
      ∀ a ∈ I, M.coefficient a = 0 := by
  rw [M.exists_comap_eq_iff (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI)]
  simp only [α.quotientMkHom_apply I hI, TwoSidedIdeal.Quotient.eq_zero_iff_mem]

@[simp]
theorem isMultiplierNondegenerate_quotientLift_coefficient_iff (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) :
    (M.quotientLift I hI hM).coefficient.IsMultiplierNondegenerate ↔
      M.coefficient.IsMultiplierNondegenerate :=
  M.isMultiplierNondegenerate_descend_coefficient_iff (α.quotientMkHom I hI)
    (α.quotientMkHom_surjective I hI) _

/-- Pushing forward along a nondegenerate multiplier homomorphism commutes with
{name}`quotientLift`. -/
theorem map_quotientLift (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0)
    {ψ : C →⋆ₙₐ[ℂ] 𝓜(ℂ, D)} (hψ : ψ.IsMultiplierNondegenerate) :
    (M.quotientLift I hI hM).map hψ =
      (M.map hψ).quotientLift I hI (fun a ha => by simp [hM a ha]) :=
  M.map_descend (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) _ hψ

/-- Extending to a Hilbert space via a nondegenerate representation commutes with
{name}`quotientLift`. -/
@[simp]
theorem toCovariantRepresentation_quotientLift (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : C →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hρ : ρ.IsNondegenerate) :
    (M.quotientLift I hI hM).toCovariantRepresentation hρ =
      (M.toCovariantRepresentation hρ).quotientLift I hI (fun a ha => by simp [hM a ha]) :=
  M.toCovariantRepresentation_descend (α.quotientMkHom I hI) (α.quotientMkHom_surjective I hI) _ hρ

end Basic

section Integration

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : CStarAction G A} {β : CStarAction G B}
  (M : CovariantMultiplierHom α C) (q : Hom α β) (hq : Function.Surjective q)
  (hker : ∀ a, q a = 0 → M.coefficient a = 0) (μ : Measure G)

/-- Strict Bochner integration of {lean}`M.descend q hq hker` on {lean}`q.convolutionMap μ f` agrees
with integrating {lean}`M` on {lean}`f`. -/
@[simp]
theorem integratedMultiplier_descend_convolutionMap
    [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ] (f : ConvolutionAlgebra α μ) :
    (M.descend q hq hker).integratedMultiplier μ (q.convolutionMap μ f).ofConv =
      M.integratedMultiplier μ f.ofConv := by
  rw [← (M.descend q hq hker).integratedMultiplier_comap μ q f, M.comap_descend q hq hker]

/-- Under a left Haar measure, {lean}`(M.descend q hq hker).integratedStarAlgHom μ` factors
{lean}`M.integratedStarAlgHom μ` through {lean}`q.convolutionMap μ`. -/
@[simp]
theorem integratedStarAlgHom_descend_comp_convolutionMap [BorelSpace G] [μ.IsHaarMeasure] :
    ((M.descend q hq hker).integratedStarAlgHom μ).comp (q.convolutionMap μ) =
      M.integratedStarAlgHom μ := by
  rw [← (M.descend q hq hker).integratedStarAlgHom_comap μ q, M.comap_descend q hq hker]

@[simp]
theorem integratedMultiplier_quotientLift_convolutionMap
    [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) (f : ConvolutionAlgebra α μ) :
    (M.quotientLift I hI hM).integratedMultiplier μ
        ((α.quotientMkHom I hI).convolutionMap μ f).ofConv =
      M.integratedMultiplier μ f.ofConv :=
  M.integratedMultiplier_descend_convolutionMap (α.quotientMkHom I hI)
    (α.quotientMkHom_surjective I hI) _ μ f

@[simp]
theorem integratedStarAlgHom_quotientLift_comp_convolutionMap [BorelSpace G] [μ.IsHaarMeasure]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a => α g a) (I : Set A))
    (hM : ∀ a ∈ I, M.coefficient a = 0) :
    ((M.quotientLift I hI hM).integratedStarAlgHom μ).comp
        ((α.quotientMkHom I hI).convolutionMap μ) =
      M.integratedStarAlgHom μ :=
  M.integratedStarAlgHom_descend_comp_convolutionMap (α.quotientMkHom I hI)
    (α.quotientMkHom_surjective I hI) _ μ

end Integration

end CovariantMultiplierHom

end TauCeti.CStarAction
