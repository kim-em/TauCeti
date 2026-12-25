/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Endomorphism
public import TauCeti.NumberTheory.NumberField.Global.Orders.IdealClassMonoid
public import TauCeti.NumberTheory.NumberField.Global.Orders.Lattice
public import TauCeti.NumberTheory.NumberField.ComplexEmbedding.IsReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Fractional ideals of imaginary quadratic orders as period lattices

Let $`K` be a quadratic number field with a complex embedding $`\sigma`, a ring homomorphism from
$`K` to $`\mathbb{C}`, that is not real, so $`K` is imaginary quadratic and $`\sigma` is one of its
two complex embeddings (the choice of $`\sigma` is the orientation). Let $`O` be an order of $`K`
and $`I` a nonzero fractional ideal of $`O`. A $`\mathbb{Z}`-basis $`v_0, v_1` of $`I` is a
$`\mathbb{Q}`-basis of $`K`, and $`\sigma v_0, \sigma v_1` are linearly independent over
$`\mathbb{R}`: otherwise every $`\sigma x = p \sigma v_0 + q \sigma v_1` would lie on one real line
through $`0` together with $`\sigma 1 = 1`, making $`\sigma` real. So $`\sigma(I)` is the lattice of
a period pair
({forward (full := TauCeti.GlobalNumberFields.NumberFieldOrder.exists_periodPair_lattice_eq)}`exists_periodPair_lattice_eq`),
and $`I` has a complex elliptic curve $`E_I = \mathbb{C} / \sigma(I)`. For the order of discriminant
$`-n` in the model $`\mathbb{Q}(\sqrt{-}n)` with its distinguished embedding and an invertible
ideal, this lattice is
{name (scope := "TauCeti.NumberTheory.QuadraticOrder.ComplexFractionalIdeal")}`TauCeti.QuadraticOrder.complexFractionalIdeal`,
studied through binary quadratic forms in
{module -checked}`TauCeti.NumberTheory.BinaryQuadraticForm.PicAction`; here the order, the field,
the orientation and the nonzero fractional ideal are arbitrary.

This file proves the endomorphism-order comparison for these lattices:

* the multiplier ring $`\{\alpha \in \mathbb{C} \mid \alpha \sigma(I) \subseteq \sigma(I)\}` of the
  lattice, its left order {lean}`fun (L : PeriodPair) => L.lattice.leftOrder`, is the image under
  $`\sigma` of the multiplier ring $`\{x \in K \mid x I \subseteq I\}` of the ideal
  ({forward (full := TauCeti.GlobalNumberFields.NumberFieldOrder.toSubring_leftOrder_lattice_eq_map)}`toSubring_leftOrder_lattice_eq_map`);
* $`O` lies in the multiplier ring of every fractional ideal, so it acts faithfully on
  $`E_I(\mathbb{C})` by the scalar maps
  ({forward (full := TauCeti.GlobalNumberFields.NumberFieldOrder.orderEndRingHom_injective)}`orderEndRingHom_injective`);
* for a proper ideal the multiplier ring of the lattice is the image of $`O`
  ({forward (full := TauCeti.GlobalNumberFields.NumberFieldOrder.leftOrderEquiv)}`leftOrderEquiv`),
  so $`O` gives exactly the scalar endomorphisms of $`E_I(\mathbb{C})` in the image of
  {name}`PeriodPair.endRingHom`.

Homothetic ideals give homothetic lattices, hence isomorphic curves. So the $`j`-invariant of $`E_I`
depends only on the ideal class of $`I` in the ideal class monoid of $`O`
({forward (full := TauCeti.GlobalNumberFields.IdealClassMonoid.jInvariant)}`IdealClassMonoid.jInvariant`),
and it is a value of the modular $`j`-function
({forward (full := TauCeti.GlobalNumberFields.IdealClassMonoid.exists_jInvariant_eq_j)}`IdealClassMonoid.exists_jInvariant_eq_j`).

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.leftOrderEquiv`: for a proper ideal $`I`,
  the order is isomorphic to the multiplier ring of the lattice $`\sigma(I)`, by $`\sigma`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.orderEndRingHom`: the action of $`O` on the
  points $`E_I(\mathbb{C})` by the scalar maps.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.jInvariant`: the $`j`-invariant of the curve
  of a nonzero fractional ideal.
* {forward}`TauCeti.GlobalNumberFields.IdealClassMonoid.jInvariant`: its descent to ideal classes.

## Main results

* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.exists_periodPair_lattice_eq`: $`\sigma(I)`
  is the lattice of a period pair.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.not_isReal_of_coe_lattice_eq`,
  {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.finrank_eq_two_of_coe_lattice_eq`:
  conversely, if $`\sigma(I)` is a period lattice, then $`\sigma` is not real and $`K` is quadratic.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.coe_lattice_mul_eq_image_mul`: the product
  of the lattices $`\sigma(I)` and $`\sigma(J)` is $`\sigma(IJ)`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.toSubring_leftOrder_lattice_eq_map`: the
  multiplier ring of $`\sigma(I)` is $`\sigma` of the multiplier ring of $`I`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.leftOrder_lattice_eq_map_of_isProper`: for a
  proper ideal it is $`\sigma(O)`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.orderEndRingHom_injective`: $`O` acts
  faithfully.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.exists_jInvariant_eq_j_and_mem_leftOrder`:
  each fractional ideal has a normalized period whose lattice is stable under the order.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.jInvariant_eq_of_homothetyCon`: homothetic
  ideals have the same $`j`-invariant.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.1.
* D. A. Cox, _Primes of the Form x² + ny²_, 2nd ed., Wiley, 2013, §10.
-/

public noncomputable section

open NumberField FractionalIdeal

namespace TauCeti.GlobalNumberFields

namespace NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K]

variable {O : NumberFieldOrder K} {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}

/-- *The lattice of a fractional ideal.* If {lean}`K` is quadratic and {lean}`σ` is not real, the
image of a nonzero fractional ideal {lean}`I` of an order is the lattice of a period pair. -/
theorem exists_periodPair_lattice_eq (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (hI : I ≠ 0) :
    ∃ L : PeriodPair, (L.lattice : Set ℂ) = σ '' I := by
  obtain ⟨b, hb⟩ := O.exists_basis_restrictScalars_eq_span hI
  set b' := b.reindex (finCongr hK)
  have hrange : Set.range b = {b' 0, b' 1} := by
    rw [← b.range_reindex (finCongr hK)]
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  have hspan : Submodule.span ℚ {b' 0, b' 1} = ⊤ := by
    rw [← hrange]
    exact b.span_eq
  refine ⟨⟨σ (b' 0), σ (b' 1), NumberField.linearIndependent_real_of_span_rat_eq_top hσ hspan⟩, ?_⟩
  have hI' : (I : Set K) = Submodule.span ℤ {b' 0, b' 1} := by
    rw [← hrange, ← hb, Submodule.coe_restrictScalars, coeToSet_coeToSubmodule]
  rw [hI', PeriodPair.lattice]
  -- `σ` maps the `ℤ`-span of `b'` onto the `ℤ`-span of its image, as a `ℤ`-linear map.
  simpa [Set.image_pair] using
    congrArg SetLike.coe (Submodule.map_span σ.toIntAlgHom.toLinearMap {b' 0, b' 1}).symm

/-- As a $`\mathbb{Z}`-module, a lattice $`\sigma(I)` is the image of {lean}`I` under {lean}`σ`. -/
theorem lattice_eq_map_of_coe_lattice_eq {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) :
    L.lattice = ((I : Submodule O.toSubalgebra K).restrictScalars ℤ).map
      σ.toIntAlgHom.toLinearMap :=
  SetLike.coe_injective (by simp [hL, coeToSet_coeToSubmodule])

/-- A fractional ideal whose image under {lean}`σ` is the lattice of a period pair is nonzero. -/
theorem ne_zero_of_coe_lattice_eq {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) : I ≠ 0 := by
  rintro rfl
  obtain ⟨y, hy, he⟩ : L.ω₁ ∈ σ '' (0 : FractionalIdeal _ K) :=
    hL ▸ SetLike.mem_coe.mpr L.ω₁_mem_lattice
  exact L.ω₁_ne_zero (by rw [← he, (mem_zero_iff _).mp hy, map_zero])

/-- If the image of a fractional ideal under {lean}`σ` is the lattice of a period pair, then
{lean}`σ` is not real: a real embedding would put both periods on the real line. -/
theorem not_isReal_of_coe_lattice_eq {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) : ¬ ComplexEmbedding.IsReal σ := by
  intro hσ
  have hreal {z : ℂ} (hz : z ∈ L.lattice) : ∃ r : ℝ, (r : ℂ) = z := by
    rw [← SetLike.mem_coe, hL] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact ⟨hσ.embedding y, hσ.coe_embedding_apply y⟩
  obtain ⟨r₁, hr₁⟩ := hreal L.ω₁_mem_lattice
  obtain ⟨r₂, hr₂⟩ := hreal L.ω₂_mem_lattice
  -- `r₂ ω₁ - r₁ ω₂ = 0` is a real linear relation between the periods.
  obtain ⟨-, h⟩ := LinearIndependent.pair_iff.mp L.indep r₂ (-r₁) (by
    rw [← hr₁, ← hr₂, Complex.real_smul, Complex.real_smul]
    push_cast
    ring)
  exact L.ω₁_ne_zero (by rw [← hr₁, neg_eq_zero.mp h, Complex.ofReal_zero])

/-- If the image of a nonzero fractional ideal under {lean}`σ` is the lattice of a period pair, then
{lean}`K` is quadratic: {lean}`I` is a free $`\mathbb{Z}`-module of rank $`[K : \mathbb{Q}]`, and
the lattice has rank two. -/
theorem finrank_eq_two_of_coe_lattice_eq {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) : Module.finrank ℚ K = 2 := by
  obtain ⟨b, hb⟩ := O.exists_basis_restrictScalars_eq_span (ne_zero_of_coe_lattice_eq hL)
  rw [← L.finrank_lattice, lattice_eq_map_of_coe_lattice_eq hL, hb,
    ← (Submodule.equivMapOfInjective σ.toIntAlgHom.toLinearMap σ.injective _).finrank_eq,
    finrank_span_eq_card (b.linearIndependent.restrict_scalars' ℤ), Fintype.card_fin]

/-- *The lattice of a product of ideals.* If the lattices of {lean}`L` and {lean}`M` are
$`\sigma(I)` and $`\sigma(J)`, then the product of the two lattices is $`\sigma(IJ)`. -/
theorem coe_lattice_mul_eq_image_mul {σ : K →+* ℂ}
    {J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} {L M : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) (hM : (M.lattice : Set ℂ) = σ '' J) :
    ((L.lattice * M.lattice : Submodule ℤ ℂ) : Set ℂ) = σ '' (I * J : FractionalIdeal _ K) := by
  rw [lattice_eq_map_of_coe_lattice_eq hL, lattice_eq_map_of_coe_lattice_eq hM,
    ← Submodule.map_mul, ← Submodule.restrictScalars_mul, ← coeToSet_coeToSubmodule (I * J),
    coeToSubmodule_mul]
  simp

/-- If $`\sigma(O)` maps $`\Lambda` into itself, then so does $`\sigma(\mathfrak{n})` for an ideal
{lean}`𝔫` of {lean}`O`: the lattice $`\sigma(\mathfrak{n}) \Lambda` lies in $`\Lambda`. -/
theorem lattice_mul_le_lattice {σ : K →+* ℂ} {𝔫 : Ideal O.toSubalgebra} {A L : PeriodPair}
    (hA : (A.lattice : Set ℂ) = σ '' (𝔫 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    (hL : O.toSubalgebra.map σ.toIntAlgHom ≤ L.lattice.leftOrder) :
    A.lattice * L.lattice ≤ L.lattice := by
  refine Submodule.mul_le.mpr fun a ha z hz ↦ ?_
  rw [← SetLike.mem_coe, hA] at ha
  obtain ⟨y, hy, rfl⟩ := ha
  obtain ⟨x, -, rfl⟩ := (mem_coeIdeal _).mp hy
  exact Submodule.mem_leftOrder_iff.mp (hL ⟨x, x.property, rfl⟩) z hz

/-- *The endomorphism-order comparison.* If the lattice of {lean}`L` is $`\sigma(I)`, its multiplier
ring $`\{\alpha \in \mathbb{C} \mid \alpha \sigma(I) \subseteq \sigma(I)\}` is the image under
{lean}`σ` of the multiplier ring of {lean}`I`. -/
theorem toSubring_leftOrder_lattice_eq_map {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) :
    L.lattice.leftOrder.toSubring = (O.multiplierRing I).map σ := by
  have hmem : ∀ z, z ∈ L.lattice ↔ ∃ y ∈ I, σ y = z := fun z ↦ by
    rw [← SetLike.mem_coe, hL]
    rfl
  -- `σ(I)` contains the nonzero period `ω₁`.
  obtain ⟨y₀, hy₀, hσy₀⟩ := (hmem _).mp L.ω₁_mem_lattice
  replace hσy₀ : σ y₀ ≠ 0 := hσy₀ ▸ L.ω₁_ne_zero
  ext α
  rw [Subalgebra.mem_toSubring, Submodule.mem_leftOrder_iff, Subring.mem_map]
  constructor
  · intro h
    obtain ⟨y₁, -, e⟩ := (hmem _).mp (h _ ((hmem _).mpr ⟨y₀, hy₀, rfl⟩))
    have hα : σ (y₁ / y₀) = α := by rw [map_div₀, e, mul_div_cancel_right₀ _ hσy₀]
    refine ⟨y₁ / y₀, (O.mem_multiplierRing_iff I _).mpr fun y hy ↦ ?_, hα⟩
    obtain ⟨y', hy', e'⟩ := (hmem _).mp (h _ ((hmem _).mpr ⟨y, hy, rfl⟩))
    rwa [σ.injective (e'.trans (by rw [map_mul, hα]) : σ y' = σ (y₁ / y₀ * y))] at hy'
  · rintro ⟨x, hx, rfl⟩ z hz
    obtain ⟨y, hy, rfl⟩ := (hmem _).mp hz
    exact (hmem _).mpr ⟨x * y, (O.mem_multiplierRing_iff I x).mp hx y hy, map_mul σ x y⟩

/-- For a proper fractional ideal {lean}`I`, the multiplier ring of the lattice $`\sigma(I)` is
$`\sigma(O)`. -/
theorem leftOrder_lattice_eq_map_of_isProper {σ : K →+* ℂ} (hI : O.IsProperFractionalIdeal I)
    {L : PeriodPair} (hL : (L.lattice : Set ℂ) = σ '' I) :
    L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom := by
  refine Subalgebra.toSubring_injective ?_
  rw [toSubring_leftOrder_lattice_eq_map hL, (O.isProperFractionalIdeal_def I).mp hI]
  rfl

/-- For a proper fractional ideal {lean}`I`, the order is isomorphic by {lean}`σ` to the multiplier
ring of the lattice $`\sigma(I)`. -/
def leftOrderEquiv {σ : K →+* ℂ} (hI : O.IsProperFractionalIdeal I) {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) : O.toSubalgebra ≃ₐ[ℤ] L.lattice.leftOrder :=
  (O.toSubalgebra.equivMapOfInjective σ.toIntAlgHom σ.injective).trans
    (Subalgebra.equivOfEq _ _ (leftOrder_lattice_eq_map_of_isProper hI hL).symm)

/-- {name}`leftOrderEquiv` is {lean}`σ`. -/
@[simp]
lemma coe_leftOrderEquiv {σ : K →+* ℂ} (hI : O.IsProperFractionalIdeal I) {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) (x : O.toSubalgebra) :
    (leftOrderEquiv hI hL x : ℂ) = σ x :=
  (rfl)

/-- The image of an order element acts on the period lattice of any fractional ideal. -/
theorem map_mem_leftOrder_lattice {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) (x : O.toSubalgebra) :
    σ x ∈ L.lattice.leftOrder := by
  rw [← Subalgebra.mem_toSubring, toSubring_leftOrder_lattice_eq_map hL]
  exact Subring.mem_map.mpr ⟨x, O.order_le_multiplierRing I x.property, rfl⟩

/-- The action of the order on the points $`E_I(\mathbb{C})` of the curve of a fractional ideal
{lean}`I`: $`x \in O` acts by the scalar map of $`\sigma x`, which lies in the multiplier ring of
$`\sigma(I)` because $`x I \subseteq I`. -/
def orderEndRingHom {σ : K →+* ℂ} {L : PeriodPair} (hL : (L.lattice : Set ℂ) = σ '' I) :
    O.toSubalgebra →+* AddMonoid.End L.weierstrassCurve.toAffine.Point :=
  L.endRingHom.comp ((σ.toIntAlgHom.comp O.toSubalgebra.val).codRestrict L.lattice.leftOrder
    (map_mem_leftOrder_lattice hL) : O.toSubalgebra →+* L.lattice.leftOrder)

/-- An element {lean}`x` of the order acts on the curve of {lean}`I` by
$`P(z) \mapsto P(\sigma(x) z)`. -/
@[simp]
lemma orderEndRingHom_weierstrassPoint {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) (x : O.toSubalgebra) (z : ℂ) :
    orderEndRingHom hL x (L.weierstrassPoint z) = L.weierstrassPoint (σ x * z) :=
  L.endRingHom_weierstrassPoint _ z

/-- *The order acts faithfully* on the points of the curve of a fractional ideal. For a proper
ideal, {name}`leftOrderEquiv` shows that every scalar endomorphism in the image of
{name}`PeriodPair.endRingHom` comes from it. -/
theorem orderEndRingHom_injective {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) :
    Function.Injective (orderEndRingHom hL) := fun _ _ h ↦
  Subtype.val_injective (σ.injective (congrArg Subtype.val (L.endRingHom_injective h)))

/-! ### The $`j`-invariant of an ideal class -/

/-- If the lattice of {lean}`L` is $`\sigma(I)` and $`J = x I`, then the lattice of
$`\sigma(x) \cdot L` is $`\sigma(J)`. -/
lemma lattice_smul_eq_image_spanSingleton_mul {σ : K →+* ℂ} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) (x : Kˣ) :
    (((Units.map σ.toMonoidHom x) • L).lattice : Set ℂ) =
      σ '' (spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * I : FractionalIdeal _ K) := by
  have hmem : ∀ z, z ∈ L.lattice ↔ ∃ y ∈ I, σ y = z := fun z ↦ by
    rw [← SetLike.mem_coe, hL]
    rfl
  ext z
  simp only [SetLike.mem_coe, PeriodPair.lattice_smul, Submodule.mem_map, LinearMap.mulLeft_apply,
    Set.mem_image, mem_singleton_mul, hmem]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨σ y, ⟨y, hy, rfl⟩, by simp⟩

variable (O) in
/-- The $`j`-invariant of the curve $`\mathbb{C} / \sigma(I)` of a nonzero fractional ideal
{lean}`I`. -/
def jInvariant (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ)
    (I : O.nonzeroFractionalIdeals) : ℂ :=
  (exists_periodPair_lattice_eq hK hσ
    (nonZeroDivisors.ne_zero I.property)).choose.weierstrassCurve.j

/-- The $`j`-invariant of {lean}`I` is that of any period pair with lattice $`\sigma(I)`. -/
lemma jInvariant_eq (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals) {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)) :
    O.jInvariant hK hσ I = L.weierstrassCurve.j := by
  have h := exists_periodPair_lattice_eq hK hσ (nonZeroDivisors.ne_zero I.property)
  simp only [jInvariant, PeriodPair.weierstrassCurve_eq_of_lattice_eq
    (SetLike.coe_injective (h.choose_spec.trans hL.symm))]

/-- The normalized period of an ideal represents its elliptic invariant and every
element of the order acts on its period lattice. -/
theorem exists_jInvariant_eq_j_and_mem_leftOrder (hK : Module.finrank ℚ K = 2)
    {σ : K →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals) :
    ∃ τ : UpperHalfPlane, O.jInvariant hK hσ I = TauCeti.ModularForm.j τ ∧
      ∀ a : O.toSubalgebra, σ a ∈ τ.periodPair.lattice.leftOrder := by
  obtain ⟨L, hL⟩ := exists_periodPair_lattice_eq hK hσ (nonZeroDivisors.ne_zero I.property)
  obtain ⟨u, τ, hτ⟩ := L.exists_lattice_eq_smul_periodPair
  refine ⟨τ, ?_, fun a ↦ ?_⟩
  · rw [jInvariant_eq hK hσ I hL, PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul hτ,
      UpperHalfPlane.weierstrassCurve_j_periodPair]
  · simpa only [hτ, PeriodPair.leftOrder_lattice_smul] using map_mem_leftOrder_lattice hL a

/-- Homothetic fractional ideals have the same $`j`-invariant. -/
theorem jInvariant_eq_of_homothetyCon (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) {I J : O.nonzeroFractionalIdeals}
    (h : O.homothetyCon I J) : O.jInvariant hK hσ I = O.jInvariant hK hσ J := by
  obtain ⟨x, hx⟩ := (O.homothetyCon_iff).mp h
  obtain ⟨L, hL⟩ := exists_periodPair_lattice_eq hK hσ (nonZeroDivisors.ne_zero I.property)
  have hL' := lattice_smul_eq_image_spanSingleton_mul hL x
  rw [hx] at hL'
  rw [jInvariant_eq hK hσ I hL, jInvariant_eq hK hσ J hL',
    PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul rfl]

end NumberFieldOrder

namespace IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

/-- The $`j`-invariant of an ideal class of an order of an imaginary quadratic field, for the
orientation given by a non-real embedding {lean}`σ`: the $`j`-invariant of the curve
$`\mathbb{C} / \sigma(I)` of any representative $`I` ({forward}`IdealClassMonoid.jInvariant_mk`),
which {name}`NumberFieldOrder.jInvariant_eq_of_homothetyCon` shows is unchanged by homothety. -/
def jInvariant (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ)
    (c : IdealClassMonoid O) : ℂ :=
  O.jInvariant hK hσ (Function.surjInv (mk_surjective O) c)

/-- The $`j`-invariant of the class of {lean}`I` is the $`j`-invariant of {lean}`I`. -/
@[simp]
theorem jInvariant_mk (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals) :
    (mk O I).jInvariant hK hσ = O.jInvariant hK hσ I :=
  NumberFieldOrder.jInvariant_eq_of_homothetyCon hK hσ
    ((O.homothetyCon_iff).mpr ((mk_eq_mk_iff O).mp (Function.surjInv_eq (mk_surjective O) _)))

/-- The $`j`-invariant of an ideal class is a value of the modular $`j`-function: it is $`j(\tau)`
for a point $`\tau` of the upper half-plane with $`\sigma(I)` homothetic to
$`\mathbb{Z} \tau + \mathbb{Z}`. -/
theorem exists_jInvariant_eq_j (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : IdealClassMonoid O) :
    ∃ τ : UpperHalfPlane, c.jInvariant hK hσ = TauCeti.ModularForm.j τ := by
  obtain ⟨I, rfl⟩ := mk_surjective O c
  obtain ⟨τ, hj, _⟩ := NumberFieldOrder.exists_jInvariant_eq_j_and_mem_leftOrder hK hσ I
  exact ⟨τ, (jInvariant_mk hK hσ I).trans hj⟩

end IdealClassMonoid

end TauCeti.GlobalNumberFields
