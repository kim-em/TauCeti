/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.IntSubring
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.IntSubring
import TauCeti.RingTheory.Dagger.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dagger algebras of Monsky–Washnitzer type

Let $`K` be a complete nontrivially normed ultrametric field with unit ball $`K^\circ`, maximal
ideal $`\mathfrak{m} \subseteq K^\circ` and residue field $`k = K^\circ / \mathfrak{m}`, and let
$`A` be a $`K`-dagger algebra with integral subring
$`A^{\mathrm{int}} = \{a \mid |a|_{\sup} \le 1\}`, a $`K^\circ`-algebra. The _special fibre_ (or
reduction) of $`A` is the $`k`-algebra

```
A^int ⧸ 𝔪 A^int  =  k ⊗[K°] A^int;
```

for a discretely valued $`K` with uniformiser $`\pi` it is
$`A^{\mathrm{int}} / \pi A^{\mathrm{int}}`. The dagger algebra $`A` is _of Monsky–Washnitzer type_
(MW-type) if $`A` is a regular ring and its special fibre is a smooth $`k`-algebra. For such $`A`
the de Rham cohomology of $`A` is the Monsky–Washnitzer cohomology of the smooth affine $`k`-variety
given by the special fibre. Regularity is part of the definition, following the errata to Kedlaya's
definition: it does not follow from smoothness of the special fibre. In
$`K\langle X\rangle^\dagger / (X^2)` the nilpotent $`X` is divisible in the integral subring by
every scalar of norm less than one, so it vanishes in the special fibre, which is therefore $`k`;
but $`K\langle X\rangle^\dagger / (X^2)` is not reduced, hence not regular.

The basic example is the Monsky–Washnitzer algebra $`W = K\langle X_1, \ldots, X_n\rangle^\dagger`
itself. Its integral subring is the integral Monsky–Washnitzer algebra
$`K^\circ\langle X\rangle^\dagger`, and reducing modulo $`\mathfrak{m}` sends an overconvergent
series with integral coefficients to a polynomial, since all but finitely many of its coefficients
lie in $`\mathfrak{m}`. So the special fibre of $`W` is the polynomial ring $`k[X_1, \ldots, X_n]`.

## Main definitions

* {forward}`TauCeti.Dagger.specialFiber` $`K` $`A`: the special fibre
  $`A^{\mathrm{int}} / \mathfrak{m} A^{\mathrm{int}}` of a dagger algebra.
* {forward}`TauCeti.Dagger.IsMWType` $`K` $`A`: $`A` is regular and its special fibre is smooth over
  $`k`.
* {forward}`AlgEquiv.mapSpecialFiber`: the isomorphism of special fibres induced by an isomorphism
  of dagger algebras.
* {forward}`TauCeti.Dagger.washnitzerAlgebra.specialFiberAlgEquiv`: the special fibre of
  $`K\langle X\rangle^\dagger` is $`k[X]`.

## Main results

* {forward}`TauCeti.Dagger.supSeminorm_lt_one_of_mem_map_maximalIdeal`: elements of
  $`\mathfrak{m} A^{\mathrm{int}}` have supremum seminorm less than one.
* {forward}`TauCeti.Dagger.algebraMap_specialFiber_bijective`: if every element of a nonzero dagger
  algebra is a scalar plus a nilpotent, its special fibre is $`k`.
* {forward}`TauCeti.Dagger.IsMWType.isReduced`: dagger algebras of MW-type are reduced.
* {forward}`TauCeti.Dagger.IsMWType.of_algEquiv`, {forward}`AlgEquiv.isMWType_iff`: being of MW-type
  is invariant under isomorphisms of dagger algebras.
* {forward}`TauCeti.Dagger.washnitzerAlgebra.isMWType`: $`K\langle X_1, \ldots, X_n\rangle^\dagger`
  is of MW-type, and {forward}`TauCeti.Dagger.isMWType_self`: so is $`K`.
* {forward}`TauCeti.Dagger.smooth_specialFiber_of_algEquiv_quotient_X_sq` and
  {forward}`TauCeti.Dagger.not_isMWType_of_algEquiv_quotient_X_sq`:
  $`K\langle X\rangle^\dagger / (X^2)` has smooth special fibre but is not of MW-type.

## References

* K. Kedlaya, _Finiteness of rigid cohomology with coefficients_, Duke Math. J. 134 (2006),
  §3.2, Definition 3.2.1, with the regularity condition of its errata.
* E. Grosse-Klönne, _Finiteness of de Rham cohomology in rigid analysis_, Duke Math. J. 113
  (2002), Introduction.
* M. van der Put, _The cohomology of Monsky and Washnitzer_, Mém. Soc. Math. France 23 (1986),
  §2.
-/

public section

namespace TauCeti.Dagger

open _root_.IsLocalRing

section Defs

variable (K : Type*) [NormedField K] [IsUltrametricDist K]
  (A : Type*) [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]

/-- The *special fibre* $`A^{\mathrm{int}} / \mathfrak{m} A^{\mathrm{int}}` of a dagger algebra
{lean}`A`, the reduction of its integral subalgebra $`A^{\mathrm{int}}` modulo the maximal ideal
$`\mathfrak{m}` of the unit ball $`K^\circ` of {lean}`K`. It is an algebra over the residue field
$`K^\circ / \mathfrak{m}` of $`K^\circ`, the base change of $`A^{\mathrm{int}}` to the residue
field. For a uniformiser $`\pi` of a discretely valued {lean}`K` it is
$`A^{\mathrm{int}} / \pi A^{\mathrm{int}}`. -/
abbrev specialFiber : Type _ :=
  intSubalgebra K A ⧸ (maximalIdeal (Subring.unitClosedBall K)).map
    (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A))

/-- A dagger algebra {lean}`A` is *of Monsky–Washnitzer type* if it is a regular ring and its
special fibre $`A^{\mathrm{int}} / \mathfrak{m} A^{\mathrm{int}}` is a smooth algebra over the
residue field $`K^\circ / \mathfrak{m}` of the unit ball $`K^\circ`. Regularity is not implied by
smoothness of the special fibre ({forward}`smooth_specialFiber_of_algEquiv_quotient_X_sq`,
{forward}`not_isMWType_of_algEquiv_quotient_X_sq`). -/
structure IsMWType : Prop where
  /-- A dagger algebra of MW-type is a regular ring. -/
  isRegularRing : IsRegularRing A
  /-- The special fibre of a dagger algebra of MW-type is smooth over the residue field. -/
  smooth : Algebra.Smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
    (specialFiber K A)

end Defs

end TauCeti.Dagger

namespace AlgEquiv

open TauCeti TauCeti.Dagger _root_.IsLocalRing

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]
  [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]

/-- The isomorphism of special fibres
$`A^{\mathrm{int}} / \mathfrak{m} A^{\mathrm{int}} \simeq B^{\mathrm{int}} / \mathfrak{m} B^{\mathrm{int}}`
induced by an isomorphism of dagger algebras $`A \simeq B`. -/
noncomputable def mapSpecialFiber (e : A ≃ₐ[K] B) :
    specialFiber K A ≃ₐ[Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K)]
      specialFiber K B :=
  AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective <|
    Ideal.quotientEquivAlg _ _ e.mapIntSubalgebra <| by
      rw [Ideal.map_map]
      exact congrArg (Ideal.map · _) (RingHom.ext fun c ↦ (AlgEquiv.commutes _ c).symm)

/-- The isomorphism of special fibres induced by $`e : A \simeq B` sends the class of
$`a \in A^{\mathrm{int}}` to the class of {lean}`e a`. -/
@[simp]
theorem mapSpecialFiber_mk (e : A ≃ₐ[K] B) (a : intSubalgebra K A) :
    e.mapSpecialFiber (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e.mapIntSubalgebra a) :=
  (rfl)

end AlgEquiv

namespace TauCeti.Dagger

open _root_.IsLocalRing

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]
  [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]

namespace IsMWType

omit [CompleteSpace K] in
/-- *Dagger algebras of MW-type are reduced*, being regular rings. -/
theorem isReduced (h : IsMWType K A) : IsReduced A :=
  have := h.isRegularRing
  inferInstance

/-- Being of MW-type is transported along isomorphisms of dagger algebras. -/
theorem of_algEquiv (h : IsMWType K A) (e : A ≃ₐ[K] B) : IsMWType K B where
  isRegularRing :=
    have := h.isRegularRing
    .of_ringEquiv e.toRingEquiv
  smooth :=
    have := h.smooth
    .of_equiv (A := specialFiber K A) e.mapSpecialFiber

end IsMWType

/-- Isomorphic dagger algebras are simultaneously of MW-type. -/
theorem _root_.AlgEquiv.isMWType_iff (e : A ≃ₐ[K] B) : IsMWType K A ↔ IsMWType K B :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩

/-- *Elements of $`\mathfrak{m} A^{\mathrm{int}}` have supremum seminorm less than one*, for the
maximal ideal $`\mathfrak{m}` of the unit ball $`K^\circ`: a scalar of norm $`< 1` times an element
of $`A^{\mathrm{int}}` has supremum seminorm $`< 1`, and the supremum seminorm is nonarchimedean. -/
theorem supSeminorm_lt_one_of_mem_map_maximalIdeal {a : intSubalgebra K A}
    (ha : a ∈ (maximalIdeal (Subring.unitClosedBall K)).map
      (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A))) :
    supSeminorm K (a : A) < 1 := by
  have ha' : a ∈ maximalIdeal (Subring.unitClosedBall K) •
      (⊤ : Submodule (Subring.unitClosedBall K) (intSubalgebra K A)) := by
    rwa [Ideal.smul_top_eq_map]
  refine Submodule.smul_induction_on ha' (fun c hc b _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [maximalIdeal_unitClosedBall, mem_unitBallIdeal] at hc
    have hb : supSeminorm K (b : A) ≤ 1 :=
      mem_intSubring_iff_supSeminorm_le_one.1 (mem_intSubalgebra.1 b.property)
    rw [Subalgebra.coe_smul, Subring.smul_def, supSeminorm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt hc
  · rw [Subalgebra.coe_add]
    exact (IsDaggerAlgebra.supSeminorm_add_le _ _).trans_lt (max_lt ha hb)

/-- *A dagger algebra whose elements are scalars up to nilpotents has the residue field as special
fibre.* If {lean}`A` is nonzero and every element of {lean}`A` is a scalar plus a nilpotent, then
the structure map $`K^\circ / \mathfrak{m} \to A^{\mathrm{int}} / \mathfrak{m} A^{\mathrm{int}}` is
bijective: an element of $`A^{\mathrm{int}}` is an integral scalar plus a nilpotent, and nilpotents
are divisible in $`A^{\mathrm{int}}` by every nonzero scalar. -/
theorem algebraMap_specialFiber_bijective [Nontrivial A]
    (h : ∀ a : A, ∃ c : K, IsNilpotent (a - algebraMap K A c)) :
    Function.Bijective (algebraMap (Subring.unitClosedBall K ⧸
      maximalIdeal (Subring.unitClosedBall K)) (specialFiber K A)) := by
  let := Ideal.Quotient.field (maximalIdeal (Subring.unitClosedBall K))
  have : Nontrivial (specialFiber K A) := Ideal.Quotient.nontrivial_iff.2 fun h1 ↦ by
    simpa using supSeminorm_lt_one_of_mem_map_maximalIdeal (Ideal.eq_top_iff_one _ |>.1 h1)
  refine ⟨RingHom.injective _, fun x ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc⟩ := h b
  -- The scalar `c` is integral: `|c| = |b - (b - c)|sup ≤ max |b|sup 0 ≤ 1`.
  have hc1 : ‖c‖ ≤ 1 := by
    rw [← supSeminorm_algebraMap (A := A), ← sub_sub_cancel (b : A) (algebraMap K A c),
      sub_eq_add_neg]
    refine (IsDaggerAlgebra.supSeminorm_add_le _ _).trans (max_le ?_ ?_)
    · exact mem_intSubring_iff_supSeminorm_le_one.1 (mem_intSubalgebra.1 b.property)
    · rw [supSeminorm_neg, IsDaggerAlgebra.supSeminorm_eq_zero_iff.2 hc]
      exact zero_le_one
  let c₀ : Subring.unitClosedBall K := ⟨c, Subring.mem_unitClosedBall.2 hc1⟩
  refine ⟨Ideal.Quotient.mk _ c₀, ?_⟩
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient, eq_comm, Ideal.Quotient.eq]
  -- The nilpotent `n = b - c` is `ϖ * (ϖ⁻¹ • n)` with `ϖ⁻¹ • n` nilpotent, hence in `A^int`.
  set n : intSubalgebra K A := b - algebraMap _ _ c₀
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  let ϖ₀ : Subring.unitClosedBall K := ⟨ϖ, Subring.mem_unitClosedBall.2 hϖ1.le⟩
  have hϖm : ϖ₀ ∈ maximalIdeal (Subring.unitClosedBall K) := by
    rw [maximalIdeal_unitClosedBall, mem_unitBallIdeal]
    exact hϖ1
  have hc₀ : algebraMap (Subring.unitClosedBall K) A c₀ = algebraMap K A c :=
    IsScalarTower.algebraMap_apply _ K A c₀
  have hn : IsNilpotent (ϖ⁻¹ • (n : A)) := IsNilpotent.smul (by simpa [n, hc₀] using hc) _
  have hn' : n = algebraMap _ _ ϖ₀ *
      ⟨ϖ⁻¹ • (n : A), mem_intSubalgebra.2 (mem_intSubring_of_isNilpotent hn)⟩ := by
    ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← Algebra.smul_def, Subring.smul_def,
      smul_smul, mul_inv_cancel₀ (norm_pos_iff.1 hϖ0), one_smul]
  rw [hn']
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hϖm)

namespace washnitzerAlgebra

variable (σ : Type*) [Finite σ]

variable (K) in
/-- *The special fibre of the Monsky–Washnitzer algebra is a polynomial ring*:
$`K\langle X\rangle^{\dagger,\mathrm{int}} / \mathfrak{m} \simeq k[X]` for the residue field
$`k = K^\circ / \mathfrak{m}`. The integral subring of $`K\langle X\rangle^\dagger` is
$`K^\circ\langle X\rangle^\dagger`
({name}`TauCeti.Dagger.intWashnitzerAlgebra.algEquivIntSubalgebra`), and
$`K^\circ\langle X\rangle^\dagger` reduces modulo $`\mathfrak{m}` to the polynomial ring over $`k`
({name}`TauCeti.Dagger.intWashnitzerAlgebra.quotientMapEquivMvPolynomial`). -/
noncomputable def specialFiberAlgEquiv :
    specialFiber K (washnitzerAlgebra σ K) ≃ₐ[Subring.unitClosedBall K ⧸
      maximalIdeal (Subring.unitClosedBall K)]
      MvPolynomial σ (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K)) :=
  let e : specialFiber K (washnitzerAlgebra σ K) ≃ₐ[Subring.unitClosedBall K]
      intWashnitzerAlgebra σ K ⧸ (maximalIdeal (Subring.unitClosedBall K)).map
        (algebraMap (Subring.unitClosedBall K) (intWashnitzerAlgebra σ K)) :=
    Ideal.quotientEquivAlg _ _ (intWashnitzerAlgebra.algEquivIntSubalgebra (K := K) σ).symm <| by
      rw [Ideal.map_map]
      exact congrArg (Ideal.map · _) (RingHom.ext fun c ↦ by simp)
  AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective <|
    e.trans <| intWashnitzerAlgebra.quotientMapEquivMvPolynomial <| by
      -- `𝔪` contains the scalars of norm in `(0, 1)`.
      obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
      refine (Submodule.ne_bot_iff _).2 ⟨⟨x, Subring.mem_unitClosedBall.2 hx1.le⟩, ?_, ?_⟩
      · rw [maximalIdeal_unitClosedBall, mem_unitBallIdeal]
        exact hx1
      · exact fun h ↦ hx0.ne' (by simpa using congrArg Subtype.val h)

/-- On the special fibre of $`K\langle X\rangle^\dagger`, the class of an integral polynomial is its
reduction modulo the maximal ideal of $`K^\circ`. -/
@[simp]
theorem specialFiberAlgEquiv_mk (p : MvPolynomial σ (Subring.unitClosedBall K)) :
    specialFiberAlgEquiv K σ (Ideal.Quotient.mk _
      (intWashnitzerAlgebra.algEquivIntSubalgebra σ (intWashnitzerAlgebra.ofMvPolynomial σ K p))) =
        p.map (Ideal.Quotient.mk _) := by
  simp [specialFiberAlgEquiv, Ideal.quotientEquivAlg_mk]

/-- *The Monsky–Washnitzer algebra $`K\langle X_1, \ldots, X_n\rangle^\dagger` is of MW-type*, with
special fibre $`k[X_1, \ldots, X_n]`. -/
theorem isMWType : IsMWType K (washnitzerAlgebra σ K) where
  isRegularRing := inferInstance
  smooth :=
    have : Algebra.Smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
        (MvPolynomial σ (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))) :=
      {}
    .of_equiv (A := MvPolynomial σ (Subring.unitClosedBall K ⧸
      maximalIdeal (Subring.unitClosedBall K))) (specialFiberAlgEquiv K σ).symm

end washnitzerAlgebra

variable (K) in
/-- *The field {lean}`K` is of MW-type*, as the Monsky–Washnitzer algebra in no variables. -/
theorem isMWType_self : IsMWType K K :=
  (washnitzerAlgebra.isMWType (Fin 0)).of_algEquiv (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K)

omit [CompleteSpace K] in
/-- Every element of $`K\langle X\rangle^\dagger / (X^2)` is a scalar plus a nilpotent: $`f - f(0)`
is divisible by $`X` in $`K\langle X\rangle^\dagger`, since dividing a restricted series by a
variable keeps it restricted. -/
private theorem exists_isNilpotent_sub_algebraMap_quotient_X_sq
    (a : washnitzerAlgebra (Fin 1) K ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}) :
    ∃ c : K, IsNilpotent (a - algebraMap K _ c) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  set c := MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 1) K)
  -- `f - c = X * g` for a power series `g`, which is again overconvergent.
  obtain ⟨g, hg⟩ : MvPowerSeries.X 0 ∣ (f : MvPowerSeries (Fin 1) K) - MvPowerSeries.C c := by
    refine MvPowerSeries.X_dvd_iff.2 fun m hm ↦ ?_
    obtain rfl : m = 0 := Finsupp.ext fun i ↦ by simpa [Subsingleton.elim i 0] using hm
    simp [c]
  obtain ⟨ρ, hρ, hfg⟩ := mem_washnitzerAlgebra.1
    (sub_mem f.property (C_mem_washnitzerAlgebra c) :
      (f : MvPowerSeries (Fin 1) K) - MvPowerSeries.C c ∈ washnitzerAlgebra (Fin 1) K)
  have hgW : g ∈ washnitzerAlgebra (Fin 1) K :=
    mem_washnitzerAlgebra.2
      ⟨ρ, hρ, (MvPowerSeries.isRestricted_X_mul_iff (by positivity)).1 (hg ▸ hfg)⟩
  refine ⟨c, 2, ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  refine ⟨⟨g, hgW⟩ ^ 2, Subtype.ext ?_⟩
  simp [MvPowerSeries.algebraMap_apply, hg, mul_pow]

omit [CompleteSpace K] in
/-- The class of $`X` in $`K\langle X\rangle^\dagger / (X^2)` is nonzero: $`X^2` does not divide
$`X` even among power series. -/
private theorem mk_X_ne_zero_quotient_X_sq :
    Ideal.Quotient.mk (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2})
      (washnitzerAlgebra.X (Fin 1) K 0) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rintro ⟨f, hf⟩
  have hdvd : (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) K) ^ 2 ∣ MvPowerSeries.X 0 :=
    ⟨f, by simpa using congrArg Subtype.val hf⟩
  simpa using MvPowerSeries.X_pow_dvd_iff.1 hdvd (Finsupp.single 0 1) (by simp)

/-- *The special fibre of $`K\langle X\rangle^\dagger / (X^2)` is smooth*: it is the residue field,
since the nilpotent $`X` is divisible in the integral subring by every scalar of norm less than one
and so vanishes in the special fibre. Nevertheless $`K\langle X\rangle^\dagger / (X^2)` is not of
MW-type ({forward}`not_isMWType_of_algEquiv_quotient_X_sq`), so the regularity condition in
{name}`IsMWType` is not implied by smoothness of the special fibre. Stated for any dagger algebra
{lean}`A` isomorphic to $`K\langle X\rangle^\dagger / (X^2)`. -/
theorem smooth_specialFiber_of_algEquiv_quotient_X_sq
    (e : A ≃ₐ[K] washnitzerAlgebra (Fin 1) K ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}) :
    Algebra.Smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
      (specialFiber K A) := by
  have : Nontrivial A := ⟨⟨_, 0, (map_ne_zero_iff _ e.symm.injective).2 mk_X_ne_zero_quotient_X_sq⟩⟩
  have : Algebra.Smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
      (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K)) := {}
  refine .of_equiv (AlgEquiv.ofBijective (Algebra.ofId _ _) (algebraMap_specialFiber_bijective
    fun a ↦ ?_))
  obtain ⟨c, hc⟩ := exists_isNilpotent_sub_algebraMap_quotient_X_sq (e a)
  exact ⟨c, by simpa using hc.map e.symm⟩

omit [CompleteSpace K] in
/-- *$`K\langle X\rangle^\dagger / (X^2)` is not of MW-type*: it is not reduced, since the class of
$`X` is a nonzero nilpotent. Its special fibre is smooth
({name}`smooth_specialFiber_of_algEquiv_quotient_X_sq`). Stated for any dagger algebra {lean}`A`
isomorphic to $`K\langle X\rangle^\dagger / (X^2)`. -/
theorem not_isMWType_of_algEquiv_quotient_X_sq
    (e : A ≃ₐ[K] washnitzerAlgebra (Fin 1) K ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}) :
    ¬ IsMWType K A := by
  intro h
  have := h.isReduced
  have hX : IsNilpotent (Ideal.Quotient.mk (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2})
      (washnitzerAlgebra.X (Fin 1) K 0)) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hnil := hX.map e.symm
  exact mk_X_ne_zero_quotient_X_sq ((map_eq_zero_iff _ e.symm.injective).1 hnil.eq_zero)

end TauCeti.Dagger
