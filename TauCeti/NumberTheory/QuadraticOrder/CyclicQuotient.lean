/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.Quotient.Ring
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideals of cyclic quotient in a quadratic order

Let $`\mathbb{Z}[\omega]` = {forward_lean}`QuadraticAlgebra ℤ a b`, so $`\omega^2 = a + b \omega`,
with minimal polynomial $`f = X^2 - b X - a` and discriminant $`D = b^2 + 4 a`. This file describes
the ideals $`\mathfrak{n}` of $`\mathbb{Z}[\omega]` whose residue ring is $`\mathbb{Z}/N` (a ring
isomorphism $`\mathbb{Z}[\omega]/\mathfrak{n} \simeq_{+*} \operatorname{ZMod}(N)`), for any
$`N : \mathbb{N}`. The invertible ideals among them are the level ideals of Heegner points: a CM
elliptic curve $`\mathbb{C}/\mathfrak{b}` with multiplication by the order, together with the cyclic
$`N`-isogeny $`\mathbb{C}/\mathfrak{b} \to \mathbb{C}/\mathfrak{n}^{-1}\mathfrak{b}`, is a point of
the modular curve $`X_0(N)`, and for invertible $`\mathfrak{n}` the condition
$`O/\mathfrak{n} \cong \mathbb{Z}/N` is what makes the kernel
$`\mathfrak{n}^{-1}\mathfrak{b}/\mathfrak{b}` cyclic. When $`N` shares a factor with the conductor,
some of these ideals may fail to be invertible: in $`\mathbb{Z}[\sqrt{-}3]` ($`D = -12`, conductor
$`2`) the ideal $`(2, 1 + \sqrt{-}3)` of the non-primitive form $`(2, 2, 2)` has residue ring
$`\mathbb{Z}/2` but is not invertible.

* For a root $`r` of $`f` modulo $`N`, the ideal $`(N, \omega - r)` is the kernel of the evaluation
  $`\mathbb{Z}[\omega] \to \mathbb{Z}/N`, $`\omega \mapsto r`
  ({forward}`QuadraticAlgebra.ker_lift_eq_span`), so its residue ring is $`\mathbb{Z}/N`
  ({forward}`QuadraticAlgebra.quotientSpanNatCastOmegaSubEquiv`),
  $`x \in (N, \omega - r) \leftrightarrow N \mid \operatorname{re}(x) + \operatorname{im}(x)\, r`
  ({forward}`QuadraticAlgebra.mem_span_natCast_omega_sub_iff`), and the ideal depends only on $`r`
  modulo $`N` ({forward}`QuadraticAlgebra.span_natCast_omega_sub_eq_iff`). For a prime $`N` these
  are the primes above $`N`, studied in
  {module -checked}`TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal`.
* A ring homomorphism $`\mathbb{Z}[\omega] \to \mathbb{Z}/N` is the evaluation $`\omega \mapsto u`
  at a root $`u \in \mathbb{Z}/N` of $`f` ({name}`QuadraticAlgebra.lift`), and it is surjective.
  Hence the ideals with residue ring $`\mathbb{Z}/N` are exactly the ideals $`(N, \omega - r)` with
  $`r` a root of $`f` modulo $`N`
  ({forward}`QuadraticAlgebra.nonempty_quotient_ringEquiv_zmod_iff`). Taking kernels is a bijection
  from the roots of $`f` in $`\mathbb{Z}/N` onto these ideals
  ({forward}`QuadraticAlgebra.zmodRootEquivIdeal`), since a ring homomorphism to $`\mathbb{Z}/N` is
  determined by its kernel.
* *Existence.* Such an ideal exists exactly when $`D` is a square modulo $`4N`
  ({forward}`QuadraticAlgebra.exists_nonempty_quotient_ringEquiv_zmod_iff`). For the order of
  discriminant $`D` in $`\mathbb{Q}(\sqrt{D})` ({name}`TauCeti.QuadraticOrder.toSubalgebra`) this
  reads: some ideal has residue ring $`\mathbb{Z}/N` if and only if
  $`D \equiv s^2(\operatorname{mod}(4, N))` for some integer $`s`
  ({forward}`TauCeti.QuadraticOrder.exists_nonempty_quotient_ringEquiv_zmod_iff`). When $`N` is
  coprime to the conductor every such ideal is invertible, and this is the Heegner condition of
  Gross. In the order of discriminant $`D`, $`(N, \omega - r)` is the form ideal
  $`N\mathbb{Z} + \frac{-s + \sqrt{D}}{2}\mathbb{Z}` with $`s = 2r - D`; this description is
  {name (scope := "TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.CyclicQuotient")}`TauCeti.BinaryQuadraticForm.nonempty_quotient_ringEquiv_zmod_iff_exists_orderIdeal`.

For example, in $`\mathbb{Z}[i]` ($`D = -4`) the ideal $`(5, i + 2) = (2 + i)` has residue ring
$`\mathbb{Z}/5`, while no ideal has residue ring $`\mathbb{Z}/4`, since $`-4` is not a square modulo
$`16`: the ideal $`(2)` has norm $`4` but residue ring $`\mathbb{F}_2[i]/(i + 1)^2`, whose additive
group is $`(\mathbb{Z}/2)^2`.

## Main definitions

* {forward}`QuadraticAlgebra.quotientSpanNatCastOmegaSubEquiv`: a ring isomorphism
  $`\mathbb{Z}[\omega]/(N, \omega - r) \simeq_{+*} \operatorname{ZMod}(N)` for a root $`r` of $`f`
  modulo $`N`.
* {forward}`QuadraticAlgebra.zmodRootEquivIdeal`: the bijection from the roots of $`f` in
  {forward_lean}`ZMod N` onto the ideals of $`\mathbb{Z}[\omega]` with residue ring
  {forward_lean}`ZMod N`.

## Main results

* {forward}`QuadraticAlgebra.ker_lift_eq_span`: the kernel of $`\omega \mapsto u` is
  $`(N, \omega - r)` when $`r \equiv u`.
* {forward}`QuadraticAlgebra.mem_span_natCast_omega_sub_iff`:
  $`x \in (N, \omega - r) \leftrightarrow N \mid \operatorname{re}(x) + \operatorname{im}(x)\, r`.
* {forward}`QuadraticAlgebra.card_quotient_span_natCast_omega_sub`: the norm of $`(N, \omega - r)`
  is $`N`.
* {forward}`QuadraticAlgebra.span_natCast_omega_sub_eq_iff`:
  $`(N, \omega - s) = (N, \omega - r) \leftrightarrow s \equiv r(\operatorname{mod}(N))`.
* {forward}`QuadraticAlgebra.nonempty_quotient_ringEquiv_zmod_iff`: the ideals with residue ring
  {forward_lean}`ZMod N` are the ideals $`(N, \omega - r)` with $`N \mid r^2 - b r - a`.
* {forward}`QuadraticAlgebra.exists_nonempty_quotient_ringEquiv_zmod_iff`: such an ideal exists if
  and only if $`\operatorname{discr}(a, b)` is a square modulo $`4N`.
* {forward}`TauCeti.QuadraticOrder.exists_nonempty_quotient_ringEquiv_zmod_iff`: the same for the
  order of discriminant $`D`.

## References

* B. H. Gross, _Heegner points on X₀(N)_, in _Modular forms (Durham, 1983)_, Ellis Horwood, 1984,
  §§I.1–I.2.
* B. H. Gross and D. B. Zagier, _Heegner points and derivatives of L-series_, Invent. Math. 84
  (1986), Chapter II, §1.
* D. A. Cox, _Primes of the Form x² + ny²_, §7.
-/

public section

namespace QuadraticAlgebra

variable {a b : ℤ} {N : ℕ} {r : ℤ}

/-- *Roots modulo {lean}`N`.* The image of an integer {lean}`r` in $`\mathbb{Z}/N` is a root of the
defining relation of {lean}`QuadraticAlgebra ℤ a b` exactly when {lean}`r` is a root of
$`X^2 - b X - a` modulo {lean}`N`. -/
theorem intCast_mul_self_eq_iff_dvd :
    (r : ZMod N) * r = a • (1 : ZMod N) + b • (r : ZMod N) ↔ (N : ℤ) ∣ r ^ 2 - b * r - a := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, zsmul_eq_mul, zsmul_eq_mul, mul_one]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- *Evaluation at a root modulo {lean}`N`.* For an integer {lean}`r` whose image in {lean}`ZMod N`
is a root of $`X^2 - b X - a`, the evaluation $`\omega \mapsto r` sends {lean}`x` to
$`\operatorname{re}(x) + \operatorname{im}(x)\, r`. Not a simp lemma: its left-hand side is not in
simp normal form, since the generated simp lemma {name}`lift_apply_apply` rewrites it first. -/
theorem lift_intCast_apply (hu : (r : ZMod N) * r = a • 1 + b • (r : ZMod N))
    (x : QuadraticAlgebra ℤ a b) :
    (lift ⟨(r : ZMod N), hu⟩ : QuadraticAlgebra ℤ a b →ₐ[ℤ] ZMod N) x =
      ((x.re + x.im * r : ℤ) : ZMod N) := by
  simp [zsmul_eq_mul]

/-- *The kernel of the evaluation at a root modulo {lean}`N`.* If {lean}`u` in {lean}`ZMod N` is a
root of $`X^2 - b X - a` and the integer {lean}`r` reduces to {lean}`u`, the kernel of
$`\omega \mapsto u` is $`(N, \omega - r)`. -/
theorem ker_lift_eq_span {u : ZMod N} (hu : u * u = a • 1 + b • u) (hr : (r : ZMod N) = u) :
    RingHom.ker (lift ⟨u, hu⟩ : QuadraticAlgebra ℤ a b →+* ZMod N) =
      Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  subst hr
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker, RingHom.coe_coe, lift_intCast_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨k, hk⟩ := hx
    refine Ideal.mem_span_pair.mpr ⟨k, x.im, ?_⟩
    ext
    · simp only [re_add, re_mul, re_natCast, im_natCast, re_intCast, im_intCast, re_sub, im_sub,
        re_omega, im_omega]
      linear_combination -hk
    · simp
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩ <;> simp [RingHom.mem_ker]

/-- *The residue ring of $`(N, \omega - r)` is $`\mathbb{Z}/N`*, for a root {lean}`r` of
$`X^2 - b X - a` modulo {lean}`N`: the class of $`x` goes to
$`\operatorname{re}(x) + \operatorname{im}(x)\, r`. -/
noncomputable def quotientSpanNatCastOmegaSubEquiv (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    QuadraticAlgebra ℤ a b ⧸
        Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ≃+*
      ZMod N :=
  (Ideal.quotEquivOfEq (ker_lift_eq_span (intCast_mul_self_eq_iff_dvd.mpr hr) rfl).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (ZMod.ringHom_surjective
      (lift ⟨_, intCast_mul_self_eq_iff_dvd.mpr hr⟩).toRingHom)).toRingEquiv

/-- {name}`quotientSpanNatCastOmegaSubEquiv` sends the class of {lean}`x` to
$`\operatorname{re}(x) + \operatorname{im}(x)\, r`. -/
@[simp]
theorem quotientSpanNatCastOmegaSubEquiv_mk (hr : (N : ℤ) ∣ r ^ 2 - b * r - a)
    (x : QuadraticAlgebra ℤ a b) :
    quotientSpanNatCastOmegaSubEquiv hr (Ideal.Quotient.mk _ x) =
      ((x.re + x.im * r : ℤ) : ZMod N) := by
  rw [quotientSpanNatCastOmegaSubEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    AlgEquiv.coe_toRingEquiv, Ideal.quotientKerAlgEquivOfSurjective_mk, lift_intCast_apply]

/-- The inverse of {name}`quotientSpanNatCastOmegaSubEquiv` sends {lean}`(k : ZMod N)` to the class
of {lean}`k`. Not a simp lemma: {name}`map_intCast` already rewrites both sides to the integer cast
{lean}`k`. -/
theorem quotientSpanNatCastOmegaSubEquiv_symm_intCast (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) (k : ℤ) :
    (quotientSpanNatCastOmegaSubEquiv hr).symm (k : ZMod N) =
      Ideal.Quotient.mk _ (k : QuadraticAlgebra ℤ a b) := by
  rw [RingEquiv.symm_apply_eq, quotientSpanNatCastOmegaSubEquiv_mk]
  simp

/-- *Membership in $`(N, \omega - r)`.* For a root {lean}`r` of $`X^2 - b X - a` modulo {lean}`N`,
an element {lean}`x` of $`\mathbb{Z}[\omega]` lies in $`(N, \omega - r)` exactly when
{lean}`(N : ℤ) ∣ x.re + x.im * r`, that is, when {lean}`x` vanishes under $`\omega \mapsto r` modulo
{lean}`N`. -/
@[simp]
theorem mem_span_natCast_omega_sub_iff (hr : (N : ℤ) ∣ r ^ 2 - b * r - a)
    {x : QuadraticAlgebra ℤ a b} :
    x ∈ Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ↔
      (N : ℤ) ∣ x.re + x.im * r := by
  rw [← ker_lift_eq_span (intCast_mul_self_eq_iff_dvd.mpr hr) rfl, RingHom.mem_ker,
    RingHom.coe_coe, lift_intCast_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- *The norm of $`(N, \omega - r)` is {lean}`N`.* For a root {lean}`r` of $`X^2 - b X - a` modulo
{lean}`N`, the residue ring of $`(N, \omega - r)` is $`\mathbb{Z}/N`, so its {name}`Nat.card` is
{lean}`N`. For $`N \ne 0` this says that it has exactly {lean}`N` elements; for $`N = 0` the residue
ring is $`\mathbb{Z}`, which is infinite. -/
@[simp]
theorem card_quotient_span_natCast_omega_sub (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    Nat.card (QuadraticAlgebra ℤ a b ⧸
      Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)}) = N :=
  (Nat.card_congr (quotientSpanNatCastOmegaSubEquiv hr).toEquiv).trans (Nat.card_zmod N)

/-- *Two roots give the same ideal iff they agree modulo {lean}`N`.* For a root {lean}`r` of
$`X^2 - b X - a` modulo {lean}`N`, the ideals $`(N, \omega - s)` and $`(N, \omega - r)` coincide
exactly when $`s \equiv r(\operatorname{mod}(N))`. When {lean}`N` is prime these ideals are the
primes above {lean}`N`
({name (scope := "TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal")}`QuadraticAlgebra.isMaximal_span_natCast_omega_sub`).
-/
theorem span_natCast_omega_sub_eq_iff (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) {s : ℤ} :
    Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (s : QuadraticAlgebra ℤ a b)} =
        Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ↔
      (N : ℤ) ∣ r - s := by
  constructor
  · intro h
    have hs : ω - (s : QuadraticAlgebra ℤ a b) ∈
        Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} :=
      h ▸ Ideal.subset_span (by simp)
    rw [mem_span_natCast_omega_sub_iff hr] at hs
    convert hs using 1
    simp only [re_sub, re_omega, re_intCast, im_sub, im_omega, im_intCast, sub_zero, Int.cast_id]
    ring
  · rintro ⟨k, hk⟩
    have key : ω - (s : QuadraticAlgebra ℤ a b) =
        (k : QuadraticAlgebra ℤ a b) * (N : QuadraticAlgebra ℤ a b) +
          (ω - (r : QuadraticAlgebra ℤ a b)) := by
      have : ((r - s : ℤ) : QuadraticAlgebra ℤ a b) = ((N * k : ℤ) : QuadraticAlgebra ℤ a b) := by
        rw [hk]
      push_cast at this
      linear_combination this
    rw [key, Ideal.span_pair_mul_left_add]

/-- *The ideals of $`\mathbb{Z}[\omega]` with residue ring $`\mathbb{Z}/N`* are the ideals
$`(N, \omega - r)` with $`r` a root of $`X^2 - b X - a` modulo {lean}`N`. By
{name}`span_natCast_omega_sub_eq_iff`, $`r` is unique modulo {lean}`N`. -/
theorem nonempty_quotient_ringEquiv_zmod_iff {I : Ideal (QuadraticAlgebra ℤ a b)} :
    Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N) ↔
      ∃ r : ℤ, (N : ℤ) ∣ r ^ 2 - b * r - a ∧
        I = Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, hI⟩ ↦ hI ▸ ⟨quotientSpanNatCastOmegaSubEquiv hr⟩⟩
  obtain ⟨f, rfl⟩ := Ideal.nonempty_quotient_ringEquiv_zmod_iff.mp h
  obtain ⟨⟨u, hu⟩, hf⟩ := lift.surjective f.toIntAlgHom
  have hr : ((ZMod.cast u : ℤ) : ZMod N) = u := ZMod.intCast_zmod_cast u
  refine ⟨ZMod.cast u, intCast_mul_self_eq_iff_dvd.mp (by rwa [hr]), ?_⟩
  rw [← ker_lift_eq_span hu hr, hf]
  exact Ideal.ext fun x ↦ by
    rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.coe_coe, RingHom.toIntAlgHom_apply]

/-- *The ideals with residue ring $`\mathbb{Z}/N` are the roots modulo {lean}`N`*:
$`u \mapsto \ker (\omega \mapsto u)` is a bijection from the roots of $`X^2 - b X - a` in
{lean}`ZMod N` onto the ideals of $`\mathbb{Z}[\omega]` with residue ring {lean}`ZMod N`. The ideal
of $`u` is $`(N, \omega - r)` for any integer $`r` reducing to $`u` ({name}`ker_lift_eq_span`). -/
noncomputable def zmodRootEquivIdeal :
    {u : ZMod N // u * u = a • 1 + b • u} ≃
      {I : Ideal (QuadraticAlgebra ℤ a b) // Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N)} :=
  lift.trans ((RingHom.equivIntAlgHom (R := QuadraticAlgebra ℤ a b) (S := ZMod N)).symm.trans
    RingHom.zmodKerEquiv)

/-- The ideal of the root {lean}`u` is the kernel of the evaluation $`\omega \mapsto u`. -/
@[simp]
theorem coe_zmodRootEquivIdeal_apply (u : {u : ZMod N // u * u = a • 1 + b • u}) :
    (zmodRootEquivIdeal u : Ideal (QuadraticAlgebra ℤ a b)) =
      RingHom.ker (lift u : QuadraticAlgebra ℤ a b →+* ZMod N) := by
  simp [zmodRootEquivIdeal]

/-- The ideal of the reduction of a root {lean}`r` of $`X^2 - b X - a` modulo {lean}`N` is
$`(N, \omega - r)`. -/
theorem coe_zmodRootEquivIdeal_intCast (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    (zmodRootEquivIdeal ⟨(r : ZMod N), intCast_mul_self_eq_iff_dvd.mpr hr⟩ :
        Ideal (QuadraticAlgebra ℤ a b)) =
      Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  rw [coe_zmodRootEquivIdeal_apply, ker_lift_eq_span _ rfl]

/-- The root of the ideal $`(N, \omega - r)` is the reduction of {lean}`r` modulo {lean}`N`. -/
@[simp]
theorem coe_zmodRootEquivIdeal_symm_span (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    (zmodRootEquivIdeal.symm
        ⟨Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)},
          ⟨quotientSpanNatCastOmegaSubEquiv hr⟩⟩ : ZMod N) = r := by
  rw [(Equiv.symm_apply_eq _).mpr (Subtype.ext (coe_zmodRootEquivIdeal_intCast hr).symm)]

/-- *Existence of an ideal with residue ring $`\mathbb{Z}/N`.* The quadratic order
$`\mathbb{Z}[\omega]` has an ideal with residue ring $`\mathbb{Z}/N` if and only if its discriminant
$`b^2 + 4 a` is a square modulo $`4N`. When {lean}`N` is coprime to the conductor these ideals are
invertible, and this is Gross's Heegner condition. -/
theorem exists_nonempty_quotient_ringEquiv_zmod_iff :
    (∃ I : Ideal (QuadraticAlgebra ℤ a b), Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N)) ↔
      ∃ s : ℤ, (4 * N : ℤ) ∣ s ^ 2 - discr a b := by
  simp only [nonempty_quotient_ringEquiv_zmod_iff, discr_def]
  rw [show (b ^ 2 + 4 * a) = (-b) ^ 2 + 4 * a by ring, ← Int.exists_dvd_sq_add_mul_sub_iff]
  simp only [neg_mul, ← sub_eq_add_neg]
  exact ⟨fun ⟨_, r, hr, _⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨_, r, hr, rfl⟩⟩

end QuadraticAlgebra

namespace TauCeti.QuadraticOrder

/-- *Existence of an ideal with residue ring $`\mathbb{Z}/N` in the order of discriminant
{lean}`D`.* The order of discriminant {lean}`D` in $`\mathbb{Q}(\sqrt{D})` has an ideal with residue
ring $`\mathbb{Z}/N` if and only if {lean}`D` is a square modulo $`4N`. When {lean}`N` is coprime to
the conductor these ideals are invertible, and this is Gross's Heegner condition. -/
theorem exists_nonempty_quotient_ringEquiv_zmod_iff (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) (N : ℕ) :
    (∃ I : Ideal (toSubalgebra D hD), Nonempty (toSubalgebra D hD ⧸ I ≃+* ZMod N)) ↔
      ∃ s : ℤ, (4 * N : ℤ) ∣ s ^ 2 - D := by
  have h := QuadraticAlgebra.exists_nonempty_quotient_ringEquiv_zmod_iff
    (a := (D - D ^ 2) / 4) (b := D) (N := N)
  rw [parameter_discr D hD, Ideal.exists_nonempty_quotient_ringEquiv_zmod_iff] at h
  rw [← h, Ideal.exists_nonempty_quotient_ringEquiv_zmod_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.comp (equivToSubalgebra D hD).toRingHom⟩,
    fun ⟨f⟩ ↦ ⟨f.comp (equivToSubalgebra D hD).symm.toRingHom⟩⟩

end TauCeti.QuadraticOrder
