/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Associative
public import TauCeti.RingTheory.PowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The boxed-convolution monoid of formal power series

Scalar boxed convolution {name}`PowerSeries.boxedConvolution` is commutative, associative, and has
the two-sided identity $`1 + X` over every commutative semiring. Because $`R[\![X]\!]` already
carries Cauchy multiplication with identity $`1`, we package boxed convolution on the multiplicative
type wrapper {forward_lean}`TauCeti.BoxedConvolution R`
({forward (full := TauCeti.BoxedConvolution.toBoxed)}`toBoxed` /
{forward (full := TauCeti.BoxedConvolution.ofBoxed)}`ofBoxed`).

Both standard constant-coefficient conventions sit compatibly inside this monoid:

* the constant coefficient and the linear coefficient are monoid homomorphisms
  {forward (full := TauCeti.BoxedConvolution.constantCoeffHom)}`BoxedConvolution.constantCoeffHom`
  and {forward (full := TauCeti.BoxedConvolution.coeffOneHom)}`BoxedConvolution.coeffOneHom` to
  $`R`;
* the kernel of {forward (full := TauCeti.BoxedConvolution.constantCoeffHom)}`constantCoeffHom`,
  {forward (full := TauCeti.BoxedConvolution.normalizedSubmonoid)}`BoxedConvolution.normalizedSubmonoid`
  of $`R`, consists of the
  normalised series $`1 + \sum_{n \ge 1} a_n X^n`, which contains all one-variable free cumulant
  series and (for normalised functionals) moment series;
* on series with zero constant coefficient (Nica and Speicher's convention
  $`\sum_{n \ge 1} a_n X^n`), $`X` acts as a two-sided identity
  ({name}`PowerSeries.boxedConvolution_X_of_constantCoeff_eq_zero`).

Iterating
{name (full := TauCeti.IsFreelyIndependentElements.freeCumulantSeries_mul)}`IsFreelyIndependentElements.freeCumulantSeries_mul`
along
{name (full := TauCeti.IsFreelyIndependent.cond_adjoin_singleton_list_prod)}`IsFreelyIndependent.cond_adjoin_singleton_list_prod`
expresses the free cumulant series of a product of variables from pairwise distinct members of a
freely independent family as the product in
{forward_lean (ns := TauCeti.IsFreelyIndependentElements)}`BoxedConvolution R` of their individual
free cumulant series.

## Main definitions

* {forward_lean}`TauCeti.BoxedConvolution R`: multiplicative wrapper around $`R[\![X]\!]` whose
  product is boxed convolution and whose identity is $`1 + X`.
* {forward}`TauCeti.BoxedConvolution.constantCoeffHom`,
  {forward}`TauCeti.BoxedConvolution.coeffOneHom`: the constant and linear coefficients as monoid
  homomorphisms from {forward_lean}`TauCeti.BoxedConvolution R` to $`R`.
* {forward}`TauCeti.BoxedConvolution.map`, {forward}`TauCeti.BoxedConvolution.mapNormalized`: base
  change on {forward_lean (ns := TauCeti.IsFreelyIndependentElements)}`BoxedConvolution R` and
  {forward (full := TauCeti.BoxedConvolution.normalizedSubmonoid)}`normalizedSubmonoid` of $`R`
  along a ring homomorphism from $`R` to $`S`.
* {forward}`TauCeti.BoxedConvolution.normalizedSubmonoid` of $`R`: the submonoid of series with
  constant coefficient $`1`.

## Main results

* {forward}`TauCeti.toBoxed_momentSeries_mem_normalizedSubmonoid`,
  {forward}`TauCeti.toBoxed_freeCumulantSeries_mem_normalizedSubmonoid`: moment series (for
  normalised $`\varphi` over a commutative semiring) and free cumulant series belong to
  {forward (full := TauCeti.BoxedConvolution.normalizedSubmonoid)}`normalizedSubmonoid` of $`R`.
* {forward}`TauCeti.IsFreelyIndependent.toBoxed_freeCumulantSeries_list_prod` and
  {forward}`TauCeti.IsFreelyIndependentElements.toBoxed_freeCumulantSeries_list_prod`: the free
  cumulant series of a finite product of free variables is the boxed-convolution product of their
  free cumulant series.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lectures 17 and 18.
* A. Nica, R. Speicher, *A "Fourier transform" for multiplicative functions on non-crossing
  partitions*, J. Algebraic Combin. 6 (1997), 141–160.
-/

public section

open Function PowerSeries

namespace TauCeti

/-- A multiplicative type wrapper around {lean}`R⟦X⟧` equipping formal power series with scalar
boxed convolution {name}`PowerSeries.boxedConvolution` and identity $`1 + X`. -/
@[ext]
structure BoxedConvolution (R : Type*) where
  /-- Wraps a power series in {lean}`BoxedConvolution R`. -/
  toBoxed ::
  /-- Unwraps an element of {lean}`BoxedConvolution R` to its underlying power series. -/
  ofBoxed : R⟦X⟧

namespace BoxedConvolution

section TypeWrapper

variable {R : Type*}

theorem ofBoxed_toBoxed (f : R⟦X⟧) : (toBoxed f).ofBoxed = f := (rfl)

@[simp]
theorem toBoxed_ofBoxed (x : BoxedConvolution R) : toBoxed x.ofBoxed = x := (rfl)

theorem ofBoxed_injective : Function.Injective (@ofBoxed R) :=
  fun _ _ => BoxedConvolution.ext

theorem toBoxed_injective : Function.Injective (@toBoxed R) :=
  Function.LeftInverse.injective ofBoxed_toBoxed

@[simp]
theorem ofBoxed_inj {x y : BoxedConvolution R} : x.ofBoxed = y.ofBoxed ↔ x = y :=
  ofBoxed_injective.eq_iff

theorem toBoxed_inj {f g : R⟦X⟧} : toBoxed f = toBoxed g ↔ f = g :=
  toBoxed_injective.eq_iff

variable (R) in
/-- {name}`BoxedConvolution.ofBoxed` and {name}`BoxedConvolution.toBoxed` as an equivalence of
types. -/
def equiv : BoxedConvolution R ≃ R⟦X⟧ where
  toFun := ofBoxed
  invFun := toBoxed
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : BoxedConvolution R) : equiv R x = x.ofBoxed := (rfl)

@[simp]
theorem equiv_symm_apply (f : R⟦X⟧) : (equiv R).symm f = toBoxed f := (rfl)

instance [Nontrivial R⟦X⟧] : Nontrivial (BoxedConvolution R) := (equiv R).nontrivial
instance [Subsingleton R⟦X⟧] : Subsingleton (BoxedConvolution R) := (equiv R).subsingleton
instance [DecidableEq R⟦X⟧] : DecidableEq (BoxedConvolution R) := (equiv R).decidableEq

end TypeWrapper

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The identity of {lean}`BoxedConvolution R` is $`1 + X`. -/
noncomputable instance : One (BoxedConvolution R) where
  one := toBoxed (1 + X)

/-- Multiplication in {lean}`BoxedConvolution R` is scalar boxed convolution. -/
noncomputable instance : Mul (BoxedConvolution R) where
  mul x y := toBoxed (x.ofBoxed.boxedConvolution y.ofBoxed)

@[simp]
theorem ofBoxed_one : (1 : BoxedConvolution R).ofBoxed = 1 + X := (rfl)

@[simp]
theorem toBoxed_one_add_X : toBoxed (1 + X : R⟦X⟧) = 1 := (rfl)

@[simp]
theorem ofBoxed_mul (x y : BoxedConvolution R) :
    (x * y).ofBoxed = x.ofBoxed.boxedConvolution y.ofBoxed := (rfl)

@[simp]
theorem toBoxed_boxedConvolution (f g : R⟦X⟧) :
    toBoxed (f.boxedConvolution g) = toBoxed f * toBoxed g := (rfl)

/-- Formal power series form a commutative monoid under boxed convolution, with identity $`1 + X`.
-/
noncomputable instance : CommMonoid (BoxedConvolution R) where
  mul_assoc x y z := BoxedConvolution.ext (boxedConvolution_assoc x.ofBoxed y.ofBoxed z.ofBoxed)
  one_mul x := BoxedConvolution.ext (one_add_X_boxedConvolution x.ofBoxed)
  mul_one x := BoxedConvolution.ext (boxedConvolution_one_add_X x.ofBoxed)
  mul_comm x y := BoxedConvolution.ext (boxedConvolution_comm x.ofBoxed y.ofBoxed)

/-- The constant coefficient as a monoid homomorphism {lean}`BoxedConvolution R →* R`. -/
noncomputable def constantCoeffHom : BoxedConvolution R →* R where
  toFun x := constantCoeff x.ofBoxed
  map_one' := by simp
  map_mul' x y := constantCoeff_boxedConvolution x.ofBoxed y.ofBoxed

@[simp]
theorem constantCoeffHom_apply (x : BoxedConvolution R) :
    constantCoeffHom x = constantCoeff x.ofBoxed := (rfl)

/-- The linear coefficient as a monoid homomorphism {lean}`BoxedConvolution R →* R`. -/
noncomputable def coeffOneHom : BoxedConvolution R →* R where
  toFun x := coeff 1 x.ofBoxed
  map_one' := by simp
  map_mul' x y := coeff_one_boxedConvolution x.ofBoxed y.ofBoxed

@[simp]
theorem coeffOneHom_apply (x : BoxedConvolution R) :
    coeffOneHom x = coeff 1 x.ofBoxed := (rfl)

@[simp]
theorem constantCoeff_ofBoxed_pow (x : BoxedConvolution R) (n : ℕ) :
    constantCoeff (x ^ n).ofBoxed = constantCoeff x.ofBoxed ^ n :=
  map_pow constantCoeffHom x n

@[simp]
theorem coeff_one_ofBoxed_pow (x : BoxedConvolution R) (n : ℕ) :
    coeff 1 (x ^ n).ofBoxed = coeff 1 x.ofBoxed ^ n :=
  map_pow coeffOneHom x n

/-- Base change of boxed-convolution elements along a ring homomorphism {lean}`f : R →+* S`. -/
noncomputable def map {S : Type*} [CommSemiring S] (f : R →+* S) :
    BoxedConvolution R →* BoxedConvolution S where
  toFun x := toBoxed (PowerSeries.map f x.ofBoxed)
  map_one' := BoxedConvolution.ext <| by simp
  map_mul' x y := BoxedConvolution.ext (map_boxedConvolution x.ofBoxed y.ofBoxed f)

@[simp]
theorem ofBoxed_map {S : Type*} [CommSemiring S] (f : R →+* S) (x : BoxedConvolution R) :
    (map f x).ofBoxed = PowerSeries.map f x.ofBoxed := (rfl)

@[simp]
theorem map_toBoxed {S : Type*} [CommSemiring S] (f : R →+* S) (p : R⟦X⟧) :
    map f (toBoxed p) = toBoxed (PowerSeries.map f p) := (rfl)

@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (BoxedConvolution R) :=
  MonoidHom.ext fun _ => BoxedConvolution.ext <| PowerSeries.ext fun _ => by simp

theorem map_comp {S T : Type*} [CommSemiring S] [CommSemiring T] (f : R →+* S) (g : S →+* T) :
    map (g.comp f) = (map g).comp (map f) :=
  MonoidHom.ext fun _ => BoxedConvolution.ext <| PowerSeries.ext fun _ => by simp

theorem map_comp_apply {S T : Type*} [CommSemiring S] [CommSemiring T] (f : R →+* S)
    (g : S →+* T) (x : BoxedConvolution R) :
    map (g.comp f) x = map g (map f x) :=
  DFunLike.congr_fun (map_comp f g) x

@[simp]
theorem constantCoeffHom_comp_map {S : Type*} [CommSemiring S] (f : R →+* S) :
    constantCoeffHom.comp (map f) = (f : R →* S).comp constantCoeffHom :=
  MonoidHom.ext fun _ => by simp

theorem constantCoeffHom_map {S : Type*} [CommSemiring S] (f : R →+* S)
    (x : BoxedConvolution R) :
    constantCoeffHom (map f x) = f (constantCoeffHom x) := by
  simp

@[simp]
theorem coeffOneHom_comp_map {S : Type*} [CommSemiring S] (f : R →+* S) :
    coeffOneHom.comp (map f) = (f : R →* S).comp coeffOneHom :=
  MonoidHom.ext fun _ => by simp

theorem coeffOneHom_map {S : Type*} [CommSemiring S] (f : R →+* S)
    (x : BoxedConvolution R) :
    coeffOneHom (map f x) = f (coeffOneHom x) := by
  simp

variable (R) in
/-- The submonoid of {lean}`BoxedConvolution R` consisting of normalised series
$`1 + \sum_{n \ge 1} a_n X^n`, those with constant coefficient $`1`. -/
noncomputable def normalizedSubmonoid : Submonoid (BoxedConvolution R) :=
  MonoidHom.mker constantCoeffHom

@[simp]
theorem mem_normalizedSubmonoid_iff {x : BoxedConvolution R} :
    x ∈ normalizedSubmonoid R ↔ constantCoeff x.ofBoxed = 1 :=
  Iff.rfl

/-- Base change preserves the normalised boxed-convolution submonoid. -/
theorem map_mem_normalizedSubmonoid {S : Type*} [CommSemiring S] (f : R →+* S)
    {x : BoxedConvolution R} (hx : x ∈ normalizedSubmonoid R) :
    map f x ∈ normalizedSubmonoid S := by
  simpa using congrArg f (mem_normalizedSubmonoid_iff.mp hx)

/-- Base change on the normalised boxed-convolution submonoid along a ring homomorphism
{lean}`f : R →+* S`. -/
noncomputable def mapNormalized {S : Type*} [CommSemiring S] (f : R →+* S) :
    normalizedSubmonoid R →* normalizedSubmonoid S where
  toFun x := ⟨map f x.val, map_mem_normalizedSubmonoid f x.property⟩
  map_one' := Subtype.ext (map_one (map f))
  map_mul' x y := Subtype.ext (map_mul (map f) x.val y.val)

@[simp]
theorem coe_mapNormalized {S : Type*} [CommSemiring S] (f : R →+* S)
    (x : normalizedSubmonoid R) :
    ((mapNormalized f x : normalizedSubmonoid S) : BoxedConvolution S) = map f x := (rfl)

@[simp]
theorem subtype_comp_mapNormalized {S : Type*} [CommSemiring S] (f : R →+* S) :
    (normalizedSubmonoid S).subtype.comp (mapNormalized f) =
      (map f).comp (normalizedSubmonoid R).subtype :=
  MonoidHom.ext fun _ => rfl

@[simp]
theorem mapNormalized_id :
    mapNormalized (RingHom.id R) = MonoidHom.id (normalizedSubmonoid R) :=
  MonoidHom.ext fun x => Subtype.ext <| by simp

theorem mapNormalized_comp {S T : Type*} [CommSemiring S] [CommSemiring T]
    (f : R →+* S) (g : S →+* T) :
    mapNormalized (g.comp f) = (mapNormalized g).comp (mapNormalized f) :=
  MonoidHom.ext fun x => Subtype.ext <| by simp [map_comp_apply]

theorem mapNormalized_comp_apply {S T : Type*} [CommSemiring S] [CommSemiring T]
    (f : R →+* S) (g : S →+* T) (x : normalizedSubmonoid R) :
    mapNormalized (g.comp f) x = mapNormalized g (mapNormalized f x) :=
  DFunLike.congr_fun (mapNormalized_comp f g) x

end CommSemiring

end BoxedConvolution

open BoxedConvolution

section MomentSeries

variable {R A : Type*} [CommSemiring R] [Monoid A]

/-- For a normalised functional {lean}`φ`, every moment series belongs to the normalised
boxed-convolution submonoid. -/
theorem toBoxed_momentSeries_mem_normalizedSubmonoid {φ : A → R} (hφ : φ 1 = 1) (a : A) :
    toBoxed (momentSeries φ a) ∈ normalizedSubmonoid R :=
  mem_normalizedSubmonoid_iff.mpr <| by simpa using hφ

end MomentSeries

section Monoid

variable {R A : Type*} [CommRing R] [Monoid A]

/-- Every one-variable free cumulant series belongs to the normalised boxed-convolution
submonoid. -/
theorem toBoxed_freeCumulantSeries_mem_normalizedSubmonoid (φ : A → R) (a : A) :
    toBoxed (freeCumulantSeries φ a) ∈ normalizedSubmonoid R :=
  mem_normalizedSubmonoid_iff.mpr (constantCoeff_freeCumulantSeries φ a)

/-- For a normalised functional {lean}`φ`, the free cumulant series of $`1` is the boxed-convolution
identity $`1 + X`. -/
theorem toBoxed_freeCumulantSeries_one {φ : A → R} (hφ : φ 1 = 1) :
    toBoxed (freeCumulantSeries φ (1 : A)) = 1 := by
  simp [freeCumulantSeries_one hφ]

end Monoid

section FreeProduct

variable {R A ι : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ : A →ₗ[R] R}

/-- _Free cumulants of a finite product of free variables_: if {lean}`l : List (ι × A)` has pairwise
distinct indices and each letter $`p_2` belongs to $`B(p_1)`, where {lean}`B` is freely independent
for a normalised {lean}`φ`, then the free cumulant series of {lean}`(l.map Prod.snd).prod` is the
product in {lean}`BoxedConvolution R` of the free cumulant series of the letters. No traciality
hypothesis is needed. -/
theorem IsFreelyIndependent.toBoxed_freeCumulantSeries_list_prod {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) (hφ : φ 1 = 1) {l : List (ι × A)}
    (hnodup : (l.map Prod.fst).Nodup) (hl : ∀ p ∈ l, p.2 ∈ B p.1) :
    toBoxed (freeCumulantSeries φ (l.map Prod.snd).prod) =
      (l.map fun p => toBoxed (freeCumulantSeries φ p.2)).prod := by
  induction l with
  | nil => simp [toBoxed_freeCumulantSeries_one hφ]
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hl' : ∀ q ∈ l, q.2 ∈ B q.1 := fun q hq => hl q (List.mem_cons_of_mem p hq)
    have hmul := (isFreelyIndependentElements_iff.mpr
      (h.cond_adjoin_singleton_list_prod hφ hnodup.1 (hl p List.mem_cons_self) hl'))
      |>.freeCumulantSeries_mul hφ (i := true) (j := false) (by decide)
    simp only [Bool.cond_true, Bool.cond_false] at hmul
    simp only [List.map_cons, List.prod_cons]
    rw [hmul, toBoxed_boxedConvolution, ih hnodup.2 hl']

/-- _Free cumulants of a finite product of free elements_: for a duplicate-free list {lean}`l` of
indices of a freely independent family {lean}`c` under a normalised {lean}`φ`, the free cumulant
series of {lean}`(l.map c).prod` is the boxed-convolution product of the free cumulant series of the
factors. -/
theorem IsFreelyIndependentElements.toBoxed_freeCumulantSeries_list_prod {c : ι → A}
    (h : IsFreelyIndependentElements φ c) (hφ : φ 1 = 1) {l : List ι} (hnodup : l.Nodup) :
    toBoxed (freeCumulantSeries φ (l.map c).prod) =
      (l.map fun i => toBoxed (freeCumulantSeries φ (c i))).prod := by
  simpa [Function.comp_def] using
    (isFreelyIndependentElements_iff.mp h).toBoxed_freeCumulantSeries_list_prod hφ
      (l := l.map fun i => (i, c i))
      (by simpa [Function.comp_def] using hnodup)
      (by simp [Algebra.self_mem_adjoin_singleton])

end FreeProduct

end TauCeti
