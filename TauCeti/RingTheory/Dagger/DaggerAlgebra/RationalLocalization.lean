/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational localisation of dagger algebras

Let $`K` be a complete nontrivially normed ultrametric field, $`A` a $`K`-dagger algebra and
$`g, f_1, \ldots, f_m \in A`. The _rational localisation_ of $`A` is the dagger algebra

$`A\langle f/g\rangle^\dagger = A\langle X_1, \ldots, X_m\rangle^\dagger / (g X_i - f_i)`,

where
$`A\langle X_1, \ldots, X_m\rangle^\dagger = A \otimes^\dagger_K K\langle X_1, \ldots, X_m\rangle^\dagger`
is the relative overconvergent polydisc, a dagger tensor product
({name}`TauCeti.Dagger.DaggerTensorProduct`). The class of $`X_i` is the ratio $`f_i/g`. When
$`g, f_1, \ldots, f_m` generate the unit ideal, $`g` becomes a unit of
$`A\langle f/g\rangle^\dagger`.

The rational localisation is not the algebraic localisation $`A[1/g]`: in the Laurent localisation
$`W_1\langle 1/X\rangle^\dagger` of $`W_1 = K\langle X\rangle^\dagger`, the coordinate ring of the
dagger annulus $`|X| = 1`, the element $`X - a = X(1 - a/X)` is a unit for every $`a \in K` with
$`0 < |a| < 1`, whereas $`X - a` is not a unit of $`W_1[1/X]`.

## Universal property

Let $`g, f_1, \ldots, f_m` generate the unit ideal of $`A`. A $`K`-algebra homomorphism
$`\varphi : A \to C` into a dagger algebra extends to $`A\langle f/g\rangle^\dagger`, necessarily
uniquely, if and only if $`|\varphi f_i (y)| \le |\varphi g (y)|` at every classical point $`y` of
$`C` and for every $`i`; that is, if and only if the induced map
$`\operatorname{Sp} C \to \operatorname{Sp} A` lands in the rational domain
$`R(f/g) = \{x : |f_i(x)| \le |g(x)|\}`. No continuity is imposed. The condition is pointwise, not a
comparison $`|\varphi f_i|\sup \le |\varphi g|\sup` of supremum seminorms: for $`\varphi = id` on
$`W_1`, $`g = X` and $`f_1 = \pi` with $`0 < |\pi| < 1`, one has
$`|\pi|\sup = |\pi| \le 1 = |X|\sup`, but the condition fails at the origin, and indeed $`X` is not
a unit of $`W_1`.

The proof rests on weak completeness ({name}`TauCeti.Dagger.washnitzerAlgebra.lift`) and on the
absolute values at classical points being spectral norms on the residue fields, which are finite
over $`K` ({name}`TauCeti.Dagger.IsDaggerAlgebra.isAlgebraic_quotient`,
{name}`MaximalSpectrum.pointNorm_mul` and the related lemmas in
{module}`TauCeti.RingTheory.Affinoid.SupSeminorm`). If $`\varphi g` is a unit and each
$`b_i = \varphi f_i \cdot (\varphi g)^{-1}` has supremum seminorm at most $`1`, the homomorphism
$`A \otimes^\dagger_K K\langle X\rangle^\dagger \to C` given by $`\varphi` and by $`X_i \mapsto b_i`
kills every $`g X_i - f_i`. Conversely, $`\varphi g` becomes a unit and the image of $`X_i` is
forced to be $`b_i`, an element of supremum seminorm at most $`1`. The pointwise condition is
equivalent: since $`g, f_1, \ldots, f_m` have no common zero, it forces $`\varphi g` to vanish
nowhere, hence to be a unit of $`C`, and $`|b_i(y)| = |\varphi f_i(y)| / |\varphi g(y)|`.

## Main definitions

* {forward}`TauCeti.Dagger.RationalLocalization` applied to $`K`, $`g` and $`f` (written K, g, f):
  the rational localisation $`A\langle f/g\rangle^\dagger`, a $`K`-dagger algebra.
* {forward}`TauCeti.Dagger.RationalLocalization.mkₐ`: the quotient map
  $`A\langle X_1, \ldots, X_m\rangle^\dagger \to A\langle f/g\rangle^\dagger`, with kernel
  {forward}`TauCeti.Dagger.RationalLocalization.relIdeal` of $`K`, $`g` and $`f`
  ({forward}`TauCeti.Dagger.RationalLocalization.ker_mkₐ`).
* {forward}`TauCeti.Dagger.RationalLocalization.of`: the structure map
  $`A \to A\langle f/g\rangle^\dagger`.
* {forward}`TauCeti.Dagger.RationalLocalization.ratio`: the ratio $`f_i/g`, the class of $`X_i`.
* {forward}`TauCeti.Dagger.RationalLocalization.lift`: the homomorphism
  $`A\langle f/g\rangle^\dagger \to C` extending $`\varphi` and sending $`f_i/g` to an element
  $`b_i` of supremum seminorm at most $`1` with $`\varphi(g) \cdot b_i = \varphi(f_i)`.

## Main results

The following four results assume that $`g, f_1, \ldots, f_m` generate the unit ideal of $`A`.

* {forward}`TauCeti.Dagger.RationalLocalization.isUnit_of`: $`g` is a unit of
  $`A\langle f/g\rangle^\dagger`.
* {forward}`TauCeti.Dagger.RationalLocalization.algHom_ext`: homomorphisms out of
  $`A\langle f/g\rangle^\dagger` into a dagger algebra are determined on $`A`.
* {forward}`TauCeti.Dagger.RationalLocalization.existsUnique_algHom`: the universal property, with
  the condition that $`\varphi g` is a unit and $`|\varphi f_i \cdot (\varphi g)^{-1}|\sup \le 1`.
* {forward}`TauCeti.Dagger.RationalLocalization.existsUnique_algHom_iff_forall_pointNorm_le`: the
  universal property, with the pointwise condition $`|\varphi f_i (y)| \le |\varphi g (y)|`.

Without the unit-ideal hypothesis:

* {forward}`TauCeti.Dagger.RationalLocalization.pointNorm_of_le`: $`|f_i(x)| \le |g(x)|` at every
  classical point $`x` of $`A\langle f/g\rangle^\dagger`, so
  $`\operatorname{Sp} A\langle f/g\rangle^\dagger \to \operatorname{Sp} A` lands in the rational
  domain $`R(f/g)`.

## References

* E. Grosse-Klönne, _Rigid analytic spaces with overconvergent structure sheaf_,
  J. reine angew. Math. 519 (2000), §1, 1.18.
* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §7.2.3 (the
  affinoid statement).

The definition, the API and the universal-property argument adapt the affinoid rational localisation
{name (scope := "TauCeti.RingTheory.Affinoid.RationalFraction")}`TauCeti.RationalFraction`
({module -checked}`TauCeti.RingTheory.Affinoid.RationalFraction` and
{module -checked}`TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basic`).
-/

public section

namespace TauCeti.Dagger

open washnitzerAlgebra (X)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A] {m : ℕ}

local notation "W " σ:max => washnitzerAlgebra σ K

/-- The relative overconvergent polydisc `A⟨X₁, …, Xₘ⟩† = A ⊗†_K K⟨X₁, …, Xₘ⟩†`. -/
local notation "P" => DaggerTensorProduct K K A (W (Fin m))

namespace RationalLocalization

variable (K) in
/-- The ideal of
$`A\langle X_1, \ldots, X_m\rangle^\dagger = A \otimes^\dagger_K K\langle X_1, \ldots, X_m\rangle^\dagger`
generated by the elements $`g X_i - f_i`, whose quotient is the rational localisation
$`A\langle f/g\rangle^\dagger`. -/
noncomputable def relIdeal (g : A) (f : Fin m → A) : Ideal P :=
  Ideal.span (Set.range fun i ↦ DaggerTensorProduct.inl K K A (W (Fin m)) g *
    DaggerTensorProduct.inr K K A (W (Fin m)) (X (Fin m) K i) -
      DaggerTensorProduct.inl K K A (W (Fin m)) (f i))

end RationalLocalization

variable (K) in
/-- *The rational localisation*
$`A\langle f/g\rangle^\dagger = A\langle X_1, \ldots, X_m\rangle^\dagger / (g X_i - f_i)` of a
dagger algebra {lean}`A` at $`g, f_1, \ldots, f_m`, where
$`A\langle X_1, \ldots, X_m\rangle^\dagger = A \otimes^\dagger_K K\langle X_1, \ldots, X_m\rangle^\dagger`.
When $`g, f_1, \ldots, f_m` generate the unit ideal, it represents the rational domain $`R(f/g)`
among dagger algebras
({forward}`TauCeti.Dagger.RationalLocalization.existsUnique_algHom_iff_forall_pointNorm_le`). -/
def RationalLocalization (g : A) (f : Fin m → A) : Type _ :=
  P ⧸ RationalLocalization.relIdeal K g f

namespace RationalLocalization

variable {g : A} {f : Fin m → A}

noncomputable instance : CommRing (RationalLocalization K g f) :=
  inferInstanceAs (CommRing (P ⧸ relIdeal K g f))

noncomputable instance : Algebra K (RationalLocalization K g f) :=
  inferInstanceAs (Algebra K (P ⧸ relIdeal K g f))

/-- The rational localisation of a dagger algebra is a dagger algebra. -/
instance : IsDaggerAlgebra K (RationalLocalization K g f) :=
  IsDaggerAlgebra.quotient (A := P) _

variable (K g f) in
/-- The quotient map from $`A\langle X_1, \ldots, X_m\rangle^\dagger` onto the rational
localisation. -/
noncomputable def mkₐ : P →ₐ[K] RationalLocalization K g f :=
  Ideal.Quotient.mkₐ K _

/-- The quotient map $`A\langle X_1, \ldots, X_m\rangle^\dagger \to A\langle f/g\rangle^\dagger` is
surjective. -/
theorem mkₐ_surjective : Function.Surjective (mkₐ K g f) :=
  Ideal.Quotient.mkₐ_surjective K _

/-- The kernel of the quotient map
$`A\langle X_1, \ldots, X_m\rangle^\dagger \to A\langle f/g\rangle^\dagger` is the ideal of the
$`g X_i - f_i`. -/
theorem ker_mkₐ : RingHom.ker (mkₐ K g f : P →+* RationalLocalization K g f) = relIdeal K g f :=
  Ideal.Quotient.mkₐ_ker K _

/-- The defining relation $`g X_i = f_i` holds in the rational localisation. -/
theorem mkₐ_relation (i : Fin m) :
    mkₐ K g f (DaggerTensorProduct.inl K K A (W (Fin m)) g *
      DaggerTensorProduct.inr K K A (W (Fin m)) (X (Fin m) K i)) =
        mkₐ K g f (DaggerTensorProduct.inl K K A (W (Fin m)) (f i)) :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)

/-- Homomorphisms out of $`A\langle f/g\rangle^\dagger` are determined by their composites with the
quotient map. -/
@[ext]
theorem algHom_ext_mkₐ {C : Type*} [Semiring C] [Algebra K C]
    {ψ₁ ψ₂ : RationalLocalization K g f →ₐ[K] C}
    (h : ψ₁.comp (mkₐ K g f) = ψ₂.comp (mkₐ K g f)) : ψ₁ = ψ₂ :=
  Ideal.Quotient.algHom_ext K h

variable (K g f) in
/-- The structure map $`A \to A\langle f/g\rangle^\dagger`. -/
noncomputable def of : A →ₐ[K] RationalLocalization K g f :=
  (mkₐ K g f).comp (DaggerTensorProduct.inl K K A (W (Fin m)))

variable (K g f) in
/-- The ratio $`f_i/g` in $`A\langle f/g\rangle^\dagger`: the class of the variable $`X_i`. -/
noncomputable def ratio (i : Fin m) : RationalLocalization K g f :=
  mkₐ K g f (DaggerTensorProduct.inr K K A (W (Fin m)) (X (Fin m) K i))

/-- *$`g \cdot (f_i/g) = f_i`* in the rational localisation. -/
@[simp]
theorem of_mul_ratio (i : Fin m) : of K g f g * ratio K g f i = of K g f (f i) := by
  rw [of, ratio, AlgHom.comp_apply, ← map_mul, mkₐ_relation, AlgHom.comp_apply]

/-- *The denominator becomes a unit.* If $`g, f_1, \ldots, f_m` generate the unit ideal of
{lean}`A`, then {lean}`g` is a unit of $`A\langle f/g\rangle^\dagger`. -/
theorem isUnit_of (h : Ideal.span (insert g (Set.range f)) = ⊤) : IsUnit (of K g f g) := by
  rw [← Ideal.span_singleton_eq_top, eq_top_iff,
    ← Ideal.map_top (of K g f : A →+* RationalLocalization K g f), ← h, Ideal.map_span,
    Ideal.span_le]
  rintro _ ⟨a, ha | ⟨i, rfl⟩, rfl⟩
  · exact ha ▸ Ideal.mem_span_singleton_self _
  · rw [RingHom.coe_coe, ← of_mul_ratio]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- If $`g, f_1, \ldots, f_m` generate the unit ideal of {lean}`A`, then $`f_i/g` is $`f_i` times
the inverse of {lean}`g` in $`A\langle f/g\rangle^\dagger`. -/
theorem ratio_eq_of_mul_inverse (h : Ideal.span (insert g (Set.range f)) = ⊤) (i : Fin m) :
    ratio K g f i = of K g f (f i) * Ring.inverse (of K g f g) := by
  rw [← of_mul_ratio, mul_comm, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_of h), one_mul]

/-- The image of a ratio $`f_i/g` under any {lean}`K`-algebra homomorphism into a dagger algebra has
supremum seminorm at most $`1`. In particular $`|(f_i/g)(x)| \le 1` at every classical point $`x` of
$`A\langle f/g\rangle^\dagger`. -/
theorem supSeminorm_map_ratio_le_one {C : Type*} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]
    (ψ : RationalLocalization K g f →ₐ[K] C) (i : Fin m) :
    supSeminorm K (ψ (ratio K g f i)) ≤ 1 :=
  -- By definition `fᵢ/g` is the image of the variable `Xᵢ` of `K⟨X⟩†`.
  washnitzerAlgebra.supSeminorm_apply_X_le_one
    ((ψ.comp (mkₐ K g f)).comp (DaggerTensorProduct.inr K K A (W (Fin m)))) i

section Lift

variable {C : Type*} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]

/-- The homomorphism $`A\langle X_1, \ldots, X_m\rangle^\dagger \to C` given by {lean}`φ` on
{lean}`A` and by $`X_i \mapsto b_i`.
-/
private noncomputable def liftP (φ : A →ₐ[K] C) {b : Fin m → C}
    (hb : ∀ i, supSeminorm K (b i) ≤ 1) : P →ₐ[K] C :=
  DaggerTensorProduct.lift φ (washnitzerAlgebra.lift ⟨b, hb⟩) fun c ↦ by
    rw [AlgHom.commutes, AlgHom.commutes]

/-- *The extension of $`\varphi : A \to C` to $`A\langle f/g\rangle^\dagger` sending $`f_i/g` to
$`b_i`*, for a dagger algebra {lean}`C` and elements $`b_1, \ldots, b_m \in C` with
$`|b_i|\sup \le 1` and $`\varphi(g) \cdot b_i = \varphi(f_i)`. No continuity is assumed. -/
noncomputable def lift (φ : A →ₐ[K] C) {b : Fin m → C} (hb : ∀ i, supSeminorm K (b i) ≤ 1)
    (hφ : ∀ i, φ g * b i = φ (f i)) : RationalLocalization K g f →ₐ[K] C :=
  Ideal.Quotient.liftₐ _ (liftP φ hb) fun _ hx ↦ RingHom.mem_ker.mp <|
    (Ideal.span_le (I := RingHom.ker (liftP φ hb : P →+* C)).mpr (by
      rintro _ ⟨i, rfl⟩
      simp [liftP, hφ])) hx

variable (φ : A →ₐ[K] C) {b : Fin m → C} (hb : ∀ i, supSeminorm K (b i) ≤ 1)
  (hφ : ∀ i, φ g * b i = φ (f i))

private theorem lift_mkₐ (x : P) : lift φ hb hφ (mkₐ K g f x) = liftP φ hb x :=
  Ideal.Quotient.lift_mk _ _ _

/-- {name}`lift` extends {lean}`φ` on {lean}`A`. -/
@[simp]
theorem lift_of (a : A) : lift φ hb hφ (of K g f a) = φ a :=
  (lift_mkₐ φ hb hφ _).trans (DaggerTensorProduct.lift_inl _ _ _ a)

/-- {name}`lift` extends {lean}`φ` on {lean}`A`, as homomorphisms. -/
@[simp]
theorem lift_comp_of : (lift φ hb hφ).comp (of K g f) = φ :=
  AlgHom.ext (lift_of φ hb hφ)

/-- {name}`lift` sends each ratio $`f_i/g` to $`b_i`. -/
@[simp]
theorem lift_ratio (i : Fin m) : lift φ hb hφ (ratio K g f i) = b i :=
  (lift_mkₐ φ hb hφ _).trans <| (DaggerTensorProduct.lift_inr _ _ _ _).trans
    (washnitzerAlgebra.lift_X ⟨b, hb⟩ i)

end Lift

variable {C : Type*} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]

/-- *Homomorphisms out of $`A\langle f/g\rangle^\dagger` into a dagger algebra are determined on
{lean}`A`* when $`g, f_1, \ldots, f_m` generate the unit ideal: the image of $`f_i/g` is then forced
to be $`\varphi f_i \cdot (\varphi g)^{-1}`. No continuity is assumed. -/
theorem algHom_ext (h : Ideal.span (insert g (Set.range f)) = ⊤)
    {ψ₁ ψ₂ : RationalLocalization K g f →ₐ[K] C}
    (hψ : ψ₁.comp (of K g f) = ψ₂.comp (of K g f)) : ψ₁ = ψ₂ := by
  refine algHom_ext_mkₐ (DaggerTensorProduct.algHom_ext hψ
    (washnitzerAlgebra.algHom_ext fun i ↦ ?_))
  -- The coordinate goal is a composite application; expose `ratio` to use its public formula.
  change ψ₁ (ratio K g f i) = ψ₂ (ratio K g f i)
  have hof (a : A) : ψ₁ (of K g f a) = ψ₂ (of K g f a) := AlgHom.congr_fun hψ a
  rw [ratio_eq_of_mul_inverse h, map_mul, map_mul,
    (isUnit_of h).map_ringInverse ψ₁, (isUnit_of h).map_ringInverse ψ₂,
    hof, hof]

/-- *Uniqueness of {name}`lift`*: a homomorphism $`A\langle f/g\rangle^\dagger \to C` extending
{lean}`φ` is {lean}`lift φ`, when $`g, f_1, \ldots, f_m` generate the unit ideal. -/
theorem lift_unique (h : Ideal.span (insert g (Set.range f)) = ⊤) {φ : A →ₐ[K] C} {b : Fin m → C}
    (hb : ∀ i, supSeminorm K (b i) ≤ 1) (hφ : ∀ i, φ g * b i = φ (f i))
    {ψ : RationalLocalization K g f →ₐ[K] C} (hψ : ψ.comp (of K g f) = φ) : ψ = lift φ hb hφ :=
  algHom_ext h (by rw [hψ, lift_comp_of])

/-- *The universal property of the rational localisation.* Let $`g, f_1, \ldots, f_m` generate the
unit ideal of a dagger algebra {lean}`A`. A {lean}`K`-algebra homomorphism $`\varphi : A \to C` into
a dagger algebra extends to $`A\langle f/g\rangle^\dagger` if and only if {lean}`φ g` is a unit and
every $`\varphi f_i \cdot (\varphi g)^{-1}` has supremum seminorm at most $`1`, and the extension is
then unique. -/
theorem existsUnique_algHom (h : Ideal.span (insert g (Set.range f)) = ⊤) (φ : A →ₐ[K] C) :
    (∃! ψ : RationalLocalization K g f →ₐ[K] C, ψ.comp (of K g f) = φ) ↔
      IsUnit (φ g) ∧ ∀ i, supSeminorm K (φ (f i) * Ring.inverse (φ g)) ≤ 1 := by
  refine ⟨fun ⟨ψ, hψ, _⟩ ↦ ?_, fun ⟨hg, hb⟩ ↦ ?_⟩
  · subst hψ
    refine ⟨(isUnit_of h).map ψ, fun i ↦ ?_⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← (isUnit_of h).map_ringInverse ψ, ← map_mul,
      ← ratio_eq_of_mul_inverse h]
    exact supSeminorm_map_ratio_le_one ψ i
  · have hφ (i : Fin m) : φ g * (φ (f i) * Ring.inverse (φ g)) = φ (f i) := by
      rw [mul_comm, mul_assoc, Ring.inverse_mul_cancel _ hg, mul_one]
    exact ⟨lift φ hb hφ, lift_comp_of φ hb hφ, fun _ ↦ lift_unique h hb hφ⟩

/-- *The universal property of the rational localisation, pointwise.* Let $`g, f_1, \ldots, f_m`
generate the unit ideal of a dagger algebra {lean}`A`. A {lean}`K`-algebra homomorphism
$`\varphi : A \to C` into a dagger algebra extends to $`A\langle f/g\rangle^\dagger` if and only if
$`|\varphi f_i (y)| \le |\varphi g (y)|` at every classical point $`y` of {lean}`C` and for every
$`i`, and the extension is then unique. -/
theorem existsUnique_algHom_iff_forall_pointNorm_le (h : Ideal.span (insert g (Set.range f)) = ⊤)
    (φ : A →ₐ[K] C) :
    (∃! ψ : RationalLocalization K g f →ₐ[K] C, ψ.comp (of K g f) = φ) ↔
      ∀ y : MaximalSpectrum C, ∀ i, pointNorm K y (φ (f i)) ≤ pointNorm K y (φ g) := by
  rw [existsUnique_algHom h]
  refine ⟨fun ⟨hg, hb⟩ y i ↦ ?_, fun hle ↦ ?_⟩
  · exact (IsDaggerAlgebra.supSeminorm_mul_inverse_le_one_iff (K := K) hg).mp (hb i) y
  -- At a zero `y` of `φ g`, every `φ fᵢ` vanishes too, so `φ` would map the unit ideal into `y`.
  have hg : IsUnit (φ g) := by
    refine (isUnit_iff_forall_pointNorm_ne_zero (K := K)).mpr fun y hy ↦ ?_
    have hmem : Ideal.map φ (Ideal.span (insert g (Set.range f))) ≤ y.asIdeal := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨a, ha | ⟨i, rfl⟩, rfl⟩
      · exact y.pointNorm_eq_zero_iff.mp (ha ▸ hy)
      · exact y.pointNorm_eq_zero_iff.mp
          (le_antisymm ((hle y i).trans_eq hy) (pointNorm_nonneg _))
    rw [h, Ideal.map_top] at hmem
    exact y.isMaximal.ne_top (top_le_iff.mp hmem)
  exact ⟨hg, fun i ↦
    (IsDaggerAlgebra.supSeminorm_mul_inverse_le_one_iff (K := K) hg).mpr fun y ↦ hle y i⟩

/-- *The classical points of $`A\langle f/g\rangle^\dagger` lie over the rational domain*:
$`|f_i(x)| \le |g(x)|` at every classical point {lean}`x` of $`A\langle f/g\rangle^\dagger`, since
$`f_i = g \cdot (f_i/g)` there and $`|(f_i/g)(x)| \le 1`. Together with {name}`isUnit_of`, this says
that $`\operatorname{Sp} A\langle f/g\rangle^\dagger \to \operatorname{Sp} A` lands in $`R(f/g)`. -/
theorem pointNorm_of_le (x : MaximalSpectrum (RationalLocalization K g f)) (i : Fin m) :
    pointNorm K x (of K g f (f i)) ≤ pointNorm K x (of K g f g) := by
  rw [← of_mul_ratio, x.pointNorm_mul]
  refine mul_le_of_le_one_right (pointNorm_nonneg _) ?_
  exact (IsDaggerAlgebra.pointNorm_le_supSeminorm x _).trans
    (supSeminorm_map_ratio_le_one (AlgHom.id K _) i)

end RationalLocalization

end TauCeti.Dagger
