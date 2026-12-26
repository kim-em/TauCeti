/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of a polynomial law

For an $`R`-polynomial law $`f\colon M \to_{\mathrm{pl}}[R] N`, the kernel
$`\operatorname{Ker}(f) \subseteq M` is the set of $`x \in M` such that
$`f_S(b \otimes x + m) = f_S(m)` for every commutative $`R`-algebra $`S`, every $`b \in S` and
every $`m \in S \otimes_R M`. It is an $`R`-submodule of $`M`, and $`f` is _faithful_ if
$`\operatorname{Ker}(f) = 0`.

The kernel is the largest submodule through which $`f` factors: for a submodule $`K` of $`M`,
the law $`f` is $`g \circ \pi` for a polynomial law $`g\colon M / K \to_{\mathrm{pl}}[R] N`,
where $`\pi` is the law of the quotient map, exactly when $`K \le \operatorname{Ker}(f)`. The
law induced on $`M / \operatorname{Ker}(f)` is faithful.

The algebras $`S` range over the universe of $`R`, as in the components
{name}`PolynomialLaw.toFun'`, which determine the law;
{forward}`PolynomialLaw.toFun_add_tmul_of_mem_ker` gives the defining property for algebras in
any universe.

## Main declarations

* {forward}`PolynomialLaw.ker` of $`f`: the kernel of $`f`, an $`R`-submodule of $`M`.
* {forward}`PolynomialLaw.IsFaithful` $`f`: $`f` has kernel $`0`.
* {forward}`PolynomialLaw.ker_zero`, {forward}`LinearMap.ker_toPolynomialLaw`,
  {forward}`PolynomialLaw.isFaithful_id`: the zero law has kernel $`M`, the kernel of the law of
  a linear map is its kernel, and the identity law is faithful.
* {forward}`PolynomialLaw.liftQ` of $`f`, $`K` and $`hK`: the law on $`M / K` induced by $`f`
  when $`hK` proves $`K \le \operatorname{Ker}(f)`, with {forward}`PolynomialLaw.liftQ_comp_mkQ`.
* {forward}`PolynomialLaw.exists_eq_comp_mkQ_iff_le_ker`: $`f` factors through $`M / K` iff
  $`K \le \operatorname{Ker}(f)`.
* {forward}`PolynomialLaw.comap_mkQ_ker_liftQ`: the preimage in $`M` of the kernel of the
  induced law on $`M / K` is $`\operatorname{Ker}(f)`.
* {forward}`PolynomialLaw.ker_liftQ`: the kernel of the induced law on $`M / K` is the image of
  $`\operatorname{Ker}(f)` in $`M / K`.
* {forward}`PolynomialLaw.isFaithful_liftQ_ker`: the law induced on
  $`M / \operatorname{Ker}(f)` is faithful.
* {forward}`PolynomialLaw.ker_comp_toPolynomialLaw_of_surjective`: along a surjective linear map
  $`u`, the kernel of $`f \circ u` is the preimage of $`\operatorname{Ker}(f)`.
* {forward}`PolynomialLaw.liftOfSurjective` of $`f`, $`u`, $`hu` and $`h`: the law on $`M'`
  induced by $`f` along a surjective linear map $`u\colon M \to M'` with kernel in
  $`\operatorname{Ker}(f)`, with {forward}`PolynomialLaw.liftOfSurjective_comp`, its values
  {forward}`PolynomialLaw.liftOfSurjective_toFun'_baseChange` and
  {forward}`PolynomialLaw.ground_liftOfSurjective_apply`, and its kernel
  {forward}`PolynomialLaw.comap_ker_liftOfSurjective`.

## References

* [G. Chenevier, _The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings_](https://arxiv.org/abs/0809.0415), §1.17 and
  Lemma 1.18, p. 16
-/

public section

noncomputable section

universe u

open TensorProduct LinearMap

namespace PolynomialLaw

section CommSemiring

variable {R : Type u} [CommSemiring R] {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The *kernel* of a polynomial law {lean}`f : M →ₚₗ[R] N`: the $`x \in M` with
$`f_S(b \otimes x + m) = f_S(m)` for every commutative {lean}`R`-algebra $`S`, $`b \in S` and
$`m \in S \otimes_{R} M`. -/
def ker (f : M →ₚₗ[R] N) : Submodule R M where
  carrier := {x | ∀ (S : Type u) [CommSemiring S] [Algebra R S] (b : S) (m : S ⊗[R] M),
    f.toFun' S (b ⊗ₜ x + m) = f.toFun' S m}
  add_mem' {x y} hx hy S _ _ b m := by
    rw [Set.mem_ofPred_eq] at hx hy
    rw [tmul_add, add_assoc, hx, hy]
  zero_mem' S _ _ b m := by
    rw [tmul_zero, zero_add]
  smul_mem' r x hx S _ _ b m := by
    rw [Set.mem_ofPred_eq] at hx
    rw [← smul_tmul, hx]

theorem mem_ker {f : M →ₚₗ[R] N} {x : M} :
    x ∈ f.ker ↔ ∀ (S : Type u) [CommSemiring S] [Algebra R S] (b : S) (m : S ⊗[R] M),
      f.toFun' S (b ⊗ₜ x + m) = f.toFun' S m :=
  Iff.rfl

/-- A polynomial law is *faithful* if its kernel is $`0`. -/
def IsFaithful (f : M →ₚₗ[R] N) : Prop :=
  f.ker = ⊥

theorem isFaithful_iff (f : M →ₚₗ[R] N) : f.IsFaithful ↔ f.ker = ⊥ :=
  Iff.rfl

/-- The zero law has kernel everything. -/
@[simp]
theorem ker_zero : (0 : M →ₚₗ[R] N).ker = ⊤ :=
  eq_top_iff.mpr fun _ _ S _ _ _ _ ↦ by simp

/-- The kernel of {lean}`f` lies in the kernel of every composite $`g \circ f`. -/
theorem ker_le_ker_comp (g : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) : f.ker ≤ (g.comp f).ker :=
  fun _ hx S _ _ b m ↦ by
    rw [comp_toFun', Function.comp_apply, Function.comp_apply, hx]

/-- The preimage of $`\operatorname{Ker}(g)` under a linear map {lean}`u` lies in the kernel of the
composite of {lean}`g` with the law of {lean}`u`. -/
theorem comap_ker_le_ker_comp_toPolynomialLaw (g : N →ₚₗ[R] P) (u : M →ₗ[R] N) :
    g.ker.comap u ≤ (g.comp u.toPolynomialLaw).ker := fun x hx S _ _ b m ↦ by
  simpa only [comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun', map_add,
    baseChange_tmul] using (Submodule.mem_comap.mp hx) S b (u.baseChange S m)

/-- Along a surjective linear map {lean}`u`, the kernel of the composite of {lean}`g` with the law
of {lean}`u` is the preimage of $`\operatorname{Ker}(g)`. -/
theorem ker_comp_toPolynomialLaw_of_surjective (g : N →ₚₗ[R] P) {u : M →ₗ[R] N}
    (hu : Function.Surjective u) : (g.comp u.toPolynomialLaw).ker = g.ker.comap u := by
  refine le_antisymm (fun x hx ↦ Submodule.mem_comap.mpr <| mem_ker.mpr fun S _ _ b n ↦ ?_)
    (comap_ker_le_ker_comp_toPolynomialLaw g u)
  obtain ⟨m, rfl⟩ := u.baseChange_surjective S hu n
  simpa only [comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun', map_add,
    baseChange_tmul] using hx S b m

/-- Composing with the law of a surjective linear map is injective. -/
theorem comp_toPolynomialLaw_injective {u : M →ₗ[R] N} (hu : Function.Surjective u) :
    Function.Injective fun g : N →ₚₗ[R] P ↦ g.comp u.toPolynomialLaw := fun g g' h ↦ by
  ext S _ _ y
  obtain ⟨m, rfl⟩ := u.baseChange_surjective S hu y
  simpa [comp_toFun', LinearMap.toPolynomialLaw_toFun'] using
    congrArg (fun F : M →ₚₗ[R] P ↦ F.toFun' S m) h

/-- Adding an element of the image of $`S \otimes K` does not change $`f_S` when
$`K \le \operatorname{Ker}(f)`. -/
theorem toFun'_add_lTensor_subtype {f : M →ₚₗ[R] N} {K : Submodule R M} (hK : K ≤ f.ker)
    (S : Type u) [CommSemiring S] [Algebra R S] (m : S ⊗[R] M) (t : S ⊗[R] K) :
    f.toFun' S (m + K.subtype.lTensor S t) = f.toFun' S m := by
  induction t generalizing m with
  | tmul b k => rw [lTensor_tmul, Submodule.subtype_apply, add_comm, hK k.property S b m]
  | add t₁ t₂ h₁ h₂ => rw [map_add, ← add_assoc, h₂, h₁]

/-- The defining property of $`x \in \operatorname{Ker}(f)` for algebras {lean}`S` in any universe:
$`f_S(b \otimes x + m) = f_S(m)` for every $`b \in S` and $`m \in S \otimes M`. -/
theorem toFun_add_tmul_of_mem_ker {f : M →ₚₗ[R] N} {x : M} (hx : x ∈ f.ker) (S : Type*)
    [CommSemiring S] [Algebra R S] (b : S) (m : S ⊗[R] M) :
    f.toFun S (b ⊗ₜ x + m) = f.toFun S m := by
  -- Lift `b` and `m` along some `ψ : MvPolynomial (Fin n) R →ₐ[R] S`. The polynomial ring lies
  -- in the universe of `R`, where `hx` applies, and `isCompat_apply` carries the result to `S`.
  obtain ⟨n, ψ, p, q, rfl, rfl⟩ := exists_lift' m b
  have h : ψ q ⊗ₜ x + ψ.toLinearMap.rTensor M p = ψ.toLinearMap.rTensor M (q ⊗ₜ x + p) := by
    simp
  rw [h, ← isCompat_apply, ← isCompat_apply, ← toFun'_eq_toFun, hx]

end CommSemiring

end PolynomialLaw

namespace LinearMap

variable {R : Type u} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The kernel of the polynomial law of a linear map {lean}`u` is the kernel of {lean}`u`. -/
@[simp]
theorem ker_toPolynomialLaw (u : M →ₗ[R] N) : u.toPolynomialLaw.ker = LinearMap.ker u := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx S _ _ b m ↦ ?_⟩
  · have h := hx R 1 0
    rw [add_zero, toPolynomialLaw_toFun', baseChange_tmul, map_zero] at h
    rw [LinearMap.mem_ker]
    simpa using congr(TensorProduct.lid R N $h)
  · rw [toPolynomialLaw_toFun', map_add, baseChange_tmul, LinearMap.mem_ker.mp hx, tmul_zero,
      zero_add]

end LinearMap

namespace PolynomialLaw

section CommSemiring

variable {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- The identity law has kernel $`0`. -/
@[simp]
theorem ker_id : (PolynomialLaw.id : M →ₚₗ[R] M).ker = ⊥ := by
  rw [← LinearMap.toPolynomialLaw_id, LinearMap.ker_toPolynomialLaw, LinearMap.ker_id]

/-- The identity law is faithful. -/
theorem isFaithful_id : (PolynomialLaw.id : M →ₚₗ[R] M).IsFaithful :=
  ker_id

end CommSemiring

section CommRing

variable {R : Type u} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommMonoid N] [Module R N] {f : M →ₚₗ[R] N} {K : Submodule R M}

/-- When $`K \le \operatorname{Ker}(f)`, $`f_S` is constant on the fibres of
$`S \otimes M \to S \otimes (M / K)`. -/
theorem toFun'_eq_of_lTensor_mkQ_eq (hK : K ≤ f.ker) (S : Type u) [CommSemiring S]
    [Algebra R S] {m m' : S ⊗[R] M} (h : K.mkQ.lTensor S m = K.mkQ.lTensor S m') :
    f.toFun' S m = f.toFun' S m' := by
  -- `lTensor_exact` and the subtraction `m - m'` need `S` to be an additive group; over the
  -- ring `R` it is one, with negation `(-1) • ·`, extending the given `AddCommMonoid`.
  let _ : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  have hex : Function.Exact (K.subtype.lTensor S) (K.mkQ.lTensor S) :=
    lTensor_exact S (LinearMap.exact_subtype_mkQ K) K.mkQ_surjective
  obtain ⟨t, ht⟩ := (hex (m - m')).mp (by rw [map_sub, h, sub_self])
  rw [← toFun'_add_lTensor_subtype hK S m' t, ht, add_sub_cancel]

/-- The polynomial law on $`M / K` induced by {lean}`f` when $`K \le \operatorname{Ker}(f)`: its
component at $`S` sends $`y \in S \otimes (M / K)` to $`f_S(m)` for any preimage
$`m \in S \otimes M` of $`y`. -/
def liftQ (f : M →ₚₗ[R] N) (K : Submodule R M) (hK : K ≤ f.ker) : (M ⧸ K) →ₚₗ[R] N where
  toFun' S _ _ y := f.toFun' S (Function.surjInv (K.mkQ.lTensor_surjective S K.mkQ_surjective) y)
  isCompat' {S _ _ S' _ _} φ := funext fun y ↦ by
    simp only [Function.comp_apply, isCompat_apply']
    refine toFun'_eq_of_lTensor_mkQ_eq hK S' ?_
    rw [Function.surjInv_eq (K.mkQ.lTensor_surjective S' K.mkQ_surjective)]
    conv_rhs => rw [← Function.surjInv_eq (K.mkQ.lTensor_surjective S K.mkQ_surjective) y]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, lTensor_comp_rTensor,
      rTensor_comp_lTensor]

/-- The component of {lean}`f.liftQ K hK` at {lean}`S` evaluated at the image of
$`m \in S \otimes M` is $`f_S(m)`. -/
theorem liftQ_toFun'_lTensor_mkQ (hK : K ≤ f.ker) (S : Type u) [CommSemiring S] [Algebra R S]
    (m : S ⊗[R] M) : (f.liftQ K hK).toFun' S (K.mkQ.lTensor S m) = f.toFun' S m :=
  toFun'_eq_of_lTensor_mkQ_eq hK S
    (Function.surjInv_eq (K.mkQ.lTensor_surjective S K.mkQ_surjective) _)

/-- {lean}`f` is the composite of {lean}`f.liftQ K hK` with the law of the quotient map
$`M \to M / K`. -/
@[simp]
theorem liftQ_comp_mkQ (hK : K ≤ f.ker) : (f.liftQ K hK).comp K.mkQ.toPolynomialLaw = f := by
  ext S _ _ m
  rw [comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun', baseChange_eq_lTensor,
    liftQ_toFun'_lTensor_mkQ]

/-- The {name}`toFun` form of {name}`liftQ_toFun'_lTensor_mkQ`, for algebras {lean}`S` in any
universe: the component of {lean}`f.liftQ K hK` at {lean}`S` evaluated at the image of
$`m \in S \otimes M` is $`f_S(m)`. -/
@[simp]
theorem liftQ_toFun_lTensor_mkQ (hK : K ≤ f.ker) (S : Type*) [CommSemiring S] [Algebra R S]
    (m : S ⊗[R] M) : (f.liftQ K hK).toFun S (K.mkQ.lTensor S m) = f.toFun S m := by
  rw [← baseChange_eq_lTensor, ← LinearMap.toPolynomialLaw_toFun, ← toFun_comp_apply,
    liftQ_comp_mkQ]

/-- On {lean}`M`, the law {lean}`f.liftQ K hK` sends the class of {lean}`x` to $`f(x)`. -/
@[simp]
theorem ground_liftQ_mk (hK : K ≤ f.ker) (x : M) :
    (f.liftQ K hK).ground (Submodule.Quotient.mk x) = f.ground x := by
  rw [ground_apply, ground_apply, ← Submodule.mkQ_apply, ← lTensor_tmul,
    liftQ_toFun'_lTensor_mkQ]

/-- A law on $`M / K` is determined by its composite with the law of the quotient map. -/
@[ext high]
theorem ext_mkQ ⦃g g' : (M ⧸ K) →ₚₗ[R] N⦄
    (h : g.comp K.mkQ.toPolynomialLaw = g'.comp K.mkQ.toPolynomialLaw) : g = g' :=
  comp_toPolynomialLaw_injective K.mkQ_surjective h

/-- *The kernel is the largest submodule through which a law factors*: {lean}`f` factors through the
quotient map $`M \to M / K` exactly when $`K \le \operatorname{Ker}(f)`. -/
theorem exists_eq_comp_mkQ_iff_le_ker :
    (∃ g : (M ⧸ K) →ₚₗ[R] N, f = g.comp K.mkQ.toPolynomialLaw) ↔ K ≤ f.ker := by
  refine ⟨?_, fun hK ↦ ⟨f.liftQ K hK, (liftQ_comp_mkQ hK).symm⟩⟩
  rintro ⟨g, rfl⟩
  exact (LinearMap.ker_toPolynomialLaw K.mkQ ▸ (Submodule.ker_mkQ K).ge).trans
    (ker_le_ker_comp g _)

/-- The preimage in {lean}`M` of the kernel of the law induced on $`M / K` is
$`\operatorname{Ker}(f)`. -/
theorem comap_mkQ_ker_liftQ (hK : K ≤ f.ker) : (f.liftQ K hK).ker.comap K.mkQ = f.ker := by
  rw [← ker_comp_toPolynomialLaw_of_surjective _ K.mkQ_surjective, liftQ_comp_mkQ]

/-- The kernel of the law induced on $`M / K` is the image of $`\operatorname{Ker}(f)` in $`M / K`.
-/
@[simp]
theorem ker_liftQ (hK : K ≤ f.ker) : (f.liftQ K hK).ker = f.ker.map K.mkQ := by
  rw [← comap_mkQ_ker_liftQ hK, Submodule.map_comap_eq_of_surjective K.mkQ_surjective]

/-- *The law induced on $`M / \operatorname{Ker}(f)` is faithful.* -/
theorem isFaithful_liftQ_ker : (f.liftQ f.ker le_rfl).IsFaithful := by
  rw [isFaithful_iff, ker_liftQ, Submodule.mkQ_map_self]

variable {M' : Type*} [AddCommGroup M'] [Module R M']

/-- The polynomial law on {lean}`M'` induced by {lean}`f` along a surjective linear map
{lean}`u : M →ₗ[R] M'` whose kernel lies in $`\operatorname{Ker}(f)`: the law {lean}`f.liftQ` on
$`M / \ker u`, transported to {lean}`M'` by the first isomorphism theorem. It is the unique law
whose composite with the law of {lean}`u` is {lean}`f` ({forward}`liftOfSurjective_comp`,
{name}`comp_toPolynomialLaw_injective`). -/
def liftOfSurjective (f : M →ₚₗ[R] N) (u : M →ₗ[R] M') (hu : Function.Surjective u)
    (h : LinearMap.ker u ≤ f.ker) : M' →ₚₗ[R] N :=
  (f.liftQ _ h).comp (u.quotKerEquivOfSurjective hu).symm.toLinearMap.toPolynomialLaw

/-- {lean}`f` is the composite of {lean}`f.liftOfSurjective u hu h` with the law of {lean}`u`. -/
@[simp]
theorem liftOfSurjective_comp {u : M →ₗ[R] M'} (hu : Function.Surjective u)
    (h : LinearMap.ker u ≤ f.ker) : (f.liftOfSurjective u hu h).comp u.toPolynomialLaw = f := by
  have hmk : (u.quotKerEquivOfSurjective hu).symm.toLinearMap ∘ₗ u = (LinearMap.ker u).mkQ := by
    ext x
    simp
  rw [liftOfSurjective, ← comp_assoc, ← LinearMap.toPolynomialLaw_comp, hmk, liftQ_comp_mkQ]

/-- The component of {lean}`f.liftOfSurjective u hu h` at {lean}`S` evaluated at the image of
$`m \in S \otimes M` is $`f_S(m)`. -/
theorem liftOfSurjective_toFun'_baseChange {u : M →ₗ[R] M'} (hu : Function.Surjective u)
    (h : LinearMap.ker u ≤ f.ker) (S : Type u) [CommSemiring S] [Algebra R S] (m : S ⊗[R] M) :
    (f.liftOfSurjective u hu h).toFun' S (u.baseChange S m) = f.toFun' S m := by
  simpa only [comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun'] using
    congrArg (fun F : M →ₚₗ[R] N ↦ F.toFun' S m) (liftOfSurjective_comp hu h)

/-- The {name}`toFun` form of {name}`liftOfSurjective_toFun'_baseChange`, for algebras {lean}`S` in
any universe. -/
@[simp]
theorem liftOfSurjective_toFun_baseChange {u : M →ₗ[R] M'} (hu : Function.Surjective u)
    (h : LinearMap.ker u ≤ f.ker) (S : Type*) [CommSemiring S] [Algebra R S] (m : S ⊗[R] M) :
    (f.liftOfSurjective u hu h).toFun S (u.baseChange S m) = f.toFun S m := by
  rw [← LinearMap.toPolynomialLaw_toFun, ← toFun_comp_apply, liftOfSurjective_comp]

/-- On {lean}`M'`, the law {lean}`f.liftOfSurjective u hu h` sends {lean}`u x` to $`f(x)`. -/
@[simp]
theorem ground_liftOfSurjective_apply {u : M →ₗ[R] M'} (hu : Function.Surjective u)
    (h : LinearMap.ker u ≤ f.ker) (x : M) :
    (f.liftOfSurjective u hu h).ground (u x) = f.ground x := by
  rw [← u.ground_toPolynomialLaw, ← ground_comp, liftOfSurjective_comp]

/-- The preimage under {lean}`u` of the kernel of {lean}`f.liftOfSurjective u hu h` is
$`\operatorname{Ker}(f)`. -/
@[simp]
theorem comap_ker_liftOfSurjective {u : M →ₗ[R] M'} (hu : Function.Surjective u)
    (h : LinearMap.ker u ≤ f.ker) : (f.liftOfSurjective u hu h).ker.comap u = f.ker := by
  rw [← ker_comp_toPolynomialLaw_of_surjective _ hu, liftOfSurjective_comp]

end CommRing

end PolynomialLaw
