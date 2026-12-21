/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.Logic.Function.Iterate
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebra automorphisms as ring automorphisms; cancelling factors

The underlying ring automorphism of an algebra automorphism turns the identity and product of the
$`R`-algebra automorphisms of $`A` ({name}`AlgEquiv`) into the identity and composition of ring
equivalences ({forward}`AlgEquiv.toRingEquiv_one`, {forward}`AlgEquiv.toRingEquiv_mul`,
{forward}`AlgEquiv.toRingEquiv_pow`, {forward}`AlgEquiv.orderOf_toRingEquiv`). For inverses,
Mathlib's {name}`AlgEquiv.aut_inv` and {name}`AlgEquiv.symm_toRingEquiv` already apply. An algebra
with no nontrivial automorphisms admits at most one isomorphism from any algebra
({forward}`AlgEquiv.subsingleton_of_subsingleton_aut`). A group homomorphism into the algebra
endomorphisms, lifted to the automorphisms through {name}`AlgEquiv.algHomUnitsEquiv`, still acts by
the same endomorphisms ({forward}`AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply`). The ring maps
underlying a bijective algebra map and its inverse, both written as coerced algebra maps, form a
{name}`RingHomInvPair` ({forward}`AlgEquiv.ringHomInvPair_ofBijective`,
{forward}`AlgEquiv.ringHomInvPair_ofBijective_symm`). The iterates of an automorphism and of its
inverse cancel ({forward}`AlgEquiv.iterate_apply_iterate_symm_apply`,
{forward}`AlgEquiv.iterate_symm_apply_iterate_apply`): these restate
{name}`Equiv.iterate_apply_iterate_symm_apply` and {name}`Equiv.iterate_symm_apply_iterate_apply`
with the coercions of the $`R`-algebra automorphisms of $`A`, which {tactic}`simp` and {tactic}`rw`
do not identify with those of $`A \simeq A`.

The remaining lemmas relate the action of an algebra automorphism on one factor to its action on a
product or quotient with a fixed cancellable factor. An automorphism negating a nonzero element is
nontrivial when multiplication by $`2` is injective. An automorphism multiplying an element by a
fixed factor $`c` multiplies it by $`c^k` under its $`k`-th power, so when the element is
cancellable, the order of $`c` divides the order of the automorphism
({forward}`AlgEquiv.orderOf_dvd_orderOf_of_apply_eq_mul`). Finally, compatible ring equivalences
$`e : K \simeq_{+*} K'` and $`eL : L \simeq_{+*} L'` (whose inverses also commute with
{name}`algebraMap`, {forward}`RingEquiv.symm_apply_algebraMap_of_compat`) induce a group isomorphism
{forward}`RingEquiv.algAutCongr` from the $`K`-algebra automorphisms of $`L` to the $`K'`-algebra
automorphisms of $`L'` by conjugation; $`eL` intertwines an automorphism with its conjugate
({forward}`RingEquiv.semiconj_algAutCongr`), and conjugation by an involution is an involution
({forward}`RingEquiv.algAutCongr_algAutCongr`).
-/

public section

namespace AlgEquiv

variable {R A : Type*} [CommSemiring R]

section Semiring

variable [Semiring A] [Algebra R A]

/-- {lean}`n` steps of an algebra automorphism {lean}`σ` cancel {lean}`n` steps of $`\sigma^{-1}`:
the form of {name}`Equiv.iterate_apply_iterate_symm_apply` that {tactic}`simp` and {tactic}`rw` find
for {lean}`σ`. -/
@[simp]
theorem iterate_apply_iterate_symm_apply (σ : A ≃ₐ[R] A) (n : ℕ) (a : A) :
    σ^[n] (σ.symm^[n] a) = a :=
  σ.toEquiv.iterate_apply_iterate_symm_apply n a

/-- {lean}`n` steps of the inverse $`\sigma^{-1}` of an algebra automorphism cancel {lean}`n` steps
of {lean}`σ`: the form of {name}`Equiv.iterate_symm_apply_iterate_apply` that {tactic}`simp` and
{tactic}`rw` find for {lean}`σ`. -/
@[simp]
theorem iterate_symm_apply_iterate_apply (σ : A ≃ₐ[R] A) (n : ℕ) (a : A) :
    σ.symm^[n] (σ^[n] a) = a :=
  σ.toEquiv.iterate_symm_apply_iterate_apply n a

/-- The identity algebra automorphism is the identity ring automorphism. -/
@[simp]
theorem toRingEquiv_one : ((1 : A ≃ₐ[R] A) : A ≃+* A) = RingEquiv.refl A :=
  (rfl)

/-- A product of algebra automorphisms is the composite of the ring automorphisms, the right
factor applied first. -/
@[simp]
theorem toRingEquiv_mul (σ τ : A ≃ₐ[R] A) :
    ((σ * τ : A ≃ₐ[R] A) : A ≃+* A) = (τ : A ≃+* A).trans σ :=
  (rfl)

/-- A power of an algebra automorphism has underlying ring automorphism equal to the same power of
its underlying ring automorphism. -/
@[simp]
theorem toRingEquiv_pow (σ : A ≃ₐ[R] A) (n : ℕ) :
    ((σ ^ n : A ≃ₐ[R] A) : A ≃+* A) = (σ : A ≃+* A) ^ n := by
  simpa only [MulSemiringAction.toRingEquiv_algEquiv] using
    map_pow (MulSemiringAction.toRingEquiv (A ≃ₐ[R] A) A) σ n

/-- The multiplicative order of an algebra automorphism agrees with that of its underlying ring
automorphism. -/
@[simp]
theorem orderOf_toRingEquiv (σ : A ≃ₐ[R] A) : orderOf (σ : A ≃+* A) = orderOf σ := by
  simpa only [MulSemiringAction.toRingEquiv_algEquiv] using
    orderOf_injective (MulSemiringAction.toRingEquiv (A ≃ₐ[R] A) A)
      (fun _ _ h ↦ AlgEquiv.toRingEquiv_injective (by
        simpa only [MulSemiringAction.toRingEquiv_algEquiv] using h)) σ

/-- Iterating an algebra automorphism by its group-theoretic order gives the identity. -/
theorem iterate_orderOf_eq_id (σ : A ≃ₐ[R] A) : (σ : A → A)^[orderOf σ] = id :=
  (AlgEquiv.coe_pow σ _).symm.trans (congrArg DFunLike.coe (pow_orderOf_eq_one σ))

/-- If an algebra {lean}`B` has no nontrivial automorphisms, then there is at most one isomorphism
from any algebra onto {lean}`B`. -/
theorem subsingleton_of_subsingleton_aut {B : Type*} [Semiring B] [Algebra R B]
    [Subsingleton (B ≃ₐ[R] B)] : Subsingleton (A ≃ₐ[R] B) :=
  ⟨fun e₁ e₂ ↦ AlgEquiv.ext fun x ↦ by
    simpa using congr($(Subsingleton.elim (e₁.symm.trans e₂) AlgEquiv.refl) (e₁ x)).symm⟩

/-- An automorphism fixing a left-regular factor {lean}`x` fixes $`x \cdot y` exactly when it fixes
{lean}`y`. -/
theorem apply_mul_eq_mul_iff (σ : A ≃ₐ[R] A) {x y : A} (hx : IsLeftRegular x)
    (hσx : σ x = x) : σ (x * y) = x * y ↔ σ y = y := by
  rw [map_mul, hσx, hx.eq_iff]

/-- If an automorphism {lean}`σ` multiplies {lean}`u` by a factor {lean}`c` that it fixes, then
$`\sigma^k` multiplies {lean}`u` by $`c^k`. -/
theorem pow_apply_eq_mul_pow (σ : A ≃ₐ[R] A) {u c : A} (hc : σ c = c) (h : σ u = u * c)
    (k : ℕ) : (σ ^ k) u = u * c ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply, ih, map_mul, map_pow, h, hc, mul_assoc]

/-- If an automorphism {lean}`σ` multiplies a left-cancellable {lean}`u` by a factor {lean}`c` that
it fixes, then the order of {lean}`c` divides the order of {lean}`σ`: {lean}`σ ^ orderOf σ = 1`
multiplies {lean}`u` by {lean}`c ^ orderOf σ`. -/
theorem orderOf_dvd_orderOf_of_apply_eq_mul (σ : A ≃ₐ[R] A) {u c : A} (hu : IsLeftRegular u)
    (hc : σ c = c) (h : σ u = u * c) : orderOf c ∣ orderOf σ := by
  -- `σ ^ orderOf σ = 1` fixes `u`, and multiplies it by `c ^ orderOf σ`
  refine orderOf_dvd_of_pow_eq_one (hu.mul_left_eq_self_iff.1 ?_)
  rw [← σ.pow_apply_eq_mul_pow hc h, pow_orderOf_eq_one, one_apply]

/-- A group homomorphism {lean}`f` into the algebra endomorphisms, lifted to the units and then to
the algebra automorphisms through {name}`AlgEquiv.algHomUnitsEquiv`, still acts by {lean}`f`: the
automorphism attached to {lean}`g` applies {lean}`f g`. -/
theorem algHomUnitsEquiv_comp_toHomUnits_apply {G : Type*} [Group G] (f : G →* (A →ₐ[R] A))
    (g : G) (x : A) : (algHomUnitsEquiv R A).toMonoidHom.comp f.toHomUnits g x = f g x := by
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, algHomUnitsEquiv_apply_apply,
    MonoidHom.coe_toHomUnits]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
    OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_ofClass]

end Semiring

/-- An automorphism that negates a nonzero element is not the identity when multiplication by
$`2` is injective. -/
theorem ne_one_of_apply_eq_neg [Ring A] [Algebra R A] (σ : A ≃ₐ[R] A)
    (h2 : IsLeftRegular (2 : A)) {x : A} (hx : x ≠ 0) (h : σ x = -x) : σ ≠ 1 := by
  rintro rfl
  exact hx <| h2 <| by simpa [two_mul, eq_neg_iff_add_eq_zero] using h

/-- An automorphism fixing the nonzero element {lean}`e` negates $`x / e` exactly when it negates
{lean}`x`. -/
theorem apply_div_eq_neg_iff [DivisionRing A] [Algebra R A] (σ : A ≃ₐ[R] A) {x e : A}
    (he : e ≠ 0) (hσe : σ e = e) : σ (x / e) = -(x / e) ↔ σ x = -x := by
  rw [map_div₀, hσe, ← neg_div, div_left_inj₀ he]

section OfBijective

variable {B B' : Type*} [Semiring B] [Semiring B'] [Algebra R B] [Algebra R B']

/-- The ring map underlying a bijective algebra map {lean}`φ` and that of its inverse
{lean}`(AlgEquiv.ofBijective φ hφ).symm` are mutually inverse. This is Mathlib's
{name}`RingHomInvPair.of_ringEquiv` with both maps written as coerced algebra maps, the form that
{name (scope := "Mathlib.Algebra.Module.Submodule.Equiv")}`LinearEquiv.ofBijective` needs for maps
semilinear over {lean}`φ`; instance search does not identify the two coercions. -/
theorem ringHomInvPair_ofBijective (φ : B →ₐ[R] B') (hφ : Function.Bijective φ) :
    RingHomInvPair (φ : B →+* B') (((ofBijective φ hφ).symm : B' →ₐ[R] B) : B' →+* B) :=
  RingHomInvPair.of_ringEquiv (ofBijective φ hφ).toRingEquiv

/-- The mirror of {name}`AlgEquiv.ringHomInvPair_ofBijective`: Mathlib's
{name}`RingHomInvPair.of_ringEquiv_symm` with both maps written as coerced algebra maps. -/
theorem ringHomInvPair_ofBijective_symm (φ : B →ₐ[R] B') (hφ : Function.Bijective φ) :
    RingHomInvPair (((ofBijective φ hφ).symm : B' →ₐ[R] B) : B' →+* B) (φ : B →+* B') :=
  RingHomInvPair.of_ringEquiv_symm (ofBijective φ hφ).toRingEquiv

end OfBijective

end AlgEquiv

namespace RingEquiv

variable {K K' L L' : Type*} [CommSemiring K] [CommSemiring K'] [Semiring L] [Semiring L']
  [Algebra K L] [Algebra K' L']

/-- If ring equivalences {lean}`e : K ≃+* K'` and {lean}`eL : L ≃+* L'` commute with
{name}`algebraMap`, then their inverses also commute with {name}`algebraMap`. -/
theorem symm_apply_algebraMap_of_compat {e : K ≃+* K'} {eL : L ≃+* L'}
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (c' : K') :
    eL.symm (algebraMap K' L' c') = algebraMap K L (e.symm c') :=
  eL.symm_apply_eq.2 (by rw [heL, e.apply_symm_apply])

/-- *Conjugation of algebra automorphisms along compatible ring equivalences.* Given ring
equivalences {lean}`e : K ≃+* K'` and {lean}`eL : L ≃+* L'` commuting with {name}`algebraMap`,
conjugation $`\sigma \mapsto eL \circ \sigma \circ eL^{-1}` is a group isomorphism
{lean}`(L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L')`. -/
def algAutCongr (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L') where
  toFun σ := AlgEquiv.ofCommutes (e := eL.symm.trans (σ.toRingEquiv.trans eL)) fun c' ↦ by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, symm_apply_algebraMap_of_compat heL,
      AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, heL, e.apply_symm_apply]
  invFun σ' := AlgEquiv.ofCommutes (e := eL.trans (σ'.toRingEquiv.trans eL.symm)) fun c ↦ by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, heL, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes]
    exact eL.symm_apply_eq.2 (heL c).symm
  left_inv σ := AlgEquiv.ext fun x ↦ by simp
  right_inv σ' := AlgEquiv.ext fun x' ↦ by simp
  map_mul' σ τ := AlgEquiv.ext fun x' ↦ by simp

/-- Conjugation along {lean}`(e, eL)` evaluates on {lean}`x'` as {lean}`eL (σ (eL.symm x'))`. -/
@[simp]
theorem algAutCongr_apply (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (σ : L ≃ₐ[K] L) (x' : L') :
    algAutCongr e eL heL σ x' = eL (σ (eL.symm x')) :=
  (rfl)

/-- The underlying ring equivalence of {lean}`algAutCongr e eL heL σ` is
{lean}`eL.symm.trans ((σ : L ≃+* L).trans eL)`. -/
@[simp]
theorem toRingEquiv_algAutCongr (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (σ : L ≃ₐ[K] L) :
    ((algAutCongr e eL heL σ : L' ≃ₐ[K'] L') : L' ≃+* L') =
      eL.symm.trans ((σ : L ≃+* L).trans eL) :=
  (rfl)

/-- {lean}`eL` intertwines {lean}`σ` with its conjugate:
$`eL \circ \sigma = (eL \circ \sigma \circ eL^{-1}) \circ eL`. -/
theorem semiconj_algAutCongr (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (σ : L ≃ₐ[K] L) :
    Function.Semiconj eL σ (algAutCongr e eL heL σ) :=
  fun x ↦ by simp

/-- *Conjugation by an involution is an involution*: if {lean}`eL ∘ eL = id`, as for a complex
conjugation, then conjugating twice along {lean}`(e, eL)` is the identity. -/
theorem algAutCongr_algAutCongr (e : K ≃+* K) (eL : L ≃+* L)
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K L (e c)) (heL₂ : ∀ x, eL (eL x) = x)
    (σ : L ≃ₐ[K] L) : algAutCongr e eL heL (algAutCongr e eL heL σ) = σ := by
  have hsymm (x : L) : eL.symm x = eL x := by rw [symm_apply_eq, heL₂]
  exact AlgEquiv.ext fun x ↦ by simp [hsymm, heL₂]

/-- Conjugation along identity ring equivalences is the identity automorphism of {lean}`L ≃ₐ[K] L`.
-/
@[simp]
theorem algAutCongr_refl
    (h : ∀ c : K, RingEquiv.refl L (algebraMap K L c) = algebraMap K L (RingEquiv.refl K c)) :
    algAutCongr (RingEquiv.refl K) (RingEquiv.refl L) h = MulEquiv.refl (L ≃ₐ[K] L) := by
  ext; rfl

/-- The inverse of {lean}`algAutCongr e eL heL` is {lean}`algAutCongr e.symm eL.symm _`. -/
@[simp]
theorem algAutCongr_symm (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (algAutCongr e eL heL).symm =
      algAutCongr e.symm eL.symm (symm_apply_algebraMap_of_compat heL) :=
  (rfl)

/-- Conjugating along {lean}`(e, eL)` and then {lean}`(e', eL')` is conjugating along
{lean}`(e.trans e', eL.trans eL')`. -/
@[simp]
theorem algAutCongr_trans {K'' L'' : Type*} [CommSemiring K''] [Semiring L''] [Algebra K'' L'']
    (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (e' : K' ≃+* K'') (eL' : L' ≃+* L'')
    (heL' : ∀ c' : K', eL' (algebraMap K' L' c') = algebraMap K'' L'' (e' c')) :
    (algAutCongr e eL heL).trans (algAutCongr e' eL' heL') =
      algAutCongr (e.trans e') (eL.trans eL') (fun c ↦ by simp [heL, heL']) := by
  ext; simp

omit [CommSemiring K'] [Algebra K' L'] in
/-- Over a fixed base ring {lean}`K`, conjugating along {lean}`(RingEquiv.refl K, φ)` for an algebra
equivalence {lean}`φ : L ≃ₐ[K] L'` recovers {lean}`AlgEquiv.autCongr φ`. -/
@[simp]
theorem algAutCongr_refl_toRingEquiv [Algebra K L'] (φ : L ≃ₐ[K] L')
    (h : ∀ c : K, (φ : L ≃+* L') (algebraMap K L c) = algebraMap K L' (RingEquiv.refl K c)) :
    algAutCongr (RingEquiv.refl K) (φ : L ≃+* L') h = AlgEquiv.autCongr φ := by
  ext; rfl

end RingEquiv
