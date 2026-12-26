/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.DeltaRing.Pi
public import TauCeti.RingTheory.DeltaRing.Subring
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverse perfection of a $`\delta`-ring

For a $`\delta`-ring $`A` with Frobenius lift $`\varphi`, the inverse limit $`\lim_{\varphi} A` of
$`\cdots \to A \to A \to A` along $`\varphi` is the ring of sequences $`(a_n)_{n \ge 0}` in $`A`
with $`\varphi a_{n+1} = a_n`, a subring of $`\mathbb{N} \to A`
({forward}`TauCeti.DeltaRing.limPerfection`). Since $`\varphi` commutes with $`\delta`
({name}`TauCeti.DeltaRing.delta_frobenius`), this subring is closed under the coordinatewise
$`\delta`, so $`\lim_{\varphi} A` is a $`\delta`-ring and each coefficient map $`a \mapsto a_n` is a
$`\delta`-map. Its Frobenius lift is coordinatewise; it is bijective, with inverse the shift
$`(a_n) \mapsto (a_{n+1})`, so $`\lim_{\varphi} A` is a perfect $`\delta`-ring.

By Remark 2.27 of Bhatt and Scholze, $`\lim_{\varphi}` is right adjoint to the inclusion of perfect
$`\delta`-rings into $`\delta`-rings. This file proves the bijection on hom-sets of that adjunction:
for a perfect $`\delta`-ring $`P`, composing with the zeroth coefficient is a bijection from
$`\delta`-maps $`P \to \lim_{\varphi} A` to $`\delta`-maps $`P \to A`
({forward}`TauCeti.DeltaRing.limPerfection.lift`). The inverse sends $`g` to
$`x \mapsto (g(\varphi^{-n}(x)))_n`. Naturality of this bijection in $`P` and $`A` is not stated
here.

## Main definitions

* {forward}`TauCeti.DeltaRing.limPerfection` applied to $`p` and $`A`: the inverse perfection
  $`\lim_{\varphi} A`, with its $`\delta`-structure
  {forward}`TauCeti.DeltaRing.instDeltaRingLimPerfection`.
* {forward}`TauCeti.DeltaRing.limPerfection.coeff` applied to $`p`, $`A` and $`n`: the $`n`-th
  coefficient ring homomorphism from $`\lim_{\varphi} A` to $`A`.
* {forward}`TauCeti.DeltaRing.limPerfection.lift`: the hom-set bijection of the adjunction.

## Main results

* {forward}`TauCeti.DeltaRing.limPerfection.isDeltaMap_coeff`: the coefficients are $`\delta`-maps.
* {forward}`TauCeti.DeltaRing.limPerfection.coeff_frobenius`: the Frobenius lift is coordinatewise.
* {forward}`TauCeti.DeltaRing.limPerfection.isPerfect`: $`\lim_{\varphi} A` is perfect.
* {forward}`TauCeti.DeltaRing.limPerfection.coeff_frobeniusEquiv_symm`: the inverse of its Frobenius
  lift is the shift.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Definition 2.26 and Remark 2.27.
-/

public section

namespace TauCeti.DeltaRing

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A]

/-- The *inverse perfection* $`\lim_{\varphi} A` of a $`\delta`-ring: the sequences
$`(a_n)_{n \ge 0}` in {lean}`A` with $`\varphi a_{n+1} = a_n`, as a subring of $`\mathbb{N} \to A`.
-/
def limPerfection : Subring (ℕ → A) where
  carrier := {a | ∀ n, frobenius p A (a (n + 1)) = a n}
  mul_mem' ha hb n := by simp [ha n, hb n]
  one_mem' n := by simp
  add_mem' ha hb n := by simp [ha n, hb n]
  zero_mem' n := by simp
  neg_mem' ha n := by simp [ha n]

variable {p A}

/-- Membership in $`\lim_{\varphi} A`: $`\varphi a_{n+1} = a_n` for every $`n`. -/
theorem mem_limPerfection {a : ℕ → A} :
    a ∈ limPerfection p A ↔ ∀ n, frobenius p A (a (n + 1)) = a n :=
  Iff.rfl

/-- $`\lim_{\varphi} A` is closed under the coordinatewise $`\delta`, since $`\varphi` commutes with
$`\delta`. -/
theorem delta_mem_limPerfection {a : ℕ → A} (ha : a ∈ limPerfection p A) :
    delta p a ∈ limPerfection p A := fun n ↦ by
  rw [pi_delta_apply, pi_delta_apply, ← delta_frobenius, ha n]

variable (p A)

/-- The $`\delta`-structure on $`\lim_{\varphi} A`, restricting the coordinatewise
$`\delta`-structure of $`\mathbb{N} \to A`. -/
noncomputable instance instDeltaRingLimPerfection : DeltaRing p (limPerfection p A) :=
  subring _ fun _ ↦ delta_mem_limPerfection

namespace limPerfection

/-- The {lean}`n`-th coefficient ring homomorphism from $`\lim_{\varphi} A` to $`A`,
$`(a_m)_m \mapsto a_n`. -/
def coeff (n : ℕ) : limPerfection p A →+* A :=
  (Pi.evalRingHom (fun _ ↦ A) n).comp (limPerfection p A).subtype

variable {p A}

/-- The {lean}`n`-th coefficient of $`a \in \lim_{\varphi} A` is the {lean}`n`-th term of the
sequence {lean}`a`. -/
theorem coeff_apply (a : limPerfection p A) (n : ℕ) : coeff p A n a = (a : ℕ → A) n :=
  (rfl)

/-- Elements of $`\lim_{\varphi} A` with the same coefficients are equal. -/
@[ext]
theorem ext {a b : limPerfection p A} (h : ∀ n, coeff p A n a = coeff p A n b) : a = b :=
  Subtype.ext (funext h)

/-- $`\varphi` of the $`(n + 1)`-th coefficient is the {lean}`n`-th coefficient. -/
@[simp]
theorem frobenius_coeff_succ (a : limPerfection p A) (n : ℕ) :
    frobenius p A (coeff p A (n + 1) a) = coeff p A n a :=
  a.property n

/-- $`\delta` on $`\lim_{\varphi} A` is coordinatewise. -/
@[simp]
theorem coeff_delta (a : limPerfection p A) (n : ℕ) :
    coeff p A n (delta p a) = delta p (coeff p A n a) :=
  congrFun (coe_delta_subring _ _ a) n

variable (p A) in
/-- *The coefficients of $`\lim_{\varphi} A` are $`\delta`-maps.* -/
theorem isDeltaMap_coeff (n : ℕ) : IsDeltaMap p (coeff p A n) :=
  ⟨fun a ↦ coeff_delta a n⟩

/-- The Frobenius lift of $`\lim_{\varphi} A` is coordinatewise. -/
@[simp]
theorem coeff_frobenius (a : limPerfection p A) (n : ℕ) :
    coeff p A n (frobenius p _ a) = frobenius p A (coeff p A n a) :=
  ((isDeltaMap_coeff p A n).map_frobenius a)

/-- The Frobenius lift of $`\lim_{\varphi} A` moves the coefficients up by one. -/
theorem coeff_succ_frobenius (a : limPerfection p A) (n : ℕ) :
    coeff p A (n + 1) (frobenius p _ a) = coeff p A n a := by
  rw [coeff_frobenius, frobenius_coeff_succ]

variable (p A) in
/-- *$`\lim_{\varphi} A` is a perfect $`\delta`-ring*: its Frobenius lift is bijective, with inverse
the shift $`(a_n) \mapsto (a_{n+1})`. -/
theorem isPerfect : IsPerfect p (limPerfection p A) := by
  refine isPerfect_iff.2 ⟨fun a b h ↦ ext fun n ↦ ?_, fun b ↦ ?_⟩
  · rw [← coeff_succ_frobenius a, h, coeff_succ_frobenius]
  · refine ⟨⟨fun n ↦ coeff p A (n + 1) b, fun n ↦ frobenius_coeff_succ b (n + 1)⟩,
      ext fun n ↦ ?_⟩
    rw [coeff_frobenius]
    exact frobenius_coeff_succ b n

/-- The inverse of the Frobenius lift of $`\lim_{\varphi} A` is the shift
$`(a_n) \mapsto (a_{n+1})`. -/
@[simp]
theorem coeff_frobeniusEquiv_symm (a : limPerfection p A) (n : ℕ) :
    coeff p A n ((isPerfect p A).frobeniusEquiv.symm a) = coeff p A (n + 1) a := by
  conv_rhs => rw [← (isPerfect p A).frobenius_frobeniusEquiv_symm a]
  rw [coeff_succ_frobenius]

section Lift

variable {P : Type*} [CommRing P] [DeltaRing p P] (hP : IsPerfect p P)

/-- The ring homomorphism $`x \mapsto (g(\varphi^{-n}(x)))_n` into $`\lim_{\varphi} A`, for a
$`\delta`-map $`g : P \to A` out of a perfect $`\delta`-ring. -/
private noncomputable def liftRingHom (g : P →+* A) (hg : IsDeltaMap p g) :
    P →+* limPerfection p A :=
  (RingHom.pi fun n ↦ g.comp ((hP.frobeniusEquiv.symm : P →+* P) ^ n)).codRestrict _ fun x n ↦ by
    simp only [RingHom.pi_apply, RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_coe,
      Function.iterate_succ_apply', ← hg.map_frobenius, IsPerfect.frobenius_frobeniusEquiv_symm]

private theorem coeff_liftRingHom (g : P →+* A) (hg : IsDeltaMap p g) (x : P) (n : ℕ) :
    coeff p A n (liftRingHom hP g hg x) = g (hP.frobeniusEquiv.symm^[n] x) :=
  (rfl)

private theorem isDeltaMap_liftRingHom (g : P →+* A) (hg : IsDeltaMap p g) :
    IsDeltaMap p (liftRingHom hP g hg) :=
  IsDeltaMap.codRestrict _ _ (IsDeltaMap.pi fun n ↦ hg.comp ⟨fun x ↦ by
    rw [RingHom.coe_pow, RingHom.coe_coe,
      Function.Commute.iterate_right (f := delta p) hP.delta_frobeniusEquiv_symm n x]⟩) _

/-- The coefficients of a $`\delta`-map $`f : P \to \lim_{\varphi} A` out of a perfect
$`\delta`-ring are determined by its zeroth coefficient: $`f(x)_n = f(\varphi^{-n} x)_0`. -/
private theorem coeff_eq_coeff_zero {f : P →+* limPerfection p A} (hf : IsDeltaMap p f) (n : ℕ)
    (x : P) : coeff p A n (f x) = coeff p A 0 (f (hP.frobeniusEquiv.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rw [Function.iterate_zero_apply]
  | succ n ih =>
    conv_lhs =>
      rw [← hP.frobenius_frobeniusEquiv_symm x, hf.map_frobenius, coeff_succ_frobenius]
    rw [ih, Function.iterate_succ_apply]

variable (p A) in
/-- *The hom-set bijection of the adjunction between $`\lim_{\varphi}` and the inclusion of perfect
$`\delta`-rings*: for a perfect $`\delta`-ring {lean}`P`, $`\delta`-maps $`P \to A` correspond to
$`\delta`-maps $`P \to \lim_{\varphi} A`, by composing with the zeroth coefficient (Bhatt and
Scholze, _Prisms and prismatic cohomology_, Remark 2.27). Naturality in {lean}`P` and {lean}`A` is
not stated here. -/
noncomputable def lift :
    {g : P →+* A // IsDeltaMap p g} ≃ {f : P →+* limPerfection p A // IsDeltaMap p f} where
  toFun g := ⟨liftRingHom hP g.val g.property, isDeltaMap_liftRingHom hP g.val g.property⟩
  invFun f := ⟨(coeff p A 0).comp f.val, (isDeltaMap_coeff p A 0).comp f.property⟩
  left_inv g := Subtype.ext (RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, coeff_liftRingHom, Function.iterate_zero_apply])
  right_inv f := Subtype.ext (RingHom.ext fun x ↦ ext fun n ↦ by
    rw [coeff_liftRingHom, coeff_eq_coeff_zero hP f.property n x, RingHom.comp_apply])

/-- The {lean}`n`-th coefficient of the $`\delta`-map $`P \to \lim_{\varphi} A` attached to
{lean}`g` is $`x \mapsto g(\varphi^{-n}(x))`. -/
@[simp]
theorem coeff_lift (g : {g : P →+* A // IsDeltaMap p g}) (n : ℕ) (x : P) :
    coeff p A n ((lift p A hP g).val x) = g.val (hP.frobeniusEquiv.symm^[n] x) :=
  coeff_liftRingHom hP g.val g.property x n

/-- The $`\delta`-map $`P \to \lim_{\varphi} A` attached to {lean}`g` has zeroth coefficient
{lean}`g`. -/
theorem coeff_zero_lift (g : {g : P →+* A // IsDeltaMap p g}) (x : P) :
    coeff p A 0 ((lift p A hP g).val x) = g.val x := by
  rw [coeff_lift, Function.iterate_zero_apply]

/-- The $`\delta`-map $`P \to A` attached to $`f : P \to \lim_{\varphi} A` is its zeroth
coefficient. -/
@[simp]
theorem lift_symm_apply (f : {f : P →+* limPerfection p A // IsDeltaMap p f}) (x : P) :
    ((lift p A hP).symm f).val x = coeff p A 0 (f.val x) :=
  (rfl)

end Lift

end limPerfection

end TauCeti.DeltaRing
