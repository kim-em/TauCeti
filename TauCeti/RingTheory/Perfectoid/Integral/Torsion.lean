/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion of an integral perfectoid ring and of its tilt

Let $`A` be a nonzero integral perfectoid ring ({name}`TauCeti.Perfectoid.IsIntegralPerfectoid`),
with tilt $`A^\flat = \operatorname{PreTilt}(A, p)`, sharp map $`x \mapsto x^\sharp`
({name}`PreTilt.untilt`) and Fontaine's map $`\theta : W(A^\flat) \to A`. No torsion-freeness is
assumed. This file shows that the sharp map identifies torsion in the tilt with torsion in $`A`: if
$`t \in A^\flat` has $`t^\sharp` associated to a divisor $`\pi` of $`p`, then $`x \mapsto x^\sharp`
restricts to an additive isomorphism $`A^\flat[t] \simeq_{+} A[\pi]` between the $`t`-torsion of
$`A^\flat` and the $`\pi`-torsion of $`A` (Česnavičius–Scholze, _Purity for flat cohomology_,
(2.1.2.5)).

Two cases are singled out there. If $`\xi` generates $`\ker \theta`, its zeroth Witt coordinate
$`\xi_0 = p^\flat` has $`(p^\flat)^\sharp` associated to $`p`
({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.associated_untilt_coeff_zero`, in
{module}`TauCeti.RingTheory.Perfectoid.Integral.Tilt`), so $`A^\flat[p^\flat] \cong A[p]`. If $`A`
is $`\varpi`-adically complete with $`\varpi^p \mid p` and $`\varpi` is associated to
$`(\varpi^\flat)^\sharp`, then $`A^\flat[\varpi^\flat] \cong A[\varpi]`; in particular $`A^\flat` is
$`\varpi^\flat`-torsion-free if and only if $`A` is $`\varpi`-torsion-free.

The sharp map is multiplicative but not additive on $`A^\flat`. Fix a generator
$`\xi = [\xi_0] + p u` of $`\ker \theta`; it is distinguished, so $`u` is a unit, and
$`t \mid \xi_0` because $`t^\sharp \mid p`
({name (full := TauCeti.Perfectoid.IsIntegralPerfectoid.dvd_coeff_zero_of_ker_fontaineTheta_eq_span)}`dvd_coeff_zero_of_ker_fontaineTheta_eq_span`).
Everything happens inside $`A^\flat[\xi_0]`:

* If $`[\xi_0] w = 0` in $`W(A^\flat)`, then $`\xi w = p u w` lies in $`\ker \theta`, so
  $`p \theta(w) = 0`.
* For $`a, b \in A^\flat[\xi_0]`, the defect $`[a + b] - [a] - [b]` has vanishing zeroth Witt
  coordinate, so it is $`p w` with $`[\xi_0] w = 0` (since $`p` is a nonzerodivisor of
  $`W(A^\flat)`), and $`(a + b)^\sharp - a^\sharp - b^\sharp = \theta(p w) = 0`.
* If $`a \in A^\flat[\xi_0]` and $`a^\sharp = 0`, then $`[a] \in (\xi)`, so $`\xi_0 \mid a` and
  $`a^2 = 0`; as $`A^\flat` is perfect, hence reduced, $`a = 0`.
* If $`p y = 0` in $`A`, write $`y = \theta(w)` and $`p w = z \xi` with $`z = [z_0] + p z'`.
  Comparing zeroth Witt coordinates gives $`\xi_0 z_0 = 0`, and cancelling $`p` gives
  $`w = u [z_0] + z' \xi`, so $`y = \theta(u) z_0^\sharp = (u_0 z_0)^\sharp`, since
  $`\theta(u) \equiv u_0^\sharp` modulo $`p`.

The isomorphism is linear over $`A_{\mathrm{inf}}(A) = W(A^\flat)`, which acts on $`A^\flat` through
the zeroth Witt coordinate and on $`A` through $`\theta`
({forward}`PreTilt.torsionByEquiv_coeff_zero_smul`): $`p` kills $`A[\pi]`, and
$`\theta(w) \equiv (w_0)^\sharp` modulo $`p`
({name}`WittVector.natCast_dvd_fontaineTheta_sub_untilt`).

If $`A^\flat` is a domain, the sharp map detects zero. If $`x^\sharp = 0`, then $`p^\flat \mid x`.
If $`p^\flat = 0` this gives $`x = 0`. Otherwise $`p^\flat` is a nonzerodivisor of $`A^\flat`, so
$`A` is $`p`-torsion-free; writing $`x = p^\flat y` gives $`y^\sharp = 0`, so every power of
$`p^\flat` divides $`x`, and $`x = 0` because $`A^\flat` is $`p^\flat`-adically separated.

## Main definitions

* {forward}`PreTilt.torsionByEquiv`: for $`t^\sharp` associated to $`\pi` and $`\pi \mid p`, the
  sharp map $`A^\flat[t] \simeq_{+} A[\pi]`.

## Main results

* {forward}`PreTilt.coe_torsionByEquiv_apply`, {forward}`PreTilt.untilt_torsionByEquiv_symm_apply`:
  {forward}`PreTilt.torsionByEquiv` is the sharp map.
* {forward}`PreTilt.exists_mul_eq_zero_untilt_eq_of_associated`: for $`t^\sharp` associated to
  $`\pi` with $`\pi \mid p`, every element of $`A` killed by $`\pi` is the sharp of an element of
  $`A^\flat` killed by $`t`.
* {forward}`PreTilt.torsionByEquiv_coeff_zero_smul`: {forward}`PreTilt.torsionByEquiv` is
  $`W(A^\flat)`-linear.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isSMulRegular_iff_isSMulRegular_of_associated`:
  for $`t^\sharp` associated to $`\pi` with $`\pi \mid p`, $`A^\flat` is $`t`-torsion-free if and
  only if $`A` is $`\pi`-torsion-free.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_eq_zero_iff`,
  {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_ne_zero_iff`: if $`A^\flat` is a domain,
  the sharp map detects zero.

## References

* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, (2.1.2.5).
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Remark 3.11.
-/

public section

open Ideal WittVector

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

section Generator

variable {ξ : WittVector p (PreTilt A p)} (hξ : RingHom.ker (fontaineTheta A p) = span {ξ})
include hξ

/-- If $`[\xi_0] w = 0`, then {lean}`p` kills $`\theta(w)`: with $`\xi = [\xi_0] + p u`,
$`\xi w = p u w` lies in $`\ker \theta`, so $`p \theta(u) \theta(w) = 0`, and $`\theta(u)` is a
unit. -/
private theorem natCast_mul_fontaineTheta_eq_zero {w : WittVector p (PreTilt A p)}
    (hw : teichmuller p (ξ.coeff 0) * w = 0) : (p : A) * fontaineTheta A p w = 0 := by
  have hξk : ξ ∈ RingHom.ker (fontaineTheta A p) := hξ ▸ mem_span_singleton_self ξ
  obtain ⟨u, hu⟩ :=
    isDistinguished_iff_exists_unit.mp (isDistinguished_of_ker_fontaineTheta_eq_span hξ)
  have h : fontaineTheta A p (ξ * w) = 0 := RingHom.mem_ker.mp (mul_mem_right w _ hξk)
  rw [hu, add_mul, hw, zero_add, map_mul, map_mul, map_natCast] at h
  have hθu : IsUnit (fontaineTheta A p u) := u.isUnit.map _
  rw [← hθu.mul_right_eq_zero]
  linear_combination h

/-- *The sharp map is additive on $`\xi_0`-torsion.* -/
private theorem untilt_add_of_coeff_zero_mul_eq_zero {a b : PreTilt A p} (ha : ξ.coeff 0 * a = 0)
    (hb : ξ.coeff 0 * b = 0) : (a + b).untilt = a.untilt + b.untilt := by
  -- The defect `[a + b] - [a] - [b]` has vanishing zeroth Witt coordinate, so it is `p w`.
  obtain ⟨w, hw⟩ := mem_span_singleton.mp
    ((mem_span_p_iff_coeff_zero_eq_zero
      (teichmuller p (a + b) - teichmuller p a - teichmuller p b)).mpr (by
        simp [sub_coeff_zero, teichmuller_coeff_zero]))
  -- `[ξ₀]` kills `p w`, hence `w`.
  have hξw : teichmuller p (ξ.coeff 0) * w = 0 := by
    refine (mul_cancel_left_mem_nonZeroDivisors (p_mem_nonZeroDivisors (R := PreTilt A p))).mp ?_
    rw [mul_zero, mul_left_comm, ← hw]
    simp [mul_sub, ← map_mul, mul_add, ha, hb]
  have h := congrArg (fontaineTheta A p) hw
  rw [map_sub, map_sub, fontaineTheta_teichmuller, fontaineTheta_teichmuller,
    fontaineTheta_teichmuller, map_mul, map_natCast,
    natCast_mul_fontaineTheta_eq_zero hξ hξw] at h
  linear_combination h

/-- *The sharp map is injective on $`\xi_0`-torsion.* If $`\xi_0 a = 0` and $`a^\sharp = 0`, then
$`[a] \in (\xi)`, so $`\xi_0 \mid a` and $`a^2 = 0`; the tilt is perfect, hence reduced. -/
private theorem eq_zero_of_coeff_zero_mul_eq_zero_of_untilt_eq_zero {a : PreTilt A p}
    (ha : ξ.coeff 0 * a = 0) (h : a.untilt = 0) : a = 0 := by
  have := TauCeti.isReduced_of_perfectRing (PreTilt A p) p
  have hmem : teichmuller p a ∈ span {ξ} := by
    rw [← hξ, RingHom.mem_ker, fontaineTheta_teichmuller, h]
  obtain ⟨z, hz⟩ := mem_span_singleton'.mp hmem
  have hcoeff := congrArg (WittVector.coeff · 0) hz
  simp only [mul_coeff_zero, teichmuller_coeff_zero] at hcoeff
  exact IsReduced.eq_zero a ⟨2, by linear_combination -a * hcoeff + z.coeff 0 * ha⟩

/-- *The sharp map is onto {lean}`p`-torsion from $`\xi_0`-torsion.* If $`p y = 0`, write
$`y = \theta(w)` and $`p w = z \xi` with $`z = [z_0] + p z'`; then $`\xi_0 z_0 = 0` and
$`w = u [z_0] + z' \xi`, so $`y = \theta(u) z_0^\sharp = (u_0 z_0)^\sharp`. -/
private theorem exists_untilt_eq_of_natCast_mul_eq_zero {y : A} (hy : (p : A) * y = 0) :
    ∃ a : PreTilt A p, ξ.coeff 0 * a = 0 ∧ a.untilt = y := by
  have hξk : ξ ∈ RingHom.ker (fontaineTheta A p) := hξ ▸ mem_span_singleton_self ξ
  obtain ⟨u, hu⟩ :=
    isDistinguished_iff_exists_unit.mp (isDistinguished_of_ker_fontaineTheta_eq_span hξ)
  obtain ⟨w, rfl⟩ := surjective_fontaineTheta (p := p) y
  have hpw : (p : WittVector p (PreTilt A p)) * w ∈ span {ξ} := by
    rw [← hξ, RingHom.mem_ker, map_mul, map_natCast, hy]
  obtain ⟨z, hz⟩ := mem_span_singleton'.mp hpw
  obtain ⟨z', hz'⟩ := mem_span_singleton.mp
    ((mem_span_p_iff_coeff_zero_eq_zero (z - teichmuller p (z.coeff 0))).mpr (by
      simp [sub_coeff_zero, teichmuller_coeff_zero]))
  -- Zeroth Witt coordinates: `z₀ ξ₀ = (p w)₀ = 0`.
  have hz₀ : ξ.coeff 0 * z.coeff 0 = 0 := by
    rw [mul_comm, ← mul_coeff_zero, hz,
      (mem_span_p_iff_coeff_zero_eq_zero _).mp (mem_span_singleton.mpr (dvd_mul_right _ w))]
  have hξz : teichmuller p (ξ.coeff 0) * teichmuller p (z.coeff 0) = 0 := by
    rw [← map_mul, hz₀, teichmuller_zero]
  -- Cancelling `p` from `p w = z ξ` gives `w = u [z₀] + z' ξ`.
  have hw : w = ↑u * teichmuller p (z.coeff 0) + z' * ξ := by
    refine (mul_cancel_left_mem_nonZeroDivisors (p_mem_nonZeroDivisors (R := PreTilt A p))).mp ?_
    linear_combination -hz + ξ * hz' + teichmuller p (z.coeff 0) * hu + hξz
  -- So `y = θ(u) z₀♯`, and `θ(u) ≡ u₀♯` modulo `p`, which kills `z₀♯`.
  have hpz := natCast_mul_fontaineTheta_eq_zero hξ hξz
  rw [fontaineTheta_teichmuller] at hpz
  obtain ⟨c, hc⟩ := natCast_dvd_fontaineTheta_sub_untilt (u : WittVector p (PreTilt A p))
  refine ⟨(u : WittVector p (PreTilt A p)).coeff 0 * z.coeff 0, by
    rw [mul_left_comm, hz₀, mul_zero], ?_⟩
  rw [hw, map_add, map_mul (fontaineTheta A p), map_mul (fontaineTheta A p),
    RingHom.mem_ker.mp hξk, mul_zero, add_zero, fontaineTheta_teichmuller, map_mul PreTilt.untilt]
  linear_combination -(z.coeff 0).untilt * hc - c * hpz

end Generator

section Torsion

variable {t : PreTilt A p} (ht : t.untilt ∣ (p : A))
include ht

/-- If $`t^\sharp \mid p`, the {lean}`t`-torsion of the tilt lies in its $`\xi_0`-torsion for every
generator {lean}`ξ` of $`\ker \theta`, since $`t \mid \xi_0`. -/
private theorem coeff_zero_mul_eq_zero {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (fontaineTheta A p) = span {ξ}) {a : PreTilt A p} (ha : t * a = 0) :
    ξ.coeff 0 * a = 0 := by
  obtain ⟨c, hc⟩ := dvd_coeff_zero_of_ker_fontaineTheta_eq_span hξ ht
  rw [hc, mul_right_comm, ha, zero_mul]

/-- *The sharp map is additive on {lean}`t`-torsion* when $`t^\sharp \mid p`. -/
private theorem untilt_add_of_mul_eq_zero {a b : PreTilt A p} (ha : t * a = 0) (hb : t * b = 0) :
    (a + b).untilt = a.untilt + b.untilt := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  exact untilt_add_of_coeff_zero_mul_eq_zero hξ (coeff_zero_mul_eq_zero ht hξ ha)
    (coeff_zero_mul_eq_zero ht hξ hb)

/-- *The sharp map is injective on {lean}`t`-torsion* when $`t^\sharp \mid p`. -/
private theorem eq_zero_of_mul_eq_zero_of_untilt_eq_zero {a : PreTilt A p} (ha : t * a = 0)
    (h : a.untilt = 0) : a = 0 := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  exact eq_zero_of_coeff_zero_mul_eq_zero_of_untilt_eq_zero hξ (coeff_zero_mul_eq_zero ht hξ ha) h

/-- *Every $`t^\sharp`-torsion element of {lean}`A` is a sharp of {lean}`t`-torsion* when
$`t^\sharp \mid p`. -/
private theorem exists_mul_eq_zero_untilt_eq {y : A} (hy : t.untilt * y = 0) :
    ∃ a : PreTilt A p, t * a = 0 ∧ a.untilt = y := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  obtain ⟨c, hc⟩ := ht
  obtain ⟨a, hξa, rfl⟩ := exists_untilt_eq_of_natCast_mul_eq_zero hξ
    (by rw [hc, mul_right_comm, hy, zero_mul])
  -- `t a` lies in the `ξ₀`-torsion and has sharp `t♯ a♯ = 0`, so it vanishes.
  refine ⟨a, eq_zero_of_coeff_zero_mul_eq_zero_of_untilt_eq_zero hξ
    (by rw [mul_left_comm, hξa, mul_zero]) (by rw [map_mul, hy]), rfl⟩

end Torsion

end TauCeti.Perfectoid.IsIntegralPerfectoid

namespace PreTilt

open TauCeti.Perfectoid IsIntegralPerfectoid
open Submodule (mem_torsionBy_self_iff)

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)] {t : PreTilt A p} {π : A}

/-- *Torsion of an integral perfectoid ring and of its tilt* (Česnavičius–Scholze, *Purity for flat
cohomology*, (2.1.2.5)). If $`t \in A^\flat` has $`t^\sharp` associated to a divisor {lean}`π` of
{lean}`p`, the sharp map $`x \mapsto x^\sharp` restricts to an additive isomorphism from the
{lean}`t`-torsion of $`A^\flat` to the {lean}`π`-torsion of {lean}`A`
({forward}`PreTilt.coe_torsionByEquiv_apply`), linear over $`W(A^\flat)`
({forward}`PreTilt.torsionByEquiv_coeff_zero_smul`). With $`t = p^\flat` this is
$`A^\flat[p^\flat] \cong A[p]`; with $`t = \varpi^\flat` for $`\varpi` associated to
$`(\varpi^\flat)^\sharp` and $`\varpi^p \mid p` it is $`A^\flat[\varpi^\flat] \cong A[\varpi]`. -/
noncomputable def torsionByEquiv (ht : Associated t.untilt π) (hπ : π ∣ (p : A)) :
    Submodule.torsionBy (PreTilt A p) (PreTilt A p) t ≃+ Submodule.torsionBy A A π :=
  have htp : t.untilt ∣ (p : A) := ht.dvd.trans hπ
  have hmem (x : PreTilt A p) (hx : t * x = 0) : π * x.untilt = 0 := by
    obtain ⟨u, rfl⟩ := ht
    rw [mul_right_comm, ← map_mul, hx, untilt_zero, zero_mul]
  let f : Submodule.torsionBy (PreTilt A p) (PreTilt A p) t →+ Submodule.torsionBy A A π :=
    AddMonoidHom.mk' (fun x ↦ ⟨(x : PreTilt A p).untilt,
      mem_torsionBy_self_iff.mpr (hmem x (mem_torsionBy_self_iff.mp x.property))⟩) fun x y ↦
      Subtype.ext (untilt_add_of_mul_eq_zero htp (mem_torsionBy_self_iff.mp x.property)
        (mem_torsionBy_self_iff.mp y.property))
  AddEquiv.ofBijective f
    ⟨(injective_iff_map_eq_zero f).mpr fun x hx ↦ Subtype.ext
      (eq_zero_of_mul_eq_zero_of_untilt_eq_zero htp (mem_torsionBy_self_iff.mp x.property)
        (congrArg Subtype.val hx)),
    fun y ↦ by
      obtain ⟨u, rfl⟩ := ht
      obtain ⟨x, hx, hxy⟩ := exists_mul_eq_zero_untilt_eq htp (y := y) (by
        have hy := mem_torsionBy_self_iff.mp y.property
        rw [mul_right_comm, u.mul_left_eq_zero] at hy
        exact hy)
      exact ⟨⟨x, mem_torsionBy_self_iff.mpr hx⟩, Subtype.ext hxy⟩⟩

/-- {name}`PreTilt.torsionByEquiv` is the sharp map. -/
@[simp]
theorem coe_torsionByEquiv_apply (ht : Associated t.untilt π) (hπ : π ∣ (p : A))
    (x : Submodule.torsionBy (PreTilt A p) (PreTilt A p) t) :
    (torsionByEquiv ht hπ x : A) = (x : PreTilt A p).untilt :=
  (rfl)

/-- The inverse of {name}`PreTilt.torsionByEquiv` is a section of the sharp map. -/
@[simp]
theorem untilt_torsionByEquiv_symm_apply (ht : Associated t.untilt π) (hπ : π ∣ (p : A))
    (y : Submodule.torsionBy A A π) :
    ((torsionByEquiv ht hπ).symm y : PreTilt A p).untilt = y := by
  rw [← coe_torsionByEquiv_apply ht hπ, AddEquiv.apply_symm_apply]

/-- *Torsion of {lean}`A` is the sharp of torsion of the tilt.* If $`t^\sharp` is associated to a
divisor {lean}`π` of {lean}`p`, every element of {lean}`A` killed by {lean}`π` is the sharp of an
element of $`A^\flat` killed by {lean}`t`. -/
theorem exists_mul_eq_zero_untilt_eq_of_associated (ht : Associated t.untilt π)
    (hπ : π ∣ (p : A)) {y : A} (hy : π * y = 0) : ∃ σ : PreTilt A p, t * σ = 0 ∧ σ.untilt = y :=
  ⟨(torsionByEquiv ht hπ).symm ⟨y, mem_torsionBy_self_iff.mpr hy⟩,
    mem_torsionBy_self_iff.mp ((torsionByEquiv ht hπ).symm _).property,
    untilt_torsionByEquiv_symm_apply ht hπ _⟩

/-- *{name}`PreTilt.torsionByEquiv` is linear over $`A_{\mathrm{inf}}(A) = W(A^\flat)`*, which acts
on $`A^\flat` through the zeroth Witt coordinate and on {lean}`A` through Fontaine's map $`\theta`.
Indeed {lean}`p` kills the {lean}`π`-torsion of {lean}`A`, and $`\theta(w) \equiv (w_0)^\sharp`
modulo {lean}`p`. -/
theorem torsionByEquiv_coeff_zero_smul (ht : Associated t.untilt π) (hπ : π ∣ (p : A))
    (w : WittVector p (PreTilt A p)) (x : Submodule.torsionBy (PreTilt A p) (PreTilt A p) t) :
    torsionByEquiv ht hπ (w.coeff 0 • x) =
      WittVector.fontaineTheta A p w • torsionByEquiv ht hπ x := by
  obtain ⟨c, hc⟩ := WittVector.natCast_dvd_fontaineTheta_sub_untilt w
  obtain ⟨d, hd⟩ := hπ
  have hx : π * (x : PreTilt A p).untilt = 0 :=
    mem_torsionBy_self_iff.mp (torsionByEquiv ht ⟨d, hd⟩ x).property
  ext
  simp only [coe_torsionByEquiv_apply, Submodule.coe_smul, smul_eq_mul, map_mul]
  linear_combination
    -(x : PreTilt A p).untilt * hc - c * d * hx - c * (x : PreTilt A p).untilt * hd

end PreTilt

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- *Torsion-freeness transfers along tilting* (Česnavičius–Scholze, *Purity for flat cohomology*,
(2.1.2.5)). If $`t \in A^\flat` has $`t^\sharp` associated to a divisor {lean}`π` of {lean}`p`, then
$`A^\flat` is {lean}`t`-torsion-free if and only if {lean}`A` is {lean}`π`-torsion-free. For
instance, if $`\varpi` is associated to $`(\varpi^\flat)^\sharp` and $`\varpi^p \mid p`, then
$`A^\flat` is $`\varpi^\flat`-torsion-free if and only if {lean}`A` is $`\varpi`-torsion-free. -/
theorem isSMulRegular_iff_isSMulRegular_of_associated {t : PreTilt A p} {π : A}
    (ht : Associated t.untilt π) (hπ : π ∣ (p : A)) :
    IsSMulRegular (PreTilt A p) t ↔ IsSMulRegular A π := by
  rw [isSMulRegular_iff_torsionBy_eq_bot, isSMulRegular_iff_torsionBy_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (PreTilt.torsionByEquiv ht hπ).subsingleton_congr

section Domain

variable [IsDomain (PreTilt A p)]

/-- *The sharp map detects zero when the tilt is a domain.* If the tilt of an integral perfectoid
ring {lean}`A` is a domain, then $`x^\sharp = 0` only for $`x = 0`.
{name}`PreTilt.untilt_eq_zero_iff` makes the same assertion for reduced {lean}`A`. -/
@[simp]
theorem untilt_eq_zero_iff {x : PreTilt A p} : x.untilt = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ PreTilt.untilt_zero⟩
  obtain ⟨g, -, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have ht := associated_untilt_coeff_zero hg
  set t := g.coeff 0
  have hdvd {y : PreTilt A p} (hy : y.untilt = 0) : t ∣ y :=
    (dvd_iff_untilt_dvd ht.dvd).mpr (hy ▸ dvd_zero _)
  rcases eq_or_ne t 0 with h0 | h0
  · simpa [h0] using hdvd hx
  -- `A` is `p`-torsion-free, so every power of `p♭` divides `x`.
  have hreg : IsSMulRegular A (p : A) :=
    (isSMulRegular_iff_isSMulRegular_of_associated ht dvd_rfl).mp
      (IsSMulRegular.of_ne_zero h0)
  have hpow (n : ℕ) : ∀ y : PreTilt A p, y.untilt = 0 → t ^ n ∣ y := by
    induction n with
    | zero => exact fun _ _ ↦ pow_zero t ▸ one_dvd _
    | succ n ih =>
      intro y hy
      obtain ⟨z, rfl⟩ := hdvd hy
      obtain ⟨v, hv⟩ := ht
      have hz : z.untilt = 0 := hreg.right_eq_zero_of_smul <| by
        rw [smul_eq_mul, ← hv, mul_right_comm, ← map_mul, hy, zero_mul]
      rw [pow_succ']
      exact mul_dvd_mul_left t (ih z hz)
  have := isAdicComplete_span_coeff_zero hg
  exact IsHausdorff.eq_zero_of_forall_pow_dvd t fun n ↦ hpow n x hx

/-- If the tilt of an integral perfectoid ring {lean}`A` is a domain, then {lean}`x.untilt ≠ 0` if
and only if $`x \ne 0`. -/
theorem untilt_ne_zero_iff {x : PreTilt A p} : x.untilt ≠ 0 ↔ x ≠ 0 :=
  untilt_eq_zero_iff.not

end Domain

end TauCeti.Perfectoid.IsIntegralPerfectoid
