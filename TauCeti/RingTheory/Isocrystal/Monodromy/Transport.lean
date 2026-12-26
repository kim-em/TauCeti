/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Monodromy transport

Let $`K` be a commutative semiring and $`A` a $`K`-algebra which is also a $`\mathbb{Q}`-module. For
a scalar $`c : K` and an element $`N : A`, the _monodromy transport_ along $`c` is the finite
exponential

$$`\operatorname{monodromyTransport}\ c\ N = \exp(-(c \cdot N))`

of Mathlib's {name}`IsNilpotent.exp`. It is meaningful when $`N` is nilpotent, which holds for the
monodromy operator of a finite-dimensional $`(\varphi, N)`-module
({name (scope := "TauCeti.RingTheory.Isocrystal.Monodromy.Basic")}`TauCeti.pow_finrank_eq_zero_of_isocrystal_monodromy`).

This is how the comparison of Hyodo–Kato cohomology with de Rham cohomology depends on the choice of
a uniformizer $`\pi` of a $`p`-adic field, which serves as the scalars $`K` in that application. Let
$`e` be the ramification index, $`N_{\mathrm{raw}}` the monodromy at the uniformizer log point and
$`N_{\mathrm{norm}} = N_{\mathrm{raw}} / e` its $`p`-normalized form. The coordinate of the
uniformizer torsor translates by $`\log_K(u)` when $`\pi` is replaced by $`\pi u`, the induced
coordinate of the $`p`-torsor by $`e \log_K(u)`, and the Hyodo–Kato maps $`\rho_{\pi}`, obtained by
evaluating horizontal sections at the coordinate $`0`, satisfy

```
ρ_{πu} = ρ_π ∘ exp(-log_K(u) N_raw) = ρ_π ∘ exp(-e log_K(u) N_norm).
```

That identity concerns cohomology and is not proved here; this file supplies the algebra of the
transport itself. In its notation the two transports are
$`\operatorname{monodromyTransport}(\log_K(u), N_{\mathrm{raw}})` and
$`\operatorname{monodromyTransport}(e \cdot \log_K(u), N_{\mathrm{norm}})`, and they agree by
{forward (full := TauCeti.monodromyTransport_mul_inv_smul)}`monodromyTransport_mul_inv_smul`. The
transport is the identity when the coordinate does not change or the monodromy vanishes, and for
nilpotent $`N` it is additive in the coordinate, which together with
$`\log_K(u u') = \log_K(u) + \log_K(u')` is the cocycle condition for a change of uniformizer. On
the two-dimensional module with $`N e_1 = e_0` and $`N e_0 = 0`, the transport sends $`e_1` to
$`e_1 - c e_0`, which fixes the sign.

## Main definitions

* {forward}`TauCeti.monodromyTransport` $`c` $`N`: the transport $`\exp (-(c \cdot N))`.

## Main results

* {forward}`TauCeti.monodromyTransport_zero_left`, {forward}`TauCeti.monodromyTransport_zero_right`:
  the transport is the identity at $`c = 0` and at $`N = 0`.
* {forward}`TauCeti.monodromyTransport_add`: for nilpotent $`N`, the transport along $`c + d` is the
  product of the transports along $`c` and $`d`.
* {forward}`TauCeti.isUnit_monodromyTransport`: for nilpotent $`N`, the transport is a unit, with
  inverse the transport along $`-c`
  ({forward}`TauCeti.monodromyTransport_mul_monodromyTransport_neg`).
* {forward}`TauCeti.monodromyTransport_mul`, {forward}`TauCeti.monodromyTransport_mul_inv_smul`:
  rescaling the coordinate by $`a` is rescaling the monodromy by $`a`; for $`e \ne 0` the transport
  of $`e^{-1} \cdot N` along $`e \cdot c` is the transport of $`N` along $`c`.
* {forward}`TauCeti.monodromyTransport_eq_one_sub_smul`: if $`N^2 = 0`, the transport is
  $`1 - c \cdot N`.
* {forward}`TauCeti.map_monodromyTransport`: for nilpotent $`N`, the transport is compatible with
  $`K`-algebra homomorphisms, for instance with scalar extension of endomorphisms.

## References

* K. Česnavičius and T. Koshikawa, _The $`A_{\mathrm{inf}}`-cohomology in the semistable case_,
  Compositio Math. 155 (2019), §9.1 and Proposition 9.2.
-/

public section

open IsNilpotent

namespace TauCeti

section CommSemiring

variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A] [Module ℚ A]

/-- The _monodromy transport_ {lean}`exp (-(c • N))` along a coordinate change {lean}`c` for a
monodromy operator {lean}`N`, as Mathlib's finite exponential {name}`IsNilpotent.exp`. It takes the
junk value $`0` when $`c \cdot N` is not nilpotent. -/
noncomputable def monodromyTransport (c : K) (N : A) : A :=
  exp (-(c • N))

/-- Unfolding {name}`monodromyTransport` to the finite exponential. -/
theorem monodromyTransport_def (c : K) (N : A) : monodromyTransport c N = exp (-(c • N)) :=
  (rfl)

/-- A zero coordinate change gives the identity transport. -/
@[simp]
theorem monodromyTransport_zero_left (N : A) : monodromyTransport (0 : K) N = 1 := by
  simp [monodromyTransport_def]

/-- Vanishing monodromy gives the identity transport. -/
@[simp]
theorem monodromyTransport_zero_right (c : K) : monodromyTransport c (0 : A) = 1 := by
  simp [monodromyTransport_def]

/-- Rescaling the coordinate change by {lean}`a` is the same as rescaling the monodromy by
{lean}`a`. -/
theorem monodromyTransport_mul (a c : K) (N : A) :
    monodromyTransport (a * c) N = monodromyTransport c (a • N) := by
  rw [monodromyTransport_def, monodromyTransport_def, smul_smul, mul_comm]

/-- *The cocycle condition.* For nilpotent monodromy, transport along $`c + d` is the product of
the transports along {lean}`c` and {lean}`d`. -/
theorem monodromyTransport_add {N : A} (hN : IsNilpotent N) (c d : K) :
    monodromyTransport (c + d) N = monodromyTransport c N * monodromyTransport d N := by
  simpa only [monodromyTransport_def, ← smul_neg, Units.val_mul, coe_expSMulHom, toAdd_mul,
    toAdd_ofAdd] using
    congrArg Units.val ((expSMulHom K hN.neg).map_mul (.ofAdd c) (.ofAdd d))

/-- For nilpotent monodromy, the transport is a unit. -/
theorem isUnit_monodromyTransport {N : A} (hN : IsNilpotent N) (c : K) :
    IsUnit (monodromyTransport c N) := by
  simpa only [monodromyTransport_def, coe_expSMulHom, toAdd_ofAdd, smul_neg] using
    (expSMulHom K hN.neg (.ofAdd c)).isUnit

/-- If $`N^2 = 0`, the transport along {lean}`c` is $`1 - c \cdot N`. -/
theorem monodromyTransport_eq_one_sub_smul {N : A} (hN : N ^ 2 = 0) (c : K) :
    monodromyTransport c N = 1 - c • N := by
  have h : (-(c • N)) ^ 2 = 0 := by rw [neg_sq, smul_pow, hN, smul_zero]
  rw [monodromyTransport_def, exp_eq_sum h]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-- For nilpotent monodromy, the transport is compatible with {lean}`K`-algebra homomorphisms. -/
theorem map_monodromyTransport {B F : Type*} [Ring B] [Algebra K B] [Module ℚ B] [FunLike F A B]
    [AlgHomClass F K A B] {N : A} (hN : IsNilpotent N) (f : F) (c : K) :
    f (monodromyTransport c N) = monodromyTransport c (f N) := by
  rw [monodromyTransport_def, monodromyTransport_def, map_exp (hN.smul c).neg, map_neg,
    map_smul]

end CommSemiring

section CommRing

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] [Module ℚ A]

/-- The transport of $`-c` inverts the transport of {lean}`c`. -/
theorem monodromyTransport_mul_monodromyTransport_neg {N : A} (hN : IsNilpotent N) (c : K) :
    monodromyTransport c N * monodromyTransport (-c) N = 1 := by
  rw [← monodromyTransport_add hN, add_neg_cancel, monodromyTransport_zero_left]

end CommRing

/-- *Change of normalization.* For $`e \ne 0`, the transport of the normalized monodromy
$`e^{-1} \cdot N` along $`e \cdot c` is the transport of {lean}`N` along {lean}`c`. For the
ramification index {lean}`e`, $`c = \log_K(u)` and the monodromy $`N = N_{\mathrm{raw}}` at the
uniformizer log point, this identifies the two forms $`\exp(-e \log_K(u) N_{\mathrm{norm}})` and
$`\exp(-\log_K(u) N_{\mathrm{raw}})` of the uniformizer change. -/
theorem monodromyTransport_mul_inv_smul {K A : Type*} [Semifield K] [Ring A] [Algebra K A]
    [Module ℚ A] {e : K} (he : e ≠ 0) (c : K) (N : A) :
    monodromyTransport (e * c) (e⁻¹ • N) = monodromyTransport c N := by
  rw [monodromyTransport_mul, smul_inv_smul₀ he]

end TauCeti
