/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Adelic vectors along an isotropic splitting

Let $`D = (k, l, \iota)` be an isotropic splitting of a framed hermitian space $`V = (J, x)` of
signs $`s` over a framed hermitian space $`V_0 = (J_0, x_0)` of signs $`s_0`, along $`p`. Its adelic
frames $`x^{-1} l`, $`x^{-1} k` and $`x^{-1} \iota x_0`
({name}`TauCeti.IsotropicSplitting.infiniteSplitting`,
{name}`TauCeti.IsotropicSplitting.finiteSplitting`) carry adelic vectors $`a, b \in \mathbb{A}^p`
and $`w \in \mathbb{A}^{n_0}` to adelic vectors $`x^{-1} l a`, $`x^{-1} k b` and
$`x^{-1} \iota x_0 w` of $`V`. On these vectors the adelic Heisenberg datum $`\beta_s` of $`V` is
read off from the Gram identities of the splitting: the frames $`k` and $`l` are isotropic and
orthogonal to the core, the core carries the datum $`\beta_{s_0}` of $`V_0`, and $`l` and $`k` are
dual, $`\beta_s(x^{-1} l a, x^{-1} k b) = \beta_1(a, b)`.

## Main definitions

* {forward}`TauCeti.IsotropicSplitting.lVec`, {forward}`TauCeti.IsotropicSplitting.kVec`,
  {forward}`TauCeti.IsotropicSplitting.coreVec`: the adelic vectors $`x^{-1} l a`, $`x^{-1} k b` and
  $`x^{-1} \iota x_0 w`.
* {forward}`TauCeti.IsotropicSplitting.lCoordVec`, {forward}`TauCeti.IsotropicSplitting.kCoordVec`,
  {forward}`TauCeti.IsotropicSplitting.ιCoordVec`: the coordinates $`a`, $`b` and $`w` of an adelic
  vector $`x^{-1}(l a + \iota x_0 w + k b)` of $`V`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.adelicHeisenbergDatum_lVec_kVec` and its seven companions:
  the Heisenberg datum of $`V` on the vectors of the splitting.
* {forward}`TauCeti.IsotropicSplitting.swap_kVec`, {forward}`TauCeti.IsotropicSplitting.swap_lVec`:
  exchanging the frames exchanges the vectors $`x^{-1} k a` and $`x^{-1} l a`.
* {forward}`TauCeti.IsotropicSplitting.lCoordVec_lVec` and its eight companions: the coordinates of
  the vectors $`x^{-1} l a`, $`x^{-1} \iota x_0 w` and $`x^{-1} k b`.
* {forward}`TauCeti.IsotropicSplitting.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec`:
  every adelic vector $`y` of $`V` is $`x^{-1}(l a + \iota x_0 w + k b)` for its coordinates $`a`,
  $`w` and $`b`.
* {forward}`TauCeti.IsotropicSplitting.lVec_rationalVectors`: the frame $`l` is the frame $`k` of
  the swapped splitting, so it carries rational vectors to rational vectors.
* {forward}`TauCeti.IsotropicSplitting.kVec_rationalVectors`,
  {forward}`TauCeti.IsotropicSplitting.coreVec_rationalVectors`: the frame $`k` and the core carry
  rational vectors to rational vectors.
* {forward}`TauCeti.IsotropicSplitting.coreVec_comp`,
  {forward}`TauCeti.IsotropicSplitting.kVec_comp`: the vectors of the core and of the frame $`k` of
  a composite splitting $`D \circ D'`.

## References

Ported from [src/Lib/Weil/MixedModel/ZeroTerm.lean][ZeroTerm] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where the cocycle identities are proved by expanding
coordinates; here they follow from {name}`TauCeti.adelicHeisenbergDatum_adelicMulVec_eq_one`,
{name}`TauCeti.adelicHeisenbergDatum_adelicMulVec` and the Gram identities of the splitting.

[ZeroTerm]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-! ### Vectors in the adelic frames -/

/-- The adelic vectors $`x^{-1} l a`, $`a \in \mathbb{A}^p`, along the adelic frame {name}`l` of a
splitting. -/
def lVec :
    ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.l, D.finiteSplitting.l).adelicMulVec

/-- The adelic vectors $`x^{-1} k b`, $`b \in \mathbb{A}^p`, along the adelic frame {name}`k` of a
splitting. -/
def kVec :
    ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.k, D.finiteSplitting.k).adelicMulVec

/-- The adelic vectors $`x^{-1} \iota x_0 w` of the core, for adelic vectors $`w` of {lean}`V₀`. -/
def coreVec :
    ((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.ι, D.finiteSplitting.ι).adelicMulVec

/-- The vector $`x^{-1} l a` is $`(x_{\infty}^{-1} l a_{\infty}, x_f^{-1} l a_f)`. -/
theorem lVec_apply (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.lVec a = (D.infiniteSplitting.l *ᵥ a.1, D.finiteSplitting.l *ᵥ a.2) :=
  Prod.adelicMulVec_apply _ _

/-- The vector $`x^{-1} k b` is $`(x_{\infty}^{-1} k b_{\infty}, x_f^{-1} k b_f)`. -/
theorem kVec_apply (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.kVec b = (D.infiniteSplitting.k *ᵥ b.1, D.finiteSplitting.k *ᵥ b.2) :=
  Prod.adelicMulVec_apply _ _

/-- The vector $`x^{-1} \iota x_0 w` is
$`(x_{\infty}^{-1} \iota {x_0}_{\infty} w_{\infty}, x_f^{-1} \iota {x_0}_f w_f)`. -/
theorem coreVec_apply (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.coreVec w = (D.infiniteSplitting.ι *ᵥ w.1, D.finiteSplitting.ι *ᵥ w.2) :=
  Prod.adelicMulVec_apply _ _

/-- The vectors $`x^{-1} k a` of the splitting with the frames exchanged are the vectors
$`x^{-1} l a` of the splitting. -/
@[simp]
theorem swap_kVec : D.swap.kVec = D.lVec := by
  ext a <;> simp [kVec_apply, lVec_apply]

/-- The vectors $`x^{-1} l a` of the splitting with the frames exchanged are the vectors
$`x^{-1} k a` of the splitting. -/
@[simp]
theorem swap_lVec : D.swap.lVec = D.kVec := by
  ext a <;> simp [kVec_apply, lVec_apply]

/-- The coordinates $`a \in \mathbb{A}^p` along the adelic frame {name}`l` of an adelic vector
$`y = x^{-1}(l a + \iota x_0 w + k b)` of {lean}`V`:
$`y \mapsto (\operatorname{lCoord}_\infty(y_\infty), \operatorname{lCoord}_f(y_f))`. -/
def lCoordVec :
    ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) →ₜ+ (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.lCoord, D.finiteSplitting.lCoord).adelicMulVec

/-- The coordinates $`b \in \mathbb{A}^p` along the adelic frame {name}`k` of an adelic vector
$`y = x^{-1}(l a + \iota x_0 w + k b)` of {lean}`V`:
$`y \mapsto (\operatorname{kCoord}_\infty(y_\infty), \operatorname{kCoord}_f(y_f))`. -/
def kCoordVec :
    ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) →ₜ+ (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.kCoord, D.finiteSplitting.kCoord).adelicMulVec

/-- The coordinates $`w \in \mathbb{A}^{n_0}` along the core of an adelic vector
$`y = x^{-1}(l a + \iota x_0 w + k b)` of {lean}`V`:
$`y \mapsto (\iota\operatorname{Coord}_\infty(y_\infty), \iota\operatorname{Coord}_f(y_f))`. -/
def ιCoordVec :
    ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) →ₜ+ (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.ιCoord, D.finiteSplitting.ιCoord).adelicMulVec

/-- The coordinates $`a` of {lean}`y` along {name}`l` are
$`(\operatorname{lCoord}_\infty(y_\infty), \operatorname{lCoord}_f(y_f))`. -/
theorem lCoordVec_apply (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.lCoordVec y = (D.infiniteSplitting.lCoord *ᵥ y.1, D.finiteSplitting.lCoord *ᵥ y.2) :=
  Prod.adelicMulVec_apply _ _

/-- The coordinates $`b` of {lean}`y` along {name}`k` are
$`(\operatorname{kCoord}_\infty(y_\infty), \operatorname{kCoord}_f(y_f))`. -/
theorem kCoordVec_apply (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.kCoordVec y = (D.infiniteSplitting.kCoord *ᵥ y.1, D.finiteSplitting.kCoord *ᵥ y.2) :=
  Prod.adelicMulVec_apply _ _

/-- The coordinates $`w` of {lean}`y` along the core are
$`(\iota\operatorname{Coord}_\infty(y_\infty), \iota\operatorname{Coord}_f(y_f))`. -/
theorem ιCoordVec_apply (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.ιCoordVec y = (D.infiniteSplitting.ιCoord *ᵥ y.1, D.finiteSplitting.ιCoord *ᵥ y.2) :=
  Prod.adelicMulVec_apply _ _

/-- The coordinates along {name}`l` of $`x^{-1} l a` are {lean}`a`. -/
@[simp]
theorem lCoordVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.lCoordVec (D.lVec a) = a := by
  simp only [lCoordVec_apply, lVec_apply, mulVec_mulVec, lCoord_mul_l, one_mulVec]

/-- The coordinates along {name}`l` of $`x^{-1} \iota x_0 w` vanish. -/
@[simp]
theorem lCoordVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.lCoordVec (D.coreVec w) = 0 := by
  simp only [lCoordVec_apply, coreVec_apply, mulVec_mulVec, lCoord_mul_ι, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along {name}`l` of $`x^{-1} k b` vanish. -/
@[simp]
theorem lCoordVec_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.lCoordVec (D.kVec b) = 0 := by
  simp only [lCoordVec_apply, kVec_apply, mulVec_mulVec, lCoord_mul_k, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along {name}`k` of $`x^{-1} l a` vanish. -/
@[simp]
theorem kCoordVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.kCoordVec (D.lVec a) = 0 := by
  simp only [kCoordVec_apply, lVec_apply, mulVec_mulVec, kCoord_mul_l, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along {name}`k` of $`x^{-1} \iota x_0 w` vanish. -/
@[simp]
theorem kCoordVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.kCoordVec (D.coreVec w) = 0 := by
  simp only [kCoordVec_apply, coreVec_apply, mulVec_mulVec, kCoord_mul_ι, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along {name}`k` of $`x^{-1} k b` are {lean}`b`. -/
@[simp]
theorem kCoordVec_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.kCoordVec (D.kVec b) = b := by
  simp only [kCoordVec_apply, kVec_apply, mulVec_mulVec, kCoord_mul_k, one_mulVec]

/-- The coordinates along the core of $`x^{-1} l a` vanish. -/
@[simp]
theorem ιCoordVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.ιCoordVec (D.lVec a) = 0 := by
  simp only [ιCoordVec_apply, lVec_apply, mulVec_mulVec, ιCoord_mul_l, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along the core of $`x^{-1} \iota x_0 w` are {lean}`w`. -/
@[simp]
theorem ιCoordVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.ιCoordVec (D.coreVec w) = w := by
  simp only [ιCoordVec_apply, coreVec_apply, mulVec_mulVec, ιCoord_mul_ι, one_mulVec]

/-- The coordinates along the core of $`x^{-1} k b` vanish. -/
@[simp]
theorem ιCoordVec_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.ιCoordVec (D.kVec b) = 0 := by
  simp only [ιCoordVec_apply, kVec_apply, mulVec_mulVec, ιCoord_mul_k, zero_mulVec,
    Prod.mk_zero_zero]

/-- *Recomposition along the splitting*: every adelic vector {lean}`y` of {lean}`V` is
$`x^{-1}(l a + \iota x_0 w + k b)` for its coordinates $`a = \operatorname{lCoordVec}(y)`,
$`w = \iota\operatorname{CoordVec}(y)` and $`b = \operatorname{kCoordVec}(y)`. -/
theorem lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.lVec (D.lCoordVec y) + D.coreVec (D.ιCoordVec y) + D.kVec (D.kCoordVec y) = y := by
  -- Each component is the vector form of `k kCoord + ι ιCoord + l lCoord = 1`.
  refine Prod.ext ?_ ?_
  · simpa [lVec_apply, coreVec_apply, kVec_apply, lCoordVec_apply, ιCoordVec_apply,
      kCoordVec_apply, add_comm, add_left_comm] using
      k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec
        D.infiniteSplitting y.1
  · simpa [lVec_apply, coreVec_apply, kVec_apply, lCoordVec_apply, ιCoordVec_apply,
      kCoordVec_apply, add_comm, add_left_comm] using
      k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec
        D.finiteSplitting y.2

variable (t : E) (ht : t ∈ skewAdjoint E)

/-- The adelic frame {name}`k` is isotropic: $`\beta_s(x^{-1} k a, x^{-1} k b) = 1`. -/
@[simp high]
theorem adelicHeisenbergDatum_kVec_kVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.kVec a) (D.kVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.k, D.finiteSplitting.k))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    D.infiniteSplitting.gram_kk
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kk) a b

/-- The adelic frame {name}`l` is isotropic: $`\beta_s(x^{-1} l a, x^{-1} l b) = 1`. -/
@[simp high]
theorem adelicHeisenbergDatum_lVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.lVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.l, D.finiteSplitting.l)) t ht
    D.infiniteSplitting.gram_ll
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ll) a b

/-- The core is orthogonal to the frame {name}`k`: $`\beta_s(x^{-1} \iota x_0 w, x^{-1} k b) = 1`.
-/
@[simp high]
theorem adelicHeisenbergDatum_coreVec_kVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.kVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    D.infiniteSplitting.gram_kι
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kι) w b

/-- The frame {name}`k` is orthogonal to the core: $`\beta_s(x^{-1} k b, x^{-1} \iota x_0 w) = 1`.
-/
@[simp high]
theorem adelicHeisenbergDatum_kVec_coreVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.kVec b) (D.coreVec w) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.k, D.finiteSplitting.k))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    D.infiniteSplitting.gram_ιk
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιk) b w

/-- The core is orthogonal to the frame {name}`l`: $`\beta_s(x^{-1} \iota x_0 w, x^{-1} l a) = 1`.
-/
@[simp high]
theorem adelicHeisenbergDatum_coreVec_lVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.lVec a) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.l, D.finiteSplitting.l)) t ht
    D.infiniteSplitting.gram_lι
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_lι) w a

/-- The frame {name}`l` is orthogonal to the core: $`\beta_s(x^{-1} l a, x^{-1} \iota x_0 w) = 1`.
-/
@[simp high]
theorem adelicHeisenbergDatum_lVec_coreVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.coreVec w) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    D.infiniteSplitting.gram_ιl
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιl) a w

/-- On the core the datum of {lean}`V` is that of {lean}`V₀`:
$`\beta_s(x^{-1} \iota x_0 w, x^{-1} \iota x_0 w') = \beta_{s_0}(w, w')`. -/
@[simp high]
theorem adelicHeisenbergDatum_coreVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (w' : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.coreVec w') =
      adelicHeisenbergDatum n₀ t ht s₀ w w' :=
  adelicHeisenbergDatum_adelicMulVec
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    (by simpa using D.infiniteSplitting.gram_ιι)
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιι) w w'

/-- The frames {name}`l` and {name}`k` are dual: $`\beta_s(x^{-1} l a, x^{-1} k b) = \beta_1(a, b)`,
the datum of the standard signs on $`\mathbb{A}^p`. -/
@[simp high]
theorem adelicHeisenbergDatum_lVec_kVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.kVec b) = adelicHeisenbergDatum p t ht 1 a b :=
  adelicHeisenbergDatum_adelicMulVec
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    (by simpa using D.infiniteSplitting.gram_kl)
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kl) a b

/-- The frame {name}`k` carries rational vectors to rational vectors:
$`x^{-1} k \gamma = x^{-1} (k \gamma)`. -/
@[simp]
theorem kVec_rationalVectors (γ : p → E) :
    D.kVec ((FramedHermitianSpace.standard E p).rationalVectors γ) =
      V.rationalVectors (D.k *ᵥ γ) := by
  rw [FramedHermitianSpace.rationalVectors_apply, FramedHermitianSpace.rationalVectors_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [kVec, Prod.adelicMulVec_apply, infiniteSplitting_k, finiteSplitting_k,
      FramedHermitianSpace.frame_standard, Prod.fst_one, Prod.snd_one, inv_one, Units.val_one,
      one_mulVec, ← mulVec_mulVec, Function.comp_def, RingHom.map_mulVec, Matrix.coe_units_inv]

/-- The frame {name}`l` carries rational vectors to rational vectors:
$`x^{-1} l \gamma = x^{-1} (l \gamma)`. -/
@[simp]
theorem lVec_rationalVectors (γ : p → E) :
    D.lVec ((FramedHermitianSpace.standard E p).rationalVectors γ) =
      V.rationalVectors (D.l *ᵥ γ) := by
  rw [← swap_kVec, kVec_rationalVectors, swap_k]

/-- The core carries rational vectors to rational vectors:
$`x^{-1} \iota x_0 (x_0^{-1} \gamma) = x^{-1} (\iota \gamma)`. -/
@[simp]
theorem coreVec_rationalVectors (γ : n₀ → E) :
    D.coreVec (V₀.rationalVectors γ) = V.rationalVectors (D.ι *ᵥ γ) := by
  rw [FramedHermitianSpace.rationalVectors_apply, FramedHermitianSpace.rationalVectors_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [coreVec, Prod.adelicMulVec_apply, infiniteSplitting_ι, finiteSplitting_ι,
      ← mulVec_mulVec, ← Matrix.coe_units_inv, GeneralLinearGroup.mulVec_inv_mulVec,
      Function.comp_def, RingHom.map_mulVec]

/-! ### Composite splittings and splittings with the same core -/

section Comp

variable {n₁ q : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q] {s₁ : n₁ → ℤˣ}
  {V₁ : FramedHermitianSpace E s₁}

/-- The core of a composite splitting:
$`x^{-1} (\iota \iota') x_1 w = x^{-1} \iota x_0 (x_0^{-1} \iota' x_1 w)`. -/
@[simp]
theorem coreVec_comp (D' : IsotropicSplitting V₀.gram V₁.gram q)
    (w : (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) :
    (D.comp D').coreVec w = D.coreVec (D'.coreVec w) := by
  refine Prod.ext ?_ ?_ <;>
    simp [coreVec_apply, mulVec_mulVec, Matrix.mul_assoc, Matrix.map_mul]

/-- The frame {name}`k` of a composite splitting:
$`x^{-1} (k, \iota k') (b, b') = x^{-1} k b + x^{-1} \iota x_0 (x_0^{-1} k' b')`. -/
theorem kVec_comp (D' : IsotropicSplitting V₀.gram V₁.gram q)
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (b' : (q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) :
    (D.comp D').kVec (adelicSplitEquiv E (Equiv.refl _) (b, b')) =
      D.kVec b + D.coreVec (D'.kVec b') := by
  refine Prod.ext ?_ ?_ <;>
    simp [kVec_apply, coreVec_apply, mulVec_mulVec, Matrix.mul_assoc, Matrix.map_mul, fromCols_map]

/-- Splittings with the same core embedding have the same vectors of the core. -/
theorem coreVec_eq_of_ι_eq {D' : IsotropicSplitting V.gram V₀.gram q} (hι : D'.ι = D.ι) :
    D'.coreVec = D.coreVec := by
  ext w <;> simp [coreVec_apply, hι]

/-- If $`k' = k C` for a matrix {lean}`C` over {lean}`E`, then $`x^{-1} k' b = x^{-1} k (C b)`, for
a splitting {lean}`D'` of {lean}`V` over any core. -/
theorem kVec_eq_kVec_adelicMulVec {D' : IsotropicSplitting V.gram V₁.gram q} {C : Matrix p q E}
    (hk : D'.k = D.k * C) (b : (q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) :
    D'.kVec b = D.kVec (Prod.adelicMulVec (C.map (algebraMap E _), C.map (algebraMap E _)) b) := by
  refine Prod.ext ?_ ?_ <;>
    simp [kVec_apply, hk, mulVec_mulVec, Matrix.mul_assoc, Matrix.map_mul]

end Comp

end IsotropicSplitting

end TauCeti
