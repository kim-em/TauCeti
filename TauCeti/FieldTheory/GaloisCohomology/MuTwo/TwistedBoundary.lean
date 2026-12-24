/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PinPlusPlane.GaloisAction
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.EvensNorm
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.TwistedBoundary
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted boundary of the $`\operatorname{Pin}^+` lift of a Kummer representation

Let $`K` be a field in which $`2 \ne 0`, let $`L/K` be a quadratic extension with an embedding
$`\sigma : L \to K^s`, let $`a \in L^x`, and let
$`\rho_a = \operatorname{Ind} \alpha_a : G_K \to C_2 \wr C_2` be the representation induced from the
Kummer character of $`a` on $`G_L` ({name}`TauCeti.kummerInd`). Through the signed-permutation
representation $`C_2 \wr C_2 \subset O_2`, it is the action of $`G_K` on the roots of
$`X^2 - \sigma a` and of its conjugate. For a square root $`r_2` of $`2` in $`K^s`, composing
$`\rho_a` with the lift $`\operatorname{pinLift} : C_2 \wr C_2 \to D_{16} \subset M_2(K^s)` gives a
lift $`\tilde{\rho}_a` of $`\rho_a` to $`\operatorname{Pin}^+` ({forward}`TauCeti.kummerIndLift`).

The matrix $`\tilde{\rho}_a(g)` has entries in $`K^s`, on which $`G_K` acts, so $`\tilde{\rho}_a`
has a *twisted boundary*
$`\delta(\tilde{\rho}_a)(g, h) = \tilde{\rho}_a(g) \cdot g(\tilde{\rho}_a(h)) \cdot \tilde{\rho}_a(g h)^{-1}`
({name}`TauCeti.twistedBoundary`). Two signs enter it. The factor set of
{name (full := TauCeti.pinLift)}`pinLift` is the $`D_{16}` extension cocycle $`c_{D_{16}}`; and $`g`
fixes $`e_1` and $`e_2` but sends $`t = (e_1 - e_2)/\sqrt{2}` to $`\pm t` according to the sign
$`\operatorname{rootSign}(r_2, g)` of $`\sqrt{2}`, so it multiplies $`\operatorname{pinLift}(w)` by
$`(-1)^{\operatorname{rootSign}(r_2, g) \cdot c(w)}`, where $`c(w)` is the swap coordinate of $`w`
({forward}`TauCeti.map_pinLift_galois`). The swap coordinate of $`\rho_a(h)` is the character of
$`G_K` with kernel $`G_L`, which is $`\operatorname{rootSign}(\sigma(x), h)` for any
$`x \in L \setminus K` ({name}`TauCeti.coordC_kummerInd`, in
{module}`TauCeti.FieldTheory.GaloisCohomology.MuTwo.EvensNorm`). Hence, as an identity of matrices,

```
δ(\tilde{ρ}_a)(g, h) = (−1)^{c_{D₁₆}(ρ_a g, ρ_a h) + rootSign √2 g · rootSign x h}
```

({forward}`TauCeti.twistedBoundary_kummerIndLift`): for $`x` a square root of the discriminant $`d`
of $`L/K`, this is $`\delta(\tilde{\rho}_a) = \rho_a^* c_{D_{16}} + (2) \cup (d)` at cochain level.
The $`\mathbb{F}_2`-reading of the twisted boundary ({name}`TauCeti.twistedBoundaryF2`) records its
exponent ({forward}`TauCeti.twistedBoundaryF2_kummerIndLift`).

This is the cochain identity by which Serre's second proof of his Théorème 1′ compares the Evens
norm $`N^{\mathrm{Ev}}((a))`, the class of $`\rho_a^* c_{D_{16}}`, with the second Stiefel–Whitney
class of the trace form $`\operatorname{Tr}_*\langle a \rangle`: the correction $`(2) \cup (d)`
involves the discriminant of $`L/K`, and not that of $`\operatorname{Tr}_*\langle a \rangle`.

## Main definitions

* {name}`TauCeti.twistedBoundary`: the twisted boundary of a $`\operatorname{GL}_2(K^s)`-valued
  $`1`-cochain of $`G_K`.
* {name}`TauCeti.twistedBoundaryF2`: the twisted boundary read in $`\mathbb{F}_2`.
* {forward}`TauCeti.kummerIndLift`: the lift
  $`\tilde{\rho}_a = \operatorname{pinLift} \circ \rho_a`.

## Main results

* {name}`TauCeti.twistedBoundary_conj`: changing frame by $`Q` conjugates the twisted boundary by
  $`Q`.
* {forward}`TauCeti.twistedBoundary_pinDiagonalLift_rootSign`: the boundary of a diagonal root-sign
  lift.
* {forward}`TauCeti.map_pinLift_galois`:
  $`g(\operatorname{pinLift}(w)) = (-1)^{\operatorname{rootSign}(\sqrt{2}, g) \cdot c(w)} \operatorname{pinLift}(w)`.
* {forward}`TauCeti.twistedBoundary_kummerIndLift`,
  {forward}`TauCeti.twistedBoundaryF2_kummerIndLift`:
  $`\delta(\tilde{\rho}_a)(g, h) = (-1)^{c_{D_{16}}(\rho_a(g), \rho_a(h)) + \operatorname{rootSign}(\sqrt{2}, g) \cdot \operatorname{rootSign}(\sigma(x), h)}`
  for any $`x \in L \setminus K`; for $`x` a square root of the discriminant $`d \in K` of $`L/K`,
  this is $`\delta(\tilde{\rho}_a) = \rho_a^* c_{D_{16}} + (2) \cup (d)` at cochain level.

## References

* J.-P. Serre, _L'invariant de Witt de la forme Tr(x²)_, Comment. Math. Helv. *59* (1984),
  651–676, second proof of Théorème 1′.
* B. Kahn, *Classes de Stiefel-Whitney de formes quadratiques et de représentations galoisiennes
  réelles*, Invent. Math. *78* (1984), 223–256.
-/

public section

noncomputable section

namespace TauCeti

open Matrix WreathC2 ContCohomology

universe u

variable {K : Type u} [Field K]

/-! ### The Galois action on the lift -/

section NeZero

variable [NeZero (2 : K)]

/-- $`g \in G_K` sends a square root {lean}`r2` of $`2` to
$`(-1)^{\operatorname{rootSign}(r_2, g)} r_2`. -/
private theorem apply_sqrt_two {r2 : SeparableClosure K} (hr2 : r2 ^ 2 = 2)
    (g : AbsoluteGaloisGroup K) :
    (g : SeparableClosure K →+* SeparableClosure K) r2 = (-1) ^ (rootSign r2 g).val * r2 := by
  have hr0 : r2 ≠ 0 := by
    rintro rfl
    exact two_ne_zero (α := SeparableClosure K) (by simpa using hr2.symm)
  rcases g.apply_eq_or_eq_neg_of_sq_eq (c := (2 : K)) (by rw [hr2, map_ofNat]) with h | h
  · simp [h]
  · have hne : g r2 ≠ r2 := by
      rwa [h, ne_eq, neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero, not_or,
        and_iff_right two_ne_zero]
    simp [rootSign_of_apply_ne hne, h, ZMod.val_one]

/-- *The Galois action on the lift {name}`pinLift`:* $`g \in G_K` fixes $`e_1` and $`e_2` and sends
$`t = (e_1 - e_2)/\sqrt{2}` to $`(-1)^{\operatorname{rootSign}(r_2, g)} t`, since
$`g r_2 = \pm r_2`; so it multiplies $`\operatorname{pinLift}(w)` by
$`(-1)^{\operatorname{rootSign}(r_2, g) \cdot c(w)}`, where $`c(w)` is the top coordinate of
{lean}`w`, which counts the factors $`t`. -/
theorem map_pinLift_galois {r2 : SeparableClosure K} (hr2 : r2 ^ 2 = 2)
    (g : AbsoluteGaloisGroup K) (w : WreathC2) :
    (pinLift hr2 w).map g = (-1) ^ (rootSign r2 g * coordC w).val * pinLift hr2 w := by
  refine (map_pinLift_of_map_root hr2 (g : SeparableClosure K →+* SeparableClosure K) _
    (apply_sqrt_two hr2 g) w).trans ?_
  rw [Algebra.smul_def, map_pow, map_neg, map_one]

end NeZero

/-! ### Frame changes and sign twists -/

/-- *The twisted boundary of a diagonal lift of Kummer characters is a cup product:* if
$`c_0^2, c_1^2 \in K`, the twisted boundary of
$`g \mapsto e_1^{\operatorname{rootSign}(c_0, g)} e_2^{\operatorname{rootSign}(c_1, g)}` is
$`(g, h) \mapsto (-1)^{\operatorname{rootSign}(c_1, g) \cdot \operatorname{rootSign}(c_0, h)}`, the
sign of the cup product of the Kummer characters of $`c_1^2` and $`c_0^2`. -/
theorem twistedBoundary_pinDiagonalLift_rootSign {c : Fin 2 → SeparableClosure K}
    {w : Fin 2 → K} (hc : ∀ i, c i ^ 2 = algebraMap K (SeparableClosure K) (w i))
    (g h : AbsoluteGaloisGroup K) :
    twistedBoundary (fun g => pinDiagonalLift fun i => rootSign (c i) g) (g, h) =
      (-1) ^ (rootSign (c 1) g * rootSign (c 0) h).val := by
  have hmul : (fun i => rootSign (c i) (g * h)) =
      (fun i => rootSign (c i) g) + fun i => rootSign (c i) h := funext fun i =>
    rootSign_mul (g.apply_eq_or_eq_neg_of_sq_eq (hc i)) (h.apply_eq_or_eq_neg_of_sq_eq (hc i))
  have hD := (isPinLift_pinDiagonalLift (R := SeparableClosure K)
    fun i => rootSign (c i) (g * h)).mem_orthogonalGroup
  have hmap : (pinDiagonalLift fun i => rootSign (c i) h).map g =
      (pinDiagonalLift fun i => rootSign (c i) h : Matrix (Fin 2) (Fin 2) (SeparableClosure K)) :=
    map_pinDiagonalLift (g : SeparableClosure K →+* SeparableClosure K) _
  rw [twistedBoundary_apply, hmap, pinDiagonalLift_mul, ← hmul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_of_right_inverse ((mem_orthogonalGroup_iff _ _).1 hD)),
    Matrix.mul_one]

/-! ### The lift of the Kummer representation -/

section KummerInd

variable {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]

variable [NeZero (2 : K)]

/-- *The lift $`\tilde{\rho}_a = \operatorname{pinLift} \circ \rho_a`* of the representation
$`\rho_a` = {lean}`kummerInd σ hdeg a r hr s hs` into $`D_{16} \subset M_2(K^s)`, for a square root
{lean}`r2` of $`2` in $`K^s`. -/
def kummerIndLift (σ : L →ₐ[K] SeparableClosure K) (hdeg : Module.finrank K L = 2) (a : Lˣ)
    (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L)) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) {r2 : SeparableClosure K} (hr2 : r2 ^ 2 = 2)
    (g : AbsoluteGaloisGroup K) : Matrix (Fin 2) (Fin 2) (SeparableClosure K) :=
  pinLift hr2 (kummerInd σ hdeg a r hr s hs g)

/-- $`\tilde{\rho}_a(g)` is the {name}`pinLift` of $`\rho_a(g)`. -/
theorem kummerIndLift_def (σ : L →ₐ[K] SeparableClosure K) (hdeg : Module.finrank K L = 2)
    (a : Lˣ) (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L)) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) {r2 : SeparableClosure K} (hr2 : r2 ^ 2 = 2)
    (g : AbsoluteGaloisGroup K) :
    kummerIndLift σ hdeg a r hr s hs hr2 g = pinLift hr2 (kummerInd σ hdeg a r hr s hs g) :=
  (rfl)

/-- *$`\delta(\tilde{\rho}_a) = \rho_a^* c_{D_{16}} + (2) \cup (d)` at cochain level,* as an
identity of matrices:
$`\delta(\tilde{\rho}_a)(g, h) = (-1)^{c_{D_{16}}(\rho_a(g), \rho_a(h)) + \operatorname{rootSign}(\sqrt{2}, g) \cdot \operatorname{rootSign}(x, h)}`
for a generator {lean}`x` of $`L = K(x)`, such as a square root of the discriminant $`d`. The factor
set of {name}`pinLift` is $`c_{D_{16}}` ({name}`TauCeti.pinLift_mul_mul_inv`), {lean}`g` twists
$`\operatorname{pinLift}(w)` by the sign $`(-1)^{\operatorname{rootSign}(\sqrt{2}, g) \cdot c(w)}`
({name}`TauCeti.map_pinLift_galois`), and the top coordinate of $`\rho_a h` is
{lean}`rootSign (σ x) h` ({name}`TauCeti.coordC_kummerInd`). This $`(2) \cup (d)` is Serre's
$`(2)(d_E)`: it is the discriminant of $`L/K` that enters, and not that of
$`\operatorname{Tr}_*\langle a \rangle`. -/
theorem twistedBoundary_kummerIndLift (σ : L →ₐ[K] SeparableClosure K)
    (hdeg : Module.finrank K L = 2) {x : L} (hx : x ∉ Set.range (algebraMap K L)) (a : Lˣ)
    (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L)) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) {r2 : SeparableClosure K} (hr2 : r2 ^ 2 = 2)
    (g h : AbsoluteGaloisGroup K) :
    twistedBoundary (kummerIndLift σ hdeg a r hr s hs hr2) (g, h) =
      (-1) ^ (wreathD16Cocycle (kummerInd σ hdeg a r hr s hs g, kummerInd σ hdeg a r hr s hs h) +
        rootSign r2 g * rootSign (σ x) h).val := by
  rw [twistedBoundary_apply, kummerIndLift_def, kummerIndLift_def, kummerIndLift_def, map_mul]
  refine (pinLift_mul_map_mul_inv hr2 (g : SeparableClosure K →+* SeparableClosure K) _
    (apply_sqrt_two hr2 g) _ _).trans ?_
  rw [coordC_kummerInd σ hdeg a r hr s hs hx, Algebra.smul_def, mul_one, map_pow, map_neg,
    map_one]

/-- *$`\delta(\tilde{\rho}_a) = \rho_a^* c_{D_{16}} + (2) \cup (d)` at cochain level, in
$`\mathbb{F}_2`:* the twisted boundary of $`\tilde{\rho}_a`, read in $`\mathbb{F}_2`, is
$`c_{D_{16}}(\rho_a(g), \rho_a(h)) + \operatorname{rootSign}(\sqrt{2}, g) \cdot \operatorname{rootSign}(x, h)`.
-/
theorem twistedBoundaryF2_kummerIndLift (σ : L →ₐ[K] SeparableClosure K)
    (hdeg : Module.finrank K L = 2) {x : L} (hx : x ∉ Set.range (algebraMap K L)) (a : Lˣ)
    (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L)) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) {r2 : SeparableClosure K} (hr2 : r2 ^ 2 = 2)
    (g h : AbsoluteGaloisGroup K) :
    twistedBoundaryF2 (kummerIndLift σ hdeg a r hr s hs hr2) (g, h) =
      wreathD16Cocycle (kummerInd σ hdeg a r hr s hs g, kummerInd σ hdeg a r hr s hs h) +
        rootSign r2 g * rootSign (σ x) h := by
  apply twistedBoundaryF2_eq_of_eq_sign
  simpa only [Algebra.smul_def, map_pow, map_neg, map_one, mul_one] using
    (twistedBoundary_kummerIndLift σ hdeg hx a r hr s hs hr2 g h)

end KummerInd

end TauCeti
