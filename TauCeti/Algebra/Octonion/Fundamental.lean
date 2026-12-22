/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Algebra.Octonion.Derivation
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The imaginary octonions are the fundamental representation of
$`G_2 = \operatorname{Der} \mathbb{O}`

{module}`TauCeti.Algebra.Octonion.Derivation` builds the derivation algebra
$`\operatorname{Der} \mathbb{O}` of the split octonions, shows that it is $`14`-dimensional, and
exhibits the imaginary octonions {name}`TauCeti.Octonion.imaginaryLieSubmodule` as a
$`7`-dimensional Lie submodule of $`\mathbb{O}` on which it acts faithfully. That makes
$`\operatorname{Im} \mathbb{O}` the _candidate_ fundamental representation of $`G_2`. This file
proves that it really is one: over a field in which $`2` is nonzero, $`\operatorname{Im} \mathbb{O}`
is an *irreducible* representation of $`\operatorname{Der} \mathbb{O}`
({forward}`TauCeti.Octonion.isIrreducible_imaginaryLieSubmodule`), of dimension $`7` by
{name}`TauCeti.Octonion.finrank_imaginary`.

The whole argument runs on two of the three explicit families of derivations of
{module}`TauCeti.Algebra.Octonion.Derivation`, the vector families
{name}`TauCeti.Octonion.upperDerivation` and {name}`TauCeti.Octonion.lowerDerivation`, and never
mentions the $`\mathfrak{sl}_3` family. Write $`\varepsilon = \langle1, -1, 0, 0\rangle` for the
imaginary part of the diagonal idempotent of $`\mathbb{O}`, the one imaginary direction on the
scalar diagonal. The two computations that do the work are iterations of a single vector derivation:

* applying $`\operatorname{upperDerivation}(u)` twice kills every entry but the upper vector one,
  where it leaves $`-2 \langle u, w\rangle \cdot u`, so one more
  $`\operatorname{lowerDerivation}(t)` lands on the line through $`\varepsilon`
  ({forward}`TauCeti.Octonion.lowerDerivation_upperDerivation_upperDerivation_apply`), with
  coefficient $`2 \langle u, w\rangle \langle t, u\rangle`;
* symmetrically for {name (full := TauCeti.Octonion.lowerDerivation)}`lowerDerivation` twice
  followed by {name (full := TauCeti.Octonion.upperDerivation)}`upperDerivation`
  ({forward}`TauCeti.Octonion.upperDerivation_lowerDerivation_lowerDerivation_apply`), with
  coefficient $`2 \langle t, v\rangle \langle u, t\rangle`.

Taking $`u = t` a standard basis vector makes the coefficient $`2 w_i`, respectively $`2 v_i`. So a
Lie submodule containing a nonzero imaginary octonion contains $`\varepsilon`: if some lower
coordinate $`w_i` is nonzero the first computation produces a nonzero multiple of $`\varepsilon`, if
some upper coordinate $`v_i` is nonzero the second does, and if all of them vanish the octonion is
already a nonzero multiple of $`\varepsilon`. Conversely $`\varepsilon` generates:
$`\operatorname{upperDerivation}(u)` and $`\operatorname{lowerDerivation}(t)` send $`\varepsilon` to
the upper vector $`2 u` and the lower vector $`2 t`, so with $`2` invertible every imaginary
octonion $`\langle a, -a, v, w\rangle` is $`a \cdot \varepsilon` plus the images of $`\varepsilon`
under the two derivations attached to $`2^{-1} v` and $`2^{-1} w`. Together these two directions say
that $`\operatorname{Im} \mathbb{O}` is a _minimal_ nonzero Lie submodule of $`\mathbb{O}`
({forward}`TauCeti.Octonion.eq_imaginaryLieSubmodule_of_le_of_ne_bot`), which is irreducibility.

Some hypothesis on $`2` is necessary for irreducibility: where $`2` vanishes so does
{tactic}`trace 1`, so $`1` is imaginary, and a derivation kills $`1`, so the line through $`1` is a
Lie submodule of $`\operatorname{Im} \mathbb{O}` different from $`0` and from
$`\operatorname{Im} \mathbb{O}`. That is
{forward}`TauCeti.Octonion.not_isIrreducible_imaginaryLieSubmodule_of_two_eq_zero`, proved below
over every nontrivial base ring in which $`2` vanishes, so the hypothesis is not an artefact of the
argument. Faithfulness, however, holds over every commutative ring by
{name}`TauCeti.Octonion.isFaithful_imaginaryLieSubmodule`.

## Main results

* {forward}`TauCeti.Octonion.lowerDerivation_upperDerivation_upperDerivation_apply` and
  {forward}`TauCeti.Octonion.upperDerivation_lowerDerivation_lowerDerivation_apply`: three vector
  derivations, applied to an arbitrary octonion, land on the line through
  $`\varepsilon = \langle1, -1, 0, 0\rangle`, with the coefficients displayed above.
* {forward}`TauCeti.Octonion.imaginaryLieSubmodule_le_of_mem`: a Lie submodule of $`\mathbb{O}`
  containing $`\varepsilon` contains every imaginary octonion, as soon as $`2` is invertible.
* {forward}`TauCeti.Octonion.diagonal_mem_of_mem_of_trace_eq_zero`: over a field in which $`2` is
  nonzero, a Lie submodule of $`\mathbb{O}` containing a nonzero imaginary octonion contains
  $`\varepsilon`.
* {forward}`TauCeti.Octonion.eq_imaginaryLieSubmodule_of_le_of_ne_bot`:
  *$`\operatorname{Im} \mathbb{O}` is a minimal nonzero Lie submodule of $`\mathbb{O}`.*
* {forward}`TauCeti.Octonion.isIrreducible_imaginaryLieSubmodule`: *$`\operatorname{Im} \mathbb{O}`
  is an irreducible representation of $`\operatorname{Der} \mathbb{O}`*, with
  {forward}`TauCeti.Octonion.instIsIrreducibleImaginaryLieSubmodule` its instance form.
* {forward}`TauCeti.Octonion.not_isIrreducible_imaginaryLieSubmodule_of_two_eq_zero`: and it is
  *reducible* where $`2` vanishes, so the hypothesis on $`2` is necessary.

## Implementation notes

The element $`\varepsilon` is spelled out as the vector-matrix literal $`\langle1, -1, 0, 0\rangle`
rather than given a name of its own: it occurs only as the right-hand side of the two computations
and as the generator in the statements above, and {module}`TauCeti.Algebra.Octonion.Basic` names no
other individual octonion either.

The computational lemmas are stated over a commutative ring and for an arbitrary octonion, not only
an imaginary one; nothing in them needs the trace to vanish. Invertibility of $`2` enters only in
the generation lemma, and a field only where a nonzero coefficient has to be inverted, so the two
halves of minimality carry different hypotheses. The minimality statement is made for Lie submodules
of $`\mathbb{O}` itself, which is where the derivations act; irreducibility of the subtype
$`\uparrow(\operatorname{Im} \mathbb{O})` is read off it by pushing a Lie submodule of the subtype
forward along {name}`LieSubmodule.incl`, which is injective.

## References

The identification of $`\operatorname{Der} \mathbb{O}` with the split
{name (scope := "Mathlib.Algebra.Lie.SerreConstruction")}`LieAlgebra.g₂` is
{name (scope := "TauCeti.Algebra.Octonion.G2")}`TauCeti.Octonion.g₂EquivDerivationLieAlgebra` in
{module -checked}`TauCeti.Algebra.Octonion.G2`, and its type-$`G_2` Killing-simplicity is in
{module -checked}`TauCeti.Algebra.Octonion.Simple`.

* T. A. Springer and F. D. Veldkamp, _Octonions, Jordan Algebras and Exceptional Groups_, §2.
* J. C. Baez, _The octonions_, Bull. Amer. Math. Soc. 39 (2002), §4.1.
-/

public section

namespace TauCeti

namespace Octonion

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Iterating a vector derivation -/

section Computation

variable {R : Type*} [CommRing R]

/-- Applying {lean}`TauCeti.Octonion.upperDerivation u` twice kills every entry but the upper vector
one, where it leaves $`-2 \langle u, w\rangle \cdot u`: the two cross-product terms vanish because
{lean}`u ⨯₃ u = 0` and {lean}`∀ v : Fin 3 → R, u ⬝ᵥ (u ⨯₃ v) = 0`. -/
theorem upperDerivation_upperDerivation_apply (u : Fin 3 → R) (x : Octonion R) :
    (upperDerivation u : Module.End R (Octonion R))
        ((upperDerivation u : Module.End R (Octonion R)) x) =
      ⟨0, 0, -(2 * (u ⬝ᵥ x.w)) • u, 0⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [dot_self_cross]
  · simp [dot_self_cross]
  · simp only [upperDerivation_apply_v, upperDerivation_apply_a, upperDerivation_apply_b]
    congr 1
    ring
  · simp [cross_self]

/-- Applying {lean}`TauCeti.Octonion.lowerDerivation t` twice kills every entry but the lower vector
one, where it leaves $`-2 \langle t, v\rangle \cdot t`: the two cross-product terms vanish because
{lean}`t ⨯₃ t = 0` and {lean}`∀ w : Fin 3 → R, t ⬝ᵥ (t ⨯₃ w) = 0`. This statement is the mirror
image of {name}`TauCeti.Octonion.upperDerivation_upperDerivation_apply`. -/
theorem lowerDerivation_lowerDerivation_apply (t : Fin 3 → R) (x : Octonion R) :
    (lowerDerivation t : Module.End R (Octonion R))
        ((lowerDerivation t : Module.End R (Octonion R)) x) =
      ⟨0, 0, 0, -(2 * (t ⬝ᵥ x.v)) • t⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [dot_self_cross]
  · simp [dot_self_cross]
  · simp [cross_self]
  · simp only [lowerDerivation_apply_w, lowerDerivation_apply_a, lowerDerivation_apply_b]
    congr 1
    ring

/-- *Two upper vector derivations and one lower one land on the diagonal imaginary line.* The double
upper derivation of {name}`TauCeti.Octonion.upperDerivation_upperDerivation_apply` leaves a pure
upper vector, which a lower derivation turns into a multiple of
$`\varepsilon = \langle1, -1, 0, 0\rangle`. -/
theorem lowerDerivation_upperDerivation_upperDerivation_apply (t u : Fin 3 → R) (x : Octonion R) :
    (lowerDerivation t : Module.End R (Octonion R))
        ((upperDerivation u : Module.End R (Octonion R))
          ((upperDerivation u : Module.End R (Octonion R)) x)) =
      (2 * (u ⬝ᵥ x.w) * (t ⬝ᵥ u)) • (⟨1, -1, 0, 0⟩ : Octonion R) := by
  rw [upperDerivation_upperDerivation_apply]
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [dotProduct_smul]
  · simp [dotProduct_smul]
  · simp
  · simp

/-- *Two lower vector derivations and one upper one land on the diagonal imaginary line.* The double
lower derivation of {name}`TauCeti.Octonion.lowerDerivation_lowerDerivation_apply` leaves a pure
lower vector, which an upper derivation turns into the multiple
$`2 \langle t, v\rangle \langle u, t\rangle` of $`\varepsilon = \langle1, -1, 0, 0\rangle`; these
statements are the mirror images of
{name}`TauCeti.Octonion.lowerDerivation_upperDerivation_upperDerivation_apply` and its inputs. -/
theorem upperDerivation_lowerDerivation_lowerDerivation_apply (u t : Fin 3 → R) (x : Octonion R) :
    (upperDerivation u : Module.End R (Octonion R))
        ((lowerDerivation t : Module.End R (Octonion R))
          ((lowerDerivation t : Module.End R (Octonion R)) x)) =
      (2 * (t ⬝ᵥ x.v) * (u ⬝ᵥ t)) • (⟨1, -1, 0, 0⟩ : Octonion R) := by
  rw [lowerDerivation_lowerDerivation_apply]
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [dotProduct_smul]
  · simp [dotProduct_smul]
  · simp
  · simp

/-- An upper vector derivation moves $`\varepsilon = \langle1, -1, 0, 0\rangle` onto the upper
vector $`2 u`: the diagonal entries of $`\varepsilon` differ by $`2`, and its vector entries vanish.
-/
theorem upperDerivation_apply_diagonal (u : Fin 3 → R) :
    (upperDerivation u : Module.End R (Octonion R)) ⟨1, -1, 0, 0⟩ =
      ⟨0, 0, (2 : R) • u, 0⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp only [upperDerivation_apply_v]
    congr 1
    ring
  · simp

/-- A lower vector derivation moves $`\varepsilon = \langle1, -1, 0, 0\rangle` onto the lower vector
$`2 t`, the mirror image of the statement {name}`TauCeti.Octonion.upperDerivation_apply_diagonal`.
-/
theorem lowerDerivation_apply_diagonal (t : Fin 3 → R) :
    (lowerDerivation t : Module.End R (Octonion R)) ⟨1, -1, 0, 0⟩ =
      ⟨0, 0, 0, (2 : R) • t⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp only [lowerDerivation_apply_w]
    congr 1
    ring

end Computation

/-! ### $`\varepsilon` generates the imaginary octonions -/

section Generation

variable {R : Type*} [CommRing R] [Invertible (2 : R)]
  {N : LieSubmodule R (derivationLieAlgebra R (Octonion R)) (Octonion R)}

/-- *$`\varepsilon = \langle1, -1, 0, 0\rangle` generates the imaginary octonions.* A Lie submodule
of $`\mathbb{O}` containing $`\varepsilon` contains every imaginary octonion: writing
$`x = \langle a, -a, v, w\rangle`, the three summands of
$`x = a \cdot \varepsilon + D_+ \varepsilon + D_- \varepsilon` for the vector derivations $`D_+`,
$`D_-` attached to $`2^{-1} \cdot v` and $`2^{-1} \cdot w` are all in the submodule, by
{name}`TauCeti.Octonion.upperDerivation_apply_diagonal` and
{name}`TauCeti.Octonion.lowerDerivation_apply_diagonal`. -/
theorem imaginaryLieSubmodule_le_of_mem (h : (⟨1, -1, 0, 0⟩ : Octonion R) ∈ N) :
    imaginaryLieSubmodule R ≤ N := by
  intro x hx
  have hb : x.b = -x.a := by
    have htr : x.a + x.b = 0 := by simpa using mem_imaginaryLieSubmodule.mp hx
    linear_combination htr
  have hdecomp : x = x.a • (⟨1, -1, 0, 0⟩ : Octonion R) +
      (⁅upperDerivation (⅟(2 : R) • x.v), (⟨1, -1, 0, 0⟩ : Octonion R)⁆ +
        ⁅lowerDerivation (⅟(2 : R) • x.w), (⟨1, -1, 0, 0⟩ : Octonion R)⁆) := by
    simp only [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply,
      upperDerivation_apply_diagonal, lowerDerivation_apply_diagonal]
    refine Octonion.ext ?_ ?_ ?_ ?_
    · simp
    · simp [hb]
    · simp [smul_smul]
    · simp [smul_smul]
  rw [hdecomp]
  exact N.add_mem (N.smul_mem _ h) (N.add_mem (N.lie_mem h) (N.lie_mem h))

end Generation

/-! ### Minimality and irreducibility -/

section Field

variable {K : Type*} [Field K]
  {N : LieSubmodule K (derivationLieAlgebra K (Octonion K)) (Octonion K)}

/-- *A Lie submodule of $`\mathbb{O}` containing a nonzero imaginary octonion contains
$`\varepsilon = \langle1, -1, 0, 0\rangle`.* If some lower coordinate of {lean}`x` is nonzero,
{name}`TauCeti.Octonion.lowerDerivation_upperDerivation_upperDerivation_apply` at the matching
standard basis vector produces the nonzero multiple $`2 w_i \cdot \varepsilon`; if some upper
coordinate is nonzero,
{name}`TauCeti.Octonion.upperDerivation_lowerDerivation_lowerDerivation_apply` does; and if both
vector entries vanish then {lean}`x` is already $`\varepsilon` scaled by {lean}`x.a` with
{lean}`x.a ≠ 0`. -/
theorem diagonal_mem_of_mem_of_trace_eq_zero (h2 : (2 : K) ≠ 0) {x : Octonion K} (hxN : x ∈ N)
    (hx : trace x = 0) (hx0 : x ≠ 0) : (⟨1, -1, 0, 0⟩ : Octonion K) ∈ N := by
  have hb : x.b = -x.a := by
    have htr : x.a + x.b = 0 := by simpa using hx
    linear_combination htr
  have key : ∀ c : K, c ≠ 0 → c • (⟨1, -1, 0, 0⟩ : Octonion K) ∈ N →
      (⟨1, -1, 0, 0⟩ : Octonion K) ∈ N := by
    intro c hc hmem
    have := N.smul_mem c⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  rcases eq_or_ne x.w 0 with hw | hw
  · rcases eq_or_ne x.v 0 with hv | hv
    · have hxa : x.a ≠ 0 := fun h0 =>
        hx0 (Octonion.ext h0 (by simp [hb, h0]) hv hw)
      refine key x.a hxa ?_
      have hxeq : x.a • (⟨1, -1, 0, 0⟩ : Octonion K) = x := by
        refine Octonion.ext ?_ ?_ ?_ ?_
        · simp
        · simp [hb]
        · simp [hv]
        · simp [hw]
      rwa [hxeq]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      rw [Pi.zero_apply] at hi
      refine key (2 * x.v i) (by simp [h2, hi]) ?_
      have := N.lie_mem (x := upperDerivation (Pi.single i 1))
        (N.lie_mem (x := lowerDerivation (Pi.single i 1))
          (N.lie_mem (x := lowerDerivation (Pi.single i 1)) hxN))
      simp only [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply,
        upperDerivation_lowerDerivation_lowerDerivation_apply] at this
      simpa [single_dotProduct] using this
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    rw [Pi.zero_apply] at hi
    refine key (2 * x.w i) (by simp [h2, hi]) ?_
    have := N.lie_mem (x := lowerDerivation (Pi.single i 1))
      (N.lie_mem (x := upperDerivation (Pi.single i 1))
        (N.lie_mem (x := upperDerivation (Pi.single i 1)) hxN))
    simp only [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply,
      lowerDerivation_upperDerivation_upperDerivation_apply] at this
    simpa [single_dotProduct] using this

/-- *The imaginary octonions are a minimal nonzero Lie submodule of $`\mathbb{O}`.* A nonzero Lie
submodule contained in $`\operatorname{Im} \mathbb{O}` contains
$`\varepsilon = \langle1, -1, 0, 0\rangle` by
{name}`TauCeti.Octonion.diagonal_mem_of_mem_of_trace_eq_zero`, hence all of
$`\operatorname{Im} \mathbb{O}` by {name}`TauCeti.Octonion.imaginaryLieSubmodule_le_of_mem`. -/
theorem eq_imaginaryLieSubmodule_of_le_of_ne_bot (h2 : (2 : K) ≠ 0)
    (hle : N ≤ imaginaryLieSubmodule K) (hne : N ≠ ⊥) : N = imaginaryLieSubmodule K := by
  have h2' : Invertible (2 : K) := invertibleOfNonzero h2
  rw [Ne, LieSubmodule.eq_bot_iff] at hne
  push Not at hne
  obtain ⟨x, hxN, hx0⟩ := hne
  exact le_antisymm hle
    (imaginaryLieSubmodule_le_of_mem
      (diagonal_mem_of_mem_of_trace_eq_zero h2 hxN (mem_imaginaryLieSubmodule.mp (hle hxN)) hx0))

/-- *The imaginary octonions are an irreducible representation of $`\operatorname{Der} \mathbb{O}`.*
Over a field in which $`2` is nonzero the $`7`-dimensional Lie submodule
$`\operatorname{Im} \mathbb{O}` of {Lean.Doc.module}`TauCeti.Algebra.Octonion.Derivation` is
irreducible, so together with {name}`TauCeti.Octonion.finrank_imaginary` and
{name}`TauCeti.Octonion.isFaithful_imaginaryLieSubmodule` it is the $`7`-dimensional fundamental
representation of $`G_2 = \operatorname{Der} \mathbb{O}`.

Where $`2` vanishes the statement fails, by
{forward}`TauCeti.Octonion.not_isIrreducible_imaginaryLieSubmodule_of_two_eq_zero`: there $`1` is
imaginary and is killed by every derivation, so it spans a Lie submodule of
$`\operatorname{Im} \mathbb{O}` that is neither
{lean}`(⊥ : LieSubmodule K (derivationLieAlgebra K (Octonion K)) (imaginaryLieSubmodule K))` nor
{lean}`(⊤ : LieSubmodule K (derivationLieAlgebra K (Octonion K)) (imaginaryLieSubmodule K))`. -/
theorem isIrreducible_imaginaryLieSubmodule (h2 : (2 : K) ≠ 0) :
    LieModule.IsIrreducible K (derivationLieAlgebra K (Octonion K))
      (imaginaryLieSubmodule K) := by
  have hεmem : (⟨1, -1, 0, 0⟩ : Octonion K) ∈ imaginaryLieSubmodule K := by simp
  have hε0 : (⟨1, -1, 0, 0⟩ : Octonion K) ≠ 0 := fun h => by simpa using congrArg Octonion.a h
  have hnt : Nontrivial (imaginaryLieSubmodule K) :=
    (LieSubmodule.nontrivial_iff_ne_bot K _ _).mpr fun h =>
      hε0 ((LieSubmodule.eq_bot_iff _).mp h _ hεmem)
  refine LieModule.IsIrreducible.mk fun P hP => ?_
  have hinj : Function.Injective (imaginaryLieSubmodule K).incl :=
    LieSubmodule.injective_incl _
  have hle : P.map (imaginaryLieSubmodule K).incl ≤ imaginaryLieSubmodule K := by
    rw [LieSubmodule.map_le_iff_le_comap, LieSubmodule.comap_incl_self]
    exact le_top
  have hne : P.map (imaginaryLieSubmodule K).incl ≠ ⊥ := by
    intro h
    exact hP (LieSubmodule.map_injective_of_injective hinj (by rw [h, LieSubmodule.map_bot]))
  refine LieSubmodule.map_injective_of_injective hinj ?_
  rw [LieSubmodule.map_incl_top]
  exact eq_imaginaryLieSubmodule_of_le_of_ne_bot h2 hle hne

/-- *The imaginary octonions are an irreducible representation of $`\operatorname{Der} \mathbb{O}`*,
the instance form of {name}`TauCeti.Octonion.isIrreducible_imaginaryLieSubmodule`. -/
instance instIsIrreducibleImaginaryLieSubmodule [NeZero (2 : K)] :
    LieModule.IsIrreducible K (derivationLieAlgebra K (Octonion K))
      (imaginaryLieSubmodule K) :=
  isIrreducible_imaginaryLieSubmodule (NeZero.ne (2 : K))

end Field

/-! ### The hypothesis on $`2` is necessary -/

section CharTwo

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- *In characteristic $`2` the imaginary octonions are reducible*, so the hypothesis $`2 \ne 0` of
{name}`TauCeti.Octonion.isIrreducible_imaginaryLieSubmodule` cannot be dropped. Where $`2` vanishes
so does {tactic}`trace 1`, making $`1` imaginary; a derivation kills $`1`
({name}`TauCeti.derivationLieAlgebra.apply_one_eq_zero`), so $`1` lies in the largest submodule
{name}`LieModule.maxTrivSubmodule` on which $`\operatorname{Der} \mathbb{O}` acts trivially, which
therefore meets $`\operatorname{Im} \mathbb{O}` in more than $`0`. It does not contain all of
$`\operatorname{Im} \mathbb{O}`: a lower vector derivation moves the imaginary octonion
$`\langle0, 0, e_0, 0\rangle` onto $`-\varepsilon`, which is nonzero. -/
theorem not_isIrreducible_imaginaryLieSubmodule_of_two_eq_zero (h2 : (2 : R) = 0) :
    ¬ LieModule.IsIrreducible R (derivationLieAlgebra R (Octonion R))
      (imaginaryLieSubmodule R) := by
  intro h
  have h1 : (1 : Octonion R) ∈ imaginaryLieSubmodule R :=
    mem_imaginaryLieSubmodule.mpr (by rw [trace_one, h2])
  have h1triv : (1 : Octonion R) ∈
      LieModule.maxTrivSubmodule R (derivationLieAlgebra R (Octonion R)) (Octonion R) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro D
    simp
  rcases IsSimpleOrder.eq_bot_or_eq_top
      ((LieModule.maxTrivSubmodule R (derivationLieAlgebra R (Octonion R))
        (Octonion R)).comap (imaginaryLieSubmodule R).incl) with hbot | htop
  · rw [LieSubmodule.comap_incl_eq_bot] at hbot
    have hmem : (1 : Octonion R) ∈
        imaginaryLieSubmodule R ⊓ LieModule.maxTrivSubmodule R
          (derivationLieAlgebra R (Octonion R)) (Octonion R) := ⟨h1, h1triv⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    simpa using congrArg Octonion.a hmem
  · rw [LieSubmodule.comap_incl_eq_top] at htop
    have hx : (⟨0, 0, Pi.single 0 1, 0⟩ : Octonion R) ∈ imaginaryLieSubmodule R := by simp
    have hzero := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp (htop hx)
      (lowerDerivation (Pi.single 0 1))
    have ha := congrArg Octonion.a hzero
    simp only [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply,
      lowerDerivation_apply_a, zero_a, single_dotProduct, Pi.single_eq_same, mul_one,
      neg_eq_zero] at ha
    exact one_ne_zero ha

end CharTwo

end Octonion

end TauCeti
