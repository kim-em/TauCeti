/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Determinant.Range
public import TauCeti.RepresentationTheory.WeilDeligne.Determinant
public import TauCeti.RepresentationTheory.WeilDeligne.Induction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of an induced Weil–Deligne parameter

For a raw Weil–Deligne parameter $`D' = (V', r', N')` and an injective open map $`\iota` (a group
homomorphism from $`W'` to $`W`) with image of finite index, the induced parameter
{name}`TauCeti.WeilDeligneParameter.ind` has underlying representation
$`\operatorname{coind}_{\iota}(r')`, so its determinant character is

$`\det(\operatorname{Ind} D')(w) = \operatorname{sgn}_{W/\iota W'}(w)^{\dim V'} \cdot \det D'(\operatorname{Ver}(w))`,

with $`\operatorname{Ver}` the transfer $`W \to \operatorname{range}(\iota) \simeq_{*} W'`
({forward}`TauCeti.WeilDeligneParameter.detChar_ind`). The monodromy plays no role: the determinant
of a parameter has zero monodromy.

## References

* P. Deligne, _Les constantes des équations fonctionnelles des fonctions L_, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §1, Prop. 1.2, p. 508, and §8.4.1,
  p. 568.
-/

public section

noncomputable section

open Module

namespace TauCeti

namespace WeilDeligneParameter

variable {E W W' : Type*} [Field E] [Group W] [Group W'] [TopologicalSpace W]
  [TopologicalSpace W'] {deg : W →* Multiplicative ℤ} {q : ℕ}
  [SeparatelyContinuousMul W] {V' : Type*} [AddCommGroup V'] [Module E V']
  {deg' : W' →* Multiplicative ℤ} (ι : W' →* W) {f : ℕ}
  {hf : ∀ w, (deg (ι w)).toAdd = f * (deg' w).toAdd} {hq : (q : E) ≠ 0} {hι : IsOpenMap ι}
  [ι.range.FiniteIndex]

/-- *The determinant of an induced parameter.* For {lean}`ι` injective,
$`\det(\operatorname{Ind} D')(w) = \operatorname{sgn}_{W/\iota W'}(w)^{\dim V'} \cdot \det D'(\operatorname{Ver}(w))`,
where $`\operatorname{Ver}` is the transfer {lean}`W → ι.range` followed by {lean}`ι.range ≃* W'`.
-/
theorem detChar_ind (hι' : Function.Injective ι) [FiniteDimensional E V']
    (D' : WeilDeligneParameter E W' V' deg' (q ^ f)) :
    (ind ι f hf hq hι D').detChar =
      (Units.map (Int.castRingHom E).toMonoidHom).comp ι.range.quotientSign ^ finrank E V' *
        MonoidHom.transfer (D'.detChar.comp (MonoidHom.ofInjective hι').symm.toMonoidHom) := by
  rw [← detChar_r, ind_r, Representation.detChar_coind_of_injective ι hι', detChar_r]

end WeilDeligneParameter

end TauCeti
