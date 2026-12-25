/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.JordanHolder
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Algebra.Group.Equiv.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition factors of products

The composition factors of a product $`G \times H` of finite groups are those of $`G` together with
those of $`H`: the kernel of the second projection is a copy of $`G` with quotient $`H`, and
composition factors are additive along a normal subgroup and its quotient. Consequently a power
$`\iota \to H` has {forward_lean}`Nat.card ι` copies of each composition factor of $`H`, and the
power $`S^k` of a finite simple group $`S` has composition length $`k`. This is how the composition
length of a finite group is read off its chief factors, each of which is such a power.

## Main results

* {forward}`TauCeti.compositionFactors_prod`, {forward}`TauCeti.compositionLength_prod`: composition
  factors and composition length of $`G \times H`.
* {forward}`TauCeti.compositionFactors_fun`, {forward}`TauCeti.compositionLength_fun`: composition
  factors and composition length of $`\iota \to H`.
* {forward}`TauCeti.compositionFactors_fun_of_isSimpleGroup`,
  {forward}`TauCeti.compositionLength_fun_of_isSimpleGroup`: the power $`\iota \to S` of a finite
  simple group $`S` has {forward_lean}`Nat.card ι` composition factors, all equal to $`S`.
* {forward}`TauCeti.compositionLength_eq_of_mulEquiv_fun`: a finite group isomorphic to
  $`\iota \to S`, for a simple group $`S`, has composition length {forward_lean}`Nat.card ι`.
-/

public section

namespace TauCeti

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

/-- The composition factors of $`G \times H` are those of {lean}`G` together with those of
{lean}`H`. -/
@[simp]
theorem compositionFactors_prod :
    compositionFactors (G × H) = compositionFactors G + compositionFactors H := by
  have hrange : (MonoidHom.inl G H).range = (MonoidHom.snd G H).ker := by
    ext ⟨a, b⟩
    simp [MonoidHom.ker_snd, Subgroup.mem_prod, eq_comm]
  -- The kernel of the second projection is the image of `G`, and the quotient by it is `H`.
  rw [← compositionFactors_quotient_add (MonoidHom.snd G H).ker, add_comm,
    compositionFactors_congr (QuotientGroup.quotientKerEquivOfSurjective _ Prod.snd_surjective),
    ← compositionFactors_congr ((MonoidHom.ofInjective (f := MonoidHom.inl G H)
      fun _ _ h ↦ by simpa using congr_arg Prod.fst h).trans (MulEquiv.subgroupCongr hrange))]

/-- The composition length of $`G \times H` is the sum of those of {lean}`G` and {lean}`H`. -/
@[simp]
theorem compositionLength_prod :
    compositionLength (G × H) = compositionLength G + compositionLength H := by
  rw [← card_compositionFactors, compositionFactors_prod, Multiset.card_add,
    card_compositionFactors, card_compositionFactors]

/-- The composition factors of a finite power $`\iota \to H` are those of {lean}`H`, each repeated
{lean}`Nat.card ι` times. -/
@[simp]
theorem compositionFactors_fun (ι : Type*) [Finite ι] :
    compositionFactors (ι → H) = Nat.card ι • compositionFactors H := by
  have := Fintype.ofFinite ι
  rw [compositionFactors_congr (MulEquiv.arrowCongr (Fintype.equivFin ι) (MulEquiv.refl H)),
    Nat.card_eq_fintype_card]
  induction Fintype.card ι with
  | zero =>
    rw [zero_smul, compositionFactors_eq_zero_iff]
    infer_instance
  | succ n ih =>
    -- `Fin (n + 1) → H` is `H × (Fin n → H)`, through `Fin (n + 1) ≃ Option (Fin n)`.
    rw [compositionFactors_congr ((MulEquiv.arrowCongr (finSuccEquiv n) (.refl H)).trans
      MulEquiv.piOptionEquivProd), compositionFactors_prod, ih, succ_nsmul']

/-- The composition length of a finite power $`\iota \to H` is {lean}`Nat.card ι` times that of
{lean}`H`. -/
@[simp]
theorem compositionLength_fun (ι : Type*) [Finite ι] :
    compositionLength (ι → H) = Nat.card ι * compositionLength H := by
  rw [← card_compositionFactors, compositionFactors_fun, Multiset.card_nsmul,
    card_compositionFactors]

/-- The composition factors of a finite power $`\iota \to H` of a finite simple group {lean}`H` are
{lean}`Nat.card ι` copies of {lean}`H`. -/
theorem compositionFactors_fun_of_isSimpleGroup (ι : Type*) [Finite ι] [IsSimpleGroup H] :
    compositionFactors (ι → H) = Nat.card ι • {IsoClass.mk H} := by
  rw [compositionFactors_fun, compositionFactors_of_isSimpleGroup]

/-- A finite power $`\iota \to H` of a finite simple group {lean}`H` has composition length
{lean}`Nat.card ι`. -/
theorem compositionLength_fun_of_isSimpleGroup (ι : Type*) [Finite ι] [IsSimpleGroup H] :
    compositionLength (ι → H) = Nat.card ι := by
  rw [compositionLength_fun, compositionLength_eq_one_iff.2 ‹_›, mul_one]

omit [Finite H] in
/-- A finite group {lean}`G` isomorphic to a power $`\iota \to H` of a simple group {lean}`H` has
composition length {lean}`Nat.card ι`. The simple group need not be assumed finite: for nonempty
{lean}`ι` it embeds in the finite group as the constant functions. -/
theorem compositionLength_eq_of_mulEquiv_fun {ι : Type*} [Finite ι] [IsSimpleGroup H]
    (e : G ≃* (ι → H)) : compositionLength G = Nat.card ι := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · rw [Nat.card_of_isEmpty, compositionLength_eq_zero_iff]
    exact e.toEquiv.subsingleton
  · have : Finite H := Finite.of_injective (fun x ↦ e.symm fun _ ↦ x) fun x y h ↦
      congr_fun (e.symm.injective h) i
    rw [compositionLength_congr e, compositionLength_fun_of_isSimpleGroup]

end TauCeti
