/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.RepresentationTheory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending eigenvalue characters of a representation

For a representation $`\rho` of a group $`G` on a $`k`-module $`V` over a commutative semiring $`k`
and $`v : V`, the elements of $`G` acting on $`v` by a unit scalar form a subgroup
{forward}`Representation.eigenSubgroup` of $`\rho` and $`v`. Over a field $`k`, $`g` lies in
{forward}`Representation.eigenSubgroup` of $`\rho` and $`v` iff
$`\exists c \in k,\ \rho(g)(v) = c \cdot v` (no nonzero or unit condition on the scalar is needed).

When $`c \mapsto c \cdot v` is injective, the unique unit eigenvalue defines a linear character
{forward}`Representation.eigenCharacter` of $`\rho` and $`hv`, a monoid homomorphism from
{forward}`Representation.eigenSubgroup` of $`\rho` and $`v` to $`k^\times`. When $`G` is
commutative and $`k^x` is divisible ({name}`IsRootableBy` for $`k^\times` and $`\mathbb{N}`, e.g.
an algebraically closed field via
{name (scope := "TauCeti.FieldTheory.IsAlgClosed.Units")}`TauCeti.IsAlgClosed.unitsIsRootableByNat`),
Baer's criterion extends {forward (full := Representation.eigenCharacter)}`eigenCharacter` to a
global character $`\chi`, a monoid homomorphism from $`G` to $`k^\times`, agreeing with every unit
eigenvalue
({forward (full := Representation.exists_monoidHom_eq_of_apply_eq_smul)}`exists_monoidHom_eq_of_apply_eq_smul`)
and, over a field with $`v \ne 0`, with every scalar eigenvalue
({forward (full := Representation.exists_monoidHom_coe_eq_of_apply_eq_smul)}`exists_monoidHom_coe_eq_of_apply_eq_smul`).

## Main definitions

* {forward}`Representation.eigenSubgroup`, {forward}`Representation.eigenCharacter`

## Main results

* {forward}`Representation.apply_mul_eq_smul_of_apply_eq_smul`
* {forward}`Representation.mem_eigenSubgroup_iff`,
  {forward}`Representation.mem_eigenSubgroup_of_apply_eq`,
  {forward}`Representation.eigenSubgroup_comp`,
  {forward}`Representation.mem_eigenSubgroup_iff_exists_smul`
* {forward}`Representation.eigenCharacter_apply_smul`,
  {forward}`Representation.coe_eigenCharacter_eq_of_apply_eq_smul`,
  {forward}`Representation.eigenCharacter_eq_one_of_apply_eq`
* {forward}`Representation.exists_monoidHom_eq_of_apply_eq_smul`,
  {forward}`Representation.exists_monoidHom_coe_eq_of_apply_eq_smul`

## References

* I. Kaplansky, _Infinite Abelian Groups_, revised edition, University of Michigan Press, 1969,
  Theorem 2 (injectivity of divisible abelian groups).

## Provenance

Adapted and generalized from [New.exists\_character\_of\_eigenvalues][grh-lean-279] in
[src/Lib/GaloisRep/Main/AttachedRepresentations.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/Main/AttachedRepresentations.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe][grh-lean-commit], Apache 2.0,
Copyright 2026 Anthropic, PBC).

[grh-lean-279]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean#L279
[grh-lean-commit]: https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe
-/

public section

namespace Representation

/-- If {lean}`ρ g` and {lean}`ρ h` act on {lean}`v` by scalars {lean}`c` and {lean}`d`, then
{lean}`ρ (g * h)` acts on {lean}`v` by $`c \cdot d`. -/
theorem apply_mul_eq_smul_of_apply_eq_smul {k G V : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) {v : V} {g h : G} {c d : k}
    (hc : ρ g v = c • v) (hd : ρ h v = d • v) : ρ (g * h) v = (c * d) • v := by
  simp [mul_apply_eq_comp, hc, hd, smul_smul, mul_comm d c]

section EigenSubgroup

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- The subgroup of {lean}`G` consisting of elements that act on {lean}`v` by a unit scalar. -/
def eigenSubgroup (v : V) : Subgroup G where
  carrier := {g : G | ∃ c : kˣ, ρ g v = (c : k) • v}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, by simpa using ρ.apply_mul_eq_smul_of_apply_eq_smul hc hd⟩
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    calc
      ρ g⁻¹ v = ((c⁻¹ : kˣ) : k) • ρ g⁻¹ (ρ g v) := by
        rw [hc, ← map_smul, smul_smul, Units.inv_mul, one_smul]
      _ = ((c⁻¹ : kˣ) : k) • v := by rw [ρ.inv_self_apply]

/-- An element of {lean}`G` lies in {lean}`ρ.eigenSubgroup v` iff it acts on {lean}`v` by a unit
scalar. -/
@[simp]
theorem mem_eigenSubgroup_iff {v : V} {g : G} :
    g ∈ ρ.eigenSubgroup v ↔ ∃ c : kˣ, ρ g v = (c : k) • v :=
  Iff.rfl

/-- Any element fixing {lean}`v` lies in {lean}`ρ.eigenSubgroup v`. -/
theorem mem_eigenSubgroup_of_apply_eq {v : V} {g : G} (hg : ρ g v = v) : g ∈ ρ.eigenSubgroup v :=
  ⟨1, by simpa using hg⟩

/-- The {name}`eigenSubgroup` of a pulled-back representation is the preimage of
{name}`eigenSubgroup`. -/
@[simp]
theorem eigenSubgroup_comp {H : Type*} [Group H] (f : H →* G) (v : V) :
    eigenSubgroup (ρ.comp f) v = (ρ.eigenSubgroup v).comap f :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- The linear character on {lean}`ρ.eigenSubgroup v` sending each element to its unique unit
eigenvalue on {lean}`v`, assuming $`c \mapsto c \cdot v` is injective. -/
noncomputable def eigenCharacter {v : V} (hv : Function.Injective (· • v : k → V)) :
    ρ.eigenSubgroup v →* kˣ :=
  let c (g : ρ.eigenSubgroup v) : kˣ := Classical.choose g.property
  have hc (g : ρ.eigenSubgroup v) : ρ g v = (c g : k) • v := Classical.choose_spec g.property
  { toFun := c
    map_one' := Units.ext <| hv <| by simpa using (hc 1).symm
    map_mul' g h := Units.ext <| hv <| by
      simpa [← hc (g * h)] using ρ.apply_mul_eq_smul_of_apply_eq_smul (hc g) (hc h) }

/-- Every element of {lean}`ρ.eigenSubgroup v` acts on {lean}`v` through
{lean}`ρ.eigenCharacter hv`. -/
theorem eigenCharacter_apply_smul {v : V} (hv : Function.Injective (· • v : k → V))
    (g : ρ.eigenSubgroup v) : (ρ.eigenCharacter hv g : k) • v = ρ g v :=
  (Classical.choose_spec g.property).symm

/-- If $`g` lies in {forward}`Representation.eigenSubgroup` of $`\rho` and $`v` acts on {lean}`v` by
{lean}`c`, then {lean}`ρ.eigenCharacter hv g` equals {lean}`c`. -/
theorem coe_eigenCharacter_eq_of_apply_eq_smul {v : V} (hv : Function.Injective (· • v : k → V))
    {g : ρ.eigenSubgroup v} {c : k} (hc : ρ g v = c • v) : (ρ.eigenCharacter hv g : k) = c :=
  hv ((ρ.eigenCharacter_apply_smul hv g).trans hc)

/-- Any element fixing {lean}`v` lies in the kernel of {lean}`ρ.eigenCharacter hv`. -/
theorem eigenCharacter_eq_one_of_apply_eq {v : V} (hv : Function.Injective (· • v : k → V))
    {g : ρ.eigenSubgroup v} (hg : ρ g v = v) : ρ.eigenCharacter hv g = 1 :=
  Units.ext (ρ.coe_eigenCharacter_eq_of_apply_eq_smul hv (by simpa using hg))

end EigenSubgroup

/-- If {lean}`G` is commutative, $`k^x` is divisible ({lean}`IsRootableBy kˣ ℕ`), and
$`c \mapsto c \cdot v` is injective, some linear character $`\chi` of type {lean}`G →* kˣ` agrees
with every unit scalar by which {lean}`G` acts on {lean}`v`. -/
theorem exists_monoidHom_eq_of_apply_eq_smul {k G V : Type*} [CommSemiring k] [CommGroup G]
    [AddCommMonoid V] [Module k V] [IsRootableBy kˣ ℕ] (ρ : Representation k G V) {v : V}
    (hv : Function.Injective (· • v : k → V)) :
    ∃ χ : G →* kˣ, ∀ (g : G) (c : kˣ), ρ g v = (c : k) • v → χ g = c := by
  obtain ⟨χ, hχ⟩ := ((ρ.eigenSubgroup v).subtype.exists_comp_eq_iff_ker_le_ker_of_isRootableBy
    (ρ.eigenCharacter hv)).mpr (by simp)
  exact ⟨χ, fun g c hc ↦ (DFunLike.congr_fun hχ ⟨g, ⟨c, hc⟩⟩).trans
    (Units.ext (ρ.coe_eigenCharacter_eq_of_apply_eq_smul hv hc))⟩

section Field

variable {k G V : Type*} [Field k] [AddCommMonoid V] [Module k V]

/-- Over a field, {lean}`g ∈ ρ.eigenSubgroup v` iff $`\rho g v = c \cdot v` for some scalar $`c : k`
(no unit or nonzero condition is needed; for $`v = 0` both sides always hold). -/
theorem mem_eigenSubgroup_iff_exists_smul [Group G] (ρ : Representation k G V) {v : V} {g : G} :
    g ∈ ρ.eigenSubgroup v ↔ ∃ c : k, ρ g v = c • v := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  by_cases hv : v = 0
  · exact ⟨1, by simp [hv]⟩
  · refine ⟨Units.mk0 c ?_, hc⟩
    rintro rfl
    exact ρ.apply_ne_zero g hv (hc.trans (zero_smul k v))

/-- Over a field {lean}`k` with divisible unit group ({lean}`IsRootableBy kˣ ℕ`), for a commutative
group {lean}`G` and $`v \ne 0`, some linear character $`\chi` of type {lean}`G →* kˣ` agrees with
every scalar eigenvalue of {lean}`G` on {lean}`v`. -/
theorem exists_monoidHom_coe_eq_of_apply_eq_smul [CommGroup G] [IsRootableBy kˣ ℕ]
    (ρ : Representation k G V) {v : V} (hv : v ≠ 0) :
    ∃ χ : G →* kˣ, ∀ (g : G) (c : k), ρ g v = c • v → (χ g : k) = c := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  obtain ⟨χ, hχ⟩ := ρ.exists_monoidHom_eq_of_apply_eq_smul (smul_left_injective k hv)
  refine ⟨χ, fun g c hc ↦ ?_⟩
  obtain ⟨u, hu⟩ := ρ.mem_eigenSubgroup_iff_exists_smul.mpr ⟨c, hc⟩
  rw [hχ g u hu, smul_left_injective k hv (hu.symm.trans hc)]

end Field

end Representation
