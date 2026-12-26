/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.Ideal.Span
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral sign representation of $`\mathbb{Z}`

The integral sign representation {forward}`TauCeti.intSignRep` of the infinite cyclic group
{lean}`Multiplicative ℤ`, in which $`n` acts on $`\mathbb{Z}` by $`(-1)^n`. For its generator $`T`,
the map $`T - 𝟙` is multiplication by $`-2`, so it has range $`2\mathbb{Z}`; dually, precomposition
with $`T - 𝟙` is multiplication by $`-2` on $`\operatorname{Hom}(\mathbb{Z}, \mathbb{Z})`, whose
range corresponds to $`2\mathbb{Z}` under evaluation at $`1`.

## Main definitions

* {forward}`TauCeti.intSignRep`: the integral sign representation of $`\mathbb{Z}`.

## Main results

* {forward}`TauCeti.intSignRep_ρ_ofAdd_one`: the generator acts by $`-1`.
* {forward}`TauCeti.intSignRep_ρ_ofAdd_one_sub_id_apply`: $`T - 𝟙` is multiplication by $`-2`.
* {forward}`TauCeti.range_intSignRep_ρ_ofAdd_one_sub_id`: $`T - 𝟙` has range $`2\mathbb{Z}`.
* {forward}`TauCeti.lcomp_intSignRep_ρ_ofAdd_one_sub_id_apply`: precomposition with $`T - 𝟙` is
  multiplication by $`-2` on $`\operatorname{Hom}(\mathbb{Z}, \mathbb{Z})`.
* {forward}`TauCeti.map_range_lcomp_intSignRep_ρ_ofAdd_one_sub_id`: the range of precomposition with
  $`T - 𝟙` corresponds to $`2\mathbb{Z}` under the evaluation isomorphism
  $`\operatorname{Hom}(\mathbb{Z}, \mathbb{Z}) \simeq \mathbb{Z}`.
-/

public section

noncomputable section

namespace TauCeti

/-- The integral sign representation of $`\mathbb{Z}`, in which $`n` acts on $`\mathbb{Z}` by
$`(-1)^n`. Its local system on the circle is the rank-one integral system of monodromy $`-1`. -/
abbrev intSignRep : Rep ℤ (Multiplicative ℤ) :=
  Rep.of ((Units.coeHom (Module.End ℤ ℤ)).comp (zpowersHom (Module.End ℤ ℤ)ˣ (-1)))

/-- In the sign representation, {lean}`n` acts by $`(-1)^n`. -/
theorem intSignRep_ρ_apply (n : Multiplicative ℤ) :
    intSignRep.ρ n = ↑((-1 : (Module.End ℤ ℤ)ˣ) ^ n.toAdd) :=
  rfl

/-- The generator of $`\mathbb{Z}` acts by $`-1` in the sign representation. -/
theorem intSignRep_ρ_ofAdd_one : intSignRep.ρ (Multiplicative.ofAdd 1) = -1 := by
  simp [intSignRep]

/-- In the sign representation, $`T - 𝟙` acts as multiplication by $`-2`. -/
theorem intSignRep_ρ_ofAdd_one_sub_id_apply (x : ℤ) :
    (intSignRep.ρ (Multiplicative.ofAdd 1) - LinearMap.id : Module.End ℤ ℤ) x = -2 * x := by
  rw [intSignRep_ρ_ofAdd_one]
  simp
  ring

/-- In the sign representation, $`T - 𝟙 = -2` has range $`2\mathbb{Z}`. -/
theorem range_intSignRep_ρ_ofAdd_one_sub_id :
    LinearMap.range (intSignRep.ρ (Multiplicative.ofAdd 1) - LinearMap.id) =
      Ideal.span {2} := by
  ext x
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  constructor <;> rintro ⟨y, rfl⟩ <;>
    exact ⟨-y, by rw [intSignRep_ρ_ofAdd_one_sub_id_apply]; ring⟩

/-- In the sign representation, precomposition with $`T - 𝟙` is multiplication by $`-2` on
$`\operatorname{Hom}(\mathbb{Z}, \mathbb{Z})`. -/
theorem lcomp_intSignRep_ρ_ofAdd_one_sub_id_apply (φ : ℤ →ₗ[ℤ] ℤ) :
    LinearMap.lcomp ℤ ℤ (intSignRep.ρ (Multiplicative.ofAdd 1) - LinearMap.id) φ = -2 • φ := by
  ext
  simpa [intSignRep_ρ_ofAdd_one_sub_id_apply] using φ.map_smul (2 : ℤ) 1

/-- In the sign representation, the maps $`\varphi \circ (T - 𝟙)` correspond to $`2\mathbb{Z}` under
the evaluation isomorphism $`\operatorname{Hom}(\mathbb{Z}, \mathbb{Z}) \simeq \mathbb{Z}`. -/
theorem map_range_lcomp_intSignRep_ρ_ofAdd_one_sub_id :
    (LinearMap.range (LinearMap.lcomp ℤ ℤ
        (intSignRep.ρ (Multiplicative.ofAdd 1) - LinearMap.id))).map
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ : (ℤ →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ) = Ideal.span {(2 : ℤ)} := by
  ext x
  rw [Submodule.mem_map, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨-φ 1, by simp⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨-y • LinearMap.id, rfl⟩, by simp⟩

end TauCeti
