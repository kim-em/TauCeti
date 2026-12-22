/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# The value group of a composite of monoid-with-zero homomorphisms

For monoid-with-zero homomorphisms $`f` from $`M` to $`G` and $`g` from $`G` to $`H` such that $`g`
reflects units ({name}`IsLocalHom` of $`g`), the value group of $`g \circ f` is the image of the
value group of $`f` under the monoid homomorphism $`G^\times \to H^\times` induced by $`g`. Every
$`g` from a group with zero to a nontrivial monoid with zero reflects units. For instance, for
valuations $`v` and $`w = g \circ v` with $`w` coarser than $`v`, the value group of $`w` is the
image of the value group of $`v`.

This complements {module -checked}`TauCeti.Algebra.GroupWithZero.Range`.

## Main results

* {forward}`MonoidWithZeroHom.valueGroup_comp`: the value group of $`g \circ f` is the
  image of the value group of $`f` under {name}`Units.map` of $`g`.
-/

public section

namespace MonoidWithZeroHom

variable {M G H : Type*} [MonoidWithZero M] [MonoidWithZero G] [MonoidWithZero H]

/-- For {lean}`g` reflecting units, the value group of {lean}`g.comp f` is the image of the value
group of {lean}`f` under the map {lean}`Gˣ →* Hˣ` induced by {lean}`g`. -/
theorem valueGroup_comp (g : G →*₀ H) [IsLocalHom g] (f : M →*₀ G) :
    (g.comp f).valueGroup = f.valueGroup.map (Units.map (g : G →* H)) := by
  rw [valueGroup_def, valueGroup_def, MonoidHom.map_closure]
  congr 1
  ext δ
  simp only [Set.mem_image, SetLike.mem_coe, mem_valueMonoid_iff, Set.mem_preimage,
    Set.mem_range, comp_apply]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨u, hu⟩ := IsUnit.of_map g (f m) (hm ▸ δ.isUnit)
    exact ⟨u, ⟨m, hu.symm⟩, Units.ext (by simpa [hu] using hm)⟩
  · rintro ⟨γ, ⟨m, hm⟩, rfl⟩
    exact ⟨m, by simp [hm]⟩

end MonoidWithZeroHom
