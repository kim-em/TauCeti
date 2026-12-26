/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Charpoly
import scripts.DocRoles

set_option doc.verso true

/-!
# Representations in which a scalar is a product of commutators

Let $`\rho` be a representation of a group $`G` on a vector space $`V` over a field $`k`, and
suppose that some element $`z` of the commutator subgroup of $`G` acts by a scalar $`\zeta`. The
determinant of the action on a subrepresentation $`\sigma` is a homomorphism from $`G` to the
abelian group $`k^x`, so it is trivial on $`z`; on the other hand $`z` acts on $`\sigma` by
$`\zeta`, whose determinant is $`\zeta^{\dim \sigma}`. Hence $`\zeta^{\dim \sigma} = 1` for every
subrepresentation $`\sigma`.

If moreover $`\zeta` is a primitive $`n`-th root of unity with $`n = \dim V`, then every nonzero
subrepresentation has dimension divisible by $`n`, hence equal to $`n`, so $`\rho` is irreducible.
This is the linear-algebra core of the fact that the twisted relation
$`[A_1,B_1]\cdots[A_g,B_g] = \zeta \cdot 1` in $`\operatorname{SU}(r)`, with $`\zeta` a primitive
$`r`-th root of unity, admits no proper invariant subspaces: in the language of gauge theory, a
projectively flat connection of coprime rank and degree has no parallel subbundles
(Wehrheim–Woodward, *Floer field theory for coprime rank and degree*, proof of Theorem 3.3.3).

## Main results

* {forward}`Subrepresentation.pow_finrank_eq_one_of_mem_commutator`: if an element of the commutator
  subgroup acts by $`\zeta`, then $`\zeta^{\dim \sigma} = 1` for every subrepresentation $`\sigma`.
* {forward}`Representation.isIrreducible_of_mem_commutator`: if moreover $`\zeta` is a primitive
  $`(\dim V)`-th root of unity and $`V \ne 0`, the representation is irreducible.
-/

public section

open Module

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

namespace Subrepresentation

/-- *A scalar in the commutator subgroup is a root of unity of order dividing the dimension of every
subrepresentation.* If {lean}`z` lies in the commutator subgroup of {lean}`G` and acts by the scalar
{lean}`ζ`, then $`\zeta^{\dim \sigma} = 1` for every subrepresentation {lean}`σ`: the determinant of
the action on {lean}`σ` is a homomorphism to the abelian group $`k^x`, so it is $`1` on {lean}`z`,
while {lean}`z` acts on {lean}`σ` by {lean}`ζ`. -/
theorem pow_finrank_eq_one_of_mem_commutator (σ : Subrepresentation ρ) {z : G}
    (hz : z ∈ commutator G) {ζ : k} (hzζ : ρ z = ζ • 1) :
    ζ ^ finrank k σ.toSubmodule = 1 := by
  have hdet := Group.Abelianization.commutator_le_ker σ.toRepresentation.detChar hz
  rw [MonoidHom.mem_ker, Units.ext_iff] at hdet
  have hσ : σ.toRepresentation z = ζ • 1 := by
    ext v
    simp [toRepresentation_apply, hzζ]
  simpa [hσ] using hdet

end Subrepresentation

namespace Representation

/-- *Irreducibility from a primitive root of unity in the commutator subgroup.* Let {lean}`V` be a
nonzero finite-dimensional representation of {lean}`G`, and suppose an element of the commutator
subgroup of {lean}`G` acts by a primitive $`(\dim V)`-th root of unity {lean}`ζ`. Then {lean}`V` is
irreducible: by {name}`Subrepresentation.pow_finrank_eq_one_of_mem_commutator` every nonzero
subrepresentation has dimension divisible by $`\dim V`, so it is all of {lean}`V`. No hypothesis on
the field is needed. -/
theorem isIrreducible_of_mem_commutator [FiniteDimensional k V] [Nontrivial V] {z : G}
    (hz : z ∈ commutator G) {ζ : k} (hζ : IsPrimitiveRoot ζ (finrank k V))
    (hzζ : ρ z = ζ • 1) : ρ.IsIrreducible where
  toNontrivial := inferInstance
  eq_bot_or_eq_top σ := by
    refine or_iff_not_imp_left.2 fun hσ ↦ Subrepresentation.toSubmodule_injective ?_
    have hpos : 0 < finrank k σ.toSubmodule := by
      refine Nat.pos_of_ne_zero fun h ↦ hσ (Subrepresentation.toSubmodule_injective ?_)
      rwa [Submodule.finrank_eq_zero] at h
    have hdvd := (hζ.pow_eq_one_iff_dvd _).1 (σ.pow_finrank_eq_one_of_mem_commutator hz hzζ)
    exact Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (Nat.le_of_dvd hpos hdvd))

end Representation
