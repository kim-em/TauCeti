/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Projection
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RingTheory.Idempotents.Jacobson
import scripts.DocRoles

set_option doc.verso true

/-!
# The Brauer projection at a normal $`p`-subgroup

Let $`k` be a field of characteristic $`p`, $`G` a finite group and $`Q` a normal $`p`-subgroup of
$`G`. A nonzero idempotent of $`k[G]` fixed by conjugation by $`Q` has nonzero Brauer projection at
$`Q`. This is the step of Webb, Corollary 12.3.4, pp. 236–237, that does not involve blocks.

* $`Q` acts trivially on every irreducible representation $`\rho` of $`G`
  ({name}`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`). So for $`z \in k[G]` fixed by
  conjugation by $`Q`, $`\rho(z) = \sum_g z_g \rho(g)` is a sum of a function constant on the orbits
  of $`Q` acting on $`G` by conjugation; the orbits have $`p`-power size, and the sum is the sum
  over the fixed points $`C_G(Q)`. If $`\operatorname{Br}_Q(z) = 0`, the coefficients of $`z` vanish
  there and $`\rho(z) = 0` ({forward}`TauCeti.asAlgebraHom_eq_zero_of_brauerProjection_eq_zero`).
* An idempotent $`e` of $`k[G]` acting as $`0` on every simple module lies in every maximal left
  ideal, hence in the Jacobson radical, and so is $`0`
  ({name}`IsIdempotentElem.eq_zero_of_mem_jacobson`). Thus a nonzero $`Q`-invariant idempotent $`e`
  has $`\operatorname{Br}_Q(e) \ne 0`
  ({forward}`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`).

## Main results

* {forward}`TauCeti.asAlgebraHom_eq_zero_of_brauerProjection_eq_zero`: an element of $`k[G]^Q` with
  $`\operatorname{Br}_Q(z) = 0` acts as $`0` on every irreducible representation.
* {forward}`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`: a nonzero idempotent of
  $`k[G]^Q` has nonzero Brauer projection at $`Q`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, Corollary 12.3.4, pp. 236–237.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {Q : Subgroup G} [Q.Normal]

/-- *An element with vanishing Brauer projection at a normal {lean}`p`-subgroup acts as zero on
every irreducible representation.* Let {lean}`Q` be a normal {lean}`p`-subgroup of a finite group
{lean}`G` and {lean}`k` a field of characteristic {lean}`p`. If $`z \in k[G]` is fixed by
conjugation by {lean}`Q` and $`\operatorname{Br}_Q(z) = 0`, then {lean}`z` acts as $`0` on every
irreducible representation of {lean}`G`. -/
theorem asAlgebraHom_eq_zero_of_brauerProjection_eq_zero (hQ : IsPGroup p Q)
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : Representation.IsIrreducible ρ)
    {z : MonoidAlgebra k G} (hz : z ∈ conjInvariants k Q) (hBr : brauerProjection Q z = 0) :
    ρ.asAlgebraHom z = 0 := by
  classical
  have := Fintype.ofFinite G
  have htriv := hρ.comp_eq_trivial_of_isPGroup p Q hQ
  have hq (g : G) (hg : g ∈ Q) : ρ g = 1 := by
    ext v
    simpa [Representation.trivial_apply] using congrArg (fun σ => σ ⟨g, hg⟩ v) htriv
  rw [ρ.asAlgebraHom_eq_sum z,
    IsPGroup.sum_eq_sum_centralizer_of_nsmul_eq_zero hQ (fun x => ?_) _ fun q hqQ a => ?_]
  · refine Finset.sum_eq_zero fun g hg => ?_
    rw [(brauerProjection_eq_zero_iff.1 hBr) g (Finset.mem_filter.1 hg).2, zero_smul]
  · rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  · simp [(mem_conjInvariants_iff_coeff.1 hz) q hqQ a, hq q hqQ, hq q⁻¹ (Q.inv_mem hqQ)]

/-- *A nonzero idempotent fixed by a normal {lean}`p`-subgroup has nonzero Brauer projection there.*
Let {lean}`Q` be a normal {lean}`p`-subgroup of a finite group {lean}`G` and {lean}`k` a field of
characteristic {lean}`p`. If $`e \in k[G]^Q` is a nonzero idempotent, then
$`\operatorname{Br}_Q(e) \ne 0`. -/
theorem brauerProjection_ne_zero_of_isPGroup_of_normal (hQ : IsPGroup p Q)
    {e : MonoidAlgebra k G} (he : e ∈ conjInvariants k Q) (hidem : IsIdempotentElem e)
    (hne : e ≠ 0) : brauerProjection Q e ≠ 0 := by
  intro hBr
  -- `e` lies in every maximal left ideal `m`: it acts as `0` on the simple module `k[G] ⧸ m`.
  have hmem (m : Ideal (MonoidAlgebra k G)) (hm : m.IsMaximal) : e ∈ m := by
    have : IsSimpleModule (MonoidAlgebra k G) (MonoidAlgebra k G ⧸ m) :=
      isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hm)
    have hρ := (Representation.isIrreducible_ofModule'_iff
      (k := k) (G := G) (MonoidAlgebra k G ⧸ m)).2 this
    have h0 := congrArg (fun f => f (Submodule.Quotient.mk 1))
      (asAlgebraHom_eq_zero_of_brauerProjection_eq_zero hQ hρ he hBr)
    simp only [Representation.asAlgebraHom_ofModule'_apply, LinearMap.zero_apply,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  -- So `e` is an idempotent in the Jacobson radical, hence `0`.
  exact hne (hidem.eq_zero_of_mem_jacobson (by
    rw [Ring.jacobson_eq_sInf_isMaximal]; exact Submodule.mem_sInf.2 hmem))

end TauCeti
