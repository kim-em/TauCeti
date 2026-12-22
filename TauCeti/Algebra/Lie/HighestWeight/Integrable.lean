/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Integrability
public import TauCeti.Algebra.Lie.Sl2.WeightString
public import TauCeti.Algebra.Lie.Submodule.LocallyFinite
import Mathlib.RingTheory.Finiteness.Nilpotent
import scripts.DocRoles

set_option doc.verso true

/-!
# An irreducible highest weight module of dominant integral weight is integrable

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field of
characteristic zero, let $`H` be a splitting Cartan subalgebra, let $`b` be a base of its root
system and let $`M` be an irreducible $`L`-module carrying a highest weight vector $`v` of weight
$`\mathit{lam}`. This file proves that when $`\mathit{lam}` is integral along a simple root
$`\alpha_i` the module $`M` is *integrable* in that direction:

* both root vectors of $`\alpha_i` act *locally nilpotently* on the whole of $`M`, and
* every vector of $`M` lies in a *finitely generated* subspace stable under the $`sl_2` triple of
  $`\alpha_i`, so that $`M` is a locally finite module over that triple.

Integrability is the property that turns the weight cone $`\mathit{lam} - Q^+` of
{module}`TauCeti.Algebra.Lie.HighestWeight.Module` into a _finite_ set: only for an integrable
module is the set of weights stable under the Weyl group, and it is that stability, together with
the cone, which bounds the weights and eventually makes $`L(\mathit{lam})` finite-dimensional.

## The argument

Both statements have the same shape. The condition in question — being annihilated by a power of a
fixed element, or lying in a finitely generated subspace stable under a fixed set of elements —
holds on a Lie submodule of $`M`, by {module}`TauCeti.Algebra.Lie.Submodule.LocallyFinite`; an
irreducible module is therefore either everywhere or nowhere in that condition, and the highest
weight vector settles which.

* For a *positive* root vector $`e` nothing is needed beyond the definition of a highest weight
  vector: $`e` annihilates $`v` outright. The relevant Lie submodule contains $`v`, hence is
  $`\top`.
* For the *simple lowering* vector $`f_i` the input is the integrability relation of
  {module}`TauCeti.Algebra.Lie.HighestWeight.Integrability`: in an irreducible highest weight module
  $`f_i^{n + 1} v = 0`, where $`n = \mathit{lam}(\alpha_i^\vee)`.
* Local finiteness uses finite-dimensionality of $`L` and the explicit stable weight-string
  submodule {name}`TauCeti.weightStringSubmodule`; the integrability relation truncates its
  generating string to $`v, f_i v, \ldots, f_i^n v`, so its underlying submodule is finitely
  generated.

The local-nilpotence results also need {name (full := LieAlgebra.ad)}`ad` of the root vector to be
nilpotent, which is Mathlib's {name}`LieAlgebra.isNilpotent_ad_of_mem_rootSpace`: a root vector
moves the root spaces of $`L` by a nonzero root, and $`L` has only finitely many. The
local-finiteness result does not use this hypothesis.

## Main results

* {forward}`TauCeti.exists_pow_toEnd_eq_zero_of_mem_posRoots`: every positive root vector acts
  locally nilpotently on an irreducible highest weight module.
* {forward}`TauCeti.exists_pow_toEnd_eq_zero_of_mem_rootSpace_neg`: so does every lowering vector of
  a simple root along which the highest weight is integral, and
  {forward}`TauCeti.exists_pow_toEnd_eq_zero_of_mem_rootSpace_neg_of_isDominantIntegral` reads that
  off dominance.
* {forward}`TauCeti.locallyFiniteSubmodule_eq_top_of_isSl2Triple`: *integrability*, that every
  vector of the module lies in a finitely generated subspace stable under the $`sl_2` triple of such
  a simple root.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §21.2.
* V. G. Kac, _Infinite Dimensional Lie Algebras_, 3rd ed., §3.6.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}

/-! ### Local nilpotence of the root vectors -/

/-- *A positive root vector acts locally nilpotently.* On an irreducible module carrying a
highest weight vector, every element of a positive root space is annihilated on every vector by
one of its powers.

The positive root spaces annihilate the highest weight vector itself, and {name}`ad` of a root
vector is nilpotent, so the locally nilpotent vectors form a nonzero Lie submodule. -/
theorem exists_pow_toEnd_eq_zero_of_mem_posRoots [LieModule.IsIrreducible K L M]
    (hv : IsHighestWeightVector b lam v) {i : H.root}
    (hi : i ∈ posRoots (IsKilling.rootSystem H) b)
    {e : L} (he : e ∈ rootSpace H ((i : Weight K H L) : H → K)) (m : M) :
    ∃ k : ℕ, ((toEnd K L M e) ^ k) m = 0 := by
  have hα : (i : Weight K H L).IsNonZero := H.isNonZero_coe_root i
  have had : IsNilpotent (ad K L e) :=
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (χ := ⇑(i : Weight K H L)) hα he
  refine exists_pow_toEnd_eq_zero_of_isIrreducible
    (Module.End.isNilpotent_iff_of_finite.mp had) hv.ne_zero (k₀ := 1) ?_ m
  rw [pow_one]
  exact hv.lie_eq_zero_of_mem_rootSpace hi he

/-- *The lowering vector of a simple root acts locally nilpotently.* If the highest weight
{lean}`lam` of an irreducible highest weight module takes the natural value {lean}`n` on the coroot
of a simple root $`\alpha_i`, then every element of the $`-\alpha_i` root space is annihilated on
every vector by one of its powers.

The integrability relation
{name}`TauCeti.pow_toEnd_eq_zero_of_isHighestWeightVector_of_isIrreducible` makes $`f_i^{n + 1}`
annihilate the highest weight vector, and the locally nilpotent vectors form a Lie submodule. -/
theorem exists_pow_toEnd_eq_zero_of_mem_rootSpace_neg [LieModule.IsIrreducible K L M]
    (hv : IsHighestWeightVector b lam v) {i : H.root} (hi : i ∈ b.support) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K))
    {f : L} (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (m : M) :
    ∃ k : ℕ, ((toEnd K L M f) ^ k) m = 0 := by
  have hα : (i : Weight K H L).IsNonZero := H.isNonZero_coe_root i
  have had : IsNilpotent (ad K L f) :=
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (χ := ⇑(-(i : Weight K H L))) hα.neg hf
  exact exists_pow_toEnd_eq_zero_of_isIrreducible
    (Module.End.isNilpotent_iff_of_finite.mp had) hv.ne_zero
    (pow_toEnd_eq_zero_of_isHighestWeightVector_of_isIrreducible hv hi hn hf) m

/-- *Local nilpotence of a lowering vector, from dominance.* A dominant integral highest weight
is integral along every simple root, so each simple lowering vector acts locally nilpotently on an
irreducible highest weight module of that weight. The positive-root half is
{name}`TauCeti.exists_pow_toEnd_eq_zero_of_mem_posRoots`. -/
theorem exists_pow_toEnd_eq_zero_of_mem_rootSpace_neg_of_isDominantIntegral
    [LieModule.IsIrreducible K L M]
    (hv : IsHighestWeightVector b lam v) (hlam : IsDominantIntegral b lam) {i : H.root}
    (hi : i ∈ b.support)
    {f : L} (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (m : M) :
    ∃ k : ℕ, ((toEnd K L M f) ^ k) m = 0 := by
  obtain ⟨n, hn⟩ := isDominantIntegral_iff.mp hlam i hi
  exact exists_pow_toEnd_eq_zero_of_mem_rootSpace_neg hv hi hn hf m

/-! ### Local finiteness over the $`sl_2` triple of a simple root -/

/-- *Integrability of an irreducible highest weight module along a simple root.* Let {lean}`M` be
irreducible with a highest weight vector {lean}`v` of weight {lean}`lam`, let $`\alpha_i` be a
simple root and suppose $`\mathit{lam}(\alpha_i^\vee) = n` is a natural number. Then {lean}`M` is a
locally finite module over the $`sl_2` triple of $`\alpha_i`: every vector lies in a finitely
generated subspace stable under that triple.

The witness for {lean}`v` itself is the span of $`v, f_i v, \ldots, f_i^n v`: the ladder lemmas of
Mathlib's Sl2 file keep $`h_i` and $`e_i` inside it, and $`f_i` walks along it and off its end
into $`0`, by the integrability relation. Local finiteness holds on a Lie submodule, so
irreducibility spreads it from {lean}`v` to all of {lean}`M`. -/
theorem locallyFiniteSubmodule_eq_top_of_isSl2Triple [LieModule.IsIrreducible K L M]
    (hv : IsHighestWeightVector b lam v) {i : H.root} (hi : i ∈ b.support) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K)) {h₀ e₀ f₀ : L}
    (t : IsSl2Triple h₀ e₀ f₀) (he₀ : e₀ ∈ rootSpace H ((i : Weight K H L) : H → K))
    (hf₀ : f₀ ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) :
    locallyFiniteSubmodule K M (t.toLieSubalgebra K : Set L) = ⊤ := by
  have hP := hv.hasPrimitiveVectorWith (support_subset_posRoots (IsKilling.rootSystem H) b hi) t
    he₀ hf₀
  rw [hn] at hP
  have hzero : ((toEnd K L M f₀) ^ (n + 1)) v = 0 :=
    pow_toEnd_eq_zero_of_isHighestWeightVector_of_isIrreducible hv hi hn hf₀
  -- Reuse the stable weight-string submodule; `hzero` truncates its generators to a finite set.
  set N₀ : Submodule K M := (weightStringSubmodule hP).toSubmodule with hN₀
  have hspan : N₀ =
      Submodule.span K (Set.range fun k : Fin (n + 1) => ((toEnd K L M f₀) ^ (k : ℕ)) v) := by
    rw [hN₀, weightStringSubmodule_toSubmodule]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k < n + 1
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      · have hkzero := Module.End.pow_map_zero_of_le (Nat.le_of_not_gt hk) hzero
        dsimp only
        rw [hkzero]
        exact Submodule.zero_mem _
    · rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨(k : ℕ), rfl⟩
  have hfgN₀ : N₀.FG := hspan.symm ▸ Submodule.fg_span (Set.finite_range _)
  have hst : ∀ x ∈ (t.toLieSubalgebra K : Set L), ∀ u ∈ N₀, ⁅x, u⁆ ∈ N₀ := by
    intro x hx u hu
    rw [hN₀] at hu ⊢
    exact (weightStringSubmodule hP).lie_mem (x := ⟨x, hx⟩) hu
  -- irreducibility spreads local finiteness from `v` to all of `M`
  have hvN₀ : v ∈ N₀ := by
    rw [hN₀]
    exact mem_weightStringSubmodule hP
  exact locallyFiniteSubmodule_eq_top_of_isIrreducible hfgN₀ hst hv.ne_zero hvN₀

end TauCeti
