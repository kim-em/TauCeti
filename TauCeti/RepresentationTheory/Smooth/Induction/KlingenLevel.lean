/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.KlingenLevel
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.SymplecticSimilitude
-- Non-public, used only in the proofs: the maximal ideal of `ℤ_p` is open, and reduction modulo `p`
-- is a local homomorphism.
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# Klingen invariants of representations induced from the Borel subgroup of
{forward_lean (ns := TauCeti.GSp)}`GSp`

Let $`\mathcal{O}` be a valuation ring with field of fractions $`K`, and $`f`, a ring homomorphism
from $`\mathcal{O}` to $`F`, which is a local homomorphism to a field, for instance
$`\mathbb{Z}_p \to \mathbb{F}_p`. Let $`B` be the Borel subgroup of
$`\operatorname{GSp}(l \oplus l)` ({name}`TauCeti.GSp.borel`) and $`\Pi(f)` the Klingen level
({name}`TauCeti.GSp.klingenLevel`), the similitudes over $`\mathcal{O}` whose reduction along $`f`
stabilises the line of a basis vector $`e_i`.

Let $`\sigma` be a representation of $`B(K)` on a free module $`W`, trivial on the matrices in
$`B(K)` that come from $`\operatorname{GSp}(l \oplus l, \mathcal{O})`. The double coset space
$`B(K) \backslash \operatorname{GSp}(l \oplus l, K) / \Pi(f)` has $`2g` elements, where $`g` is the
number of elements of $`l`, and they are represented by matrices over $`\mathcal{O}`
({name}`TauCeti.GSp.bijective_mk_borel_map_klingenLevel`). So evaluation at the representatives
identifies the $`\Pi(f)`-invariants of the representation coinduced from $`\sigma` with $`2g` copies
of $`W`. If $`\Pi(f)` is open in $`\operatorname{GSp}(l \oplus l, K)`, these invariants are smooth
vectors, and the smooth induction of $`\sigma` has the same $`\Pi(f)`-invariants.

For $`K = \mathbb{Q}_p`, $`f` the reduction modulo $`p` and $`\sigma` an unramified character of the
diagonal torus, the Klingen invariants have dimension $`2g`. For
$`\operatorname{GSp}_4(\mathbb{Q}_p)` the dimension is $`4`.

## Main results

* {forward}`TauCeti.GSp.finrank_invariants_coind_borel_klingenLevel`: the Klingen invariants of the
  representation coinduced from $`\sigma` have dimension $`2g \cdot \dim W`.
* {forward}`TauCeti.GSp.finrank_invariants_smoothVectors_coind_borel_klingenLevel`: the same for the
  smooth induction of $`\sigma`.
* {forward}`TauCeti.GSp.finrank_invariants_smoothVectors_coind_borelDiag_klingenLevel_toZMod`: for
  an unramified character of the diagonal torus over $`\mathbb{Q}_p`, the dimension is $`2g`.

## References

* V. Pilloni, _Higher coherent cohomology and $`p`-adic modular forms of singular weights_, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, Proposition 5.1.5.1, for
  $`\operatorname{GSp}_4(\mathbb{Q}_p)`.
-/

public section

open Matrix Module Representation Topology

namespace TauCeti

namespace GSp

variable {l : Type*} [Fintype l] [LinearOrder l] {A : Type*} [CommRing A]

section Coinduced

variable {𝒪 K W : Type*} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [AddCommGroup W] [Module A W]
  {σ : Representation A (borel l K) W}

/-- If {lean}`σ` is trivial on the elements of $`B(K)` that come from
$`\operatorname{GSp}(l \oplus l, \mathcal{O})`, then it is trivial on the elements of $`B(K)` whose
conjugate by the image of a similitude over {lean}`𝒪` comes from a subgroup {lean}`Γ` of
$`\operatorname{GSp}(l \oplus l, \mathcal{O})`. -/
private theorem apply_eq_one_of_conj_mem_map
    (hσ : ∀ b : borel l K, (b : GSp l K) ∈ (map l (algebraMap 𝒪 K)).range → σ b = 1)
    {Γ : Subgroup (GSp l 𝒪)} (γ : GSp l 𝒪) {b : borel l K}
    (hb : (map l (algebraMap 𝒪 K) γ)⁻¹ * b * map l (algebraMap 𝒪 K) γ ∈
      Γ.map (map l (algebraMap 𝒪 K))) :
    σ b = 1 := by
  have hγ : map l (algebraMap 𝒪 K) γ ∈ (map l (algebraMap 𝒪 K)).range := ⟨γ, rfl⟩
  exact hσ b <| (Subgroup.mul_mem_cancel_left _ (inv_mem hγ)).1
    ((Subgroup.mul_mem_cancel_right _ hγ).1 (Subgroup.map_le_range _ _ hb))

end Coinduced

section ValuationRing

variable [Nontrivial A] {𝒪 K F W : Type*} [CommRing 𝒪] [IsDomain 𝒪] [ValuationRing 𝒪] [Field K]
  [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [Field F] [AddCommGroup W] [Module A W] [Module.Free A W]

/-- *Klingen invariants of a representation coinduced from the Borel subgroup.* Let {lean}`𝒪` be a
valuation ring with field of fractions {lean}`K`, {lean}`f` a local homomorphism from {lean}`𝒪` to a
field, and {lean}`σ` a representation of the Borel subgroup over {lean}`K` on a free module
{lean}`W` over a nontrivial ring, trivial on the matrices that come from
$`\operatorname{GSp}(l \oplus l, \mathcal{O})`. The vectors of the representation coinduced from
{lean}`σ` that are invariant under the Klingen level $`\Pi(f)` have dimension $`2g \cdot \dim W`,
where $`g` is the number of elements of {lean}`l`. -/
theorem finrank_invariants_coind_borel_klingenLevel (f : 𝒪 →+* F) [IsLocalHom f] (i : l)
    (σ : Representation A (borel l K) W)
    (hσ : ∀ b : borel l K, (b : GSp l K) ∈ (map l (algebraMap 𝒪 K)).range → σ b = 1) :
    finrank A (invariants ((σ.coind (borel l K).subtype).comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)) =
        2 * Fintype.card l * finrank A W := by
  obtain ⟨w, -, hw⟩ := exists_bijective_mk_borel_map_klingenLevel (K := K) f i
  rw [σ.finrank_invariants_coind hw fun _ _ hb ↦ apply_eq_one_of_conj_mem_map hσ _ hb]
  simp [two_mul]

/-- *Klingen invariants of a smooth induction from the Borel subgroup.* Let {lean}`𝒪` be a valuation
ring whose field of fractions {lean}`K` is a topological ring, and let {lean}`f` be a local
homomorphism from {lean}`𝒪` to a field such that the image of the Klingen level $`\Pi(f)` is open in
$`\operatorname{GSp}(l \oplus l, K)`. Let {lean}`σ` be a representation of the Borel subgroup over
{lean}`K` on a free module {lean}`W` over a nontrivial ring, trivial on the matrices that come from
$`\operatorname{GSp}(l \oplus l, \mathcal{O})`. The vectors of the smooth induction of {lean}`σ`
that are invariant under $`\Pi(f)` have dimension $`2g \cdot \dim W`, where $`g` is the number of
elements of {lean}`l`. -/
theorem finrank_invariants_smoothVectors_coind_borel_klingenLevel [TopologicalSpace K]
    [IsTopologicalRing K] {f : 𝒪 →+* F} [IsLocalHom f] {i : l}
    (hopen : IsOpen ((klingenLevel l f i).map (map l (algebraMap 𝒪 K)) : Set (GSp l K)))
    (σ : Representation A (borel l K) W)
    (hσ : ∀ b : borel l K, (b : GSp l K) ∈ (map l (algebraMap 𝒪 K)).range → σ b = 1) :
    finrank A (invariants (V := (σ.coind (borel l K).subtype).smoothVectors.toSubmodule)
      ((σ.coind (borel l K).subtype).smoothVectors.toRepresentation.comp
        ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)) =
          2 * Fintype.card l * finrank A W := by
  rw [((σ.coind (borel l K).subtype).invariantsSmoothVectorsEquiv hopen).finrank_eq,
    finrank_invariants_coind_borel_klingenLevel f i σ hσ]

end ValuationRing

section Padic

variable [Nontrivial A] {p : ℕ} [Fact p.Prime]

/-- *Klingen invariants of an unramified principal series.* Let {lean}`χ` be a character of
$`l \oplus l \to \mathbb{Q}_p^x` with values in the units of a nontrivial commutative ring, trivial
on $`l \oplus l \to \mathbb{Z}_p^x`, seen as a character of the Borel subgroup of
$`\operatorname{GSp}(l \oplus l, \mathbb{Q}_p)` through the diagonal. The vectors of its smooth
induction that are invariant under the Klingen parahoric subgroup have dimension $`2g`, where $`g`
is the number of elements of {lean}`l`. -/
theorem finrank_invariants_smoothVectors_coind_borelDiag_klingenLevel_toZMod
    {χ : (l ⊕ l → ℚ_[p]ˣ) →* Aˣ}
    (hχ : ∀ u : l ⊕ l → ℤ_[p]ˣ, χ (fun j ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]) (u j)) = 1)
    (i : l) :
    letI σ := ofLinearCharacter (χ.comp (borelDiag l ℚ_[p]))
    finrank A (invariants (V := (σ.coind (borel l ℚ_[p]).subtype).smoothVectors.toSubmodule)
      ((σ.coind (borel l ℚ_[p]).subtype).smoothVectors.toRepresentation.comp
        ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
          (map l (algebraMap ℤ_[p] ℚ_[p]))).subtype)) = 2 * Fintype.card l := by
  have hcoe : IsOpenEmbedding (algebraMap ℤ_[p] ℚ_[p]) := PadicInt.isOpenEmbedding_coe
  have hker : IsOpen (RingHom.ker (PadicInt.toZMod (p := p)) : Set ℤ_[p]) := by
    rw [PadicInt.ker_toZMod]
    exact IsLocalRing.isOpen_maximalIdeal ℤ_[p]
  have hopen : IsOpen ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
      (map l (algebraMap ℤ_[p] ℚ_[p])) : Set (GSp l ℚ_[p])) := by
    rw [Subgroup.coe_map]
    exact (isOpenEmbedding_map hcoe).isOpenMap _ (isOpen_klingenLevel hker i)
  rw [finrank_invariants_smoothVectors_coind_borel_klingenLevel hopen _ fun b hb ↦
    (ofLinearCharacter_apply_eq_one_iff (χ.comp (borelDiag l ℚ_[p]))).2
      (map_borelDiag_eq_one_of_mem_range hcoe.injective hχ hb), finrank_self, mul_one]

end Padic

end GSp

end TauCeti
