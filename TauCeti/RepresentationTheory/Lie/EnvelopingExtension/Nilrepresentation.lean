/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Lie.EnvelopingExtension.Nilpotent
public import TauCeti.RepresentationTheory.Lie.CofiniteKernel
public import TauCeti.Algebra.Lie.UniversalEnveloping.CofiniteRefinement
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending nilrepresentations across split ideal extensions

Let $`\psi`, a Lie algebra homomorphism over $`K` from $`H` to the derivations {name}`LieDerivation`
of $`S`, define a split extension $`S \rtimes_{\psi} H` of Lie algebras over a field, with $`S`
finite-dimensional, and let $`\sigma` be a finite-dimensional representation of $`S`. This file
extends $`\sigma` to a finite-dimensional representation $`\rho` of $`S \rtimes_{\psi} H` that keeps
control of the kernel and of nilpotence on $`S`:

* every element of $`S` killed by $`\rho` is killed by $`\sigma`;
* an element of $`S` acts nilpotently under $`\rho` exactly when it does under $`\sigma`.

The construction works whenever every derivation $`\psi h` takes values in a Lie ideal $`N` of $`S`
that acts nilpotently under $`\sigma`. The kernel $`I` of the enveloping-algebra extension of
$`\sigma` is a cofinite two-sided ideal of $`U(S)`, and a power of the join of $`I` and
{name}`LieIdeal.envelopingIdeal` of $`N` refines it to a cofinite ideal $`J` stable under the lifted
derivations. The representation is then the multiplication-plus-derivation action
of $`S \rtimes_{\psi} H` on $`U(S) / J`.

Two choices of $`N` give the two cases of Fulton–Harris, Proposition E.5:

* in characteristic zero, every derivation of a solvable $`S` takes values in its nilradical, so a
  nilrepresentation of $`S` extends; the extension is again a nilrepresentation when the nilradical
  of $`S \rtimes_{\psi} H` lies in that of $`S`;
* in any characteristic, when $`S \rtimes_{\psi} H` is nilpotent, a representation of $`S` by
  nilpotent operators extends to one of $`S \rtimes_{\psi} H` by nilpotent operators.

Iterating these extensions along a flag of ideals is how a faithful nilrepresentation of the centre
grows into a representation of the whole Lie algebra in the proof of Ado's theorem.

Each theorem also has an internal form, for a Lie algebra $`L` with an ideal $`S` and a Lie
subalgebra $`H` whose underlying submodules are complementary. The internal statements mention no
equivalence $`L \simeq S \rtimes H`: they compose the extensions above with the inverse of the
recognition isomorphism {name}`LieIdeal.semiDirectSumEquiv`, which carries $`s : S`, viewed in $`L`,
to $`\operatorname{inl}(s)`.

## Main results

* {forward}`TauCeti.exists_semiDirectSum_rep_of_forall_mem`: the extension for derivations with
  values in a Lie ideal acting nilpotently.
* {forward}`TauCeti.exists_semiDirectSum_rep_of_isSolvable`: in characteristic zero, a
  nilrepresentation of a solvable ideal extends, and the extension is a nilrepresentation when the
  nilradical of the extension lies in that of the ideal.
* {forward}`TauCeti.exists_semiDirectSum_rep_of_isNilpotent`: on a nilpotent split extension, a
  representation by nilpotent operators extends to one by nilpotent operators.
* {forward}`LieIdeal.exists_rep_of_isCompl_of_forall_mem`,
  {forward}`LieIdeal.exists_rep_of_isCompl_of_isSolvable` and
  {forward}`LieIdeal.exists_rep_of_isCompl_of_isNilpotent`: the internal forms, building from a
  representation $`\sigma` of a complemented ideal $`S` of $`L` a representation of $`L` on a
  possibly different module, keeping the same control of the kernel and of nilpotence on $`S`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_, Appendix E, §E.2,
  Proposition E.5.
* S. Asgarli, [_Ado's Theorem_](https://personal.math.ubc.ca/~reichst/Ado%27s-Theorem.pdf),
  Proposition 2.
-/

public section

namespace TauCeti

open _root_.LieAlgebra

universe u v w x

attribute [local instance 100] LieRing.ofAssociativeRing

section External

variable {K : Type u} {S : Type v} {H : Type w} {V : Type x}
  [Field K] [LieRing S] [LieAlgebra K S] [FiniteDimensional K S]
  [LieRing H] [LieAlgebra K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ψ : H →ₗ⁅K⁆ LieDerivation K S S)

/-- The enveloping ideal behind the extensions in this file: a cofinite two-sided ideal of $`U(S)`,
stable under the lifted derivations $`\psi h`, contained in the kernel of the enveloping extension
of {lean}`σ`, and with the same nilpotent generators as {lean}`σ`. -/
private theorem exists_stable_envelopingIdeal (N : LieIdeal K S) (σ : S →ₗ⁅K⁆ Module.End K V)
    (hσ : ∀ s ∈ N, IsNilpotent (σ s)) (hψ : ∀ h s, ψ h s ∈ N) :
    ∃ (J : Ideal (UniversalEnvelopingAlgebra K S)) (_ : J.IsTwoSided)
      (_ : ∀ h : H, UniversalEnvelopingAlgebra.envelopingDerivation K S (ψ h) ∈
        stableDerivations K (J.restrictScalars K)),
      FiniteDimensional K (UniversalEnvelopingAlgebra K S ⧸ J) ∧
      J ≤ RingHom.ker (UniversalEnvelopingAlgebra.lift K σ :
        UniversalEnvelopingAlgebra K S →+* Module.End K V) ∧
      ∀ s, IsNilpotent (Ideal.Quotient.mk J (UniversalEnvelopingAlgebra.ι K s)) ↔
        IsNilpotent (σ s) := by
  let f := (UniversalEnvelopingAlgebra.lift K σ).toRingHom
  let I := RingHom.ker f
  have : FiniteDimensional K (UniversalEnvelopingAlgebra K S ⧸ I) :=
    UniversalEnvelopingAlgebra.finite_quotient_ker_lift K σ
  have hI (s : S) : IsNilpotent (Ideal.Quotient.mk I (UniversalEnvelopingAlgebra.ι K s)) ↔
      IsNilpotent (σ s) := by
    rw [← IsNilpotent.map_iff (RingHom.kerLift_injective f), RingHom.kerLift_mk]
    simp only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, UniversalEnvelopingAlgebra.lift_ι_apply]
  obtain ⟨n, hle, hfin, hstable, hnil⟩ :=
    N.exists_cofinite_refinement_stableDerivations I fun s hs ↦ (hI s).mpr (hσ s hs)
  exact ⟨_, inferInstance, fun h ↦ hstable (ψ h) (hψ h), hfin, hle, fun s ↦ by rw [hnil, hI]⟩

/-- A finite-dimensional representation {lean}`σ` of {lean}`S` extends to a finite-dimensional
representation $`\rho` of the split extension {lean}`S ⋊⁅ψ⁆ H`, provided every derivation $`\psi h`
takes values in a Lie ideal {lean}`N` of {lean}`S` whose elements act nilpotently under {lean}`σ`.
The extension detects every direction of {lean}`S` that {lean}`σ` detects, an element of {lean}`S`
acts nilpotently under $`\rho` exactly when it does under {lean}`σ`, and when all of {lean}`S` acts
nilpotently under {lean}`σ`, every element whose derivation is locally nilpotent acts nilpotently
under $`\rho`. -/
theorem exists_semiDirectSum_rep_of_forall_mem (N : LieIdeal K S) (σ : S →ₗ⁅K⁆ Module.End K V)
    (hσ : ∀ s ∈ N, IsNilpotent (σ s)) (hψ : ∀ h s, ψ h s ∈ N) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (ρ : S ⋊⁅ψ⁆ H →ₗ⁅K⁆ Module.End K W),
      (ρ.comp (SemiDirectSum.inl ψ)).ker ≤ σ.ker ∧
      (∀ s, IsNilpotent (ρ (SemiDirectSum.inl ψ s)) ↔ IsNilpotent (σ s)) ∧
      ((∀ s, IsNilpotent (σ s)) → ∀ y : S ⋊⁅ψ⁆ H,
        (∀ s, ∃ n : ℕ, ((ψ y.right).toLinearMap ^ n) s = 0) → IsNilpotent (ρ y)) := by
  obtain ⟨J, _, hJ, hfin, hle, hJnil⟩ := exists_stable_envelopingIdeal ψ N σ hσ hψ
  refine ⟨_, inferInstance, inferInstance, hfin, envelopingQuotientRep K S ψ J hJ,
    ker_envelopingQuotientRep_comp_inl_le K S ψ J hJ σ hle, fun s ↦ ?_, fun hall y hy ↦
      isNilpotent_envelopingQuotientRep_of_locallyNilpotent K S ψ J hJ
        (fun s ↦ (hJnil s).mpr (hall s)) y hy⟩
  rw [SemiDirectSum.inl_eq_mk, envelopingQuotientRep_mk_zero, LinearMap.isNilpotent_mulLeft_iff,
    hJnil]

/-- *Extension of nilrepresentations across a split solvable ideal.* In characteristic zero, a
finite-dimensional representation of a solvable {lean}`S` on which the nilradical acts nilpotently
extends to a finite-dimensional representation $`\rho` of {lean}`S ⋊⁅ψ⁆ H` that detects every
direction of {lean}`S` detected by {lean}`σ`. When the nilradical of {lean}`S ⋊⁅ψ⁆ H` lies in the
image of the nilradical of {lean}`S`, the extension is again a nilrepresentation. -/
theorem exists_semiDirectSum_rep_of_isSolvable [CharZero K] [IsSolvable S]
    (σ : S →ₗ⁅K⁆ Module.End K V) (hσ : ∀ s ∈ LieAlgebra.nilradical K S, IsNilpotent (σ s))
    (hnr : (LieAlgebra.nilradical K (S ⋊⁅ψ⁆ H)).toSubmodule ≤
      (LieAlgebra.nilradical K S).toSubmodule.map (SemiDirectSum.inl ψ).toLinearMap) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (ρ : S ⋊⁅ψ⁆ H →ₗ⁅K⁆ Module.End K W),
      (ρ.comp (SemiDirectSum.inl ψ)).ker ≤ σ.ker ∧
      ∀ y ∈ LieAlgebra.nilradical K (S ⋊⁅ψ⁆ H), IsNilpotent (ρ y) := by
  obtain ⟨W, _, _, _, ρ, hker, hρ, -⟩ := exists_semiDirectSum_rep_of_forall_mem ψ
    (LieAlgebra.nilradical K S) σ hσ fun h s ↦ (ψ h).apply_mem_nilradical_of_isSolvable s
  refine ⟨W, _, _, inferInstance, ρ, hker, fun y hy ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp (hnr hy)
  exact (hρ s).mpr (hσ s hs)

/-- *Extension of nilpotent representations across a nilpotent split extension.* Over any field, if
{lean}`S ⋊⁅ψ⁆ H` is nilpotent, a finite-dimensional representation of {lean}`S` by nilpotent
operators extends to a finite-dimensional representation of {lean}`S ⋊⁅ψ⁆ H` by nilpotent operators
that detects every direction of {lean}`S` detected by {lean}`σ`. -/
theorem exists_semiDirectSum_rep_of_isNilpotent [LieRing.IsNilpotent (S ⋊⁅ψ⁆ H)]
    (σ : S →ₗ⁅K⁆ Module.End K V) (hσ : ∀ s, IsNilpotent (σ s)) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (ρ : S ⋊⁅ψ⁆ H →ₗ⁅K⁆ Module.End K W),
      (ρ.comp (SemiDirectSum.inl ψ)).ker ≤ σ.ker ∧ ∀ y, IsNilpotent (ρ y) := by
  obtain ⟨J, _, hJ, hfin, hle, hJnil⟩ :=
    exists_stable_envelopingIdeal ψ ⊤ σ (fun s _ ↦ hσ s) fun _ _ ↦ LieSubmodule.mem_top _
  exact ⟨_, inferInstance, inferInstance, hfin, envelopingQuotientRep K S ψ J hJ,
    ker_envelopingQuotientRep_comp_inl_le K S ψ J hJ σ hle,
    isNilpotent_envelopingQuotientRep_of_isNilpotent K S ψ J hJ fun s _ ↦ (hJnil s).mpr (hσ s)⟩

end External

section Internal

/-! ### The internal form

The theorems above, read for a Lie algebra $`L` presented internally by an ideal $`S` and a
complementary Lie subalgebra $`H`, through the recognition isomorphism
{name}`LieIdeal.semiDirectSumEquiv` $`S\ H\ hc`, a Lie algebra isomorphism over $`K` from
$`S \rtimes_{\operatorname{ad}_S \circ \iota_H} H` to $`L` (with $`\iota_H` the inclusion of $`H`),
where $`hc` states {name}`IsCompl` for the underlying submodules of $`S` and $`H`. No equivalence
appears in the statements. -/

variable {K : Type u} {L : Type v} {V : Type x}
  [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Transport of the kernel control of a representation of
{lean}`↥S ⋊⁅(LieIdeal.ad S).comp H.incl⁆ ↥H` to {lean}`L`, along the inverse of the recognition
isomorphism, which carries $`s : S`, viewed in {lean}`L`, to {name}`SemiDirectSum.inl` $`s`. -/
private theorem ker_comp_semiDirectSumEquiv_symm_le {S : LieIdeal K L} {H : LieSubalgebra K L}
    (hc : IsCompl S.toSubmodule H.toSubmodule) {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : (↥S ⋊⁅(LieIdeal.ad S).comp H.incl⁆ ↥H) →ₗ⁅K⁆ Module.End K W)
    (σ : S →ₗ⁅K⁆ Module.End K V) (hker : (ρ.comp (SemiDirectSum.inl _)).ker ≤ σ.ker) :
    ((ρ.comp (S.semiDirectSumEquiv H hc).symm.toLieHom).comp S.incl).ker ≤ σ.ker := fun s hs ↦
  hker <| by
    rw [LieHom.mem_ker, LieHom.comp_apply, ← LieIdeal.semiDirectSumEquiv_symm_coe_left S H hc]
    exact hs

/-- *Extension across a complemented ideal, internal form.* Let {lean}`S` be a finite-dimensional
ideal of {lean}`L` and {lean}`H` a complementary Lie subalgebra whose brackets with {lean}`S` lie in
a Lie ideal {lean}`N` of {lean}`S` acting nilpotently under a finite-dimensional representation
{lean}`σ` of {lean}`S`. Then there is a finite-dimensional representation $`\rho` of {lean}`L`, on a
possibly different module, that detects every direction of {lean}`S` detected by {lean}`σ`, and
under which an element of {lean}`S` acts nilpotently exactly when it does under {lean}`σ`. -/
theorem _root_.LieIdeal.exists_rep_of_isCompl_of_forall_mem (S : LieIdeal K L)
    [FiniteDimensional K S] {H : LieSubalgebra K L} (hc : IsCompl S.toSubmodule H.toSubmodule)
    (N : LieIdeal K S) (σ : S →ₗ⁅K⁆ Module.End K V) (hσ : ∀ s ∈ N, IsNilpotent (σ s))
    (hH : ∀ h ∈ H, ∀ s, LieIdeal.ad S h s ∈ N) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (ρ : L →ₗ⁅K⁆ Module.End K W),
      (ρ.comp S.incl).ker ≤ σ.ker ∧ ∀ s : S, IsNilpotent (ρ s) ↔ IsNilpotent (σ s) := by
  obtain ⟨W, _, _, _, ρ, hker, hiff, -⟩ := exists_semiDirectSum_rep_of_forall_mem
    ((LieIdeal.ad S).comp H.incl) N σ hσ fun h ↦ hH h h.property
  exact ⟨W, _, _, inferInstance, ρ.comp (S.semiDirectSumEquiv H hc).symm.toLieHom,
    ker_comp_semiDirectSumEquiv_symm_le hc ρ σ hker, fun s ↦ by
      rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, LieIdeal.semiDirectSumEquiv_symm_coe_left,
        hiff]⟩

/-- *Extension of nilrepresentations across a complemented solvable ideal, internal form.* In
characteristic zero, let {lean}`S` be a solvable ideal of a finite-dimensional Lie algebra {lean}`L`
containing the nilradical of {lean}`L`, complemented by a Lie subalgebra {lean}`H`. A
finite-dimensional representation {lean}`σ` of {lean}`S` on which the nilradical of {lean}`S` acts
nilpotently yields a finite-dimensional nilrepresentation $`\rho` of {lean}`L`, on a possibly
different module, that detects every direction of {lean}`S` detected by {lean}`σ`.

The hypothesis $`\operatorname{nilradical}(K, L) \le S` says that the nilradicals of {lean}`L` and
{lean}`S` coincide as subsets of {lean}`L`, the nilradical of {lean}`S` being the part of the
nilradical of {lean}`L` inside {lean}`S` ({name}`LieIdeal.restrict_nilradical`). -/
theorem _root_.LieIdeal.exists_rep_of_isCompl_of_isSolvable [CharZero K] [FiniteDimensional K L]
    (S : LieIdeal K L) [IsSolvable S] {H : LieSubalgebra K L}
    (hc : IsCompl S.toSubmodule H.toSubmodule) (hS : LieAlgebra.nilradical K L ≤ S)
    (σ : S →ₗ⁅K⁆ Module.End K V) (hσ : ∀ s ∈ LieAlgebra.nilradical K S, IsNilpotent (σ s)) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (ρ : L →ₗ⁅K⁆ Module.End K W),
      (ρ.comp S.incl).ker ≤ σ.ker ∧ ∀ x ∈ LieAlgebra.nilradical K L, IsNilpotent (ρ x) := by
  have hnil {s : S} : s ∈ LieAlgebra.nilradical K S ↔ (s : L) ∈ LieAlgebra.nilradical K L := by
    rw [← S.restrict_nilradical, LieIdeal.mem_restrict]
  obtain ⟨W, _, _, _, ρ, hker, hiff⟩ := S.exists_rep_of_isCompl_of_forall_mem hc
    (LieAlgebra.nilradical K S) σ hσ fun h _ ↦ (LieIdeal.ad S h).apply_mem_nilradical_of_isSolvable
  refine ⟨W, _, _, inferInstance, ρ, hker, fun x hx ↦ ?_⟩
  lift x to S using hS hx
  exact (hiff x).mpr (hσ x (hnil.mpr hx))

/-- *Extension of nilpotent representations across a complemented ideal of a nilpotent Lie algebra,
internal form.* Over any field, let {lean}`S` be a finite-dimensional ideal of a nilpotent Lie
algebra {lean}`L`, complemented by a Lie subalgebra {lean}`H`. A finite-dimensional representation
{lean}`σ` of {lean}`S` by nilpotent endomorphisms yields a finite-dimensional representation of
{lean}`L`, on a possibly different module, by nilpotent endomorphisms that detects every direction
of {lean}`S` detected by {lean}`σ`. -/
theorem _root_.LieIdeal.exists_rep_of_isCompl_of_isNilpotent [LieRing.IsNilpotent L]
    (S : LieIdeal K L) [FiniteDimensional K S] {H : LieSubalgebra K L}
    (hc : IsCompl S.toSubmodule H.toSubmodule) (σ : S →ₗ⁅K⁆ Module.End K V)
    (hσ : ∀ s, IsNilpotent (σ s)) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (ρ : L →ₗ⁅K⁆ Module.End K W),
      (ρ.comp S.incl).ker ≤ σ.ker ∧ ∀ x, IsNilpotent (ρ x) := by
  have : LieRing.IsNilpotent (↥S ⋊⁅(LieIdeal.ad S).comp H.incl⁆ ↥H) :=
    (S.semiDirectSumEquiv H hc).injective.lieAlgebra_isNilpotent
  obtain ⟨W, _, _, _, ρ, hker, hρ⟩ := exists_semiDirectSum_rep_of_isNilpotent
    ((LieIdeal.ad S).comp H.incl) σ hσ
  exact ⟨W, _, _, inferInstance, ρ.comp (S.semiDirectSumEquiv H hc).symm.toLieHom,
    ker_comp_semiDirectSumEquiv_symm_le hc ρ σ hker, fun x ↦ hρ _⟩

end Internal

end TauCeti
