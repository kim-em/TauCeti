/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.Algebra.MonoidAlgebra.LeftCoset
import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Group-algebra realization and retraction stability of Hecke operators

For a representation $`\rho` of a group $`G` on an $`A`-module $`W` and a subgroup $`K \le G`, an
endomorphism $`T` of the $`K`-fixed vectors $`W^K` is the *Hecke operator of $`f : G \to A`*
({forward}`Representation.IsHeckeOperatorOf` applied to $`\rho`, $`K`, $`T` and $`f`) if some $`a`
in {name}`MonoidAlgebra` of $`A` over $`G` acts as $`T` on $`W^K` and projects to $`f` under the map
sending $`g` to {name}`Finsupp.mapDomain` along {name}`QuotientGroup.mk` of the coefficients
({name}`MonoidAlgebra.coeff`) of $`a`, evaluated at $`g`.

## Main definitions

* {forward}`Representation.IsHeckeOperatorOf`: realization of an endomorphism of $`W^K` and a
  function $`G \to A` by a common element of $`\operatorname{MonoidAlgebra}(A, G)`.

## Main results

* {forward}`Representation.isHeckeOperatorOf_iff`: characterization of
  {forward (full := Representation.IsHeckeOperatorOf)}`IsHeckeOperatorOf` by a common group-algebra
  witness.
* {forward}`Representation.isHeckeOperatorOf_one`: $`1` on $`W^K` is realized by the indicator of
  $`K`.
* {forward}`Representation.IsHeckeOperatorOf.apply_eq_heckeOperator`: a realized endomorphism agrees
  with $`\operatorname{heckeOperator}(\rho, K, f)` on $`W^K`.
* {forward}`Representation.heckeOperator_indicator_self_apply`: on any $`K`-invariant vector, the
  Hecke operator of the indicator of $`K` acts as the identity.
* {forward}`Representation.IsHeckeOperatorOf.heckeOperator_mul`: left composition with
  $`\operatorname{heckeOperator}(\rho \circ a, J, F)` realizes the left-translated Hecke sum of
  $`f`.
* {forward}`Representation.heckeOperator_funLeft_mul_of_leftInvariant`: left-invariant factors
  commute past the left-translation Hecke operator.
* {forward}`Representation.IsHeckeOperatorOf.heckeOperator_mul_of_leftInvariant`: left-composing a
  realized Hecke operator of $`\psi \cdot \varphi` with a Hecke operator whose support leaves
  $`\psi` invariant realizes $`\psi` times the left-translated Hecke sum of $`\varphi`.
* {forward}`Representation.heckeOperator_comp_apply_mem_weightSpace_of_retraction`: under a group
  retraction $`r \circ a = id` with $`L_0 \le a^{-1}(L)` and $`L \le r^{-1}(L_0)`, if $`a(h)`
  centralizes $`\ker(r) \sqcap L` on the support of an $`L_0`-bi-invariant $`F`, then
  $`\operatorname{heckeOperator}(\rho \circ a, L_0, F)` preserves $`W^L`.
* {forward}`Representation.heckeOperator_funLeft_indicator_of_retraction`: under a group retraction
  $`r \circ a = id` with $`L = r^{-1}(L_0) \sqcap M` and $`\forall h, a(h) \in M`, applying the
  left-translation Hecke operator of a right $`L_0`-invariant $`F` along $`a` to $`1_L` gives
  $`(F \circ r) \cdot 1_M`.
* {forward}`Representation.isHeckeOperatorOf_heckeOperator_comp_of_retraction`: the restriction of
  $`\operatorname{heckeOperator}(\rho \circ a, L_0, F)` to $`W^L` is realized by
  $`(F \circ r) \cdot 1_M`.

## Provenance

Adapted and generalized from the source's operator-realization predicate IsOperatorOf, the source's
lemma on multiplying Hecke functions for that predicate, the source's lemma that local retractions
give commuting Hecke families, and the source's existence lemma for Hecke function relations in
[src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean][CommutingHeckeFamilies] of
[grh-lean](https://github.com/lsernau/grh-lean) (at commits
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe)
and [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

[CommutingHeckeFamilies]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Function Set

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]

/-- An endomorphism {lean}`T` of $`W^K` is the *Hecke operator of {lean}`f`* if some $`a` in
{name}`MonoidAlgebra` of $`A` over $`G` acts as {lean}`T` on $`W^K` and has left-coset projection
equal to {lean}`f`: the map sending $`g` to {name}`Finsupp.mapDomain` along
{lean}`(QuotientGroup.mk : G → G ⧸ K)` of the coefficients ({name}`MonoidAlgebra.coeff`) of $`a`,
evaluated at $`g`. -/
def IsHeckeOperatorOf (ρ : Representation A G W) (K : Subgroup G)
    (T : Module.End A (weightSpace (ρ.comp K.subtype) 1)) (f : G → A) : Prop :=
  ∃ a : MonoidAlgebra A G,
    (∀ g : G, f g = Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff g) ∧
    ∀ v : weightSpace (ρ.comp K.subtype) 1, (T v : W) = ρ.asAlgebraHom a v

/-- {lean}`T` is the Hecke operator of {lean}`f` on $`W^K` if and only if some element of
{lean}`MonoidAlgebra A G` projects to {lean}`f` on left cosets of {lean}`K` and acts as {lean}`T` on
$`W^K`. -/
theorem isHeckeOperatorOf_iff {ρ : Representation A G W} {K : Subgroup G}
    {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {f : G → A} :
    IsHeckeOperatorOf ρ K T f ↔
      ∃ a : MonoidAlgebra A G,
        (∀ g : G, f g = Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff g) ∧
        ∀ v : weightSpace (ρ.comp K.subtype) 1, (T v : W) = ρ.asAlgebraHom a v :=
  Iff.rfl

/-- The identity endomorphism of $`W^K` is the Hecke operator of the indicator of {lean}`K`. -/
theorem isHeckeOperatorOf_one (ρ : Representation A G W) (K : Subgroup G) :
    IsHeckeOperatorOf ρ K 1 ((K : Set G).indicator 1) := by
  classical
  refine isHeckeOperatorOf_iff.mpr ⟨1, fun g ↦ ?_, fun v ↦ by simp⟩
  simp [MonoidAlgebra.one_def, Finsupp.mapDomain_single, Finsupp.single_apply,
    Set.indicator_apply, QuotientGroup.eq]

/-- If {lean}`T` is the Hecke operator of {lean}`f` on $`W^K`, then {lean}`T` agrees with
{lean}`ρ.heckeOperator K f` on every {lean}`K`-fixed vector. -/
theorem IsHeckeOperatorOf.apply_eq_heckeOperator {ρ : Representation A G W} {K : Subgroup G}
    {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {f : G → A}
    (hT : IsHeckeOperatorOf ρ K T f) (v : weightSpace (ρ.comp K.subtype) 1) :
    (T v : W) = ρ.heckeOperator K f v := by
  obtain ⟨a, hf, hTa⟩ := isHeckeOperatorOf_iff.mp hT
  rw [hTa, asAlgebraHom_apply_eq_heckeOperator, funext hf]

/-- On a {lean}`K`-invariant vector, the Hecke operator of the indicator of {lean}`K` acts as the
identity. -/
theorem heckeOperator_indicator_self_apply {ρ : Representation A G W} {K : Subgroup G} {v : W}
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.heckeOperator K ((K : Set G).indicator 1) v = v :=
  ((isHeckeOperatorOf_one ρ K).apply_eq_heckeOperator ⟨v, hv⟩).symm

/-- Composing a Hecke operator {lean}`T` of {lean}`f` with
{lean}`Representation.heckeOperator (ρ.comp a) J F` along {lean}`a : G' →* G` yields a Hecke
operator of the left-translated Hecke sum of {lean}`f`. -/
theorem IsHeckeOperatorOf.heckeOperator_mul {G' : Type*} [Group G'] {ρ : Representation A G W}
    {K : Subgroup G} {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {f : G → A}
    (hT : IsHeckeOperatorOf ρ K T f) {a : G' →* G} {J : Subgroup G'} {F : G' → A}
    (hF : (support fun q : G' ⧸ J ↦ F q.out).Finite)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
      heckeOperator (ρ.comp a) J F v ∈ weightSpace (ρ.comp K.subtype) 1) :
    IsHeckeOperatorOf ρ K ((heckeOperator (ρ.comp a) J F).restrict h_mem * T)
      (heckeOperator ((funLeft (trivial A G A) G).comp a) J F f) := by
  classical
  obtain ⟨b, hf, hT⟩ := isHeckeOperatorOf_iff.mp hT
  refine isHeckeOperatorOf_iff.mpr
    ⟨(∑ q ∈ hF.toFinset, MonoidAlgebra.single (a q.out) (F q.out)) * b, fun g ↦ ?_, fun v ↦ ?_⟩
  · rw [heckeOperator_eq_sum hF, Finset.sum_mul, MonoidAlgebra.coeff_sum,
      Finsupp.mapDomain_finsetSum]
    simp [funLeft_apply, hf, MonoidAlgebra.mapDomain_coeff_single_mul_apply]
  · simp [hT, heckeOperator_eq_sum hF, map_sum, asAlgebraHom_single]

/-- If $`\psi : G \to A` is left-invariant under $`(a h)^{-1}` for every $`h : H` with $`F h \ne 0`,
then pointwise multiplication by {lean}`ψ` commutes with the left-translation Hecke operator of
{lean}`F` along {lean}`a`. -/
theorem heckeOperator_funLeft_mul_of_leftInvariant {H : Type*} [Group H]
    {a : H →* G} {J : Subgroup H} {F : H → A}
    {ψ : G → A} (hψ : ∀ h : H, F h ≠ 0 → ∀ g : G, ψ ((a h)⁻¹ * g) = ψ g) (φ : G → A) :
    heckeOperator ((funLeft (trivial A G A) G).comp a) J F (ψ * φ) =
      ψ * heckeOperator ((funLeft (trivial A G A) G).comp a) J F φ := by
  by_cases h : (support fun q : H ⧸ J ↦
      F q.out • ((funLeft (trivial A G A) G).comp a) q.out).Finite
  · ext g
    rw [Pi.mul_apply, heckeOperator_def, finsum_eq_sum _ h, LinearMap.sum_apply,
      LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hFq : F q.out ≠ 0 := left_ne_zero_of_smul (mem_support.mp (h.mem_toFinset.mp hq))
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply,
      funLeft_apply, trivial_apply, Pi.mul_apply, hψ q.out hFq g]
    rw [mul_left_comm]
  · rw [heckeOperator_def, finsum_of_infinite_support h, LinearMap.zero_apply,
      LinearMap.zero_apply, mul_zero]

/-- If {lean}`T` is the Hecke operator of $`\psi \cdot \varphi` on $`W^K` and $`\psi : G \to A` is
left-invariant under $`(a h)^{-1}` for every $`h` with $`F h \ne 0`, then left-composing {lean}`T`
with {lean}`Representation.heckeOperator (ρ.comp a) J F` realizes {lean}`ψ` times the
left-translated Hecke sum of {lean}`φ`. -/
theorem IsHeckeOperatorOf.heckeOperator_mul_of_leftInvariant {H : Type*} [Group H]
    {ρ : Representation A G W} {K : Subgroup G}
    {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {ψ φ : G → A}
    (hT : IsHeckeOperatorOf ρ K T (ψ * φ)) {a : H →* G} {J : Subgroup H} {F : H → A}
    (hF_fin : (support fun q : H ⧸ J ↦ F q.out).Finite)
    (hψ : ∀ h : H, F h ≠ 0 → ∀ g : G, ψ ((a h)⁻¹ * g) = ψ g)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
      heckeOperator (ρ.comp a) J F v ∈ weightSpace (ρ.comp K.subtype) 1) :
    IsHeckeOperatorOf ρ K ((heckeOperator (ρ.comp a) J F).restrict h_mem * T)
      (ψ * heckeOperator ((funLeft (trivial A G A) G).comp a) J F φ) := by
  simpa only [heckeOperator_funLeft_mul_of_leftInvariant hψ φ] using
    hT.heckeOperator_mul hF_fin h_mem

/-- Under a group retraction $`r \circ a = id` with {lean}`L₀ ≤ L.comap a` and
{lean}`L ≤ L₀.comap r`, if an {lean}`L₀`-bi-invariant $`F : H \to A` satisfies that $`a(h)`
centralizes {lean}`r.ker ⊓ L` for every $`h` with $`F h \ne 0`, then
{lean}`Representation.heckeOperator (ρ.comp a) L₀ F` preserves $`W^L`. -/
theorem heckeOperator_comp_apply_mem_weightSpace_of_retraction {H : Type*} [Group H]
    {ρ : Representation A G W} {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h)
    {L : Subgroup G} {L₀ : Subgroup H} (hL₀ : L₀ ≤ L.comap a) (hL : L ≤ L₀.comap r)
    {F : H → A} (hF_right : ∀ h, ∀ k ∈ L₀, F (h * k) = F h)
    (hF_left : ∀ k ∈ L₀, ∀ h, F (k * h) = F h)
    (hcomm : ∀ h : H, F h ≠ 0 → ∀ k ∈ r.ker ⊓ L, Commute (a h) k)
    {v : W} (hv : v ∈ weightSpace (ρ.comp L.subtype) 1) :
    heckeOperator (ρ.comp a) L₀ F v ∈ weightSpace (ρ.comp L.subtype) 1 := by
  rw [weightSpace_eq_inf_of_retraction ρ hr hL₀ hL] at hv ⊢
  refine ⟨heckeOperator_apply_mem_weightSpace (χ' := 1) hF_right
    (fun k h ↦ by simpa using hF_left k k.property h) hv.left, ?_⟩
  rw [heckeOperator_def]
  refine finsum_induction (p := fun T : Module.End A W ↦
      T v ∈ weightSpace (ρ.comp (r.ker ⊓ L).subtype) 1) (by simp)
    (fun f g hf hg ↦ by simpa only [LinearMap.add_apply] using add_mem hf hg) fun q ↦ ?_
  by_cases hFq : F q.out = 0
  · simp [hFq]
  · simpa only [LinearMap.smul_apply, MonoidHom.comp_apply] using Submodule.smul_mem _ _
      (map_mem_weightSpace_of_commute hv.right fun k ↦
        (hcomm q.out hFq k k.property).symm.map ρ)

/-- Under a group retraction $`r \circ a = id` with {lean}`L = L₀.comap r ⊓ M` and
{lean}`∀ h, a h ∈ M`, for any right {lean}`L₀`-invariant $`F : H \to A` with finite coset support,
applying the left-translation Hecke operator of {lean}`F` along {lean}`a` to the indicator of
{lean}`L` yields $`(F \circ r) \cdot 1_M`. -/
theorem heckeOperator_funLeft_indicator_of_retraction {H : Type*} [Group H]
    {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h)
    {L M : Subgroup G} {L₀ : Subgroup H}
    (hL : L = L₀.comap r ⊓ M) (haM : ∀ h : H, a h ∈ M)
    {F : H → A} (hF_right : ∀ h, ∀ k ∈ L₀, F (h * k) = F h)
    (hF_fin : (support fun q : H ⧸ L₀ ↦ F q.out).Finite) :
    heckeOperator ((funLeft (trivial A G A) G).comp a) L₀ F ((L : Set G).indicator 1) =
      (F ∘ r) * (M : Set G).indicator 1 := by
  classical
  ext g
  rw [heckeOperator_eq_sum hF_fin, LinearMap.sum_apply, Finset.sum_apply]
  have h_mem (q : H ⧸ L₀) : (a q.out)⁻¹ * g ∈ L ↔ q = (r g : H ⧸ L₀) ∧ g ∈ M := by
    rw [hL, Subgroup.mem_inf, Subgroup.mem_comap, map_mul, map_inv, hr,
      ← QuotientGroup.eq, QuotientGroup.out_eq', M.mul_mem_cancel_left (M.inv_mem (haM q.out))]
  by_cases hg : g ∈ M
  · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply,
      funLeft_apply, trivial_apply, Set.indicator_apply, SetLike.mem_coe, h_mem, hg, and_true,
      Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    by_cases hq : (r g : H ⧸ L₀) ∈ hF_fin.toFinset
    · simp [hq, hg, QuotientGroup.apply_out_mk hF_right (r g)]
    · have hzero : F (r g) = 0 := by
        rw [← QuotientGroup.apply_out_mk hF_right (r g)]
        simpa [Set.Finite.mem_toFinset, mem_support] using hq
      simp [hq, hg, hzero]
  · simp [funLeft_apply, h_mem, hg]

/-- Under a group retraction $`r \circ a = id` with {lean}`L = L₀.comap r ⊓ M` and
{lean}`∀ h, a h ∈ M`, if $`F : H \to A` is right {lean}`L₀`-invariant with finite coset support and
{lean}`Representation.heckeOperator (ρ.comp a) L₀ F` preserves $`W^L`, then its restriction to
$`W^L` is realized as the Hecke operator of $`(F \circ r) \cdot 1_M`. -/
theorem isHeckeOperatorOf_heckeOperator_comp_of_retraction {H : Type*} [Group H]
    {ρ : Representation A G W} {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h)
    {L M : Subgroup G} {L₀ : Subgroup H}
    (hL : L = L₀.comap r ⊓ M) (haM : ∀ h : H, a h ∈ M)
    {F : H → A} (hF_right : ∀ h, ∀ k ∈ L₀, F (h * k) = F h)
    (hF_fin : (support fun q : H ⧸ L₀ ↦ F q.out).Finite)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      heckeOperator (ρ.comp a) L₀ F v ∈ weightSpace (ρ.comp L.subtype) 1) :
    IsHeckeOperatorOf ρ L ((heckeOperator (ρ.comp a) L₀ F).restrict h_mem)
      ((F ∘ r) * (M : Set G).indicator 1) := by
  have h := (isHeckeOperatorOf_one ρ L).heckeOperator_mul hF_fin h_mem
  rwa [mul_one, heckeOperator_funLeft_indicator_of_retraction hr hL haM hF_right hF_fin] at h

end Representation
