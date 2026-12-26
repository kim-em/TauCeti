/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of Hecke operators along group homomorphisms

Functoriality of {name}`Representation.heckeOperator` and {name}`Representation.doubleCosetOperator`
under group homomorphisms $`\varphi : G' \to G` meeting every left coset of $`K` (or satisfying
$`K \le \operatorname{range}(\varphi)`), with subgroup $`\varphi^{-1}(K)`.

On $`K`-invariant vectors, pulling back a right $`K`-invariant function $`f` along
$`\varphi : G' \to G` meeting every left coset of $`K` leaves the Hecke operator unchanged
unconditionally ({forward}`Representation.heckeOperator_comp_apply`), and combining this with a left
translate $`g \mapsto f(c^{-1} \varphi(g))` multiplies the operator by $`\rho c`
({forward}`Representation.heckeOperator_comp_apply_inv_mul`), supplying the operator transport for
inverse-transpose duality on $`\operatorname{GL}_n`. For double coset operators
$`[\varphi^{-1}(K)\, g'\, \varphi^{-1}(K)]`, pullback along any homomorphism $`\varphi` with
$`K \le \operatorname{range}(\varphi)` ({forward}`Representation.doubleCosetOperator_comp_apply`)
holds unconditionally with no finiteness assumption on cosets.

## Main results

* {forward}`Representation.heckeOperator_comp_apply`:
  $`\operatorname{heckeOperator}(\rho \circ \varphi, \varphi^{-1}(K), f \circ \varphi, v) = \operatorname{heckeOperator}(\rho, K, f, v)`
  on $`K`-invariant vectors $`v`, unconditionally.
* {forward}`Representation.heckeOperator_comp_apply_of_apply_eq`: identifies
  $`\operatorname{heckeOperator}(\rho, \varphi^{-1}(K'), f \circ \varphi, v)` with
  $`\operatorname{heckeOperator}(\rho', K', f, v)` for $`v` fixed by $`K'` and $`f` right
  $`K'`-invariant when $`\rho(h)(v) = \rho'(\varphi(h))(v)` for all $`h` and $`\varphi` meets every
  left coset of $`K'`.
* {forward}`Representation.heckeOperator_comp_apply_inv_mul`:
  $`\operatorname{heckeOperator}(\rho \circ \varphi, \varphi^{-1}(K), g \mapsto f(c^{-1} \varphi(g)), v) = \rho(c)(\operatorname{heckeOperator}(\rho, K, f, v))`,
  unconditionally.
* {forward}`Representation.doubleCosetOperator_comp_apply`:
  $`\operatorname{doubleCosetOperator}(\rho \circ \varphi, \varphi^{-1}(K), g', v) = \operatorname{doubleCosetOperator}(\rho, K, \varphi(g'), v)`
  unconditionally for $`K \le \operatorname{range}(\varphi)`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), the file src/Lib/Adelic/Hecke/Basic.lean (the source's lemma New.heckeFun_comp) and the file
src/Lib/LocalGL/Iwahori/HeckeDegrees.lean (the source's lemma New.partialHecke_dual), generalized to
arbitrary commutative semirings $`A`, group homomorphisms $`\varphi : G' \to G` meeting every left
coset of $`K` (or satisfying $`K \le \operatorname{range}(\varphi)`), and unconditional pullback
without finite-support hypotheses.
-/

public section

open Function Set

namespace Representation

variable {A G G' W : Type*} [CommSemiring A] [Group G] [Group G'] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G}

/-- Pulling back a right {lean}`K`-invariant function {lean}`f` along {lean}`φ : G' →* G` meeting
every left coset of {lean}`K` leaves {name}`heckeOperator` unchanged on {lean}`K`-invariant vectors,
with no finiteness assumption on the support of {lean}`f`. -/
theorem heckeOperator_comp_apply {f : G → A} {v : W} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    heckeOperator (ρ.comp φ) (K.comap φ) (f ∘ φ) v = ρ.heckeOperator K f v := by
  let e := TauCeti.QuotientGroup.congrComapOfSurjectiveMk φ K hφ
  have hmem (q : G' ⧸ K.comap φ) : (e q).out⁻¹ * φ q.out ∈ K :=
    QuotientGroup.eq.mp <| by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q, TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]
  refine heckeOperator_apply_eq_map_of_equiv e LinearMap.id
    (fun q ↦ QuotientGroup.apply_eq_apply_of_inv_mul_mem hf (hmem q)) (fun q ↦ ?_)
  have hvK : ρ ((e q).out⁻¹ * φ q.out) v = v := by
    simpa using mem_weightSpace.mp hv ⟨_, hmem q⟩
  conv_rhs => rw [LinearMap.id_apply, ← hvK, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  rfl

/-- For {lean}`v` fixed by {lean}`K'` under {lean}`ρ'` and {lean}`f` right {lean}`K'`-invariant, if
$`\rho(h)(v) = \rho'(\varphi(h))(v)` for every $`h : H` and {lean}`φ : H →* H'` meets every left
coset of {lean}`K'`, then the Hecke operator of $`f \circ \varphi` at {lean}`K'.comap φ` under
{lean}`ρ` agrees on {lean}`v` with the Hecke operator of {lean}`f` at {lean}`K'` under {lean}`ρ'`.
-/
theorem heckeOperator_comp_apply_of_apply_eq {H H' : Type*} [Group H] [Group H']
    (ρ : Representation A H W) (ρ' : Representation A H' W) (φ : H →* H')
    {K' : Subgroup H'} {f : H' → A} {v : W}
    (hφ : Surjective fun h : H ↦ (φ h : H' ⧸ K'))
    (hf : ∀ g, ∀ k ∈ K', f (g * k) = f g)
    (hvK : v ∈ weightSpace (ρ'.comp K'.subtype) 1)
    (hact : ∀ h : H, ρ h v = ρ' (φ h) v) :
    heckeOperator ρ (K'.comap φ) (f ∘ φ) v = heckeOperator ρ' K' f v := by
  have heq : heckeOperator ρ (K'.comap φ) (f ∘ φ) v =
      heckeOperator (ρ'.comp φ) (K'.comap φ) (f ∘ φ) v := by
    apply heckeOperator_apply_eq_map_of_equiv (_root_.Equiv.refl (H ⧸ K'.comap φ)) LinearMap.id
    · intro _; rfl
    · intro q; exact hact q.out
  exact heq.trans (heckeOperator_comp_apply φ hφ hf hvK)

/-- Pulling back a left-translated right {lean}`K`-invariant function
$`g \mapsto f(c^{-1} \varphi(g))` along {lean}`φ : G' →* G` meeting every left coset of {lean}`K`
gives {lean}`ρ c` applied to the Hecke operator of {lean}`f`, with no finiteness assumption on the
support of {lean}`f`. -/
theorem heckeOperator_comp_apply_inv_mul {f : G → A} {v : W} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) (c : G) :
    heckeOperator (ρ.comp φ) (K.comap φ) (fun g ↦ f (c⁻¹ * φ g)) v =
      ρ c (ρ.heckeOperator K f v) :=
  (heckeOperator_comp_apply (f := fun g ↦ f (c⁻¹ * g)) φ hφ
    (fun g k hk ↦ by rw [← mul_assoc, hf _ k hk]) hv).trans
    (heckeOperator_apply_comp_inv_mul hf hv c)

open Pointwise in
/-- Pulling back $`[\varphi^{-1}(K)\, g'\, \varphi^{-1}(K)]` along {lean}`φ : G' →* G` with
{lean}`K ≤ φ.range` gives $`[K\, \varphi(g')\, K]` on {lean}`K`-invariant vectors, unconditionally.
-/
theorem doubleCosetOperator_comp_apply {v : W} (φ : G' →* G) (hφ : K ≤ φ.range) (g' : G')
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    doubleCosetOperator (ρ.comp φ) (K.comap φ) g' v = ρ.doubleCosetOperator K (φ g') v := by
  have hvK (k : G) (hk : k ∈ K) : ρ k v = v := by simpa using mem_weightSpace.mp hv ⟨k, hk⟩
  have hv' : v ∈ weightSpace ((ρ.comp φ).comp (K.comap φ).subtype) 1 :=
    mem_weightSpace.mpr fun k' ↦ by simpa using hvK (φ k') k'.property
  rw [doubleCosetOperator_apply_eq_finsum g' hv', doubleCosetOperator_apply_eq_finsum (φ g') hv]
  let φK : K.comap φ →* K := (φ.comp (K.comap φ).subtype).codRestrict K fun k' ↦ k'.property
  have hφK : Surjective φK := fun ⟨k, hk⟩ ↦
    let ⟨g, hg⟩ := hφ hk; ⟨⟨g, by rw [Subgroup.mem_comap, hg]; exact hk⟩, Subtype.ext hg⟩
  have hsub : (ConjAct.toConjAct g' • K.comap φ).subgroupOf (K.comap φ) =
      ((ConjAct.toConjAct (φ g') • K).subgroupOf K).comap φK := by
    ext k'
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct,
      inv_inv, φK, map_mul, map_inv]; rfl
  let e := (Subgroup.quotientEquivOfEq hsub).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk φK _ (QuotientGroup.mk_surjective.comp hφK))
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun q' ↦ ?_
  have hmem_sub : (e q').out⁻¹ * φK q'.out ∈ (ConjAct.toConjAct (φ g') • K).subgroupOf K :=
    QuotientGroup.eq.mp <| by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q']
      dsimp only [e]
      rw [_root_.Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
        TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]
  have hcoe : (φK q'.out : G) = φ q'.out := rfl
  have hmem : (φ g')⁻¹ * ((e q').out : G)⁻¹ * φ q'.out * φ g' ∈ K := by
    simpa [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      hcoe, mul_assoc] using hmem_sub
  have hmul : φ ((q'.out : G') * g') =
      (((e q').out : G) * φ g') *
        ((φ g')⁻¹ * ((e q').out : G)⁻¹ * φ q'.out * φ g') := by simp [mul_assoc]
  rw [MonoidHom.comp_apply, hmul, map_mul, mul_apply_eq_comp, hvK _ hmem]

end Representation
