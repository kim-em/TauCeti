/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Alcove
import scripts.DocRoles

set_option doc.verso true

/-!
# Based automorphisms acting on $`\Omega` by conjugation

Let $`P` be a root pairing with coweight space $`N`, coweight lattice $`P\lor` and coroot lattice
$`Q\lor`. An automorphism $`g` of $`P` acts on $`N` by the contragredient of its action on
weights, the inverse of {name}`RootPairing.Equiv.coweightEquiv` applied to $`g`
({name}`RootPairing.coweightAffineHom`), preserving $`P\lor` and $`Q\lor` and inducing an action
on $`P\lor / Q\lor` ({name}`RootPairing.coweightQuotientHom`). It normalizes the
extended affine Weyl group $`W_{\mathrm{ext}} = P\lor \rtimes W`: conjugation by $`g` carries the
coreflection in $`\alpha_i^\vee` to the coreflection in $`\alpha_{g i}^\vee`, and the translation by
$`\lambda` to the translation by $`g \lambda`.

Now let $`b` be a base of a finite, reduced, irreducible, crystallographic pairing. A based
automorphism $`\delta` permutes the simple roots and fixes the highest root $`\theta`
({name}`RootPairing.Base.indexEquiv_highestRoot`), so it preserves the fundamental alcove

$`A = \{x \mid \alpha_i(x) > 0 \text{ for every simple root } \alpha_i, \text{ and } \theta(x) < 1\}`,

and hence normalizes its stabilizer $`\Omega = \operatorname{Stab}_{W_{\mathrm{ext}}}(A)`. This
gives the conjugation action $`\Gamma_{\mathrm{root}} \to \operatorname{Aut}(\Omega)`,
$`\delta \cdot \omega = \delta \omega \delta^{-1}`
({forward}`RootPairing.Base.conjFundamentalAlcoveStabilizer`), the action that enters the semidirect
product $`\Omega \rtimes \Gamma_{\mathrm{root}}`. Since $`\delta` is linear, the translation part of
$`\delta \omega \delta^{-1}` is $`\delta (\omega 0)`, so the map $`\Omega \to P\lor / Q\lor` sending
$`\omega` to the class of $`\omega 0` (an isomorphism over an archimedean field,
{name}`RootPairing.fundamentalAlcoveStabilizerEquivQuotient`) intertwines the conjugation action
with the action of $`\Gamma_{\mathrm{root}}` on $`P\lor / Q\lor`
({forward}`RootPairing.fundamentalAlcoveStabilizerToQuotient_conjFundamentalAlcoveStabilizer`).

## Main definitions

* {forward}`RootPairing.Base.conjFundamentalAlcoveStabilizer`: the action of the based automorphisms
  on $`\Omega` by conjugation.

## Main results

* {forward}`RootPairing.range_coweightAffineHom_le_normalizer_extendedAffineWeylGroup`: the
  automorphisms of $`P` normalize the extended affine Weyl group.
* {forward}`RootPairing.image_coweightAffineHom_fundamentalAlcove`: a based automorphism preserves
  the fundamental alcove.
* {forward}`RootPairing.map_basedAut_le_normalizer_fundamentalAlcoveStabilizer`: the based
  automorphisms normalize $`\Omega`.
* {forward}`RootPairing.fundamentalAlcoveStabilizerToQuotient_conjFundamentalAlcoveStabilizer`: *the
  map $`\Omega \to P\lor / Q\lor` is equivariant for the actions of the based automorphisms.*

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Ch. VI, §2.3 and §4 (the group
  $`\Omega`, its isomorphism with $`P(R\lor) / Q(R\lor)`, and the automorphisms of the extended
  Dynkin diagram).
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
-/

public section

open Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-! ### Automorphisms normalize the extended affine Weyl group -/

/-- *The automorphisms of a root pairing normalize the extended affine Weyl group*
$`P\lor \rtimes W`: conjugation by $`g` carries an element with linear part $`w` and translation
part $`f(0)` to the element with linear part $`g w g^{-1}` and translation part $`g(f(0))`. -/
theorem range_coweightAffineHom_le_normalizer_extendedAffineWeylGroup :
    P.coweightAffineHom.range ≤
      Subgroup.normalizer (P.extendedAffineWeylGroup : Set (N ≃ᵃ[R] N)) := by
  rw [Subgroup.le_normalizer_iff]
  rintro _ ⟨g, rfl⟩ f hf
  rw [mem_extendedAffineWeylGroup_iff] at hf ⊢
  refine ⟨?_, ?_⟩
  · rw [← AffineEquiv.linearHom_apply, map_mul, map_mul, map_inv, AffineEquiv.linearHom_apply,
      AffineEquiv.linearHom_apply, linear_coweightAffineHom]
    exact g.conj_mem_closure_range_coreflection hf.1
  · -- The automorphism `g` acts linearly, so `(g f g⁻¹) 0 = g (f 0)`.
    simp only [AffineEquiv.coe_mul, Function.comp_apply, ← map_inv, coweightAffineHom_apply,
      map_zero]
    exact g.coweightEquiv_symm_apply_mem_coweightLattice hf.2

/-! ### Based automorphisms normalize $`\Omega` -/

section Alcove

variable [CharZero R] [Finite ι] [Nonempty ι] [Preorder R] [IsDomain R] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] {P} {b : P.Base}

/-- A based automorphism carries the fundamental alcove into itself: it permutes the simple roots
and fixes the highest root. -/
private lemma coweightAffineHom_apply_mem_fundamentalAlcove {g : P.Aut} (hg : g ∈ b.basedAut)
    {x : N} (hx : x ∈ fundamentalAlcove P b) : P.coweightAffineHom g x ∈ fundamentalAlcove P b := by
  have hθ : g.indexEquiv.symm b.highestRoot = b.highestRoot := g.indexEquiv.symm_apply_eq.mpr
    (b.indexEquiv_highestRoot g (Base.mem_basedAut_iff_forall_mem_support.mp hg)).symm
  rw [mem_fundamentalAlcove] at hx
  refine (mem_fundamentalAlcove P b).2 ⟨fun i hi ↦ ?_, ?_⟩
  · rw [← Finset.mem_coe, ← Base.mem_basedAut_iff.mp hg] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [coweightAffineHom_apply, Equiv.root'_coweightEquiv_symm_apply,
      _root_.Equiv.symm_apply_apply]
    exact hx.1 j hj
  · rw [coweightAffineHom_apply, Equiv.root'_coweightEquiv_symm_apply, hθ]
    exact hx.2

/-- *A based automorphism preserves the fundamental alcove.* -/
theorem image_coweightAffineHom_fundamentalAlcove {g : P.Aut} (hg : g ∈ b.basedAut) :
    P.coweightAffineHom g '' fundamentalAlcove P b = fundamentalAlcove P b := by
  refine (image_subset_iff.2 fun x hx ↦
    coweightAffineHom_apply_mem_fundamentalAlcove hg hx).antisymm fun y hy ↦
      ⟨P.coweightAffineHom g⁻¹ y, coweightAffineHom_apply_mem_fundamentalAlcove (inv_mem hg) hy, ?_⟩
  rw [map_inv, AffineEquiv.inv_def]
  exact AffineEquiv.apply_symm_apply _ y

variable (P b) in
/-- *The based automorphisms normalize the stabilizer $`\Omega` of the fundamental alcove*, since
they normalize the extended affine Weyl group and preserve the fundamental alcove. -/
theorem map_basedAut_le_normalizer_fundamentalAlcoveStabilizer :
    b.basedAut.map P.coweightAffineHom ≤
      Subgroup.normalizer (P.fundamentalAlcoveStabilizer b : Set (N ≃ᵃ[R] N)) := by
  rw [Subgroup.le_normalizer_iff]
  rintro _ ⟨g, hg, rfl⟩ f hf
  rw [mem_fundamentalAlcoveStabilizer] at hf ⊢
  obtain ⟨hf, hfA⟩ := hf
  refine ⟨(P.range_coweightAffineHom_le_normalizer_extendedAffineWeylGroup ⟨g, rfl⟩ f).mp hf, ?_⟩
  rw [AffineEquiv.coe_mul, AffineEquiv.coe_mul, image_comp, image_comp, ← map_inv,
    image_coweightAffineHom_fundamentalAlcove (inv_mem hg), hfA,
    image_coweightAffineHom_fundamentalAlcove hg]

variable (b) in
/-- The action of the based automorphisms on the stabilizer $`\Omega` of the fundamental alcove by
conjugation, $`\delta \cdot \omega = \delta \omega \delta^{-1}`, where $`\delta` acts on the
coweight space through {name}`RootPairing.coweightAffineHom`. This is the action defining the
semidirect product $`\Omega \rtimes \Gamma_{\mathrm{root}}`. -/
noncomputable def Base.conjFundamentalAlcoveStabilizer :
    b.basedAut →* MulAut (P.fundamentalAlcoveStabilizer b) :=
  (P.fundamentalAlcoveStabilizer b).normalizerMonoidHom.comp
    ((P.coweightAffineHom.comp b.basedAut.subtype).codRestrict _ fun δ ↦
      map_basedAut_le_normalizer_fundamentalAlcoveStabilizer P b ⟨δ, δ.property, rfl⟩)

/-- A based automorphism {lean}`δ` acts on $`\Omega` by $`\omega \mapsto \delta \omega \delta^{-1}`.
-/
@[simp]
theorem Base.coe_conjFundamentalAlcoveStabilizer_apply (δ : b.basedAut)
    (ω : P.fundamentalAlcoveStabilizer b) :
    (b.conjFundamentalAlcoveStabilizer δ ω : N ≃ᵃ[R] N) =
      P.coweightAffineHom δ * ω * (P.coweightAffineHom δ)⁻¹ :=
  (rfl)

/-- The translation part of $`\delta \omega \delta^{-1}` is $`\delta (\omega 0)`, since {lean}`δ`
acts linearly. -/
theorem Base.conjFundamentalAlcoveStabilizer_apply_zero (δ : b.basedAut)
    (ω : P.fundamentalAlcoveStabilizer b) :
    (b.conjFundamentalAlcoveStabilizer δ ω : N ≃ᵃ[R] N) 0 =
      (δ : P.Aut).coweightEquiv.symm (ω.val 0) := by
  simp only [coe_conjFundamentalAlcoveStabilizer_apply, AffineEquiv.coe_mul, Function.comp_apply,
    ← map_inv, coweightAffineHom_apply, map_zero]

/-- *The map $`\Omega \to P\lor / Q\lor` is equivariant for the based automorphisms*: the class of
the translation part of $`\delta \omega \delta^{-1}` is the image under {lean}`δ` of the class of
the translation part of {lean}`ω`. Over an archimedean field this map is the isomorphism
{name}`RootPairing.fundamentalAlcoveStabilizerEquivQuotient`. -/
theorem fundamentalAlcoveStabilizerToQuotient_conjFundamentalAlcoveStabilizer (δ : b.basedAut)
    (ω : P.fundamentalAlcoveStabilizer b) :
    P.fundamentalAlcoveStabilizerToQuotient b (b.conjFundamentalAlcoveStabilizer δ ω) =
      .ofAdd (P.coweightQuotientHom δ (P.fundamentalAlcoveStabilizerToQuotient b ω).toAdd) := by
  simp only [fundamentalAlcoveStabilizerToQuotient_apply, toAdd_ofAdd, coweightQuotientHom_mk,
    Base.conjFundamentalAlcoveStabilizer_apply_zero]

end Alcove

end RootPairing
