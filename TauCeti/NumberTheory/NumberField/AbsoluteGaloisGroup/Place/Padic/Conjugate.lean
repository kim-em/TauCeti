/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.RingTheory.Valuation.Ramification.Comap
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation of $`p`-adic places of algebraically closed extensions

Let $`c \colon \Omega' \simeq_{+*} \Omega` be a ring isomorphism between algebraically closed normal
extensions $`\Omega' / E'` and $`\Omega / E`, and let $`\varphi`, a monoid homomorphism from the
group of $`E'`-algebra automorphisms of $`\Omega'` to the group of $`E`-algebra automorphisms of
$`\Omega`, be intertwined with $`c` in the sense that $`\varphi(g)(c(x)) = c(g(x))` for all $`g` and
$`x`. When a valuation subring of $`\Omega` is induced by an embedding $`e`, a ring homomorphism
from $`\Omega` to {name}`PadicAlgCl` $`p`,, precomposing $`e` with $`c` intertwines
{name}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` with
{name}`ValuationSubring.decompositionSubgroupComap`
({forward}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv`).

## Main results

* {forward}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv`: compatibility of
  {name (full := TauCeti.PadicAlgCl.decompositionSubgroupEquiv)}`decompositionSubgroupEquiv` with
  precomposition by a ring isomorphism $`c \colon \Omega' \simeq_{+*} \Omega` intertwined with
  $`\varphi`, a monoid homomorphism from the group of $`E'`-algebra automorphisms of $`\Omega'` to
  the group of $`E`-algebra automorphisms of $`\Omega`,.

## Provenance

Adapted and generalized from the source's lemma on composing p-adic place embeddings in
[src/Lib/GaloisRep/Main/LocalConditions.lean][LocalConditions] of {lit}`grh-lean`
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), stated for arbitrary algebraically closed normal extensions $`\Omega' / E'` and $`\Omega / E`
and ring isomorphisms $`c \colon \Omega' \simeq_{+*} \Omega`.

[LocalConditions]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/LocalConditions.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open ValuationSubring

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime] (E E' : Type*) {Ω Ω' : Type*}
  [Field E] [Field E'] [Field Ω] [Field Ω']
  [Algebra E Ω] [Algebra E' Ω'] [Normal E Ω] [Normal E' Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']

/-- For {lean}`g` in the decomposition group of $`e \circ c` over {lean}`E'`,
{name}`decompositionSubgroupEquiv` for $`e \circ c` sends {lean}`g` to the image of {lean}`φ g`
(read through {name}`ValuationSubring.decompositionSubgroupComap`) under
{name}`decompositionSubgroupEquiv` for {lean}`e`, whenever {lean}`φ : (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω)`
satisfies $`\varphi(g)(c(x)) = c(g(x))` for all {lean}`g` and $`x`. -/
theorem decompositionSubgroupEquiv_comp_ringEquiv (e : Ω →+* PadicAlgCl p) (c : Ω' ≃+* Ω)
    {φ : (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x))
    (g : ((PadicAlgCl.integerValuationSubring p).comap
      (e.comp (c : Ω' →+* Ω))).decompositionSubgroup E') :
    (decompositionSubgroupEquiv E' (e.comp (c : Ω' →+* Ω)) g :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) =
      (decompositionSubgroupEquiv E e
        (((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroupComap c φ hφ
          (MulEquiv.subgroupCongr
            (by rw [ValuationSubring.comap_comap]) g)) :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  refine AlgEquiv.ext <| congrFun <|
    (RingHom.denseRange_padicAlgCl (e.comp (c : Ω' →+* Ω))).equalizer
      (AlgEquiv.continuous_padicAlgCl _) (AlgEquiv.continuous_padicAlgCl _)
      (funext fun x ↦ ?_)
  refine (decompositionSubgroupEquiv_apply_apply E' (e.comp (c : Ω' →+* Ω)) g x).trans ?_
  refine Eq.trans ?_ (decompositionSubgroupEquiv_apply_apply E e _ (c x)).symm
  simp [RingHom.comp_apply, hφ]

end TauCeti.PadicAlgCl
