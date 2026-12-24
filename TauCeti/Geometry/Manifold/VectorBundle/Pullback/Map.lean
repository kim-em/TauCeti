/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

import TauCeti.Topology.FiberBundle.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback bundles along a diffeomorphism of the new base

Let $`E` be a fibre bundle over $`B`, let $`g : B' \to B` be a $`C^n` map, and let
$`\Phi : B'' \simeq B'` be a $`C^n` diffeomorphism. Any map $`f : B'' \to B` with
$`g \circ \Phi = f` gives two pullback bundles, {forward_lean}`f *ᵖ E` over $`B''` and
{forward_lean}`g *ᵖ E` over $`B'`, with the same fibres $`E(f(x)) = E(g(\Phi(x)))`. The map
$`\langle x, v\rangle \mapsto \langle\Phi x, v\rangle` of total spaces is a $`C^n` diffeomorphism
({forward}`Bundle.Pullback.mapDiffeomorph`). It lies over $`\Phi`
({forward}`Bundle.Pullback.proj_mapDiffeomorph`) and commutes with the canonical maps to the total
space of $`E` ({forward}`Bundle.Pullback.lift_mapDiffeomorph`); these two properties determine it,
by {name}`Bundle.Pullback.totalSpace_ext`.

The equation $`g \circ \Phi = f` is a hypothesis, not a definitional equality. This lets a bundle
pulled back along one natural projection be compared with a bundle pulled back along another one
that agrees with it only up to a diffeomorphism of the bases. An example is the projection of an
associated bundle $`M \times_G (G / K) \to M / G` and the projection $`M / K \to M / G` of orbit
spaces.

## Main definitions

* {forward}`Bundle.Pullback.mapDiffeomorph`: the diffeomorphism
  $`f \mathbin{{*}^{\mathrm{p}}} E \simeq g \mathbin{{*}^{\mathrm{p}}} E` of total spaces over a
  diffeomorphism $`\Phi` of the bases, when $`g \circ \Phi = f`.

## Main results

* {forward}`Bundle.Pullback.proj_mapDiffeomorph`, {forward}`Bundle.Pullback.lift_mapDiffeomorph`,
  {forward}`Bundle.Pullback.proj_mapDiffeomorph_symm`,
  {forward}`Bundle.Pullback.lift_mapDiffeomorph_symm`: the diffeomorphism and its inverse lie over
  $`\Phi` and $`\Phi^{-1}` and commute with the canonical maps to the total space of $`E`.

## References

* D. Husemoller, _Fibre Bundles_, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 2 (induced bundles).
-/

public section

open Bundle
open scoped Manifold

namespace Bundle.Pullback

section Aux

variable {F B B' B'' : Type*} {E : B → Type*}

/-- The map $`\langle x, v\rangle \mapsto \langle\varphi x, v\rangle` from {lean}`f *ᵖ E` to
{lean}`g *ᵖ E` over a map {lean}`φ` with $`g \circ \varphi = f`, the fibre $`E(f(x))` being
identified with $`E(g(\varphi(x)))` along this equation. -/
private def mapAux (φ : B'' → B') (f : B'' → B) (g : B' → B) (h : ∀ x, g (φ x) = f x)
    (p : TotalSpace F (f *ᵖ E)) : TotalSpace F (g *ᵖ E) :=
  ⟨φ p.proj, cast (congrArg E (h p.proj).symm) p.snd⟩

private theorem lift_mapAux (φ : B'' → B') (f : B'' → B) (g : B' → B) (h : ∀ x, g (φ x) = f x)
    (p : TotalSpace F (f *ᵖ E)) :
    Pullback.lift g (mapAux φ f g h p) = Pullback.lift f p :=
  TotalSpace.ext (h p.proj) (cast_heq _ _)

end Aux

variable {𝕜 F EB HB EB' HB' EB'' HB'' B B' B'' K L : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [NormedAddCommGroup EB''] [NormedSpace 𝕜 EB''] [TopologicalSpace HB'']
  {IB'' : ModelWithCorners 𝕜 EB'' HB''} [TopologicalSpace B''] [ChartedSpace HB'' B'']
  {E : B → Type*} [∀ x, Nonempty (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [FunLike K B' B] [ContinuousMapClass K B' B] [FunLike L B'' B] [ContinuousMapClass L B'' B]
  {n : WithTop ℕ∞}

private theorem contMDiff_mapAux {φ : B'' → B'} (hφ : ContMDiff IB'' IB' n φ) (f : L) {g : K}
    (hg : ContMDiff IB' IB n g) (h : ∀ x, g (φ x) = f x) :
    ContMDiff (IB''.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F)) n (mapAux (F := F) (E := E) φ f g h) := by
  have hf : ContMDiff IB'' IB n f := (hg.comp hφ).congr fun x ↦ (h x).symm
  refine (contMDiff_iff g hg).2 ⟨hφ.comp (contMDiff_proj _), ?_⟩
  exact (contMDiff_lift f hf).congr fun p ↦ lift_mapAux φ f g h p

variable (E) in
/-- *Pulling back along a diffeomorphism of the new base.* For a diffeomorphism
$`\Phi : B'' \simeq B'`, a $`C^n` map $`g : B' \to B` and a map $`f : B'' \to B` with
$`g \circ \Phi = f`, the map $`\langle x, v\rangle \mapsto \langle\Phi x, v\rangle` is a $`C^n`
diffeomorphism from the total space of {lean}`f *ᵖ E` onto that of {lean}`g *ᵖ E`, the fibre
$`E(f(x))` being identified with $`E(g(\Phi(x)))` along the equation. It lies over {lean}`Φ`
({forward}`Bundle.Pullback.proj_mapDiffeomorph`) and commutes with the canonical maps to the total
space of {lean}`E` ({forward}`Bundle.Pullback.lift_mapDiffeomorph`). -/
def mapDiffeomorph (Φ : B'' ≃ₘ^n⟮IB'', IB'⟯ B') {f : L} {g : K} (hg : ContMDiff IB' IB n g)
    (h : ∀ x, g (Φ x) = f x) :
    TotalSpace F ((f : B'' → B) *ᵖ E) ≃ₘ^n⟮IB''.prod 𝓘(𝕜, F), IB'.prod 𝓘(𝕜, F)⟯
      TotalSpace F ((g : B' → B) *ᵖ E) where
  toFun := mapAux Φ f g h
  invFun := mapAux Φ.symm g f fun y ↦ by rw [← h, Φ.apply_symm_apply]
  left_inv p := totalSpace_ext (Φ.symm_apply_apply p.proj) (by rw [lift_mapAux, lift_mapAux])
  right_inv q := totalSpace_ext (Φ.apply_symm_apply q.proj) (by rw [lift_mapAux, lift_mapAux])
  contMDiff_toFun := contMDiff_mapAux Φ.contMDiff f hg h
  contMDiff_invFun := contMDiff_mapAux Φ.symm.contMDiff g ((hg.comp Φ.contMDiff).congr
    fun x ↦ (h x).symm) fun y ↦ by rw [← h, Φ.apply_symm_apply]

variable (Φ : B'' ≃ₘ^n⟮IB'', IB'⟯ B') {f : L} {g : K} (hg : ContMDiff IB' IB n g)
  (h : ∀ x, g (Φ x) = f x)

/-- The diffeomorphism $`f \mathbin{{*}^{\mathrm{p}}} E \simeq g \mathbin{{*}^{\mathrm{p}}} E` lies
over {lean}`Φ`. -/
@[simp]
theorem proj_mapDiffeomorph (p : TotalSpace F ((f : B'' → B) *ᵖ E)) :
    (mapDiffeomorph E Φ hg h p).proj = Φ p.proj :=
  (rfl)

/-- The diffeomorphism $`f \mathbin{{*}^{\mathrm{p}}} E \simeq g \mathbin{{*}^{\mathrm{p}}} E`
commutes with the canonical maps to the total space of {lean}`E`. -/
@[simp]
theorem lift_mapDiffeomorph (p : TotalSpace F ((f : B'' → B) *ᵖ E)) :
    Pullback.lift g (mapDiffeomorph E Φ hg h p) = Pullback.lift f p :=
  lift_mapAux Φ f g h p

/-- The inverse diffeomorphism
$`g \mathbin{{*}^{\mathrm{p}}} E \simeq f \mathbin{{*}^{\mathrm{p}}} E` lies over $`\Phi^{-1}`. -/
@[simp]
theorem proj_mapDiffeomorph_symm (q : TotalSpace F ((g : B' → B) *ᵖ E)) :
    ((mapDiffeomorph E Φ hg h).symm q).proj = Φ.symm q.proj :=
  (rfl)

/-- The inverse diffeomorphism
$`g \mathbin{{*}^{\mathrm{p}}} E \simeq f \mathbin{{*}^{\mathrm{p}}} E` commutes with the canonical
maps to the total space of {lean}`E`. -/
@[simp]
theorem lift_mapDiffeomorph_symm (q : TotalSpace F ((g : B' → B) *ᵖ E)) :
    Pullback.lift f ((mapDiffeomorph E Φ hg h).symm q) = Pullback.lift g q :=
  lift_mapAux Φ.symm g f (fun y ↦ by rw [← h, Φ.apply_symm_apply]) q

end Bundle.Pullback
