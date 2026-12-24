/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.CircleFamily.Torus
public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Torus.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The angle and time forms of products of families of tori

For finitely many positive period functions $`p i : B \to \mathbb{R}_{>0}`, the family
{forward_lean}`TauCeti.TorusFamily p` carries for each factor $`i` the angle form $`\beta_i`
({name}`TauCeti.TorusFamily.angleForm`) and, for a smooth period function, the time form
$`\eta_i = p_i \beta_i` ({name}`TauCeti.TorusFamily.timeForm`). This file shows that these forms are
compatible with products of families.

For a second family, of periods $`q k : B' \to \mathbb{R}_{>0}`, the product family over
$`B \times B'`, of the periods {forward_lean}`TauCeti.TorusFamily.prodPeriod p q` indexed by
$`\iota \oplus \kappa`, splits as the product of the two families
({name}`TauCeti.TorusFamily.prodDiffeomorph`). The first factor of the splitting pulls the angle
form $`\beta_i` of $`p` back to the angle form $`\beta_{\operatorname{inl}(i)}` of the product
family, and the time form $`\eta_i` of $`p` back to the time form $`\eta_{\operatorname{inl}(i)}`;
the second factor does the same for $`q` and the factors $`\operatorname{inr}(k)`.

## Main results

* {forward}`TauCeti.TorusFamily.mpullback_fst_prodDiffeomorph_angleForm`,
  {forward}`TauCeti.TorusFamily.mpullback_snd_prodDiffeomorph_angleForm`: the angle forms of the
  factors.
* {forward}`TauCeti.TorusFamily.mpullback_fst_prodDiffeomorph_timeForm`,
  {forward}`TauCeti.TorusFamily.mpullback_snd_prodDiffeomorph_timeForm`: the time forms of the
  factors.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace TorusFamily

variable {B ι : Type*} [Fintype ι] (p : ι → B → PositivePeriod) {EB HB : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-! ### Products -/

section Prod

variable {B' κ : Type*} [Fintype κ] (q : κ → B' → PositivePeriod) {EB' HB' : Type*}
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  (IB' : ModelWithCorners ℝ EB' HB') [TopologicalSpace B'] [ChartedSpace HB' B']
  [IsManifold IB' ∞ B']

/-- Pull a form on the family of circles of {lean}`p i` back through the coordinate {lean}`i` and
the first factor of the splitting, as the pullback through the coordinate {lean}`(.inl i : ι ⊕ κ)`
of the product family of its base change along the first projection. -/
private theorem mpullback_fst_prodDiffeomorph_mpullback_coord (i : ι)
    (φ : SmoothForm (IB.prod 𝓘(ℝ)) (CircleFamily.Pullback (p i)) ℝ 1) :
    SmoothForm.mpullback (Prod.fst ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_fst.comp (prodDiffeomorph p q IB IB' ∞).contMDiff)
        (SmoothForm.mpullback (coord p i) (contMDiff_coord p IB ∞ i) φ) =
      SmoothForm.mpullback (coord (prodPeriod p q) (.inl i))
        (contMDiff_coord (prodPeriod p q) (IB.prod IB') ∞ (.inl i))
        (SmoothForm.mpullback (CircleFamily.Pullback.comap (p i) Prod.fst)
          (CircleFamily.Pullback.contMDiff_comap (p i) Prod.fst IB (contMDiff_fst (J := IB'))) φ) :=
  SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _
    (funext (coord_fst_prodDiffeomorph p q IB IB' i)) φ

/-- Pull a form on the family of circles of {lean}`q k` back through the coordinate {lean}`k` and
the second factor of the splitting, as the pullback through the coordinate $`\operatorname{inr}(k)`
of the product family of its base change along the second projection. -/
private theorem mpullback_snd_prodDiffeomorph_mpullback_coord (k : κ)
    (φ : SmoothForm (IB'.prod 𝓘(ℝ)) (CircleFamily.Pullback (q k)) ℝ 1) :
    SmoothForm.mpullback (Prod.snd ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_snd.comp (prodDiffeomorph p q IB IB' ∞).contMDiff)
        (SmoothForm.mpullback (coord q k) (contMDiff_coord q IB' ∞ k) φ) =
      SmoothForm.mpullback (coord (prodPeriod p q) (.inr k))
        (contMDiff_coord (prodPeriod p q) (IB.prod IB') ∞ (.inr k))
        (SmoothForm.mpullback (CircleFamily.Pullback.comap (q k) Prod.snd)
          (CircleFamily.Pullback.contMDiff_comap (q k) Prod.snd IB' (contMDiff_snd (I := IB))) φ) :=
  SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _
    (funext (coord_snd_prodDiffeomorph p q IB IB' k)) φ

/-- The first factor of the splitting of the product family pulls the angle form $`\beta_i` of the
family of {lean}`p` back to the angle form $`\beta_{\operatorname{inl}(i)}` of the product family.
-/
@[simp]
theorem mpullback_fst_prodDiffeomorph_angleForm (i : ι) :
    SmoothForm.mpullback (Prod.fst ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_fst.comp (prodDiffeomorph p q IB IB' ∞).contMDiff) (angleForm p IB i) =
      angleForm (prodPeriod p q) (IB.prod IB') (.inl i) := by
  rw [← mpullback_coord_angleForm p IB i, mpullback_fst_prodDiffeomorph_mpullback_coord,
    CircleFamily.Pullback.mpullback_comap_angleForm (p i) IB Prod.fst contMDiff_fst]
  -- The period of the factor `inl i` is `p i ∘ Prod.fst` by definition of `prodPeriod`.
  exact mpullback_coord_angleForm (prodPeriod p q) (IB.prod IB') (.inl i)

/-- The second factor of the splitting of the product family pulls the angle form $`\beta_k` of the
family of {lean}`q` back to the angle form $`\beta_{\operatorname{inr}(k)}` of the product family.
-/
@[simp]
theorem mpullback_snd_prodDiffeomorph_angleForm (k : κ) :
    SmoothForm.mpullback (Prod.snd ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_snd.comp (prodDiffeomorph p q IB IB' ∞).contMDiff) (angleForm q IB' k) =
      angleForm (prodPeriod p q) (IB.prod IB') (.inr k) := by
  rw [← mpullback_coord_angleForm q IB' k, mpullback_snd_prodDiffeomorph_mpullback_coord,
    CircleFamily.Pullback.mpullback_comap_angleForm (q k) IB' Prod.snd contMDiff_snd]
  -- The period of the factor `inr k` is `q k ∘ Prod.snd` by definition of `prodPeriod`.
  exact mpullback_coord_angleForm (prodPeriod p q) (IB.prod IB') (.inr k)

/-- The first factor of the splitting of the product family pulls the time form $`\eta_i` of the
family of {lean}`p` back to the time form $`\eta_{\operatorname{inl}(i)}` of the product family. -/
@[simp]
theorem mpullback_fst_prodDiffeomorph_timeForm (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i)) :
    SmoothForm.mpullback (Prod.fst ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_fst.comp (prodDiffeomorph p q IB IB' ∞).contMDiff) (timeForm p IB i hp) =
      timeForm (prodPeriod p q) (IB.prod IB') (.inl i) (hp.comp contMDiff_fst) := by
  rw [← mpullback_coord_timeForm p IB i hp, mpullback_fst_prodDiffeomorph_mpullback_coord,
    CircleFamily.Pullback.mpullback_comap_timeForm (p i) IB Prod.fst hp contMDiff_fst]
  -- The period of the factor `inl i` is `p i ∘ Prod.fst` by definition of `prodPeriod`.
  exact mpullback_coord_timeForm (prodPeriod p q) (IB.prod IB') (.inl i) (hp.comp contMDiff_fst)

/-- The second factor of the splitting of the product family pulls the time form $`\eta_k` of the
family of {lean}`q` back to the time form $`\eta_{\operatorname{inr}(k)}` of the product family. -/
@[simp]
theorem mpullback_snd_prodDiffeomorph_timeForm (k : κ) (hq : ContMDiff IB' 𝓘(ℝ) ∞ (q k)) :
    SmoothForm.mpullback (Prod.snd ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_snd.comp (prodDiffeomorph p q IB IB' ∞).contMDiff) (timeForm q IB' k hq) =
      timeForm (prodPeriod p q) (IB.prod IB') (.inr k) (hq.comp contMDiff_snd) := by
  rw [← mpullback_coord_timeForm q IB' k hq, mpullback_snd_prodDiffeomorph_mpullback_coord,
    CircleFamily.Pullback.mpullback_comap_timeForm (q k) IB' Prod.snd hq contMDiff_snd]
  -- The period of the factor `inr k` is `q k ∘ Prod.snd` by definition of `prodPeriod`.
  exact mpullback_coord_timeForm (prodPeriod p q) (IB.prod IB') (.inr k) (hq.comp contMDiff_snd)

end Prod

end TorusFamily

end TauCeti
