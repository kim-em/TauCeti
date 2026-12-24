/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineLine
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.StrictTransform.Basic
public import TauCeti.Examples.AlgebraicGeometry.Blowup.Modification
import scripts.DocRoles

set_option doc.verso true

/-!
# The strict transform of a line under the blowup of the plane at the origin

Let $`b : \operatorname{Bl}_0 \mathbb{A}^2_k \longrightarrow \mathbb{A}^2_k` be the blowup of
$`\mathbb{A}^2_k = \operatorname{Spec} k[x, y]` at the origin and
$`L = V(y) = \operatorname{Spec} k[t]` the line $`y = 0`, embedded by $`x \mapsto t`,
$`y \mapsto 0`. The ideal of the origin pulls back to the ideal $`(t)` of the origin of $`L`, which
is an effective Cartier divisor since $`t` is a nonzerodivisor. Hence the blowup
$`\operatorname{Bl}_{(t)} L \longrightarrow L` is an isomorphism
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.isIso_blowupToBase_iff)}`Scheme.IdealSheafData.isIso_blowupToBase_iff`),
and the strict transform of $`L`, the ideal sheaf of the closed immersion
$`\operatorname{Bl}_{(t)} L \longrightarrow L \times_{\mathbb{A}^2} \operatorname{Bl}_0 \mathbb{A}^2`
({name (full := AlgebraicGeometry.Scheme.Hom.strictTransform_blowupToBase)}`Scheme.Hom.strictTransform_blowupToBase`),
is the ideal sheaf of a closed immersion
$`L \longrightarrow L \times_{\mathbb{A}^2} \operatorname{Bl}_0 \mathbb{A}^2` that is a section of
the projection to $`L`: the strict transform is a copy of the line. The exceptional divisor of
$`\operatorname{Bl}_0 \mathbb{A}^2` pulls back along it to the origin $`V(t)` of $`L`, a single
point.

* {forward}`TauCeti.BlowupStrictTransformLineExample.lineι`: the line $`V(y)`.
* {forward}`TauCeti.BlowupStrictTransformLineExample.comap_originIdealSheaf_lineι`: the origin pulls
  back to $`V(t)`.
* {forward}`TauCeti.BlowupStrictTransformLineExample.isIso_blowupToBase`: the blowup of $`L` at the
  origin is an isomorphism.
* {forward}`TauCeti.BlowupStrictTransformLineExample.strictTransformι`: the closed immersion of $`L`
  onto its strict transform, with
  {forward (full := TauCeti.BlowupStrictTransformLineExample.ker_strictTransformι)}`ker_strictTransformι`
  and
  {forward (full := TauCeti.BlowupStrictTransformLineExample.strictTransformι_fst)}`strictTransformι_fst`.
* {forward}`TauCeti.BlowupStrictTransformLineExample.comap_comap_strictTransformι_snd`: the
  exceptional divisor pulls back to $`V(t)`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.BlowupStrictTransformLineExample

open BlowupModificationExample Scheme.IdealSheafData

variable (k : Type) [Field k]

/-- The line $`V(y)` in $`\mathbb{A}^2_k = \operatorname{Spec} k[x, y]`, as
$`\operatorname{Spec} k[t] \longrightarrow \operatorname{Spec} k[x, y]` with $`x \mapsto t` and
$`y \mapsto 0`. -/
abbrev lineι : Spec (.of (Polynomial k)) ⟶ Spec (.of (MvPolynomial (Fin 2) k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![Polynomial.X, 0]).toRingHom)

/-- The ideal of the origin of $`\mathbb{A}^2_k` pulls back to the ideal $`(t)` of the origin of the
line. -/
theorem comap_originIdealSheaf_lineι :
    (originIdealSheaf k).comap (lineι k) = (Polynomial.X : Polynomial k).zeroIdealSheaf := by
  rw [originIdealSheaf_def, comap_ofIdealSpec,
    Polynomial.zeroIdealSheaf_eq_ofIdealTop, Ideal.map_span, Set.image_pair]
  simp [Set.pair_comm _ (0 : Polynomial k)]

/-- The origin of the line is an effective Cartier divisor. -/
theorem isEffectiveCartier_comap_originIdealSheaf_lineι :
    ((originIdealSheaf k).comap (lineι k)).IsEffectiveCartier := by
  rw [comap_originIdealSheaf_lineι]
  exact Polynomial.monic_X.isRelativeEffectiveCartier_zeroIdealSheaf.isEffectiveCartier

/-- The blowup of the line at the origin is an isomorphism. -/
instance isIso_blowupToBase : IsIso ((originIdealSheaf k).comap (lineι k)).blowupToBase :=
  (isIso_blowupToBase_iff _).mpr (isEffectiveCartier_comap_originIdealSheaf_lineι k)

/-- The closed immersion
$`L \longrightarrow L \times_{\mathbb{A}^2} \operatorname{Bl}_0 \mathbb{A}^2` of the line onto its
strict transform. -/
def strictTransformι :
    Spec (.of (Polynomial k)) ⟶ pullback (lineι k) (originIdealSheaf k).blowupToBase :=
  inv ((originIdealSheaf k).comap (lineι k)).blowupToBase ≫
    (originIdealSheaf k).blowupBaseChangeHom (lineι k)

/-- The strict transform of the line is a section of the projection to the line. -/
@[reassoc (attr := simp)]
theorem strictTransformι_fst : strictTransformι k ≫ pullback.fst _ _ = 𝟙 _ := by
  simp [strictTransformι]

/-- {name}`strictTransformι` is a closed immersion. -/
instance isClosedImmersion_strictTransformι : IsClosedImmersion (strictTransformι k) := by
  rw [strictTransformι]
  infer_instance

/-- *The strict transform of the line is the line.* The strict transform of $`L` under the blowup of
$`\mathbb{A}^2_k` at the origin is the ideal sheaf of the closed immersion {name}`strictTransformι`
of $`L` into $`L \times_{\mathbb{A}^2} \operatorname{Bl}_0 \mathbb{A}^2`. -/
theorem ker_strictTransformι :
    (strictTransformι k).ker = Scheme.Hom.strictTransform (lineι k)
      (originIdealSheaf k).blowupToBase (originIdealSheaf k).support.compl := by
  rw [Scheme.Hom.strictTransform_blowupToBase, strictTransformι, Scheme.Hom.ker_comp_of_isIso]

/-- *The exceptional divisor meets the strict transform of the line in the origin.* The exceptional
divisor of $`\operatorname{Bl}_0 \mathbb{A}^2_k` pulls back along
$`L \longrightarrow L \times_{\mathbb{A}^2} \operatorname{Bl}_0 \mathbb{A}^2 \longrightarrow \operatorname{Bl}_0 \mathbb{A}^2`
to the ideal $`(t)` of the origin of $`L`. -/
theorem comap_comap_strictTransformι_snd :
    ((originIdealSheaf k).comap (originIdealSheaf k).blowupToBase).comap
        (strictTransformι k ≫ pullback.snd _ _) = (Polynomial.X : Polynomial k).zeroIdealSheaf := by
  rw [strictTransformι, Category.assoc, blowupBaseChangeHom_snd, comap_comp, comap_comap_blowupMap,
    ← comap_comp, IsIso.inv_hom_id, comap_id, comap_originIdealSheaf_lineι]

end TauCeti.BlowupStrictTransformLineExample
