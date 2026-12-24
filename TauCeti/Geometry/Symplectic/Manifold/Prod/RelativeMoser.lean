/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ProdUnion
public import TauCeti.Geometry.Symplectic.Manifold.Moser.Path
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import TauCeti.Geometry.Symplectic.MixedWedge
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative Moser deformation to a product form on a product of surfaces

Let $`\sigma` and $`\tau` be area forms on two surfaces $`M` and $`N`, and
$`\omega = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau` the product form on
$`M \times N` ({name}`TauCeti.SmoothTwoForm.prod`). Let $`\beta` be a two-form on $`M \times N`
which is positive on both coordinate planes at every point: $`\beta((v, 0), (v', 0)) > 0` whenever
$`\sigma(v, v') > 0`, and $`\beta((0, w), (0, w')) > 0` whenever $`\tau(w, w') > 0`; and suppose
$`\beta \land \beta > 0` on the quadruples $`((v, 0), (v', 0), (0, w), (0, w'))` of the product
orientation. These are the conditions met by the pullback $`\beta = F'^* \omega` of the product form
along the diffeomorphism $`F'` of $`S^2 \times S^2` built from the two rulings by holomorphic
spheres in Gromov's recognition of the standard symplectic $`\mathbb{R}^4` and $`S^2 \times S^2`,
after its relative adjustment near the two cap spheres.

*The mixed-wedge path.* By the four-dimensional mixed-wedge lemma
({name}`ContinuousAlternatingMap.nondegenerate_of_mem_segment`), every form
$`\omega + s (\beta - \omega)` with $`s \in [0, 1]` is nondegenerate
({forward}`TauCeti.SmoothTwoForm.isNondegenerate_prod_add_smul_sub`), and it is symplectic when
$`\sigma`, $`\tau` and $`\beta` are closed
({forward}`TauCeti.SmoothTwoForm.isSymplectic_prod_add_smul_sub`).

*Moser's argument relative to the caps.* Suppose moreover that $`M` and $`N` are compact, that
$`\beta - \omega = d\alpha` is exact, and that $`\beta = \omega` on an open set $`U` without first
de Rham cohomology. Then $`\alpha` is closed on $`U`, so it is exact there, and subtracting the
differential of a cut-off primitive
({name}`TauCeti.exists_eventuallyEq_mextDerivₗ_of_forall_mem_mextDeriv_eq_zero`) makes it vanish
near any closed $`K \subseteq U` without changing $`d\alpha`. Moser's theorem along the path
relative to $`K` ({name}`TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq`) then
gives a diffeomorphism $`\varphi` with $`\varphi^* \beta = \omega` which fixes every point near $`K`
({forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq_prod`).

*The square of a pullback.* For $`\beta = F'^* \omega` with $`F'` a diffeomorphism, the condition on
$`\beta \land \beta` follows from the others when $`M` and $`N` are connected and
$`F'^* \omega = \omega` at a single point. Then $`F'` preserves the symplectic orientation of
$`\omega` at that point, hence at every point, so $`(F'^* \omega)^2` is a positive multiple of
$`\omega^2` everywhere
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_wedgePow_mpullback_eq_smul`), and
$`\omega^2` takes the value $`2 \sigma(v, v') \tau(w, w')` on the quadruples above
({name}`TauCeti.SmoothTwoForm.wedgePow_two_apply_mpullback_prod_pos`).

For the cap neighbourhood $`U = (D \times N) \cup (M \times D')` of simply connected open sets
$`D \subseteq M` and $`D' \subseteq N` in simply connected $`M` and $`N`, such as discs about
$`\infty` in $`S^2`, the first cohomology of $`U` vanishes
({name}`TauCeti.subsingleton_deRhamCohomology_one_prod_univ_sup_univ_prod`). So a diffeomorphism
$`F'` of $`M \times N` whose pullback $`F'^* \omega` is positive on both coordinate planes, is
cohomologous to $`\omega` and agrees with $`\omega` on $`U` is corrected to the symplectomorphism
$`F' \circ \varphi` of $`\omega`, which equals $`F'` near the smaller caps
$`(C \times N) \cup (M \times C')` for closed $`C \subseteq D`, $`C' \subseteq D'`
({forward}`TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_caps`). Exactness of
$`F'^* \omega - \omega` is a hypothesis here: it is the equality of the de Rham classes of
$`F'^* \omega` and $`\omega`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.isNondegenerate_prod_add_smul_sub`: the mixed-wedge path from the
  product form to $`\beta` is nondegenerate.
* {forward}`TauCeti.SmoothTwoForm.isSymplectic_prod_add_smul_sub`: it is a path of symplectic forms
  when $`\sigma`, $`\tau` and $`\beta` are closed.
* {forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq_prod`: Moser's
  theorem along this path, relative to a closed subset of an open set without first cohomology on
  which $`\beta` is the product form.
* {forward}`TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_caps`: the
  symplectomorphism agreeing near the caps with a diffeomorphism whose pullback of the product form
  is positive on both coordinate planes, cohomologous to the product form and equal to it on the
  caps.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (the mixed-wedge path and the
  relative Moser argument near the two cap spheres).
* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. 82 (1985),
  307–347, §0.3.C.
-/

public section

open Set Filter TopologicalSpace Module
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N} {β : SmoothTwoForm (I.prod J) (M × N)}

/-- *The mixed-wedge path on a product of surfaces is nondegenerate.* Let {lean}`σ` and {lean}`τ` be
nondegenerate two-forms on surfaces {lean}`M` and {lean}`N`, and {lean}`β` a two-form on
$`M \times N` which is positive on both coordinate planes, with positive square on the quadruples
$`((v, 0), (v', 0), (0, w), (0, w'))` of the product orientation. Then every form
$`\omega + s (\beta - \omega)` with $`s \in [0, 1]` on the segment from the product form
$`\omega = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau` to {lean}`β` is nondegenerate.
-/
theorem isNondegenerate_prod_add_smul_sub (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2)
    (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate)
    (hβ₁ : ∀ (p : M × N) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < β.eval₂ p (v, 0) (v', 0))
    (hβ₂ : ∀ (p : M × N) (w w' : TangentSpace J p.2), 0 < τ.eval₂ p.2 w w' →
      0 < β.eval₂ p (0, w) (0, w'))
    (hβ : ∀ (p : M × N) (v v' : TangentSpace I p.1) (w w' : TangentSpace J p.2),
      0 < σ.eval₂ p.1 v v' → 0 < τ.eval₂ p.2 w w' →
      0 < (β.val p).wedgePow 2
        (![(v, 0), (v', 0), (0, w), (0, w')] : Fin 4 → TangentSpace (I.prod J) p))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (σ.prod τ + s • (β - σ.prod τ)).IsNondegenerate := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have : Nontrivial E := nontrivial_of_finrank_eq_succ hE
  have : Nontrivial F := nontrivial_of_finrank_eq_succ hF
  rw [isNondegenerate_iff_separatingLeft]
  intro p u hu
  obtain ⟨v, v', hv⟩ := hσ.exists_pos_eval₂ p.1
  obtain ⟨w, w', hw⟩ := hτ.exists_pos_eval₂ p.2
  -- `TangentSpace (I.prod J) p` is the model space `E × F` by definition
  have : FiniteDimensional ℝ (TangentSpace (I.prod J) p) :=
    inferInstanceAs (FiniteDimensional ℝ (E × F))
  have h4 : finrank ℝ (TangentSpace (I.prod J) p) = 4 :=
    (finrank_prod (R := ℝ) (M := E) (M' := F)).trans (by rw [hE, hF])
  -- The value of the path at `p` lies on the segment between the values of `ω` and `β`.
  have hseg : (σ.prod τ + s • (β - σ.prod τ)).val p ∈ segment ℝ ((σ.prod τ).val p) (β.val p) := by
    refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply]
    module
  -- The hypotheses of the linear mixed-wedge lemma are read through `eval₂ φ p a b = φ_p ![a, b]`.
  have e (φ : SmoothTwoForm (I.prod J) (M × N)) (a b : TangentSpace (I.prod J) p) :
      φ.eval₂ p a b = φ.val p ![a, b] :=
    SmoothBundleForm.eval₂_apply φ p a b
  -- The product form pairs the two coordinate planes trivially and is positive on each.
  exact ContinuousAlternatingMap.nondegenerate_of_mem_segment h4 (prod_apply_inl_inr σ τ p v w)
    (prod_apply_inl_inr σ τ p v w') (prod_apply_inl_inr σ τ p v' w)
    (prod_apply_inl_inr σ τ p v' w') (hv.trans_eq (prod_apply_inl_inl σ τ p v v').symm)
    (hw.trans_eq (prod_apply_inr_inr σ τ p w w').symm) ((hβ₁ p v v' hv).trans_eq (e ..))
    ((hβ₂ p w w' hw).trans_eq (e ..)) (hβ p v v' w w' hv hw) hseg u fun z ↦ (e ..).symm.trans (hu z)

/-- *The mixed-wedge path on a product of surfaces is symplectic.* Let {lean}`σ` and {lean}`τ` be
symplectic forms on surfaces {lean}`M` and {lean}`N`, and {lean}`β` a closed two-form on
$`M \times N` which is positive on both coordinate planes, with positive square on the quadruples
$`((v, 0), (v', 0), (0, w), (0, w'))` of the product orientation. Then every form
$`\omega + s (\beta - \omega)` with $`s \in [0, 1]` on the segment from the product form
$`\omega = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau` to {lean}`β` is symplectic. -/
theorem isSymplectic_prod_add_smul_sub (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2)
    (hσ : σ.IsSymplectic) (hτ : τ.IsSymplectic) (hβc : β.IsClosed)
    (hβ₁ : ∀ (p : M × N) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < β.eval₂ p (v, 0) (v', 0))
    (hβ₂ : ∀ (p : M × N) (w w' : TangentSpace J p.2), 0 < τ.eval₂ p.2 w w' →
      0 < β.eval₂ p (0, w) (0, w'))
    (hβ : ∀ (p : M × N) (v v' : TangentSpace I p.1) (w w' : TangentSpace J p.2),
      0 < σ.eval₂ p.1 v v' → 0 < τ.eval₂ p.2 w w' →
      0 < (β.val p).wedgePow 2
        (![(v, 0), (v', 0), (0, w), (0, w')] : Fin 4 → TangentSpace (I.prod J) p))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (σ.prod τ + s • (β - σ.prod τ)).IsSymplectic := by
  have hω := isClosed_prod hσ.isClosed hτ.isClosed
  exact ⟨hω.add ((hβc.sub hω).smul s), isNondegenerate_prod_add_smul_sub hE hF
    hσ.isNondegenerate hτ.isNondegenerate hβ₁ hβ₂ hβ hs⟩

variable [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N] [CompactSpace M]
  [CompactSpace N]

/-- *Moser's theorem along the mixed-wedge path, relative to a set.* Let {lean}`σ` and {lean}`τ` be
symplectic forms on compact boundaryless surfaces {lean}`M` and {lean}`N`, and {lean}`β` a two-form
on $`M \times N` which is positive on both coordinate planes, with positive square on the quadruples
$`((v, 0), (v', 0), (0, w), (0, w'))` of the product orientation, and which differs from the product
form $`\omega = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau` by an exact form,
$`\beta - \omega = d\alpha`. Suppose that $`\beta = \omega` on an open set {lean}`U` without first
de Rham cohomology, and let $`K \subseteq U` be closed. Then there is a diffeomorphism $`\varphi` of
$`M \times N` which fixes every point near {lean}`K` and pulls {lean}`β` back to $`\omega`. -/
theorem exists_diffeomorph_eventually_fix_mpullback_eq_prod (hE : finrank ℝ E = 2)
    (hF : finrank ℝ F = 2) (hσ : σ.IsSymplectic) (hτ : τ.IsSymplectic)
    {α : SmoothForm (I.prod J) (M × N) ℝ 1} (hα : (β - σ.prod τ).val = mextDeriv α.val)
    (hβ₁ : ∀ (p : M × N) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < β.eval₂ p (v, 0) (v', 0))
    (hβ₂ : ∀ (p : M × N) (w w' : TangentSpace J p.2), 0 < τ.eval₂ p.2 w w' →
      0 < β.eval₂ p (0, w) (0, w'))
    (hβ : ∀ (p : M × N) (v v' : TangentSpace I p.1) (w w' : TangentSpace J p.2),
      0 < σ.eval₂ p.1 v v' → 0 < τ.eval₂ p.2 w w' →
      0 < (β.val p).wedgePow 2
        (![(v, 0), (v', 0), (0, w), (0, w')] : Fin 4 → TangentSpace (I.prod J) p))
    {U : Opens (M × N)} (hU : Subsingleton (deRhamCohomology (I.prod J) U 1))
    (hβU : ∀ p ∈ U, β.val p = (σ.prod τ).val p) {K : Set (M × N)} (hK : IsClosed K)
    (hKU : K ⊆ U) :
    ∃ φ : (M × N) ≃ₘ⟮I.prod J, I.prod J⟯ (M × N),
      (∀ᶠ p in 𝓝ˢ K, φ p = p) ∧ SmoothForm.mpullback φ φ.contMDiff β = σ.prod τ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have hβc : β.IsClosed :=
    (isClosed_prod hσ.isClosed hτ.isClosed).of_mextDeriv_eq_sub (β := α) hα.symm
  exact exists_diffeomorph_eventually_fix_mpullback_eq (σ.prod τ) β hα
    (fun s hs ↦ isSymplectic_prod_add_smul_sub hE hF hσ hτ hβc hβ₁ hβ₂ hβ hs) hU hβU hK hKU

/-- *The symplectomorphism agreeing with a diffeomorphism near the caps.* Let {lean}`σ` and
{lean}`τ` be symplectic forms on simply connected compact boundaryless surfaces {lean}`M` and
{lean}`N`, with product form $`\omega = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau`,
let $`D \subseteq M` and $`D' \subseteq N` be simply connected open sets, and let {lean}`F'` be a
diffeomorphism of $`M \times N` whose pullback $`F'^* \omega` is positive on both coordinate planes,
differs from $`\omega` by an exact form, and equals $`\omega` on the caps
$`(D \times N) \cup (M \times D')`. Then for closed $`C \subseteq D` and $`C' \subseteq D'` there is
a symplectomorphism $`G` of $`\omega` which equals {lean}`F'` near the smaller caps
$`(C \times N) \cup (M \times C')`. The square of $`F'^* \omega` is positive on the quadruples
$`((v, 0), (v', 0), (0, w), (0, w'))` of the product orientation by
{name}`TauCeti.SmoothTwoForm.wedgePow_two_apply_mpullback_prod_pos`, since $`F'^* \omega = \omega`
on the caps.
-/
theorem exists_mpullback_eq_prod_eventually_eq_of_caps [SimplyConnectedSpace M]
    [SimplyConnectedSpace N] (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2) (hσ : σ.IsSymplectic)
    (hτ : τ.IsSymplectic) (F' : (M × N) ≃ₘ⟮I.prod J, I.prod J⟯ (M × N))
    {α : SmoothForm (I.prod J) (M × N) ℝ 1}
    (hα : (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ) - σ.prod τ).val = mextDeriv α.val)
    (hβ₁ : ∀ (p : M × N) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)).eval₂ p (v, 0) (v', 0))
    (hβ₂ : ∀ (p : M × N) (w w' : TangentSpace J p.2), 0 < τ.eval₂ p.2 w w' →
      0 < (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)).eval₂ p (0, w) (0, w'))
    {D : Opens M} {D' : Opens N} (hD : IsSimplyConnected (D : Set M))
    (hD' : IsSimplyConnected (D' : Set N))
    (hF'D : ∀ p : M × N, p.1 ∈ D ∨ p.2 ∈ D' →
      (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)).val p = (σ.prod τ).val p)
    {C : Set M} {C' : Set N} (hC : IsClosed C) (hC' : IsClosed C') (hCD : C ⊆ D)
    (hCD' : C' ⊆ D') :
    ∃ G : (M × N) ≃ₘ⟮I.prod J, I.prod J⟯ (M × N),
      SmoothForm.mpullback G G.contMDiff (σ.prod τ) = σ.prod τ ∧
        ∀ᶠ p in 𝓝ˢ (C ×ˢ univ ∪ univ ×ˢ C'), G p = F' p := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  -- A point of the caps, where `F'^* ω = ω`, makes `F'` preserve the symplectic orientation.
  obtain ⟨x, hx⟩ := hD.nonempty
  have hβ (p : M × N) (v v' : TangentSpace I p.1) (w w' : TangentSpace J p.2)
      (hv : 0 < σ.eval₂ p.1 v v') (hw : 0 < τ.eval₂ p.2 w w') :=
    wedgePow_two_apply_mpullback_prod_pos hE hF hσ.isNondegenerate hτ.isNondegenerate F'
      (p₀ := (x, Classical.arbitrary N)) (hF'D _ (.inl hx)) p hv hw
  obtain ⟨φ, hfix, hφ⟩ := exists_diffeomorph_eventually_fix_mpullback_eq_prod hE hF hσ hτ hα hβ₁
    hβ₂ hβ (subsingleton_deRhamCohomology_one_prod_univ_sup_univ_prod hD hD')
    (fun p hp ↦ hF'D p (by simpa using hp))
    ((hC.prod isClosed_univ).union (isClosed_univ.prod hC'))
    (union_subset_union (prod_mono hCD le_rfl) (prod_mono le_rfl hCD'))
  refine ⟨φ.trans F', by rw [SmoothForm.mpullback_trans, hφ], ?_⟩
  filter_upwards [hfix] with p hp
  rw [Diffeomorph.coe_trans, Function.comp_apply, hp]

end TauCeti.SmoothTwoForm
