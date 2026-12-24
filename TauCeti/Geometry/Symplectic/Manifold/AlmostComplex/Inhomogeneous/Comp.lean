/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Chart
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Reparametrizing inhomogeneous terms along the domain

Let $`\nu` be an inhomogeneous term for an almost complex structure $`j` on a manifold $`P` and a
domain-dependent almost complex structure $`J` on a manifold $`M`. A $`C^{n+1}` map $`g : Q \to P`
whose differential intertwines an almost complex structure $`j'` on $`Q` with $`j` pulls $`\nu` back
to an inhomogeneous term $`g^* \nu` for $`j'` and the reparametrized family $`J \circ g`
({name}`TauCeti.ContMDiffAlmostComplexStructureFamily.comp`): at $`(x, y)` it is
$`\nu(g x, y) \circ dg_x`. This is how the data of the inhomogeneous Cauchy–Riemann equation
transform under a holomorphic change of the domain, for instance a biholomorphism of a Riemann
surface.

Read in charts, both transports are the identity: if $`\varphi'` is a chart of $`Q` and $`\varphi` a
chart of $`P` with $`g \circ \varphi'^{-1} = \varphi^{-1}`, such as $`\varphi' = g \gg \varphi` for
a diffeomorphism $`g`, then $`J \circ g` read in $`\varphi'` is $`J` read in $`\varphi`, and
$`g^* \nu` read in $`\varphi'` is $`\nu` read in $`\varphi` wherever $`\varphi'^{-1}` is
differentiable. The same holds in extended charts of domains with corners, with the derivatives of
the inverse extended charts taken within the range of the model.

## Main declarations

* {forward}`TauCeti.InhomogeneousTerm.comp`: the reparametrization $`g^* \nu`, with
  {forward}`TauCeti.InhomogeneousTerm.comp_val_tangentHom`; it is linear in $`\nu`
  ({forward}`TauCeti.InhomogeneousTerm.comp_zero`,
  {forward (full := TauCeti.InhomogeneousTerm.comp_add)}`comp_add`,
  {forward (full := TauCeti.InhomogeneousTerm.comp_smul)}`comp_smul`,
  {forward (full := TauCeti.InhomogeneousTerm.comp_neg)}`comp_neg`,
  {forward (full := TauCeti.InhomogeneousTerm.comp_sub)}`comp_sub`).
* {forward}`TauCeti.InhomogeneousTerm.chartTerm_comp`: transport in charts; the family counterpart
  is {name}`TauCeti.ContMDiffAlmostComplexStructureFamily.chartField_comp`.
* {forward}`TauCeti.InhomogeneousTerm.chartTermExtend_comp`: transport in extended charts of domains
  with corners, such as Riemann surfaces with boundary.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B (inhomogeneous Cauchy--Riemann equations).
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M EP HP P EQ HQ Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  {n : ℕ∞}

namespace InhomogeneousTerm

variable [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EQ]
  {j : ContMDiffAlmostComplexStructure IP n P}
  {J : ContMDiffAlmostComplexStructureFamily I M IP P n}

/-- The field $`(x, y) \mapsto \nu(g x, y) \circ dg_x` underlying the reparametrization of an
inhomogeneous term along {lean}`g`. -/
private def compField (A : DomainDependentHomSection I M IP P n) (g : Q → P) (q : Q × M) :
    TangentSpace IQ q.1 →L[ℝ] TangentSpace I q.2 :=
  A.tangentHom (g q.1, q.2) ∘L mfderiv IQ IP g q.1

/-- The field $`(x, y) \mapsto \nu(g x, y) \circ dg_x` is a jointly $`C^n` Hom section when
{lean}`g` is $`C^{n+1}`. -/
private theorem contMDiff_compField (A : DomainDependentHomSection I M IP P n) {g : Q → P}
    (hg : ContMDiff IQ IP (n + 1) g) :
    ContMDiff (IQ.prod I) ((IQ.prod I).prod 𝓘(ℝ, EQ →L[ℝ] E)) n
      (fun q : Q × M ↦ TotalSpace.mk' (EQ →L[ℝ] E)
        (E := fun q : Q × M ↦ horizontalTangentBundle I M IQ Q q →L[ℝ]
          verticalTangentBundle I M IQ Q q) q (compField A g q)) := by
  refine (TauCeti.contMDiff_hom_bundle_iff (E₁ := horizontalTangentBundle I M IQ Q)
    (E₂ := verticalTangentBundle I M IQ Q) (compField A g)).2 ?_
  have hg' : ContMDiff IQ IP n g := hg.of_le le_self_add
  -- Push a horizontal vector at `(x, y)` forward along `dg_x` to a horizontal vector at
  -- `(g x, y)`.
  have hT : ContMDiff (IQ.prod 𝓘(ℝ, EQ)) (IP.prod 𝓘(ℝ, EP)) n (tangentMap IQ IP g) :=
    hg.contMDiff_tangentMap le_rfl
  have hS : ContMDiff ((IQ.prod I).prod 𝓘(ℝ, EQ)) ((IP.prod I).prod 𝓘(ℝ, EP)) n
      (fun p : TotalSpace EQ (horizontalTangentBundle I M IQ Q) ↦
        (⟨(g p.proj.1, p.proj.2), mfderiv IQ IP g p.proj.1 p.snd⟩ :
          TotalSpace EP (horizontalTangentBundle I M IP P))) := by
    refine (Bundle.Pullback.contMDiff_iff
      (ContMDiffMap.fst : C^∞⟮IP.prod I, P × M; IP, P⟯) contMDiff_fst).2 ⟨?_, ?_⟩
    · exact (hg'.comp (contMDiff_fst.comp (contMDiff_proj _))).prodMk
        (contMDiff_snd.comp (contMDiff_proj _))
    · exact hT.comp (Bundle.Pullback.contMDiff_lift
        (ContMDiffMap.fst : C^∞⟮IQ.prod I, Q × M; IQ, Q⟯) contMDiff_fst)
  -- Apply `A` there and read the result as a vector tangent to `M`.
  have hA := (TauCeti.contMDiff_hom_bundle_iff (E₁ := horizontalTangentBundle I M IP P)
    (E₂ := verticalTangentBundle I M IP P) A.tangentHom).1 A.contMDiff_tangentHom
  have hV := (Bundle.Pullback.contMDiff_lift
    (ContMDiffMap.snd : C^∞⟮IP.prod I, P × M; I, M⟯) contMDiff_snd).comp (hA.comp hS)
  exact (Bundle.Pullback.contMDiff_iff
    (ContMDiffMap.snd : C^∞⟮IQ.prod I, Q × M; I, M⟯) contMDiff_snd).2
      ⟨contMDiff_proj _, hV⟩

/-- *Reparametrization along the domain.* For a $`C^{n+1}` map $`g : Q \to P` whose differential
intertwines an almost complex structure {lean}`j'` on {lean}`Q` with {lean}`j`, the pullback
$`g^* \nu` of an inhomogeneous term for $`(j, J)` is an inhomogeneous term for $`(j', J \circ g)`:
at $`(x, y)` it is $`\nu(g x, y) \circ dg_x`. The map {lean}`g` is given as a $`C^n` map, as the
family $`J \circ g` requires, together with its $`C^{n+1}` regularity. -/
def comp (ν : InhomogeneousTerm j J) (j' : ContMDiffAlmostComplexStructure IQ n Q)
    (g : C^n⟮IQ, Q; IP, P⟯) (hg : ContMDiff IQ IP (n + 1) g)
    (hgj : ∀ x v, mfderiv IQ IP g x (j' x v) = j (g x) (mfderiv IQ IP g x v)) :
    InhomogeneousTerm j' (J.comp g) :=
  ⟨⟨compField ν.val g, contMDiff_compField ν.val hg⟩, (mem_inhomogeneousTerms _ _ _).2 fun q ↦ by
    apply isComplexAntilinear_of_apply
    intro v
    have h := ν.tangentHom_apply_j (g q.1, q.2) (mfderiv IQ IP g q.1 v)
    rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply] at h
    -- The goal is stated in the horizontal fibre of `Q × M` pulled back from `Q`, a type synonym
    -- of `TangentSpace IQ q.1`; `rw` cannot see through the synonym to match these lemmas (as in
    -- `InhomogeneousTerm.tangentHom_apply_j`).
    erw [ContMDiffAlmostComplexStructure.horizontalEndomorphism_apply,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply]
    exact (congrArg (ν.val.tangentHom (g q.1, q.2)) (hgj q.1 v)).trans h⟩

variable (ν : InhomogeneousTerm j J) (j' : ContMDiffAlmostComplexStructure IQ n Q)
  (g : C^n⟮IQ, Q; IP, P⟯) (hg : ContMDiff IQ IP (n + 1) g)
  (hgj : ∀ x v, mfderiv IQ IP g x (j' x v) = j (g x) (mfderiv IQ IP g x v))

/-- The reparametrized term at $`(x, y)`, evaluated on a tangent vector {lean}`v`, is
$`\nu(g x, y)(dg_x v)`. -/
@[simp]
theorem comp_val_tangentHom_apply (q : Q × M) (v : TangentSpace IQ q.1) :
    (ν.comp j' g hg hgj).val.tangentHom q v =
      ν.val.tangentHom (g q.1, q.2) (mfderiv IQ IP g q.1 v) := by
  rw [DomainDependentHomSection.tangentHom_apply]
  -- The reparametrized section is the field `compField` by definition.
  rfl

/-- The reparametrized term at $`(x, y)` is $`\nu(g x, y) \circ dg_x`. -/
theorem comp_val_tangentHom (q : Q × M) :
    (ν.comp j' g hg hgj).val.tangentHom q =
      ν.val.tangentHom (g q.1, q.2) ∘L mfderiv IQ IP g q.1 := by
  ext v
  exact comp_val_tangentHom_apply ν j' g hg hgj q v

/-- The reparametrization of the zero term is zero. -/
@[simp]
theorem comp_zero : (0 : InhomogeneousTerm j J).comp j' g hg hgj = 0 :=
  ext_tangentHom fun q v ↦ by simp

/-- Reparametrization is additive. -/
@[simp]
theorem comp_add (μ : InhomogeneousTerm j J) :
    (ν + μ).comp j' g hg hgj = ν.comp j' g hg hgj + μ.comp j' g hg hgj :=
  ext_tangentHom fun q v ↦ by simp

/-- Reparametrization commutes with scalar multiplication. -/
@[simp]
theorem comp_smul (c : ℝ) : (c • ν).comp j' g hg hgj = c • ν.comp j' g hg hgj :=
  ext_tangentHom fun q v ↦ by simp

/-- Reparametrization commutes with negation. -/
@[simp]
theorem comp_neg : (-ν).comp j' g hg hgj = -ν.comp j' g hg hgj :=
  ext_tangentHom fun q v ↦ by simp

/-- Reparametrization commutes with subtraction. -/
@[simp]
theorem comp_sub (μ : InhomogeneousTerm j J) :
    (ν - μ).comp j' g hg hgj = ν.comp j' g hg hgj - μ.comp j' g hg hgj :=
  ext_tangentHom fun q v ↦ by simp

/-- *Transport in charts.* Let {lean}`φ'` be a chart of {lean}`Q` and {lean}`φ` a chart of
{lean}`P`, both with values in $`\mathbb{C}`, with $`g \circ \varphi'^{-1} = \varphi^{-1}`. At a
point {lean}`z` where $`\varphi'^{-1}` is differentiable, the reparametrized term $`g^* \nu` read in
{lean}`φ'` is {lean}`ν` read in {lean}`φ`. -/
theorem chartTerm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ' : OpenPartialHomeomorph Q ℂ} {φ : OpenPartialHomeomorph P ℂ} (hφ : g ∘ φ'.symm = φ.symm)
    (ψ : OpenPartialHomeomorph M G) {z : ℂ} (hz : MDifferentiableAt 𝓘(ℝ, ℂ) IQ φ'.symm z) :
    (ν.comp j' g hg hgj).chartTerm φ' ψ z = ν.chartTerm φ ψ z := by
  have hgd : MDifferentiableAt IQ IP g (φ'.symm z) :=
    (hg (φ'.symm z)).mdifferentiableAt (by simp)
  funext v
  have hd1 : mfderiv 𝓘(ℝ, ℂ) IP φ.symm z (1 : ℂ) =
      mfderiv IQ IP g (φ'.symm z) (mfderiv 𝓘(ℝ, ℂ) IQ φ'.symm z (1 : ℂ)) := by
    rw [← hφ]
    exact mfderiv_comp_apply z hgd hz _
  -- The tangent spaces at `g (φ'⁻¹ z)` and at `φ⁻¹ z` are both `EP`, so `ν` may be evaluated at
  -- either point on the same vector.
  have hν : ∀ x, g (φ'.symm z) = x → ∀ w : TangentSpace IP (g (φ'.symm z)),
      ν.val.tangentHom (g (φ'.symm z), ψ.symm v) w = ν.val.tangentHom (x, ψ.symm v) w := by
    rintro x rfl w
    rfl
  rw [chartTerm_apply, chartTerm_apply, comp_val_tangentHom_apply, hd1, hν _ (congrFun hφ z)]

end InhomogeneousTerm

/-! ### Transport in extended charts -/

namespace InhomogeneousTerm

variable {HD X Y : Type*} [TopologicalSpace HD] {ID : ModelWithCorners ℝ ℂ HD}
  [TopologicalSpace X] [ChartedSpace HD X] [IsManifold ID ∞ X]
  [TopologicalSpace Y] [ChartedSpace HD Y] [IsManifold ID ∞ Y]
  {jX : ContMDiffAlmostComplexStructure ID n X}
  {JX : ContMDiffAlmostComplexStructureFamily I M ID X n}
  (ν : InhomogeneousTerm jX JX) (jY : ContMDiffAlmostComplexStructure ID n Y)
  (g : C^n⟮ID, Y; ID, X⟯) (hg : ContMDiff ID ID (n + 1) g)
  (hgj : ∀ y v, mfderiv ID ID g y (jY y v) = jX (g y) (mfderiv ID ID g y v))

/-- *Transport in extended charts.* Let {lean}`X` and {lean}`Y` be modelled on the same model
{lean}`ID` with values in $`\mathbb{C}`, possibly with corners, and let {lean}`φ'` be a chart of
{lean}`Y` and {lean}`φ` a chart of {lean}`X` with
$`g \circ \operatorname{extend}(\varphi', ID)^{-1} = \operatorname{extend}(\varphi, ID)^{-1}`. At a
point {lean}`z` of the range of {lean}`ID` where $`\operatorname{extend}(\varphi', ID)^{-1}` is
differentiable within that range, the reparametrized term $`g^* \nu` read in {lean}`φ'` is {lean}`ν`
read in {lean}`φ`. -/
theorem chartTermExtend_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ' : OpenPartialHomeomorph Y HD} {φ : OpenPartialHomeomorph X HD}
    (hφ : g ∘ (φ'.extend ID).symm = (φ.extend ID).symm) (ψ : OpenPartialHomeomorph M G) {z : ℂ}
    (hz : MDifferentiableWithinAt 𝓘(ℝ, ℂ) ID (φ'.extend ID).symm (range ID) z)
    (hzr : z ∈ range ID) :
    (ν.comp jY g hg hgj).chartTermExtend φ' ψ z = ν.chartTermExtend φ ψ z := by
  have hgd : MDifferentiableAt ID ID g ((φ'.extend ID).symm z) :=
    (hg _).mdifferentiableAt (by simp)
  funext v
  have hd1 : mfderivWithin 𝓘(ℝ, ℂ) ID (φ.extend ID).symm (range ID) z (1 : ℂ) =
      mfderiv ID ID g ((φ'.extend ID).symm z)
        (mfderivWithin 𝓘(ℝ, ℂ) ID (φ'.extend ID).symm (range ID) z (1 : ℂ)) := by
    rw [← hφ, mfderiv_comp_mfderivWithin z hgd hz
      ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).2 (ID.uniqueDiffOn z hzr))]
    -- Evaluating a composite of linear maps; `rw [ContinuousLinearMap.comp_apply]` cannot see
    -- through the tangent space synonym `TangentSpace 𝓘(ℝ, ℂ) z` of `ℂ`.
    rfl
  -- The tangent spaces at `g ((φ'.extend ID)⁻¹ z)` and at `(φ.extend ID)⁻¹ z` are both `ℂ`, so
  -- `ν` may be evaluated at either point on the same vector.
  have hν : ∀ x, g ((φ'.extend ID).symm z) = x →
      ∀ w : TangentSpace ID (g ((φ'.extend ID).symm z)),
        ν.val.tangentHom (g ((φ'.extend ID).symm z), ψ.symm v) w =
          ν.val.tangentHom (x, ψ.symm v) w := by
    rintro x rfl w
    rfl
  rw [chartTermExtend_apply, chartTermExtend_apply, comp_val_tangentHom_apply, hd1,
    hν _ (congrFun hφ z)]

end InhomogeneousTerm

end TauCeti
