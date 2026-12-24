/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.LieGroup
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Chart
public import TauCeti.Topology.Algebra.Module.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex uniformization is biholomorphic

For a period lattice $`\Lambda`, the Weierstrass point map
$`z \mapsto (\mathcal{P}(z), \mathcal{P}'(z) / 2)`, extended by the point at infinity on $`\Lambda`,
is holomorphic from $`\mathbb{C}` to the points of the Weierstrass curve
$`E_{\Lambda} : y^2 = x^3 - (g_2 / 4) x - g_3 / 4`, with their complex manifold structure as a
smooth plane cubic ({name}`WeierstrassCurve.Projective.Point.instIsManifold`). Near every point it
is given by holomorphic nonsingular homogeneous coordinates: $`[\mathcal{P} : \mathcal{P}' / 2 : 1]`
off the lattice and $`[2 \mathcal{P} / \mathcal{P}' : 1 : 2 / \mathcal{P}']` near the lattice.

The point map descends to the isomorphism of topological groups
$`\mathbb{C} / \Lambda \simeq_{t+} E_{\Lambda}(\mathbb{C})` (a homeomorphic additive group
isomorphism) ({name}`PeriodPair.weierstrassPointContinuousAddEquiv`). The torus
$`\mathbb{C} / \Lambda` is a complex manifold whose projection from $`\mathbb{C}` is a local
biholomorphism, so this isomorphism is holomorphic, and its inverse, the inverse of a holomorphic
homeomorphism of Riemann surfaces, is holomorphic as well. Hence the complex uniformization
$`\mathbb{C} / \Lambda \simeq E_{\Lambda}(\mathbb{C})` is a biholomorphic group isomorphism.

Every elliptic curve $`E` over $`\mathbb{C}` is the image of the curve $`E_{\Lambda}` of its period
lattice $`\Lambda`, the {name}`WeierstrassCurve.periodLattice` of $`E` under a change of variables,
and changes of variables are biholomorphic
({name}`WeierstrassCurve.Projective.Point.diffeomorphVariableChange`). Hence $`E(\mathbb{C})` is
isomorphic to $`\mathbb{C}` modulo the {name}`WeierstrassCurve.periodLattice` of $`E` by a
biholomorphic group isomorphism.

## Main results

* {forward}`PeriodPair.contMDiff_weierstrassPoint_toProjective`: the Weierstrass point map
  $`\mathbb{C} \to E_{\Lambda}(\mathbb{C})` is holomorphic.
* {forward}`PeriodPair.weierstrassPointDiffeomorph`: the biholomorphism
  $`\mathbb{C} / \Lambda \simeq E_{\Lambda}(\mathbb{C})`, whose underlying map is the group
  isomorphism {name}`PeriodPair.weierstrassPointContinuousAddEquiv`.
* {forward}`WeierstrassCurve.exists_continuousAddEquiv_periodLattice_contMDiff`: every complex
  elliptic curve $`E` has a biholomorphic group isomorphism from $`\mathbb{C}` modulo the
  {name}`WeierstrassCurve.periodLattice` of $`E` to $`E(\mathbb{C})`.

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, Proposition VI.3.6.
-/

public section

open WeierstrassCurve
open scoped Manifold ContDiff

namespace PeriodPair

variable (L : PeriodPair)

/-- *The Weierstrass point map is holomorphic.* The map
$`z \mapsto (\mathcal{P}(z), \mathcal{P}'(z) / 2)` from $`\mathbb{C}` to the points of the
Weierstrass curve of $`\Lambda`, sending $`\Lambda` to the point at infinity, is analytic, and so
$`C^r` for every {lean}`r`. -/
theorem contMDiff_weierstrassPoint_toProjective (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) r (fun z ↦ (L.weierstrassPoint z).toProjective) := fun z₀ ↦ by
  obtain ⟨P, hP, h⟩ := L.exists_analyticAt_mk_eq_weierstrassPoint_toProjective z₀
  exact Projective.Point.contMDiffAt_of_eventually_eq_mk
    (hP.contDiffAt.contMDiffAt.of_le le_top) h

/-- The isomorphism $`\mathbb{C} / \Lambda \simeq_{t+} E_{\Lambda}(\mathbb{C})` (of topological
additive groups) induced by the Weierstrass point map is holomorphic. -/
private theorem contMDiff_weierstrassPointContinuousAddEquiv (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) r L.weierstrassPointContinuousAddEquiv := by
  rw [L.lattice.toAddSubgroup.contMDiff_quotient_iff (n := ω) le_top]
  simpa only [Function.comp_def, weierstrassPointContinuousAddEquiv_mk] using
    L.contMDiff_weierstrassPoint_toProjective r

/-- *Complex uniformization is biholomorphic.* The isomorphism of complex Lie groups
$`\mathbb{C} / \Lambda \simeq E_{\Lambda}(\mathbb{C})` induced by the Weierstrass point map, as a
$`C^r` diffeomorphism for every {lean}`r`; for $`r = \omega` it is a biholomorphism. Its underlying
map is the group isomorphism {name}`PeriodPair.weierstrassPointContinuousAddEquiv`
({forward}`PeriodPair.coe_weierstrassPointDiffeomorph`). -/
noncomputable def weierstrassPointDiffeomorph (r : ℕ∞ω) :
    (ℂ ⧸ L.lattice.toAddSubgroup) ≃ₘ^r⟮𝓘(ℂ), 𝓘(ℂ)⟯ L.weierstrassCurve.toProjective.Point where
  toEquiv := L.weierstrassPointContinuousAddEquiv.toEquiv
  contMDiff_toFun := L.contMDiff_weierstrassPointContinuousAddEquiv r
  contMDiff_invFun :=
    -- The inverse of a holomorphic homeomorphism of Riemann surfaces is holomorphic.
    (L.weierstrassPointContinuousAddEquiv.toHomeomorph.mdifferentiable_symm
      ((L.contMDiff_weierstrassPointContinuousAddEquiv 1).mdifferentiable one_ne_zero)).contMDiff

/-- The biholomorphism $`\mathbb{C} / \Lambda \simeq E_{\Lambda}(\mathbb{C})` is the group
isomorphism {name}`PeriodPair.weierstrassPointContinuousAddEquiv`. -/
@[simp]
theorem coe_weierstrassPointDiffeomorph (r : ℕ∞ω) :
    ⇑(L.weierstrassPointDiffeomorph r) = L.weierstrassPointContinuousAddEquiv :=
  (rfl)

/-- The inverse of the biholomorphism $`\mathbb{C} / \Lambda \simeq E_{\Lambda}(\mathbb{C})` is the
inverse of the group isomorphism {name}`PeriodPair.weierstrassPointContinuousAddEquiv`. -/
@[simp]
theorem coe_weierstrassPointDiffeomorph_symm (r : ℕ∞ω) :
    ⇑(L.weierstrassPointDiffeomorph r).symm = L.weierstrassPointContinuousAddEquiv.symm :=
  (rfl)

end PeriodPair

namespace WeierstrassCurve

/-- *Holomorphic uniformization of a complex elliptic curve by its period lattice.* The points of an
elliptic curve {lean}`E` over $`\mathbb{C}` are isomorphic to $`\mathbb{C}` modulo the
{name}`WeierstrassCurve.periodLattice` of $`E` by a group isomorphism which is biholomorphic, in
both directions. -/
theorem exists_continuousAddEquiv_periodLattice_contMDiff (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    ∃ e : ℂ ⧸ E.periodLattice.toAddSubgroup ≃ₜ+ E.toProjective.Point,
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm := by
  obtain ⟨L, C, hu, rfl⟩ := E.exists_periodPair_variableChange_smul_eq
  -- The period lattice is `L.lattice`. Rewriting it in the goal would also have to rewrite its
  -- discreteness instance, so the equality is substituted for a variable lattice instead.
  suffices ∀ (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ], Λ = L.lattice →
      ∃ e : ℂ ⧸ Λ.toAddSubgroup ≃ₜ+ (C • L.weierstrassCurve).toProjective.Point,
        ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm from
    this _ (periodLattice_eq_iff.mpr ⟨C, hu, rfl⟩)
  rintro _ _ rfl
  refine ⟨L.weierstrassPointContinuousAddEquiv.trans
    (Projective.Point.continuousAddEquivVariableChange _ C).symm, ?_, ?_⟩
  · simpa only [ContinuousAddEquiv.coe_trans,
      Projective.Point.coe_continuousAddEquivVariableChange_symm,
      Projective.Point.coe_diffeomorphVariableChange_symm,
      PeriodPair.coe_weierstrassPointDiffeomorph] using
      (Projective.Point.diffeomorphVariableChange _ C ω).symm.contMDiff.comp
        (L.weierstrassPointDiffeomorph ω).contMDiff
  · exact ((L.weierstrassPointDiffeomorph ω).symm.contMDiff.comp
      (Projective.Point.diffeomorphVariableChange _ C ω).contMDiff).congr fun P ↦ by
        simp only [ContinuousAddEquiv.symm_trans_apply, ContinuousAddEquiv.symm_symm,
          Projective.Point.coe_continuousAddEquivVariableChange,
          PeriodPair.coe_weierstrassPointDiffeomorph_symm,
          Projective.Point.coe_diffeomorphVariableChange, Function.comp_apply]

end WeierstrassCurve
