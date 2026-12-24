/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Analysis.LocallyConvex.Polar
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# The annihilator bundle is the dual of the quotient bundle

Let $`D` be a $`C^n` distribution of rank $`k` on a manifold $`M` of dimension $`k + r`. Two vector
bundles of rank $`r` are attached to it: the annihilator bundle $`D^0 \subseteq T\cdot M` of
covectors vanishing on $`D` ({name}`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle`), and
the quotient bundle $`TM / D` ({name}`TauCeti.IsContMDiffDistribution.quotientPrebundle`). This file
identifies the first with the dual of the second.

At a point $`x`, a covector vanishing on $`D x` descends to the quotient $`T_x M / D x`, and every
functional on the quotient arises this way from its composite with the quotient map. This is the
linear equivalence $`D^0_x \simeq (T_x M / D x)^*`
({forward}`TauCeti.CotangentBundle.annihilatorSpaceEquivDualQuotient`), characterized by
$`\alpha \mapsto ([v] \mapsto \alpha v)`, the instance at $`D x` of the identification
{name}`StrongDual.polarSubmoduleEquivDualQuotient` of the annihilator of a subspace of a
finite-dimensional topological vector space with the dual of the quotient. Together the fibre maps
are a $`C^n` map of total spaces
({forward}`TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_annihilatorSpaceEquivDualQuotient`),
so they assemble to a $`C^n` isomorphism of vector bundles

$`D^0 \cong (TM / D)^*`

({forward}`TauCeti.IsContMDiffDistribution.annihilatorDualQuotientDiffeomorph`), a $`C^n`
diffeomorphism of total spaces covering the identity and linear on each fibre, whose inverse
composes a functional on the quotient with the quotient map.

For a contact structure $`\xi`, of rank $`\dim M - 1`, this is the identification $`\xi^0 \cong L^*`
of the annihilator line with the dual of the contact line $`L = TM / \xi`, the line in which the
Levi form takes its values. Under it a local contact form defining $`\xi`, a nowhere-zero local
section of $`\xi^0`, becomes a nowhere-zero local section of $`L^*`.

For a hyperplane field $`D`, both bundles are lines, and a line bundle is trivial exactly when its
dual is ({name}`TauCeti.exists_trivialization_baseSet_eq_univ_iff_dual`). So the annihilator line
$`D^0` is trivial exactly when the quotient line $`TM / D` is
({forward}`TauCeti.IsContMDiffDistribution.exists_trivialization_annihilatorSpace_iff_quotient`). As
$`D^0` is trivial exactly when $`D` is the kernel of a global one-form vanishing nowhere, this
identifies the global defining forms of $`D` with the trivializations of $`TM / D`; for a contact
structure, the global contact forms exist exactly when the contact line is trivial.

The smoothness proof tests the fibre maps on a local frame $`[V_i]` of $`TM / D`, whose members lift
locally to $`C^n` vector fields $`V_i`
({name}`TauCeti.IsContMDiffDistribution.exists_contMDiffOn_mk_eq`): the evaluations are the
fibre-linear functions $`\alpha \mapsto \alpha(V_i)` on $`D^0`, which are $`C^n` near the point
({name}`TauCeti.CotangentBundle.contMDiffAt_annihilatorPairing`).

## Main definitions

* {forward}`TauCeti.CotangentBundle.annihilatorSpaceEquivDualQuotient` applied to $`I`, $`D` and
  $`x`: the linear equivalence $`D^0_x \simeq (T_x M / D x)^*`.
* {forward}`TauCeti.CotangentBundle.annihilatorSpaceLinearEquivDualQuotient` applied to $`I`, $`D`
  and $`x`: the same equivalence, with values in the algebraic dual of $`T_x M / D x`.
* {forward}`TauCeti.IsContMDiffDistribution.annihilatorDualQuotientDiffeomorph`: the $`C^n`
  isomorphism of vector bundles $`D^0 \cong (TM / D)^*`.

## Main results

* {forward}`TauCeti.CotangentBundle.annihilatorSpaceEquivDualQuotient_apply_mk`,
  {forward}`TauCeti.CotangentBundle.annihilatorSpaceEquivDualQuotient_symm_apply`: the equivalence
  evaluates a covector on representatives, and its inverse composes with the quotient map.
* {forward}`TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_annihilatorSpaceEquivDualQuotient`:
  the fibrewise equivalences form a $`C^n` map of total spaces $`D^0 \to (TM / D)^*`.
* {forward}`TauCeti.IsContMDiffDistribution.annihilatorDualQuotientDiffeomorph_apply`,
  {forward}`TauCeti.IsContMDiffDistribution.annihilatorDualQuotientDiffeomorph_symm_apply`: the
  bundle isomorphism and its inverse on total spaces.
* {forward}`TauCeti.IsContMDiffDistribution.exists_trivialization_annihilatorSpace_iff_quotient`:
  for a hyperplane field, the annihilator line is trivial exactly when the quotient line is.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.1 (the annihilator line of a contact structure and coorientations).
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer GTM 218 (2013), Chapter 10
  (dual bundles and bundle homomorphisms) and Chapter 19 (annihilators of distributions).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}

namespace CotangentBundle

/-! ### The fibrewise equivalence -/

section Fibre

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]

variable (I D) in
/-- The *identification of the annihilator with the dual of the quotient* at a point {lean}`x`: a
covector $`\alpha` vanishing on {lean}`D x` descends to the functional $`[v] \mapsto \alpha v` on
$`T_x M / D x`, and every functional on the quotient is obtained from its composite with the
quotient map. This is {name}`StrongDual.polarSubmoduleEquivDualQuotient` for the subspace
{lean}`D x` of the tangent space. -/
def annihilatorSpaceEquivDualQuotient (x : M) :
    annihilatorSpace I D x ≃L[𝕜] (TangentSpace I x ⧸ D x →L[𝕜] 𝕜) :=
  (ContinuousLinearEquiv.ofEq _ _ (annihilatorSpace_def x)).trans
    (StrongDual.polarSubmoduleEquivDualQuotient (D x))

/-- The functional on $`T_x M / D x` induced by a covector $`\alpha \in D^0_x` takes the value
$`\alpha v` on the class of {lean}`v`. -/
@[simp]
theorem annihilatorSpaceEquivDualQuotient_apply_mk {x : M} (α : annihilatorSpace I D x)
    (v : TangentSpace I x) :
    annihilatorSpaceEquivDualQuotient I D x α (Submodule.Quotient.mk v) =
      (α : TangentSpace I x →L[𝕜] 𝕜) v :=
  StrongDual.polarSubmoduleEquivDualQuotient_apply_mk (D x) _ v

/-- The covector in $`D^0_x` corresponding to a functional {lean}`ℓ` on $`T_x M / D x` takes the
value $`\mathcal{l} [v]` on {lean}`v`. -/
@[simp]
theorem annihilatorSpaceEquivDualQuotient_symm_apply {x : M}
    (ℓ : TangentSpace I x ⧸ D x →L[𝕜] 𝕜) (v : TangentSpace I x) :
    ((annihilatorSpaceEquivDualQuotient I D x).symm ℓ : TangentSpace I x →L[𝕜] 𝕜) v =
      ℓ (Submodule.Quotient.mk v) :=
  StrongDual.polarSubmoduleEquivDualQuotient_symm_apply (D x) ℓ v

variable (I D) in
/-- The *annihilator as the algebraic dual of the quotient*: a covector $`\alpha \in D^0_x` descends
to the linear functional $`[v] \mapsto \alpha v` on $`T_x M / D x`, and every linear functional on
the quotient arises this way. This is
{name}`TauCeti.CotangentBundle.annihilatorSpaceEquivDualQuotient`, read in the algebraic dual, every
linear functional on the finite-dimensional quotient being continuous. -/
def annihilatorSpaceLinearEquivDualQuotient (x : M) :
    annihilatorSpace I D x ≃ₗ[𝕜] Module.Dual 𝕜 (TangentSpace I x ⧸ D x) :=
  haveI : IsClosed (D x : Set (TangentSpace I x)) := Submodule.isClosed_of_finiteDimensional _
  (annihilatorSpaceEquivDualQuotient I D x).toLinearEquiv.trans
    LinearMap.toContinuousLinearMap.symm

/-- The linear functional on $`T_x M / D x` induced by a covector $`\alpha \in D^0_x` is the
continuous functional {lean}`annihilatorSpaceEquivDualQuotient I D x α`. -/
@[simp]
theorem annihilatorSpaceLinearEquivDualQuotient_apply {x : M} (α : annihilatorSpace I D x)
    (a : TangentSpace I x ⧸ D x) :
    annihilatorSpaceLinearEquivDualQuotient I D x α a =
      annihilatorSpaceEquivDualQuotient I D x α a :=
  (rfl)

end Fibre

end CotangentBundle

open CotangentBundle

namespace IsContMDiffDistribution

/-! ### The bundle isomorphism -/

variable [CompleteSpace 𝕜] [IsRCLikeNormedField 𝕜] [FiniteDimensional 𝕜 E] {n : ℕ∞ω}
  [IsManifold I 1 M] [IsManifold I (n + 1) M] {k r : ℕ}
  (hD : IsContMDiffDistribution I n k D) (hr : k + r = finrank 𝕜 E)

include hD hr in
/-- *The identification $`D^0 \cong (TM / D)^*` is smooth.* For a $`C^n` distribution {lean}`D` of
rank {lean}`k` on a manifold of dimension $`k + r`, the map of total spaces $`D^0 \to (TM / D)^*`
given on each fibre by {name}`TauCeti.CotangentBundle.annihilatorSpaceEquivDualQuotient`,
$`(x, \alpha) \mapsto (x, [v] \mapsto \alpha v)`, is $`C^n`. -/
theorem contMDiff_totalSpace_annihilatorSpaceEquivDualQuotient :
    letI := hD.annihilatorFiberBundle hr
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).toVectorBundle
    ContMDiff (I.prod 𝓘(𝕜, Fin r → 𝕜)) (I.prod 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] 𝕜)) n
      (fun p : TotalSpace (Fin r → 𝕜) (fun x ↦ annihilatorSpace I D x) ↦
        TotalSpace.mk' ((Fin r → 𝕜) →L[𝕜] 𝕜) (E := fun x ↦ TangentSpace I x ⧸ D x →L[𝕜] 𝕜)
          p.proj (annihilatorSpaceEquivDualQuotient I D p.proj p.snd)) := by
  let := hD.annihilatorFiberBundle hr
  let := (hD.quotientPrebundle hr).totalSpaceTopology
  let := (hD.quotientPrebundle hr).toFiberBundle
  let := (hD.quotientPrebundle hr).toVectorBundle
  have : ContMDiffVectorBundle n (Fin r → 𝕜) (fun x ↦ TangentSpace I x ⧸ D x) I :=
    hD.contMDiffVectorBundle_quotientPrebundle hr
  intro p₀
  let eQ := trivializationAt (Fin r → 𝕜) (fun x ↦ TangentSpace I x ⧸ D x) p₀.proj
  let e𝕜 := Trivial.trivialization M 𝕜
  have : MemTrivializationAtlas e𝕜 := ⟨rfl⟩
  let u : Set (TotalSpace (Fin r → 𝕜) fun x ↦ annihilatorSpace I D x) :=
    TotalSpace.proj ⁻¹' eQ.baseSet
  have hu : IsOpen u := eQ.open_baseSet.preimage (FiberBundle.continuous_proj _ _)
  have hp₀ : p₀ ∈ u := mem_baseSet_trivializationAt _ _ p₀.proj
  -- Test the fibre maps, along the bundle projection, on the local frame of `TM ⧸ D`.
  refine (Manifold.contMDiffOn_hom_of_localFrame (V' := Trivial M 𝕜) (e := eQ) (e' := e𝕜)
    (Pi.basisFun 𝕜 (Fin r)) (contMDiff_proj _).contMDiffOn (fun p hp ↦ ⟨hp, mem_univ _⟩)
    (u := u) fun i p hp ↦ ?_).contMDiffAt (hu.mem_nhds hp₀)
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨(contMDiff_proj _ p).contMDiffWithinAt, ?_⟩
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
  -- The frame vector `[V_i]` of `TM ⧸ D` lifts near `p` to a `C^n` vector field `σ`.
  obtain ⟨U, hU, hpU, -, σ, hσ, hσU⟩ := hD.exists_contMDiffOn_mk_eq hr eQ.open_baseSet
    (eQ.contMDiffOn_localFrame_baseSet (n := n) (Pi.basisFun 𝕜 (Fin r)) i) hp
  have hUp : TotalSpace.proj ⁻¹' U ∈ 𝓝 p :=
    (hU.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hpU
  -- Near `p`, the evaluation on the frame is the pairing of the covector with `σ`.
  refine (contMDiffAt_annihilatorPairing hD hr (hσ.contMDiffAt (hU.mem_nhds hpU))
    ).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hUp] with z hz
    simp [annihilatorPairing_apply, ← hσU z.proj hz]
  · simp [annihilatorPairing_apply, ← hσU p.proj hpU]

/-- *The annihilator bundle is the dual of the quotient bundle.* For a $`C^n` distribution {lean}`D`
of rank {lean}`k` on a manifold of dimension $`k + r`, the annihilator bundle
$`D^0 \subseteq T\cdot M` is isomorphic to the dual $`(TM / D)^*` of the quotient bundle by the
$`C^n` diffeomorphism of total spaces $`(x, \alpha) \mapsto (x, [v] \mapsto \alpha v)`, covering the
identity of {lean}`M` and linear on each fibre. Its inverse sends a functional $`\mathcal{l}` on
$`T_x M / D x` to the covector $`v \mapsto \mathcal{l} [v]`.

For a contact structure $`\xi` this identifies the annihilator line $`\xi^0` with the dual of the
contact line $`TM / \xi`. -/
def annihilatorDualQuotientDiffeomorph :
    letI := hD.annihilatorFiberBundle hr
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).toVectorBundle
    TotalSpace (Fin r → 𝕜) (fun x ↦ annihilatorSpace I D x) ≃ₘ^n⟮I.prod 𝓘(𝕜, Fin r → 𝕜),
      I.prod 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] 𝕜)⟯
      TotalSpace ((Fin r → 𝕜) →L[𝕜] 𝕜) (fun x ↦ TangentSpace I x ⧸ D x →L[𝕜] 𝕜) :=
  letI := hD.annihilatorFiberBundle hr
  letI := hD.annihilatorVectorBundle hr
  letI := (hD.quotientPrebundle hr).totalSpaceTopology
  letI := (hD.quotientPrebundle hr).toFiberBundle
  letI := (hD.quotientPrebundle hr).toVectorBundle
  bundleDiffeomorph (annihilatorSpaceEquivDualQuotient I D)
    (hD.contMDiff_totalSpace_annihilatorSpaceEquivDualQuotient hr)

/-- The bundle isomorphism $`D^0 \cong (TM / D)^*` sends a covector $`\alpha \in D^0_x` to the
functional $`[v] \mapsto \alpha v` over $`x`. -/
@[simp]
theorem annihilatorDualQuotientDiffeomorph_apply
    (p : TotalSpace (Fin r → 𝕜) fun x ↦ annihilatorSpace I D x) :
    letI := hD.annihilatorFiberBundle hr
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).toVectorBundle
    hD.annihilatorDualQuotientDiffeomorph hr p =
      ⟨p.proj, annihilatorSpaceEquivDualQuotient I D p.proj p.snd⟩ :=
  letI := hD.annihilatorFiberBundle hr
  letI := hD.annihilatorVectorBundle hr
  letI := (hD.quotientPrebundle hr).totalSpaceTopology
  letI := (hD.quotientPrebundle hr).toFiberBundle
  letI := (hD.quotientPrebundle hr).toVectorBundle
  bundleDiffeomorph_apply _ _ p

/-- The inverse of the bundle isomorphism $`D^0 \cong (TM / D)^*` sends a functional $`\mathcal{l}`
on $`T_x M / D x` to the covector $`v \mapsto \mathcal{l} [v]` over $`x`. -/
@[simp]
theorem annihilatorDualQuotientDiffeomorph_symm_apply
    (p : TotalSpace ((Fin r → 𝕜) →L[𝕜] 𝕜) fun x ↦ TangentSpace I x ⧸ D x →L[𝕜] 𝕜) :
    letI := hD.annihilatorFiberBundle hr
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).toVectorBundle
    (hD.annihilatorDualQuotientDiffeomorph hr).symm p =
      ⟨p.proj, (annihilatorSpaceEquivDualQuotient I D p.proj).symm p.snd⟩ :=
  letI := hD.annihilatorFiberBundle hr
  letI := hD.annihilatorVectorBundle hr
  letI := (hD.quotientPrebundle hr).totalSpaceTopology
  letI := (hD.quotientPrebundle hr).toFiberBundle
  letI := (hD.quotientPrebundle hr).toVectorBundle
  bundleDiffeomorph_symm_apply _ _ p

/-! ### Triviality of the quotient line of a hyperplane field -/

include hD in
/-- *The annihilator line of a hyperplane field is trivial exactly when its quotient line is.* For a
$`C^n` hyperplane field {lean}`D`, of rank {lean}`k` on a manifold of dimension $`k + 1`, the
annihilator line bundle $`D^0 \subseteq T\cdot M` has a $`C^n` linear trivialization over all of
{lean}`M` exactly when the quotient line bundle $`TM / D` has one. Indeed $`D^0` is the dual of
$`TM / D` ({name}`TauCeti.IsContMDiffDistribution.annihilatorDualQuotientDiffeomorph`), and a line
bundle is trivial exactly when its dual is
({name}`TauCeti.exists_trivialization_baseSet_eq_univ_iff_dual`). -/
theorem exists_trivialization_annihilatorSpace_iff_quotient (hk : k + 1 = finrank 𝕜 E) :
    letI := hD.annihilatorFiberBundle hk
    letI := hD.annihilatorVectorBundle hk
    letI := (hD.quotientPrebundle hk).totalSpaceTopology
    letI := (hD.quotientPrebundle hk).toFiberBundle
    letI := (hD.quotientPrebundle hk).toVectorBundle
    (∃ (e : Trivialization (Fin 1 → 𝕜) (π (Fin 1 → 𝕜) fun x ↦ annihilatorSpace I D x))
        (_ : e.IsLinear 𝕜),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear M (Fin 1 → 𝕜) I n).maximalAtlas
          (TotalSpace (Fin 1 → 𝕜) fun x ↦ annihilatorSpace I D x) ∧ e.baseSet = univ) ↔
      ∃ (e : Trivialization (Fin 1 → 𝕜) (π (Fin 1 → 𝕜) fun x ↦ TangentSpace I x ⧸ D x))
        (_ : e.IsLinear 𝕜),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear M (Fin 1 → 𝕜) I n).maximalAtlas
          (TotalSpace (Fin 1 → 𝕜) fun x ↦ TangentSpace I x ⧸ D x) ∧ e.baseSet = univ := by
  let := hD.annihilatorFiberBundle hk
  let := hD.annihilatorVectorBundle hk
  have := hD.annihilatorContMDiffVectorBundle hk
  let := (hD.quotientPrebundle hk).totalSpaceTopology
  let := (hD.quotientPrebundle hk).toFiberBundle
  let := (hD.quotientPrebundle hk).toVectorBundle
  have := hD.contMDiffVectorBundle_quotientPrebundle hk
  have h1 : finrank 𝕜 (Fin 1 → 𝕜) = 1 := finrank_fin_fun 𝕜
  rw [ContMDiffVectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_ne_zero
      (V := fun x ↦ annihilatorSpace I D x) h1,
    ContMDiffVectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_ne_zero
      (V := fun x ↦ TangentSpace I x ⧸ D x) h1,
    exists_contMDiff_section_ne_zero_iff_dual (V := fun x ↦ TangentSpace I x ⧸ D x) h1]
  -- Transport nowhere-vanishing sections along the bundle isomorphism `D⁰ ≅ (TM ⧸ D)*`.
  let Φ := hD.annihilatorDualQuotientDiffeomorph hk
  constructor
  · rintro ⟨σ, hσ, hσ₀⟩
    refine ⟨fun x ↦ annihilatorSpaceEquivDualQuotient I D x (σ x), ?_, fun x ↦ by simpa using hσ₀ x⟩
    simpa [Function.comp_def, Φ] using Φ.contMDiff.comp hσ
  · rintro ⟨f, hf, hf₀⟩
    refine ⟨fun x ↦ (annihilatorSpaceEquivDualQuotient I D x).symm (f x), ?_,
      fun x ↦ by simpa using hf₀ x⟩
    simpa [Function.comp_def, Φ] using Φ.symm.contMDiff.comp hf

end IsContMDiffDistribution

end TauCeti
