/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.HomotopyEquiv
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.Reduction
import scripts.DocRoles

set_option doc.verso true

/-!
# Reducing the Bott complex of the Klein bottle to its finite model

For the height function $`\cos \theta` on the Klein bottle, and more generally on the mapping torus
of a circle map whose maximum circle has a negative line of monodromy $`u = \pm1`, the critical set
is the minimum circle $`C_0 = 0`, of negative-normal rank $`0`, and the maximum circle $`C_1 = 1`,
of rank $`1`. Its finite Bott model ({name}`TauCeti.BottChainData.circleMappingTorus`) has the
cellular chains $`R \times R` (vertex, edge) of each circle, with trivial coefficients on $`C_0` and
coefficients in the local system of monodromy $`u` on $`C_1`, and no trajectory correspondences. Its
Bott complex is the finite complex $`R \to R^2 \to R` in degrees $`2, 1, 0`, with
$`d_2(n) = (0, (1 - u) n)` and $`d_1 = 0`.

This file takes Bott data $`B` with the ranks and dimensions of the two critical circles (hypothesis
hrank, hypothesis hdim) whose pushforwards are assumed to vanish outside the trajectory pattern of
the height function: nothing flows into $`C_1` (hypothesis hreceive) and nothing flows out of $`C_0`
(hypothesis hemit). Thus only the pushforward from $`C_1` to $`C_0` may be nonzero. Geometrically
$`C_1` is the maximum and $`C_0` the minimum, which motivates these hypotheses; the file does not
prove that Bott data of geometric chains satisfy them.

Since no component both receives and emits trajectories, the homological perturbation of
{module}`TauCeti.Geometry.Manifold.Morse.Bott.Reduction` introduces no higher transfer corrections.
Given contractions $`c(C)` of the chains on the two circles onto their cellular chains, with the
cellular boundaries of the model, under which the pushforward from $`C_1` to $`C_0` compresses to
zero (hypothesis hcomp), the transferred Bott data are exactly the finite model
({forward}`TauCeti.BottChainData.transfer_eq_circleMappingTorus`), and the total Bott differential
of $`B` on $`\prod_C M C` has a special contraction onto the Bott differential of the finite model
({forward}`TauCeti.BottChainData.circleMappingTorusReduction`). For the Klein bottle, hypothesis
hcomp is what the cancellation of the two trajectory families from $`C_1` to $`C_0`, which are
exchanged at the seam of the mapping torus and contribute opposite signs, gives on cellular chains;
that cancellation is not proved here.

For gradings of the chains in which the boundaries lower the chain degree by one and the
pushforwards shift it by $`d_{CD}`, and contractions onto the cellular chains, graded by
{name}`TauCeti.sphereCellGrading`, with inclusion and projection of degree zero and homotopy of
degree one, the reduction is a homotopy equivalence from the Bott chain complex of $`B` to the Bott
complex of the finite model
({forward}`TauCeti.BottChainData.circleMappingTorusReductionHomotopyEquiv`). Its chain maps are the
projection and inclusion of the reduction. So the homology of the Bott chain complex of $`B` is that
of the finite model:

* $`H_0 = R`, the coefficient of the vertex of $`C_0`
  ({forward}`TauCeti.BottChainData.circleMappingTorusReductionHomologyZeroEquiv`),
* $`H_1 = R \times R / (1 - u) R`, the coefficients of the edge of $`C_0` and of the vertex of
  $`C_1` ({forward}`TauCeti.BottChainData.circleMappingTorusReductionHomologyOneEquiv`),
* $`H_2 = \{r \mid (1 - u) r = 0\}`, the coefficient of the edge of $`C_1`
  ({forward}`TauCeti.BottChainData.circleMappingTorusReductionHomologyTwoEquiv`),

and zero in every other degree
({forward}`TauCeti.BottChainData.isZero_homology_chainComplex_of_circleMappingTorus`). For the Klein
bottle over $`\mathbb{Z}`, $`u = -1`, this is the integral homology of the Klein bottle in every
degree ({forward}`TauCeti.BottChainData.circleMappingTorusReductionSingularHomologyEquivNegOne`):
$`\mathbb{Z}`, $`\mathbb{Z} \times \mathbb{Z}/2` and $`0` in degrees $`0`, $`1` and $`\ge 2`.

## Main definitions

* {forward}`TauCeti.BottChainData.circleMappingTorusReduction`: the special contraction of the Bott
  differential of $`B` onto that of the finite model.
* {forward}`TauCeti.BottChainData.circleMappingTorusReductionHomotopyEquiv`: the homotopy
  equivalence of the Bott chain complex of $`B` with that of the finite model.
* {forward}`TauCeti.BottChainData.circleMappingTorusReductionHomologyZeroEquiv`,
  {forward}`TauCeti.BottChainData.circleMappingTorusReductionHomologyOneEquiv`,
  {forward}`TauCeti.BottChainData.circleMappingTorusReductionHomologyTwoEquiv`: the identifications
  of $`H_0`, $`H_1` and $`H_2` of the Bott chain complex of $`B`.
* {forward}`TauCeti.BottChainData.circleMappingTorusReductionSingularHomologyEquivNegOne`: for the
  Klein bottle over $`\mathbb{Z}`, the identification of the homology of the Bott chain complex of
  $`B` with the singular homology of the Klein bottle.

## Main results

* {forward}`TauCeti.BottChainData.transfer_eq_circleMappingTorus`: the transferred Bott data are the
  finite model.
* {forward}`TauCeti.BottChainData.isZero_homology_chainComplex_of_circleMappingTorus`: the homology
  of the Bott chain complex of $`B` vanishes outside total degrees $`0`, $`1` and $`2`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4–6.2.5 (the Morse–Bott complex with coefficients in the
  orientation lines of the negative normal bundles, and its homology).
* A. Hatcher, _Algebraic Topology_, Example 2.37 (the homology of the Klein bottle).
-/

public section

namespace TauCeti.BottChainData

variable {R : Type*} [Ring R] {M : Fin 2 → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] (B : BottChainData R (Fin 2) M) {u : ℤˣ}
  (c : ∀ C, LinearSpecialContraction (B.boundary C) ((circleMappingTorus R u).boundary C))
  (hrank : B.rank = fun C : Fin 2 ↦ (C : ℕ))
  (hdim : B.dim = fun _ ↦ 1)
  (hreceive : ∀ C, B.pushforward C 1 = 0)
  (hemit : ∀ D, B.pushforward 0 D = 0)
  (hcomp : (c 0).proj ∘ₗ B.pushforward 1 0 ∘ₗ (c 1).incl = 0)

include hreceive hemit

/-- Under {lean}`hreceive` and {lean}`hemit`, no critical circle both receives and emits
trajectories. -/
private theorem receive_or_emit_eq_zero_of_circleMappingTorus (E : Fin 2) :
    (∀ C, B.pushforward C E = 0) ∨ ∀ D, B.pushforward E D = 0 := by
  fin_cases E
  exacts [Or.inr hemit, Or.inl hreceive]

include hrank hdim hcomp

/-- *The transferred Bott data of the circle mapping torus are its finite model.* If {lean}`B` has
the ranks and dimensions of the two critical circles, its pushforwards vanish outside the trajectory
pattern from the maximum circle $`C_1` to the minimum circle $`C_0` ({lean}`hreceive`,
{lean}`hemit`), and the pushforward from $`C_1` to $`C_0` compresses to zero under {lean}`c`
({lean}`hcomp`), then the transferred Bott data are the finite model: no circle both receives and
emits trajectories, so the reduction introduces no higher transfer corrections. -/
theorem transfer_eq_circleMappingTorus : B.transfer c = circleMappingTorus R u := by
  ext : 1
  · rw [transfer_rank, hrank, circleMappingTorus_rank]
  · rw [transfer_dim, hdim, circleMappingTorus_dim]
  · rw [transfer_boundary]
  · funext C D
    rw [B.transfer_pushforward_eq_comp c (B.receive_or_emit_eq_zero_of_circleMappingTorus hreceive
      hemit), circleMappingTorus_pushforward]
    fin_cases C <;> fin_cases D
    · simp [hemit]
    · simp [hreceive]
    · exact hcomp
    · simp [hreceive]

/-- *The reduction of the circle mapping torus to its finite model*: under the hypotheses of
{name}`TauCeti.BottChainData.transfer_eq_circleMappingTorus`, a special contraction of the total
Bott differential of {lean}`B` on $`\prod_C M C` onto the Bott differential of the finite model. It
is a contraction of ungraded endomorphisms; for graded chains and contractions it is the homotopy
equivalence {forward}`TauCeti.BottChainData.circleMappingTorusReductionHomotopyEquiv`. -/
noncomputable def circleMappingTorusReduction :
    LinearSpecialContraction B.differential (circleMappingTorus R u).differential :=
  B.reductionOfTransferEq c B.emitValue (B.pushforward_eq_zero_of_emitValue_le
    (B.receive_or_emit_eq_zero_of_circleMappingTorus hreceive hemit))
    (B.transfer_eq_circleMappingTorus c hrank hdim hreceive hemit hcomp)

/-- The inclusion of the reduction of the circle mapping torus is $`i - h X i`. -/
@[simp]
theorem circleMappingTorusReduction_incl :
    (B.circleMappingTorusReduction c hrank hdim hreceive hemit hcomp).incl =
      (B.diagonalContraction c).incl - (B.diagonalContraction c).homotopy ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).incl := by
  rw [circleMappingTorusReduction, reductionOfTransferEq_incl, reduction_incl]

/-- The projection of the reduction of the circle mapping torus is $`p - p X h`. -/
@[simp]
theorem circleMappingTorusReduction_proj :
    (B.circleMappingTorusReduction c hrank hdim hreceive hemit hcomp).proj =
      (B.diagonalContraction c).proj - (B.diagonalContraction c).proj ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).homotopy := by
  rw [circleMappingTorusReduction, reductionOfTransferEq_proj, reduction_proj]

/-- The homotopy of the reduction of the circle mapping torus is $`h - h X h`. -/
@[simp]
theorem circleMappingTorusReduction_homotopy :
    (B.circleMappingTorusReduction c hrank hdim hreceive hemit hcomp).homotopy =
      (B.diagonalContraction c).homotopy - (B.diagonalContraction c).homotopy ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).homotopy := by
  rw [circleMappingTorusReduction, reductionOfTransferEq_homotopy, reduction_homotopy]

end TauCeti.BottChainData

/-! ### The homology of the Bott complex of the circle mapping torus -/

namespace TauCeti.BottChainData

open CategoryTheory CategoryTheory.Limits

universe w

variable {R : Type w} [Ring R] {M : Fin 2 → Type w} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] (B : BottChainData R (Fin 2) M) {u : ℤˣ}
  (c : ∀ C, LinearSpecialContraction (B.boundary C) ((circleMappingTorus R u).boundary C))
  (hrank : B.rank = fun C : Fin 2 ↦ (C : ℕ))
  (hdim : B.dim = fun _ ↦ 1)
  (hreceive : ∀ C, B.pushforward C 1 = 0)
  (hemit : ∀ D, B.pushforward 0 D = 0)
  (hcomp : (c 0).proj ∘ₗ B.pushforward 1 0 ∘ₗ (c 1).incl = 0)
  {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hincl : ∀ C j, ∀ y ∈ sphereCellGrading R R R 1 j, (c C).incl y ∈ S C j)
  (hproj : ∀ C j, ∀ x ∈ S C j, (c C).proj x ∈ sphereCellGrading R R R 1 j)
  (hhomotopy : ∀ C j, ∀ x ∈ S C j, (c C).homotopy x ∈ S C (j + 1))

/-- *The Bott chain complex of the circle mapping torus is homotopy equivalent to its finite model.*
Under the hypotheses of {name}`TauCeti.BottChainData.transfer_eq_circleMappingTorus`, for gradings
of the chains $`M(C)` in which the boundaries lower the chain degree by one and the pushforwards
shift it by $`d_{CD}`, and contractions onto the cellular chains $`R \times R`, graded by
{name}`TauCeti.sphereCellGrading`, with inclusion and projection of degree zero and homotopy of
degree one, the Bott chain complex of {lean}`B` is homotopy equivalent to the Bott complex
{name}`TauCeti.BottChainData.circleMappingTorusComplex` of the finite model. -/
noncomputable def circleMappingTorusReductionHomotopyEquiv :
    HomotopyEquiv (B.chainComplex hboundary hpushforward) (circleMappingTorusComplex R u) :=
  -- `circleMappingTorusComplex R u` is the Bott chain complex of the finite model by definition
  -- (it is `@[expose]`), so it is the target of `reductionHomotopyEquivOfTransferEq`. For the same
  -- reason its chains are `circleMappingTorusChains R u k`, as ascribed in the lemmas below.
  B.reductionHomotopyEquivOfTransferEq c B.emitValue
    (B.pushforward_eq_zero_of_emitValue_le
      (B.receive_or_emit_eq_zero_of_circleMappingTorus hreceive hemit))
    hboundary hpushforward hincl hproj hhomotopy
    (B.transfer_eq_circleMappingTorus c hrank hdim hreceive hemit hcomp)
    (circleMappingTorus_boundary_mem u) (circleMappingTorus_pushforward_mem u)

/-- The chain map from the Bott chain complex of {lean}`B` to the finite model is the projection of
the reduction {name}`TauCeti.BottChainData.circleMappingTorusReduction` on chains. -/
@[simp]
theorem circleMappingTorusReductionHomotopyEquiv_hom_f_apply (k : ℤ) (x : B.totalDegree S k) :
    (((B.circleMappingTorusReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy).hom.f k).hom x :
        circleMappingTorusChains R u k).val =
      (B.circleMappingTorusReduction c hrank hdim hreceive hemit hcomp).proj x.val :=
  B.reductionHomotopyEquivOfTransferEq_hom_f_apply c _ _ hboundary hpushforward hincl hproj
    hhomotopy _ _ _ k x

/-- The chain map from the finite model to the Bott chain complex of {lean}`B` is the inclusion of
the reduction {name}`TauCeti.BottChainData.circleMappingTorusReduction` on chains. -/
@[simp]
theorem circleMappingTorusReductionHomotopyEquiv_inv_f_apply (k : ℤ)
    (y : (circleMappingTorusComplex R u).X k) :
    (((B.circleMappingTorusReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy).inv.f k).hom y : B.totalDegree S k).val =
      (B.circleMappingTorusReduction c hrank hdim hreceive hemit hcomp).incl
        (y : circleMappingTorusChains R u k).val :=
  B.reductionHomotopyEquivOfTransferEq_inv_f_apply c _ _ hboundary hpushforward hincl hproj
    hhomotopy _ _ _ k y

/-- *$`H_0 = R` for the Bott chain complex of the circle mapping torus*, through its homotopy
equivalence with the finite model, in which the class of a cycle goes to its coefficient of the
vertex of the minimum circle $`C_0`. -/
noncomputable def circleMappingTorusReductionHomologyZeroEquiv :
    (B.chainComplex hboundary hpushforward).homology 0 ≃ₗ[R] R :=
  ((B.circleMappingTorusReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
    hpushforward hincl hproj hhomotopy).toHomologyIso 0).toLinearEquiv ≪≫ₗ
    circleMappingTorusHomologyZeroEquiv R u

/-- The identification of $`H_0` of the Bott chain complex of {lean}`B` with {lean}`R` sends the
class of a cycle {lean}`z` to the coefficient of the vertex of $`C_0` of the projection of {lean}`z`
by the reduction {name}`TauCeti.BottChainData.circleMappingTorusReduction`. -/
@[simp]
theorem circleMappingTorusReductionHomologyZeroEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((B.chainComplex hboundary hpushforward).d 0 (-1)).hom) :
    B.circleMappingTorusReductionHomologyZeroEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy
        ((B.chainComplex hboundary hpushforward).moduleCatKerHomologyClass (by simp) z) =
      ((B.circleMappingTorusReduction c hrank hdim hreceive hemit hcomp).proj
        (z.val : B.totalDegree S 0).val 0).1 := by
  rw [circleMappingTorusReductionHomologyZeroEquiv, LinearEquiv.trans_apply,
    HomotopyEquiv.toHomologyIso_toLinearEquiv_moduleCatKerHomologyClass,
    circleMappingTorusHomologyZeroEquiv_moduleCatKerHomologyClass,
    circleMappingTorusDegreeZeroEquiv_apply]
  exact congrArg Prod.fst (congrFun (B.circleMappingTorusReductionHomotopyEquiv_hom_f_apply c
    hrank hdim hreceive hemit hcomp hboundary hpushforward hincl hproj hhomotopy 0 z.val) 0)

/-- *$`H_1 = R \times R / (1 - u) R` for the Bott chain complex of the circle mapping torus*,
through its homotopy equivalence with the finite model, in which the class of a cycle goes to its
coefficient of the edge of the minimum circle $`C_0` and the class of its coefficient of the vertex
of the maximum circle $`C_1`. -/
noncomputable def circleMappingTorusReductionHomologyOneEquiv :
    (B.chainComplex hboundary hpushforward).homology 1 ≃ₗ[R]
      R × (R ⧸ LinearMap.range ((1 - (u : ℤ)) • LinearMap.id : R →ₗ[R] R)) :=
  ((B.circleMappingTorusReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
    hpushforward hincl hproj hhomotopy).toHomologyIso 1).toLinearEquiv ≪≫ₗ
    circleMappingTorusHomologyOneEquiv R u

/-- The identification of $`H_1` of the Bott chain complex of {lean}`B` with
$`R \times R / (1 - u) R` sends the class of a cycle {lean}`z` to the coefficient of the edge of
$`C_0` and the class of the coefficient of the vertex of $`C_1` of the projection of {lean}`z` by
the reduction {name}`TauCeti.BottChainData.circleMappingTorusReduction`. -/
@[simp]
theorem circleMappingTorusReductionHomologyOneEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((B.chainComplex hboundary hpushforward).d 1 0).hom) :
    B.circleMappingTorusReductionHomologyOneEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy
        ((B.chainComplex hboundary hpushforward).moduleCatKerHomologyClass (by simp) z) =
      (((B.circleMappingTorusReduction c hrank hdim hreceive hemit hcomp).proj
          (z.val : B.totalDegree S 1).val 0).2,
        Submodule.Quotient.mk ((B.circleMappingTorusReduction c hrank hdim hreceive hemit
          hcomp).proj (z.val : B.totalDegree S 1).val 1).1) := by
  rw [circleMappingTorusReductionHomologyOneEquiv, LinearEquiv.trans_apply,
    HomotopyEquiv.toHomologyIso_toLinearEquiv_moduleCatKerHomologyClass,
    circleMappingTorusHomologyOneEquiv_moduleCatKerHomologyClass,
    circleMappingTorusDegreeOneEquiv_apply, B.circleMappingTorusReductionHomotopyEquiv_hom_f_apply c
      hrank hdim hreceive hemit hcomp hboundary hpushforward hincl hproj hhomotopy 1 z.val]

/-- *$`H_2 = \{r \mid (1 - u) r = 0\}` for the Bott chain complex of the circle mapping torus*,
through its homotopy equivalence with the finite model, in which the class of a cycle goes to its
coefficient of the edge of the maximum circle $`C_1`. -/
noncomputable def circleMappingTorusReductionHomologyTwoEquiv :
    (B.chainComplex hboundary hpushforward).homology 2 ≃ₗ[R]
      LinearMap.ker ((1 - (u : ℤ)) • LinearMap.id : R →ₗ[R] R) :=
  ((B.circleMappingTorusReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
    hpushforward hincl hproj hhomotopy).toHomologyIso 2).toLinearEquiv ≪≫ₗ
    circleMappingTorusHomologyTwoEquiv R u

/-- The identification of $`H_2` of the Bott chain complex of {lean}`B` with
$`\{r \mid (1 - u) r = 0\}` sends the class of a cycle {lean}`z` to the coefficient of the edge of
$`C_1` of the projection of {lean}`z` by the reduction
{name}`TauCeti.BottChainData.circleMappingTorusReduction`. -/
@[simp]
theorem coe_circleMappingTorusReductionHomologyTwoEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((B.chainComplex hboundary hpushforward).d 2 1).hom) :
    (B.circleMappingTorusReductionHomologyTwoEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy
        ((B.chainComplex hboundary hpushforward).moduleCatKerHomologyClass (by simp) z) : R) =
      ((B.circleMappingTorusReduction c hrank hdim hreceive hemit hcomp).proj
        (z.val : B.totalDegree S 2).val 1).2 := by
  rw [circleMappingTorusReductionHomologyTwoEquiv, LinearEquiv.trans_apply,
    HomotopyEquiv.toHomologyIso_toLinearEquiv_moduleCatKerHomologyClass,
    coe_circleMappingTorusHomologyTwoEquiv_moduleCatKerHomologyClass,
    circleMappingTorusDegreeTwoEquiv_apply]
  exact congrArg Prod.snd (congrFun (B.circleMappingTorusReductionHomotopyEquiv_hom_f_apply c
    hrank hdim hreceive hemit hcomp hboundary hpushforward hincl hproj hhomotopy 2 z.val) 1)

include hrank hdim hreceive hemit hcomp hincl hproj hhomotopy in
/-- *The other homology groups of the Bott chain complex of the circle mapping torus vanish*:
the Bott chain complex is homotopy equivalent to the finite model, whose homology vanishes outside
total degrees $`0`, $`1` and $`2`. -/
theorem isZero_homology_chainComplex_of_circleMappingTorus {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ 1)
    (h2 : k ≠ 2) : IsZero ((B.chainComplex hboundary hpushforward).homology k) :=
  (isZero_homology_circleMappingTorusComplex u h0 h1 h2).of_iso
    ((B.circleMappingTorusReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
      hpushforward hincl hproj hhomotopy).toHomologyIso k)

end TauCeti.BottChainData

/-! ### The Klein bottle -/

namespace TauCeti.BottChainData

open CategoryTheory AlgebraicTopology

variable {M : Fin 2 → Type} [∀ C, AddCommGroup (M C)] [∀ C, Module ℤ (M C)]
  (B : BottChainData ℤ (Fin 2) M)
  (c : ∀ C, LinearSpecialContraction (B.boundary C) ((circleMappingTorus ℤ (-1)).boundary C))
  (hrank : B.rank = fun C : Fin 2 ↦ (C : ℕ))
  (hdim : B.dim = fun _ ↦ 1)
  (hreceive : ∀ C, B.pushforward C 1 = 0)
  (hemit : ∀ D, B.pushforward 0 D = 0)
  (hcomp : (c 0).proj ∘ₗ B.pushforward 1 0 ∘ₗ (c 1).incl = 0)
  {S : ∀ C, ℤ → Submodule ℤ (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hincl : ∀ C j, ∀ y ∈ sphereCellGrading ℤ ℤ ℤ 1 j, (c C).incl y ∈ S C j)
  (hproj : ∀ C j, ∀ x ∈ S C j, (c C).proj x ∈ sphereCellGrading ℤ ℤ ℤ 1 j)
  (hhomotopy : ∀ C j, ∀ x ∈ S C j, (c C).homotopy x ∈ S C (j + 1))

/-- *The Bott chain complex of the Klein bottle has the integral homology of the Klein bottle.*
Under the hypotheses of {name}`TauCeti.BottChainData.circleMappingTorusReductionHomotopyEquiv` for
the monodromy $`u = -1`, in every degree {lean}`k` the homology of the Bott chain complex of
{lean}`B` over $`\mathbb{Z}` is isomorphic to the singular homology $`H_k(K; \mathbb{Z})` of the
Klein bottle: both are $`\mathbb{Z}`, $`\mathbb{Z} \times \mathbb{Z}/2` and $`0` in degrees $`0`,
$`1` and $`\ge 2`. The isomorphism is the map induced in homology by the reduction to the finite
model, followed by {name}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne`; it
is not induced by a chain map to singular chains. -/
noncomputable def circleMappingTorusReductionSingularHomologyEquivNegOne (k : ℕ) :
    (B.chainComplex hboundary hpushforward).homology k ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of KleinBottle) :=
  ((B.circleMappingTorusReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
    hpushforward hincl hproj hhomotopy).toHomologyIso k).toLinearEquiv ≪≫ₗ
    circleMappingTorusSingularHomologyEquivNegOne k

/-- The identification of the homology of the Bott chain complex of {lean}`B` with the singular
homology of the Klein bottle is the comparison of the finite model applied to the image of a class
under the chain map of the reduction. -/
theorem circleMappingTorusReductionSingularHomologyEquivNegOne_apply (k : ℕ)
    (x : (B.chainComplex hboundary hpushforward).homology k) :
    B.circleMappingTorusReductionSingularHomologyEquivNegOne c hrank hdim hreceive hemit hcomp
        hboundary hpushforward hincl hproj hhomotopy k x =
      circleMappingTorusSingularHomologyEquivNegOne k
        ((HomologicalComplex.homologyMap
          (B.circleMappingTorusReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
            hpushforward hincl hproj hhomotopy).hom k).hom x) :=
  (rfl)

end TauCeti.BottChainData
