/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Connectivity
public import TauCeti.Topology.VectorBundle.Thom.TwistedRankDegreeHomology
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom class with coefficients in the orientation system

Let $`E \to B` be a real vector bundle of rank $`r` over an arbitrary base, with Thom pair
$`(E, E_0)`, $`E_0` the complement of the zero section, and let $`R` be a commutative ring. Let
$`\pi^*o(E)` be the orientation local system of $`E` pulled back to the total space
({name}`TauCeti.thomPairSignLocalSystem`). Every bundle, orientable or not, has a *Thom class with
coefficients in its orientation system*,

$`U \in H^r(E, E_0; \pi^*o(E), R)`,

a relative twisted cohomology class: a cocycle reads a coefficient of $`\pi^*o(E)` at the initial
vertex of a simplex and returns an element of $`R` ({forward}`TauCeti.twistedThomClass`). It is
characterized by taking the value $`1` on the fibre class over every point $`b`
({forward}`TauCeti.twistedKronecker_twistedThomClass_thomPairSignFiberClass`,
{forward}`TauCeti.eq_twistedThomClass_iff`). The fibre class over $`b`
({name}`TauCeti.thomPairSignFiberClass`) is the generator of $`H_r(E_b, E_b \setminus \{0\})` read
through a trivialization, with its coefficient the orientation of $`E_b` read the same way.
Reversing both readings changes neither, so on each fibre $`U` pairs the local orientation of $`E_b`
determined by a generator with the orientation of $`E_b` that the generator determines. An
orientation of $`E` trivializes $`o(E)`, and the condition becomes that of an ordinary Thom class
({name}`TauCeti.IsThomClass`); a non-orientable bundle has no ordinary Thom class with coefficients
in $`\mathbb{Z}`, and the twisted class takes its place.

The construction is the universal coefficient theorem in the bottom degree. The twisted homology of
the Thom pair vanishes below the rank ({name}`TauCeti.isZero_twistedHomology_thomPair`), so
evaluation on homology identifies $`H^r(E, E_0; \pi^*o(E), M)` with
$`\operatorname{Hom}(H_r(E, E_0; \pi^*o(E)), M)` for every module of values $`M`
({name}`TauCeti.thomPairTwistedCohomologyFinrankEquiv`); the fibres of $`\pi^*o(E)` are free of rank
one, hence projective. Moreover, $`H_r(E, E_0; \pi^*o(E)) \cong H_0(B; R)`, sending fibre classes to
classes of points ({name}`TauCeti.thomPairTwistedHomologyFinrankIso`), so morphisms out of it are
determined by the fibre classes ({name}`TauCeti.thomPairTwistedHomology_hom_ext`). So a class of
$`H^r(E, E_0; \pi^*o(E), M)` is determined by its values on the fibre classes
({forward}`TauCeti.twistedCohomology_thomPair_ext`), and $`U` is the class whose evaluation is this
isomorphism followed by the augmentation $`H_0(B; R) \to R`.

The fibre classes, and with them $`U`, are normalized by an orientation $`\omega` of the model
fibre: replacing $`\omega` by $`-\omega` negates them ({forward}`TauCeti.twistedThomClass_neg`).

Capping with $`U`
({name (scope := "TauCeti.AlgebraicTopology.Cohomology.Twisted.Cap")}`TauCeti.TopPair.twistedCap`)
sends the relative homology of the Thom pair with constant coefficients to the homology of $`B`
twisted by $`o(E)`, since $`o(E) \otimes o(E)` is the constant system
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystemTensorIso`). That is the map of the Thom
isomorphism $`H_{p+r}(E, E_0; R) \cong H_p(B; o(E) \otimes R)` with orientation-twisted
coefficients, which this file does not construct.

## Main definitions and results

* {forward}`TauCeti.twistedThomClass`: the Thom class with coefficients in the orientation system.
* {forward}`TauCeti.twistedKronecker_twistedThomClass`: its evaluation on $`H_r(E, E_0; \pi^*o(E))`
  is the identification with $`H_0(B; R)` followed by the augmentation.
* {forward}`TauCeti.twistedKronecker_twistedThomClass_thomPairSignFiberClass`: it takes the value
  $`1` on every fibre class.
* {forward}`TauCeti.twistedCohomology_thomPair_ext`: classes in the rank degree are determined by
  their values on the fibre classes.
* {forward}`TauCeti.eq_twistedThomClass_iff`: the Thom class is the only class taking the value $`1`
  on every fibre class.
* {forward}`TauCeti.twistedThomClass_neg`: reversing the model orientation negates it.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom class and Lemma 10.3) and §12 (the orientation double cover).
* A. Hatcher, _Algebraic Topology_, Section 3.H (local coefficients and the universal coefficient
  theorem) and Section 4.D, Theorem 4D.10 (the Thom class).
-/

public section

noncomputable section

open CategoryTheory Bundle Module

universe w

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] {ι : Type} [Fintype ι]
  {R : Type w} (hι : Fintype.card ι = finrank ℝ F) (ω : Orientation ℝ F ι)

section Ext

variable [Ring R] {k : Type*} [Ring k] [Linear k (ModuleCat.{w} R)]

/-- *Classes of the Thom pair in the rank degree are determined on fibre classes.* Two classes
of $`H^r(E, E_0; \pi^*o(E), M)` with the same value on the fibre class over every point are equal:
evaluation on homology is injective in the rank degree, and the fibre classes generate
$`H_r(E, E_0; \pi^*o(E)) \cong H_0(B; R)`. -/
theorem twistedCohomology_thomPair_ext {M : ModuleCat.{w} R}
    {u v : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) k M (finrank ℝ F)}
    (h : ∀ b : B,
      ((thomPair F E).twistedKronecker (thomPairSignLocalSystem F E R hι) k (finrank ℝ F) u).hom
          (thomPairSignFiberClass F E R hι ω b) =
        ((thomPair F E).twistedKronecker (thomPairSignLocalSystem F E R hι) k (finrank ℝ F) v).hom
          (thomPairSignFiberClass F E R hι ω b)) :
    u = v :=
  (twistedKronecker_bijective_thomPair F E (thomPairSignLocalSystem F E R hι) k M).injective
    (thomPairTwistedHomology_hom_ext hι ω h)

end Ext

section ThomClass

variable [CommRing R]

variable (F E R) in
/-- *The Thom class with coefficients in the orientation system* of a real vector bundle {lean}`E`
of rank $`r` over an arbitrary base: the class $`U \in H^r(E, E_0; \pi^*o(E), R)` taking the value
$`1` on the fibre class over every point
({forward}`TauCeti.twistedKronecker_twistedThomClass_thomPairSignFiberClass`), the only such class
({forward}`TauCeti.eq_twistedThomClass_iff`). It exists for every bundle, orientable or not, and is
normalized by the orientation {lean}`ω` of the model fibre that normalizes the fibre classes.
-/
def twistedThomClass :
    (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R (ModuleCat.of R R)
      (finrank ℝ F) :=
  (thomPairTwistedCohomologyFinrankEquiv F E (thomPairSignLocalSystem F E R hι) R
    (ModuleCat.of R R)).symm
      ((thomPairTwistedHomologyFinrankIso F E R hι ω).hom ≫
        (TopCat.of B).singularHomology₀ε (ModuleCat.of R R))

/-- The evaluation of the Thom class with coefficients in the orientation system on
$`H_r(E, E_0; \pi^*o(E))` is the identification $`H_r(E, E_0; \pi^*o(E)) \cong H_0(B; R)` followed
by the augmentation $`H_0(B; R) \to R`. -/
theorem twistedKronecker_twistedThomClass :
    (thomPair F E).twistedKronecker (thomPairSignLocalSystem F E R hι) R (finrank ℝ F)
        (twistedThomClass F E R hι ω) =
      (thomPairTwistedHomologyFinrankIso F E R hι ω).hom ≫
        (TopCat.of B).singularHomology₀ε (ModuleCat.of R R) := by
  rw [twistedThomClass, ← thomPairTwistedCohomologyFinrankEquiv_apply (F := F) (E := E)
    (thomPairSignLocalSystem F E R hι) R (ModuleCat.of R R), LinearEquiv.apply_symm_apply]

/-- *The Thom class with coefficients in the orientation system takes the value $`1` on every
fibre class.* -/
@[simp]
theorem twistedKronecker_twistedThomClass_thomPairSignFiberClass (b : B) :
    ((thomPair F E).twistedKronecker (thomPairSignLocalSystem F E R hι) R (finrank ℝ F)
        (twistedThomClass F E R hι ω)).hom (thomPairSignFiberClass F E R hι ω b) = 1 := by
  rw [twistedKronecker_twistedThomClass, ModuleCat.hom_comp, LinearMap.comp_apply,
    thomPairTwistedHomologyFinrankIso_hom_thomPairSignFiberClass,
    singularHomology₀Section_singularHomology₀ε_apply]

/-- *Characterization of the Thom class with coefficients in the orientation system*: a class of
$`H^r(E, E_0; \pi^*o(E), R)` is the Thom class exactly when it takes the value $`1` on the fibre
class over every point. -/
theorem eq_twistedThomClass_iff
    {u : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R (ModuleCat.of R R)
      (finrank ℝ F)} :
    u = twistedThomClass F E R hι ω ↔ ∀ b : B,
      ((thomPair F E).twistedKronecker (thomPairSignLocalSystem F E R hι) R (finrank ℝ F) u).hom
        (thomPairSignFiberClass F E R hι ω b) = 1 := by
  refine ⟨?_, fun h ↦ twistedCohomology_thomPair_ext hι ω fun b ↦ ?_⟩
  · rintro rfl b
    exact twistedKronecker_twistedThomClass_thomPairSignFiberClass hι ω b
  · rw [h, twistedKronecker_twistedThomClass_thomPairSignFiberClass]

/-- *Reversing the model orientation negates the Thom class with coefficients in the orientation
system*: the fibre classes normalized by $`-\omega` are the negatives of those normalized by
{lean}`ω`. -/
@[simp]
theorem twistedThomClass_neg : twistedThomClass F E R hι (-ω) = -twistedThomClass F E R hι ω := by
  refine ((eq_twistedThomClass_iff hι (-ω)).2 fun b ↦ ?_).symm
  rw [map_neg, thomPairSignFiberClass_neg, ModuleCat.hom_neg, LinearMap.neg_apply, map_neg,
    twistedKronecker_twistedThomClass_thomPairSignFiberClass, neg_neg]

end ThomClass

end TauCeti
