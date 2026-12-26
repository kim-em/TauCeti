/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.BaseChange
public import TauCeti.RingTheory.GradedAlgebra.PositivePart.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant lines of the homogeneous indecomposables

For a $`\mathbb{Z}`-graded algebra $`A`, the degree-$`p` indecomposables $`Q^p(A)` are the
degree-$`p` part of $`A^+ / A^+ \cdot A^+` ({name}`TauCeti.Indecomposables.homogeneousSubmodule`):
for $`p > 0` this is $`A^p` modulo the span of the products $`A^i \cdot A^j` with $`i, j > 0` and
$`i + j = p`, and for $`p \le 0` it is zero. Their determinant line is the top exterior power
$`\det Q^p(A) = \bigwedge^{\dim Q^p(A)} Q^p(A)` ({name}`TauCeti.detLine`) of this quotient itself,
not of a complement of the decomposables nor of all of $`A^p`: for the exterior algebra
$`\Lambda(x_3, x_5)` the degree-$`8` part is spanned by $`x_3x_5`, but $`Q^8 = 0` and its
determinant line is the scalars. A graded algebra map $`f : A \to B` with
$`\dim Q^p(A) = \dim Q^p(B)` acts on these lines by the exterior-power functor applied to the
induced map $`Q^p(f)` ({name}`LinearMap.detLineMap` applied to
{name}`TauCeti.Indecomposables.homogeneousMap` of $`f` and $`p`), with no scalar chosen.

Borel compares the cohomology of the compact dual of a symmetric space with that of an arithmetic
group through invariant forms, and measures the comparison by the scalar by which it maps the
rational determinant line of the degree-$`q` indecomposables of one onto that of the other. This
needs the rational line to realify and complexify to the line of the scalar-extended
indecomposables. This file provides that identification: for a commutative $`R`-algebra $`S`,
$`S \otimes_{R} \det Q^p(A) \simeq \det Q^p(S \otimes_{R} A)`
({forward}`TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv`), sending
$`s \otimes ([a_1] \land \cdots \land [a_n])` to
$`s \cdot [1 \otimes a_1] \land \cdots \land [1 \otimes a_n]`. When $`Q^p(A) = 0`, in particular in
every degree $`p \le 0` ({name}`TauCeti.Indecomposables.homogeneousSubmodule_eq_bot`), both lines
are the scalars and the identification sends the empty generator $`1 \otimes 1` to the empty
generator $`1`.

## Main definitions

* {forward}`TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv`: the isomorphism
  $`S \otimes_{R} \det Q^p(A) \simeq \det Q^p(S \otimes_{R} A)`.

## Main results

* {forward}`TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv_tmul_ιMulti`,
  {forward}`TauCeti.Indecomposables.coe_homogeneousDetLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti`:
  the value of the base-change isomorphism on exterior products of classes.
* {forward}`TauCeti.Indecomposables.detLineEquivOfFinrankEqZero_homogeneousDetLineBaseChangeEquiv_tmul`:
  in dimension zero it preserves the empty generator.

## References

* A. Borel, _Cohomologie de sous-groupes discrets et représentations de groupes semi-simples_,
  Astérisque 32–33 (1976), 73–112.
* A. Borel, _Cohomologie de SLₙ et valeurs de fonctions zeta aux points entiers_, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 4 (1977), 613–636, §1.3 and §6.1.
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti.Indecomposables

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜]

variable (S : Type*) [CommRing S] [Algebra R S] [StrongRankCondition R] [StrongRankCondition S]

/-- *The determinant line of the degree-{lean}`p` indecomposables commutes with extension of
scalars*: for a commutative {lean}`R`-algebra {lean}`S` and $`Q^p(A)` free over {lean}`R` (for
instance {lean}`R` a field), the isomorphism
$`S \otimes_{R} \det Q^p(A) \simeq \det Q^p(S \otimes_{R} A)` sending
$`s \otimes ([a_1] \land \cdots \land [a_n])` to
$`s \cdot [1 \otimes a_1] \land \cdots \land [1 \otimes a_n]`
({forward}`TauCeti.Indecomposables.coe_homogeneousDetLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti`). It
is the extension of scalars of determinant lines {name}`TauCeti.detLineBaseChangeEquiv` followed by
the map of determinant lines induced by $`S \otimes_{R} Q^p(A) \simeq Q^p(S \otimes_{R} A)`
({name}`TauCeti.Indecomposables.homogeneousBaseChangeEquiv`). -/
def homogeneousDetLineBaseChangeEquiv (p : ℤ) [Module.Free R (homogeneousSubmodule 𝒜 p)] :
    S ⊗[R] detLine R (homogeneousSubmodule 𝒜 p) ≃ₗ[S]
      detLine S (homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p) :=
  (detLineBaseChangeEquiv S _).trans (homogeneousBaseChangeEquiv S p).detLineCongr

variable {S}

/-- {name}`TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv` sends
$`s \otimes (x_1 \land \cdots \land x_n)` to $`s \cdot y_1 \land \cdots \land y_n`, where $`y_i` is
the image of $`1 \otimes x_i` under $`S \otimes_{R} Q^p(A) \simeq Q^p(S \otimes_{R} A)`. -/
@[simp]
theorem homogeneousDetLineBaseChangeEquiv_tmul_ιMulti {p : ℤ}
    [Module.Free R (homogeneousSubmodule 𝒜 p)] (s : S)
    (v : Fin (finrank R (homogeneousSubmodule 𝒜 p)) → homogeneousSubmodule 𝒜 p) :
    homogeneousDetLineBaseChangeEquiv (𝒜 := 𝒜) S p (s ⊗ₜ[R] exteriorPower.ιMulti R _ v) =
      s • exteriorPower.ιMulti S _
        ((fun i => homogeneousBaseChangeEquiv S p ((1 : S) ⊗ₜ[R] v i)) ∘
          Fin.cast
            ((homogeneousBaseChangeEquiv S p).finrank_eq.symm.trans finrank_baseChange)) := by
  rw [homogeneousDetLineBaseChangeEquiv, LinearEquiv.trans_apply,
    detLineBaseChangeEquiv_tmul_ιMulti, map_smul, LinearEquiv.detLineCongr_ιMulti]
  simp only [Function.comp_def, Fin.cast_cast]

/-- {name}`TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv` sends
$`s \otimes (x_1 \land \cdots \land x_n)` to $`s \cdot y_1 \land \cdots \land y_n`, where $`y_i` is
the image of $`1 \otimes x_i` under $`S \otimes_{R} Q^p(A) \simeq Q^p(S \otimes_{R} A)`; on classes,
$`[a] \mapsto [1 \otimes a]`. The element of the determinant line is given in the exterior algebra,
as an exterior product indexed by any {lean}`Fin n`. -/
theorem coe_homogeneousDetLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti {p : ℤ}
    [Module.Free R (homogeneousSubmodule 𝒜 p)] (s : S)
    {x : detLine R (homogeneousSubmodule 𝒜 p)} {n : ℕ} {v : Fin n → homogeneousSubmodule 𝒜 p}
    (hx : (x : ExteriorAlgebra R (homogeneousSubmodule 𝒜 p)) = ExteriorAlgebra.ιMulti R n v) :
    (homogeneousDetLineBaseChangeEquiv (𝒜 := 𝒜) S p (s ⊗ₜ[R] x) :
        ExteriorAlgebra S (homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p)) =
      s • ExteriorAlgebra.ιMulti S n fun i =>
        homogeneousBaseChangeEquiv S p ((1 : S) ⊗ₜ[R] v i) := by
  rw [homogeneousDetLineBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_detLineCongr,
    coe_detLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti s hx, map_smul,
    ExteriorAlgebra.map_apply_ιMulti, LinearEquiv.coe_toLinearMap, Function.comp_def]

/-- *Extension of scalars preserves the empty generator*: when $`Q^p(A) = 0`, so that both
determinant lines are identified with the scalars by {name}`TauCeti.detLineEquivOfFinrankEqZero`,
{name}`TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv` is
$`s \otimes r \mapsto s \cdot r`; in particular it sends $`1 \otimes 1` to $`1`. -/
theorem detLineEquivOfFinrankEqZero_homogeneousDetLineBaseChangeEquiv_tmul {p : ℤ}
    [Module.Free R (homogeneousSubmodule 𝒜 p)] (h : finrank R (homogeneousSubmodule 𝒜 p) = 0)
    (h' : finrank S (homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p) = 0) (s : S)
    (x : detLine R (homogeneousSubmodule 𝒜 p)) :
    detLineEquivOfFinrankEqZero h' (homogeneousDetLineBaseChangeEquiv (𝒜 := 𝒜) S p (s ⊗ₜ[R] x)) =
      s * algebraMap R S (detLineEquivOfFinrankEqZero h x) := by
  have h₀ : finrank S (S ⊗[R] homogeneousSubmodule 𝒜 p) = 0 := finrank_baseChange.trans h
  have key := LinearMap.detLineEquivOfFinrankEqZero_detLineMap
    (homogeneousBaseChangeEquiv S p).toLinearMap (homogeneousBaseChangeEquiv S p).finrank_eq h₀ h'
    (detLineBaseChangeEquiv S _ (s ⊗ₜ[R] x))
  rw [LinearEquiv.detLineMap_toLinearMap, LinearEquiv.coe_toLinearMap] at key
  rw [homogeneousDetLineBaseChangeEquiv, LinearEquiv.trans_apply, key,
    detLineEquivOfFinrankEqZero_detLineBaseChangeEquiv_tmul h h₀]

end TauCeti.Indecomposables
