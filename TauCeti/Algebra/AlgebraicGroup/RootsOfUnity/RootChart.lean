/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The root-chart coaction over the group algebra of $`\mathbb{Z}/n`, and rational characters

For a commutative ring $`A` and $`n \ne 0`, the coordinate ring of $`\mu_n` appears in two forms: as
the unity-parameter root chart $`A[h]/(h^n - 1)` ({name}`TauCeti.rootChart` applied to $`A`, $`1`
and $`n`), which receives the root-chart coaction
$`\delta : A[t]/(t^n - f) \to A[h]/(h^n - 1) \otimes_{A} A[t]/(t^n - f)`, $`t \mapsto h \otimes t`
({name}`TauCeti.rootChartCoaction`), and as the group algebra $`A[\mathbb{Z}/n]`, which carries
Mathlib's Hopf algebra structure. This file identifies the two
({forward}`TauCeti.RootsOfUnityGroup.rootChartEquiv`, $`h \mapsto e_{1}`), shows that under this
identification the coaction $`\delta` at $`f = 1` becomes the comultiplication of
$`A[\mathbb{Z}/n]`, and deduces the counit and coassociativity laws of $`\delta` for every parameter
$`f`. No hypothesis on $`A` is needed: $`A` may be the zero ring, nonreduced, or of characteristic
dividing $`n`.

It then composes with the group-algebra map $`A[\mathbb{Z}/n] \to A[\mathbb{Q}/\mathbb{Z}]` induced
by the rational character $`\mathbb{Z}/n \to \mathbb{Q}/\mathbb{Z}`, $`k \mapsto k / n`
({name}`ZMod.toRatAddCircle`), giving the injective bialgebra-compatible character map
$`F_n : A[h]/(h^n - 1) \to A[\mathbb{Q}/\mathbb{Z}]` with $`F_n(h) = e_{1/n}`
({forward}`TauCeti.RootsOfUnityGroup.rootChartRatCharacter`). Here $`\mathbb{Q}/\mathbb{Z}` is
{lean}`AddCircle (1 : ℚ)`. The maps $`F_n` are compatible with the divisibility transitions
$`h \mapsto h^{N / n}` for $`n \mid N` ({name}`TauCeti.rootChartTransition`); they are the finite
stages of the identification of the colimit of the charts $`A[h]/(h^{i+1}! - 1)` with the group
algebra $`A[\mathbb{Q}/\mathbb{Z}]`, the coordinate ring of the diagonalizable group
$`D(\mathbb{Q}/\mathbb{Z}) = \lim \mu_n`.

## Main definitions

* {forward}`TauCeti.RootsOfUnityGroup.rootChartEquiv`: the $`A`-algebra isomorphism
  $`A[h]/(h^n - 1) \simeq A[\mathbb{Z}/n]`, $`h \mapsto e_{1}`.
* {forward}`TauCeti.RootsOfUnityGroup.rootChartRatCharacter`: the character map
  $`F_n : A[h]/(h^n - 1) \to A[\mathbb{Q}/\mathbb{Z}]`, $`h \mapsto e_{1/n}`.

## Main results

* {forward}`TauCeti.RootsOfUnityGroup.comulAlgHom_comp_rootChartEquiv`:
  $`\Delta \circ E_n = (E_n \otimes E_n) \circ \delta`.
* {forward}`TauCeti.RootsOfUnityGroup.counitAlgHom_comp_rootChartEquiv`: the counit of
  $`A[\mathbb{Z}/n]` becomes evaluation at $`h = 1`.
* {forward}`TauCeti.RootsOfUnityGroup.lid_comp_map_counit_comp_rootChartCoaction`: the counit law
  $`(\varepsilon \otimes id) \circ \delta = id` of the coaction on $`A[t]/(t^n - f)`.
* {forward}`TauCeti.RootsOfUnityGroup.assoc_comp_map_comul_comp_rootChartCoaction`: the
  coassociativity law $`(\Delta \otimes id) \circ \delta = (id \otimes \delta) \circ \delta` of the
  coaction on $`A[t]/(t^n - f)`.
* {forward}`TauCeti.RootsOfUnityGroup.rootChartRatCharacter_root_pow`: $`F_n(h^k) = e_{k/n}`.
* {forward}`TauCeti.RootsOfUnityGroup.rootChartRatCharacter_injective`: $`F_n` is injective.
* {forward}`TauCeti.RootsOfUnityGroup.rootChartRatCharacter_comp_rootChartTransition`: for
  $`n \mid N`, $`F_N \circ (\operatorname{transition}(n) \to N) = F_n`.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the $`\mu_n`-action on the
  root chart as a coaction of the group algebra of the character group, and the infinite root
  chart with its $`\mathbb{Q}/\mathbb{Z}`-grading.
-/

public section

open Polynomial TensorProduct

namespace TauCeti.RootsOfUnityGroup

variable (A : Type*) [CommRing A] (n : ℕ) [NeZero n]

/-- For $`n \ne 0`, the unity-parameter root chart $`A[h]/(h^n - 1)` is the group algebra
$`A[\mathbb{Z}/n]` of the character group of $`\mu_n`, the root $`h` corresponding to the standard
generator $`e_{1}` ({forward}`rootChartEquiv_root`). -/
noncomputable def rootChartEquiv :
    rootChart A 1 n ≃ₐ[A] MonoidAlgebra A (Multiplicative (ZMod n)) :=
  (AdjoinRoot.algEquivOfEq A _ _ (by rw [map_one])).trans (adjoinRootEquiv n)

/-- The identification $`A[h]/(h^n - 1) \simeq A[\mathbb{Z}/n]` sends the root $`h` to the standard
generator $`e_{1}`. -/
@[simp]
theorem rootChartEquiv_root :
    rootChartEquiv A n (AdjoinRoot.root _) = MonoidAlgebra.single (generator n) 1 := by
  rw [rootChartEquiv, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root, adjoinRootEquiv_root]

/-- The identification $`A[h]/(h^n - 1) \simeq A[\mathbb{Z}/n]` sends $`h^k` to the basis element
$`e_k`, the exponent read modulo {lean}`n`. -/
theorem rootChartEquiv_root_pow (k : ℕ) :
    rootChartEquiv A n (AdjoinRoot.root _ ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd (k : ZMod n)) 1 := by
  simp [generator, MonoidAlgebra.single_pow, ← ofAdd_nsmul]

/-- The inverse of {name}`TauCeti.RootsOfUnityGroup.rootChartEquiv` sends $`a e_k` to
$`a \cdot h^v`, where $`v =` {lean}`k.val` is the representative of {lean}`k` in $`[0, n)`. -/
@[simp]
theorem rootChartEquiv_symm_single (k : ZMod n) (a : A) :
    (rootChartEquiv A n).symm (MonoidAlgebra.single (Multiplicative.ofAdd k) a) =
      a • AdjoinRoot.root _ ^ k.val := by
  rw [AlgEquiv.symm_apply_eq, map_smul, rootChartEquiv_root_pow, ZMod.natCast_zmod_val,
    MonoidAlgebra.smul_single', mul_one]

/-- The inverse of {name}`TauCeti.RootsOfUnityGroup.rootChartEquiv` sends the standard generator
$`e_{1}` to the root $`h`. It takes priority over {name}`rootChartEquiv_symm_single`, which would
leave $`h` raised to the power {lean}`(1 : ZMod n).val`. -/
@[simp high]
theorem rootChartEquiv_symm_single_generator :
    (rootChartEquiv A n).symm (MonoidAlgebra.single (generator n) 1) = AdjoinRoot.root _ := by
  rw [AlgEquiv.symm_apply_eq, rootChartEquiv_root]

/-- Under $`E_n =` {name}`TauCeti.RootsOfUnityGroup.rootChartEquiv`, the root-chart coaction of
$`A[h]/(h^n - 1)` on itself is the comultiplication of the group algebra $`A[\mathbb{Z}/n]`:
$`\Delta \circ E_n = (E_n \otimes E_n) \circ \delta`. -/
theorem comulAlgHom_comp_rootChartEquiv :
    (Bialgebra.comulAlgHom A _).comp (rootChartEquiv A n).toAlgHom =
      (Algebra.TensorProduct.map (rootChartEquiv A n).toAlgHom
        (rootChartEquiv A n).toAlgHom).comp (rootChartCoaction A 1 n) :=
  AdjoinRoot.algHom_ext (by simp)

/-- Under $`E_n =` {name}`TauCeti.RootsOfUnityGroup.rootChartEquiv`, the counit of the group algebra
$`A[\mathbb{Z}/n]` is evaluation of $`A[h]/(h^n - 1)` at $`h = 1`. -/
theorem counitAlgHom_comp_rootChartEquiv :
    (Bialgebra.counitAlgHom A _).comp (rootChartEquiv A n).toAlgHom =
      AdjoinRoot.liftAlgHom _ (Algebra.ofId A A) 1 (by simp) :=
  AdjoinRoot.algHom_ext (by simp)

/-- Under $`E_n =` {name}`TauCeti.RootsOfUnityGroup.rootChartEquiv`, the antipode of the group
algebra $`A[\mathbb{Z}/n]` sends the root $`h` to $`h^{n-1}`, its inverse in $`A[h]/(h^n - 1)`. -/
theorem antipode_rootChartEquiv_root :
    HopfAlgebra.antipode A (rootChartEquiv A n (AdjoinRoot.root _)) =
      rootChartEquiv A n (AdjoinRoot.root _ ^ (n - 1)) := by
  rw [rootChartEquiv_root, rootChartEquiv_root_pow, MonoidAlgebra.antipode_single,
    HopfAlgebra.antipode_one]
  simp [generator, Nat.cast_sub NeZero.one_le]

variable (f : A)

/-- The counit law of the root-chart coaction: for every {lean}`f`, the composite
$`A[t]/(t^n - f) \to A[h]/(h^n - 1) \otimes_{A} A[t]/(t^n - f) \to A \otimes_{A} A[t]/(t^n - f) \simeq A[t]/(t^n - f)`
of the coaction $`\delta`, the counit $`\varepsilon \circ E_n` of the group algebra
$`A[\mathbb{Z}/n]` and the left unitor is the identity. -/
theorem lid_comp_map_counit_comp_rootChartCoaction :
    (Algebra.TensorProduct.lid A (rootChart A f n) : _ →ₐ[A] _).comp
        ((Algebra.TensorProduct.map ((Bialgebra.counitAlgHom A _).comp
          (rootChartEquiv A n).toAlgHom) (AlgHom.id A _)).comp
          (rootChartCoaction A f n)) =
      AlgHom.id A _ :=
  AdjoinRoot.algHom_ext (by simp)

/-- The coassociativity law of the root-chart coaction: for every {lean}`f`, transporting the first
factor of the coaction $`\delta` to the group algebra $`A[\mathbb{Z}/n]` by $`E_n`, the two maps
$`A[t]/(t^n - f) \to A[\mathbb{Z}/n] \otimes_{A} (A[\mathbb{Z}/n] \otimes_{A} A[t]/(t^n - f))` given
by $`(\Delta \otimes id) \circ \delta` followed by the associator, and by
$`(id \otimes \delta) \circ \delta`, agree. -/
theorem assoc_comp_map_comul_comp_rootChartCoaction :
    (Algebra.TensorProduct.assoc A A A _ _ (rootChart A f n)).toAlgHom.comp
        ((Algebra.TensorProduct.map ((Bialgebra.comulAlgHom A _).comp
          (rootChartEquiv A n).toAlgHom) (AlgHom.id A _)).comp
          (rootChartCoaction A f n)) =
      (Algebra.TensorProduct.map (rootChartEquiv A n).toAlgHom
        ((Algebra.TensorProduct.map (rootChartEquiv A n).toAlgHom
          (AlgHom.id A _)).comp (rootChartCoaction A f n))).comp (rootChartCoaction A f n) :=
  AdjoinRoot.algHom_ext (by simp)

/-- The character map $`F_n : A[h]/(h^n - 1) \to A[\mathbb{Q}/\mathbb{Z}]`, $`h \mapsto e_{1/n}`:
the identification {name}`TauCeti.RootsOfUnityGroup.rootChartEquiv` with $`A[\mathbb{Z}/n]`,
followed by the group-algebra map induced by the rational character
$`\mathbb{Z}/n \to \mathbb{Q}/\mathbb{Z}`, $`k \mapsto k / n`. Here $`\mathbb{Q}/\mathbb{Z}` is
{lean}`AddCircle (1 : ℚ)`. -/
noncomputable def rootChartRatCharacter :
    rootChart A 1 n →ₐ[A] MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) :=
  (MonoidAlgebra.mapDomainAlgHom A A (ZMod.toRatAddCircle n).toMultiplicative).comp
    (rootChartEquiv A n).toAlgHom

/-- The character map is the group-algebra map induced by $`k \mapsto k / n` after the
identification $`A[h]/(h^n - 1) \simeq A[\mathbb{Z}/n]`. -/
theorem rootChartRatCharacter_apply (x : rootChart A 1 n) :
    rootChartRatCharacter A n x =
      MonoidAlgebra.mapDomainAlgHom A A (ZMod.toRatAddCircle n).toMultiplicative
        (rootChartEquiv A n x) := by
  rw [rootChartRatCharacter, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]

/-- The character map sends $`h^k` to the basis element $`e_{k/n}` of $`A[\mathbb{Q}/\mathbb{Z}]`.
-/
theorem rootChartRatCharacter_root_pow (k : ℕ) :
    rootChartRatCharacter A n (AdjoinRoot.root _ ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd ((k / n : ℚ) : AddCircle (1 : ℚ))) 1 := by
  simp [rootChartRatCharacter_apply, rootChartEquiv_root_pow]

/-- The character map sends the root $`h` to the basis element $`e_{1/n}` of
$`A[\mathbb{Q}/\mathbb{Z}]`. -/
@[simp]
theorem rootChartRatCharacter_root :
    rootChartRatCharacter A n (AdjoinRoot.root _) =
      MonoidAlgebra.single (Multiplicative.ofAdd ((1 / n : ℚ) : AddCircle (1 : ℚ))) 1 := by
  simpa using rootChartRatCharacter_root_pow A n 1

/-- The character map $`A[h]/(h^n - 1) \to A[\mathbb{Q}/\mathbb{Z}]` is injective, over every
commutative ring. -/
theorem rootChartRatCharacter_injective : Function.Injective (rootChartRatCharacter A n) := by
  intro x y h
  rw [rootChartRatCharacter_apply, rootChartRatCharacter_apply,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply] at h
  exact (rootChartEquiv A n).injective
    (MonoidAlgebra.mapDomain_injective (ZMod.toRatAddCircle_injective n) h)

/-- The character maps are compatible with the divisibility transitions
{name}`TauCeti.rootChartTransition`, $`h \mapsto h^{N / n}` for $`n \mid N`:
$`F_N \circ (\operatorname{transition}(n) \to N) = F_n`. -/
theorem rootChartRatCharacter_comp_rootChartTransition {N : ℕ} [NeZero N] (hnN : n ∣ N) :
    (rootChartRatCharacter A N).comp (rootChartTransition A 1 hnN) = rootChartRatCharacter A n := by
  refine AdjoinRoot.algHom_ext ?_
  have h := ZMod.toRatAddCircle_natCast_div_mul n hnN 1
  rw [mul_one, Nat.cast_one, ZMod.toRatAddCircle_one] at h
  rw [AlgHom.comp_apply, rootChartTransition_root, rootChartRatCharacter_root_pow,
    rootChartRatCharacter_root, ← ZMod.toRatAddCircle_natCast, h]

/-- The character map intertwines the root-chart coaction of $`A[h]/(h^n - 1)` on itself with the
comultiplication of $`A[\mathbb{Q}/\mathbb{Z}]`:
$`\Delta \circ F_n = (F_n \otimes F_n) \circ \delta`. -/
theorem comulAlgHom_comp_rootChartRatCharacter :
    (Bialgebra.comulAlgHom A _).comp (rootChartRatCharacter A n) =
      (Algebra.TensorProduct.map (rootChartRatCharacter A n) (rootChartRatCharacter A n)).comp
        (rootChartCoaction A 1 n) :=
  AdjoinRoot.algHom_ext (by simp)

/-- The counit of $`A[\mathbb{Q}/\mathbb{Z}]` after the character map is evaluation of
$`A[h]/(h^n - 1)` at $`h = 1`. -/
theorem counitAlgHom_comp_rootChartRatCharacter :
    (Bialgebra.counitAlgHom A _).comp (rootChartRatCharacter A n) =
      AdjoinRoot.liftAlgHom _ (Algebra.ofId A A) 1 (by simp) :=
  AdjoinRoot.algHom_ext (by simp)

end TauCeti.RootsOfUnityGroup
