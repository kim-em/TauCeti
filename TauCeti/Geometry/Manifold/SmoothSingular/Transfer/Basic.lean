/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Homotopy

import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Geometry.Manifold.SmoothSingular.ChainMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Transfer of smooth singular chain homotopy equivalences

Let $`M` and $`N` be manifolds (possibly with boundary or corners) and let $`j : N \to M` and
$`r : M \to N` be smooth maps. Given a smooth-chain homotopy $`r_* \gg j_* \sim \operatorname{id}`
and a topological homotopy $`j \circ r \sim \operatorname{id}_M`, any chain homotopy equivalence
$`\mathit{eN}` from the smooth singular chains of $`N` to the continuous singular chains of $`N`
whose forward map is the subcomplex inclusion transfers to a chain homotopy equivalence on $`M` with
forward map the subcomplex inclusion and inverse $`r_* \gg \mathit{eN}^{-1} \gg j_*`
({forward}`ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract`).

When $`j \circ r` is joined to $`id_M` by a jointly smooth map $`\Phi : \mathbb{R} \times M \to M`
with $`\Phi(0, x) = j(r(x))` and $`\Phi (1, x) = x`, the smooth prism operator
({name}`ContMDiff.smoothSingularChainHomotopyOfRealProd`) and the topological prism of
{name}`TauCeti.homotopyOfRealProd` supply both homotopy witnesses, yielding
{forward}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract`. Subtracting the stationary prism
ensures that on the identity retract ($`j = \operatorname{id}`, $`r = \operatorname{id}`) both
transferred inverse homotopies agree componentwise with $`\mathit{eN}` once the input homotopies are
trivial ($`\forall p, q,\ \operatorname{hom}_{\mathit{hsm}}(p, q) = 0` and
$`\forall q,\ \mathit{htop}(q) = q_2` for
{forward (full := ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract)}`smoothSingularChainHomotopyEquivOfHomotopyRetract`,
or the stationary homotopy $`\Phi (t, x) = x` for
{forward (full := ContMDiff.smoothSingularChainHomotopyEquivOfRetract)}`smoothSingularChainHomotopyEquivOfRetract`).
No homotopy between $`r \circ j` and $`id_N` is used: $`N` need only dominate $`M`, as happens when
$`N` is the boundaryless interior of a manifold with boundary or corners deformed inward along an
inward semiflow.

The chain transfer itself requires only a preadditive coefficient category with coproducts
({name}`CategoryTheory.Preadditive` $`C`, {name}`CategoryTheory.Limits.HasCoproducts` $`C` (at
universe $`u`)). In degrees $`n` where the relevant complexes have homology
({name}`HomologicalComplex.HasHomology` $`n`, for instance under
{name}`CategoryTheory.CategoryWithHomology` $`C`), any two homotopy inverses of the same chain map
are chain homotopic ({name}`HomotopyEquiv.homotopyInv`) and induce the same homology isomorphism
({name}`HomotopyEquiv.toHomologyIso_eq_of_homotopy`), so the transferred homotopy inverse is
independent up to chain homotopy of the auxiliary manifold $`N`, the maps $`j` and $`r`, the
homotopies, and the inverse {name}`HomotopyEquiv.inv` of $`\mathit{eN}`, and the resulting homology
isomorphism is natural with respect to smooth maps
({name}`HomotopyEquiv.homologyMap_comp_toHomologyIso_inv` and
{name}`TauCeti.chainComplexMap_smoothSingularSubcomplexMap_ι`).

When the coefficient category is $`k`-linear ({name}`CategoryTheory.Linear` $`k` $`C`), dual cochain
transfer for $`\operatorname{Hom}(-, Y)` is obtained by applying
{name (scope := "TauCeti.Algebra.Homology.LinearYoneda")}`HomotopyEquiv.linearYonedaFunctorMap`.
Concrete inward-domination transfer on the closed half-line $`[0, \infty)` is in
{module -checked}`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.HalfLine`, and the obstruction
showing that without $`j \circ r \sim \operatorname{id}_M` the transferred-inverse formula
$`r_* \gg s \gg j_*` can fail is in
{module -checked}`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Obstruction` (with the circle
counterexample in {module -checked}`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Circle`).

## Main definitions and results

* {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract`: core transfer of a
  smooth-to-singular chain homotopy equivalence from $`N` to $`M` along $`j : N \to M` and
  $`r : M \to N` from independent smooth-chain and topological domination homotopies.
* {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract_homotopyHomInvId_hom`,
  {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract_homotopyInvHomId_hom`:
  component equations for both inverse homotopies of
  {forward (full := ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract)}`smoothSingularChainHomotopyEquivOfHomotopyRetract`.
* {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract`: specialization when the domination
  homotopy is given by a jointly smooth map $`\Phi : \mathbb{R} \times M \to M` from $`j \circ r` to
  $`id_M`.
* {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract_homotopyHomInvId_hom`,
  {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract_homotopyInvHomId_hom`: component
  equations for both inverse homotopies of
  {forward (full := ContMDiff.smoothSingularChainHomotopyEquivOfRetract)}`smoothSingularChainHomotopyEquivOfRetract`.
* {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyHomInvId_hom`,
  {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyInvHomId_hom`: on
  the identity retract, both transferred inverse homotopies reduce componentwise to those of
  $`\mathit{eN}` under $`\forall p, q,\ \operatorname{hom}_{\mathit{hsm}}(p, q) = 0` and
  $`\forall q,\ \mathit{htop}(q) = q_2`, respectively.
* {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract_id_homotopyHomInvId_hom`,
  {forward}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract_id_homotopyInvHomId_hom`: on the
  identity retract with the stationary homotopy $`\Phi (t, x) = x`, both transferred inverse
  homotopies reduce componentwise to those of $`\mathit{eN}`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Chapter 9, Theorems 9.24–9.26 (inward
  flowouts and homotopy equivalence with the interior), and Chapter 18, Theorem 18.7 (smooth
  singular homology).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Simplicial Topology
open scoped Manifold ContDiff

universe u

section Retract

open TauCeti

namespace ContMDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C]

/-- *Core transfer of smooth-chain homotopy equivalences along a domination.* Given smooth maps
$`j : N \to M` and $`r : M \to N`, a smooth-chain homotopy {lean}`hsm`
$`: r_* \gg j_* \sim \mathbb{1}`, and a topological homotopy {lean}`htop`
$`: j \circ r \sim \mathbb{1}`, any chain homotopy equivalence {lean}`eN` from smooth to continuous
singular chains on {lean}`N` whose forward map is the subcomplex inclusion transfers to {lean}`M`
with forward map the subcomplex inclusion and inverse $`r_* \gg \mathit{eN}^{-1} \gg j_*`. The
topological prism witness is normalized by subtracting the stationary prism so that on the identity
retract a pointwise stationary {lean}`htop` ({lean}`∀ q, htop q = q.2`) recovers
{lean}`eN.homotopyInvHomId` componentwise, while vanishing components {lean}`∀ p q, hsm.hom p q = 0`
recover {lean}`eN.homotopyHomInvId` componentwise. -/
def smoothSingularChainHomotopyEquivOfHomotopyRetract {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) :=
  eN.ofHomotopyRetract (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    hsm
    ((Homotopy.ofEq (by rw [← Functor.map_comp, ← Functor.map_comp])).trans
      (((htop.toSSet.chainComplexMap R).trans
        ((TopCat.Homotopy.toSSet (TopCat.Homotopy.refl (𝟙 (TopCat.of M)))).chainComplexMap
          R).symm).trans
        (Homotopy.ofEq (by
          rw [TopCat.toSSet.map_id]
          exact ((SSet.chainComplexFunctor C).obj R).map_id _))))
    (.ofEq (by rw [heN, chainComplexMap_smoothSingularSubcomplexMap_ι hj R]))
    (.ofEq (by rw [heN, (chainComplexMap_smoothSingularSubcomplexMap_ι hr R).symm]))

/-- The forward map of {name}`smoothSingularChainHomotopyEquivOfHomotopyRetract` is the inclusion of
smooth singular chains into continuous singular chains on {lean}`M`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).hom =
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R :=
  HomotopyEquiv.ofHomotopyRetract_hom _ _ _ _ _ _

/-- The homotopy inverse of {name}`smoothSingularChainHomotopyEquivOfHomotopyRetract` pushes
continuous singular chains of {lean}`M` forward by {lean}`r`, applies {lean}`eN.inv` on {lean}`N`,
and pushes smooth singular chains of {lean}`N` forward by {lean}`j`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_inv {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).inv =
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨r, hr.continuous⟩)) R ≫
        eN.inv ≫ SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R :=
  HomotopyEquiv.ofHomotopyRetract_inv _ _ _ _ _ _

/-- Components of the $`\operatorname{hom} \gg \operatorname{inv} \sim \mathbb{1}` homotopy of
{name}`smoothSingularChainHomotopyEquivOfHomotopyRetract`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_homotopyHomInvId_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).homotopyHomInvId.hom
        p q =
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R).f p ≫
          eN.homotopyHomInvId.hom p q ≫
          (SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R).f q +
        hsm.hom p q := by
  simp [smoothSingularChainHomotopyEquivOfHomotopyRetract]

/-- Components of the $`\operatorname{inv} \gg \operatorname{hom} \sim \mathbb{1}` homotopy of
{name}`smoothSingularChainHomotopyEquivOfHomotopyRetract`, including the subtracted stationary
topological prism. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_homotopyInvHomId_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).homotopyInvHomId.hom
        p q =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨r, hr.continuous⟩)) R).f p ≫
          eN.homotopyInvHomId.hom p q ≫
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨j, hj.continuous⟩)) R).f q +
        ((htop.toSSet.chainComplexMap R).hom p q -
          ((TopCat.Homotopy.toSSet (TopCat.Homotopy.refl (𝟙 (TopCat.of M)))).chainComplexMap
            R).hom p q) := by
  simp [smoothSingularChainHomotopyEquivOfHomotopyRetract, sub_eq_add_neg]

/-- On the identity retract ($`j = \operatorname{id}`, $`r = \operatorname{id}`), if {lean}`hsm` has
zero homotopy components, the $`\operatorname{hom} \gg \operatorname{inv} \sim \mathbb{1}` homotopy
of {name}`smoothSingularChainHomotopyEquivOfHomotopyRetract` agrees componentwise with
{lean}`eN.homotopyHomInvId`. -/
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyHomInvId_hom
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M)) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap id hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap id hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨id, hr.continuous⟩ ≫ TopCat.ofHom ⟨id, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (hhsm : ∀ p q, hsm.hom p q = 0) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).homotopyHomInvId.hom
        p q =
      eN.homotopyHomInvId.hom p q := by
  simp [smoothSingularSubcomplexMap_id, hhsm]

/-- On the identity retract ($`j = \operatorname{id}`, $`r = \operatorname{id}`), if {lean}`htop` is
pointwise stationary ({lean}`∀ q, htop q = q.2`), the
$`\operatorname{inv} \gg \operatorname{hom} \sim \mathbb{1}` homotopy of
{name}`smoothSingularChainHomotopyEquivOfHomotopyRetract` agrees componentwise with
{lean}`eN.homotopyInvHomId`. -/
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyInvHomId_hom
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M)) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap id hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap id hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨id, hr.continuous⟩ ≫ TopCat.ofHom ⟨id, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (hhtop : ∀ q, htop q = q.2) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).homotopyInvHomId.hom
        p q =
      eN.homotopyInvHomId.hom p q := by
  have hr_id : TopCat.ofHom ⟨id, hr.continuous⟩ = 𝟙 (TopCat.of M) := rfl
  have hid : TopCat.ofHom ⟨id, hr.continuous⟩ ≫ TopCat.ofHom ⟨id, hj.continuous⟩ =
      𝟙 (TopCat.of M) :=
    Category.id_comp _
  have hhom := TopCat.Homotopy.toSSet_chainComplexMap_hom_eq R hid rfl htop
    (TopCat.Homotopy.refl (𝟙 (TopCat.of M))) hhtop
  simp [hr_id, hhom]

private def homotopySmoothDomination {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C) :
    Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _) :=
  let hsm₀ :=
    (contMDiff_snd (I := 𝓘(ℝ)) (J := I) (M := ℝ) (N := M)).smoothSingularChainHomotopyOfRealProd
      (f := id) (g := id) (fun _ ↦ rfl) (fun _ ↦ rfl) R
  (Homotopy.ofEq (by
    rw [← Functor.map_comp, ← smoothSingularSubcomplexMap_comp hj hr])).trans
    (((hΦ.smoothSingularChainHomotopyOfRealProd (f := j ∘ r) (g := id) hΦ₀ hΦ₁ R).trans
      hsm₀.symm).trans
      (Homotopy.ofEq (by simp [smoothSingularSubcomplexMap_id])))

private theorem homotopySmoothDomination_hom_eq_zero
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M))
    {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = x) (hΦ₁ : ∀ x, Φ (1, x) = x)
    (hΦ_stat : ∀ t x, Φ (t, x) = x) (R : C) (p q : ℕ) :
    (homotopySmoothDomination hj hr hΦ hΦ₀ hΦ₁ R).hom p q = 0 := by
  have hΦ_eq : Φ = Prod.snd := funext fun x ↦ hΦ_stat x.1 x.2
  subst hΦ_eq
  simp [homotopySmoothDomination]

/-- *Transfer of smooth-chain homotopy equivalences along a smooth domination.* Given smooth maps
$`j : N \to M` and $`r : M \to N` and a smooth homotopy $`\Phi : \mathbb{R} \times M \to M` from
$`j \circ r` to $`id_M`, any chain homotopy equivalence {lean}`eN` from the smooth singular chains
of {lean}`N` to the continuous singular chains of {lean}`N` whose forward map is the subcomplex
inclusion transfers to a chain homotopy equivalence on {lean}`M` with forward map the subcomplex
inclusion and inverse $`r_* \gg \mathit{eN}^{-1} \gg j_*`. No homotopy between $`r \circ j` and
$`id_N` is required. -/
def smoothSingularChainHomotopyEquivOfRetract {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) :=
  hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R
    (homotopySmoothDomination hj hr hΦ hΦ₀ hΦ₁ R)
    (homotopyOfRealProd hΦ.continuous hΦ₀ hΦ₁)
    eN heN

/-- The forward map of {name}`smoothSingularChainHomotopyEquivOfRetract` is the inclusion of smooth
singular chains into continuous singular chains on {lean}`M`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfRetract_hom {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).hom =
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R :=
  smoothSingularChainHomotopyEquivOfHomotopyRetract_hom hj hr R _ _ eN heN

/-- The homotopy inverse of {name}`smoothSingularChainHomotopyEquivOfRetract` pushes continuous
singular chains of {lean}`M` forward by {lean}`r`, applies {lean}`eN.inv` on {lean}`N`, and pushes
smooth singular chains of {lean}`N` forward by {lean}`j`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfRetract_inv {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).inv =
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨r, hr.continuous⟩)) R ≫
        eN.inv ≫ SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R :=
  smoothSingularChainHomotopyEquivOfHomotopyRetract_inv hj hr R _ _ eN heN

/-- Components of the $`\operatorname{hom} \gg \operatorname{inv} \sim \mathbb{1}` homotopy of
{name}`smoothSingularChainHomotopyEquivOfRetract`, including the subtracted stationary smooth prism.
-/
@[simp]
theorem smoothSingularChainHomotopyEquivOfRetract_homotopyHomInvId_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).homotopyHomInvId.hom p q =
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R).f p ≫
          eN.homotopyHomInvId.hom p q ≫
          (SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R).f q +
        ((hΦ.smoothSingularChainHomotopyOfRealProd (f := j ∘ r) (g := id) hΦ₀ hΦ₁ R).hom p q -
          ((contMDiff_snd (I := 𝓘(ℝ)) (J := I) (M := ℝ)
            (N := M)).smoothSingularChainHomotopyOfRealProd
              (f := id) (g := id) (fun _ ↦ rfl) (fun _ ↦ rfl) R).hom p q) := by
  simp [smoothSingularChainHomotopyEquivOfRetract, homotopySmoothDomination, sub_eq_add_neg]

/-- Components of the $`\operatorname{inv} \gg \operatorname{hom} \sim \mathbb{1}` homotopy of
{name}`smoothSingularChainHomotopyEquivOfRetract`, including the subtracted stationary topological
prism. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfRetract_homotopyInvHomId_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).homotopyInvHomId.hom p q =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨r, hr.continuous⟩)) R).f p ≫
          eN.homotopyInvHomId.hom p q ≫
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨j, hj.continuous⟩)) R).f q +
        (((TopCat.Homotopy.toSSet
            (homotopyOfRealProd
              (f := TopCat.Hom.hom
                (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩))
              (g := TopCat.Hom.hom (𝟙 (TopCat.of M))) hΦ.continuous hΦ₀ hΦ₁)).chainComplexMap
            R).hom p q -
          ((TopCat.Homotopy.toSSet (TopCat.Homotopy.refl (𝟙 (TopCat.of M)))).chainComplexMap
            R).hom p q) := by
  simp [smoothSingularChainHomotopyEquivOfRetract, sub_eq_add_neg]

/-- On the identity retract ($`j = \operatorname{id}`, $`r = \operatorname{id}`) with the stationary
homotopy $`\Phi (t, x) = x`, the $`\operatorname{hom} \gg \operatorname{inv} \sim \mathbb{1}`
homotopy of {name}`smoothSingularChainHomotopyEquivOfRetract` agrees componentwise with
{lean}`eN.homotopyHomInvId`. -/
theorem smoothSingularChainHomotopyEquivOfRetract_id_homotopyHomInvId_hom
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M))
    {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = x) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (hΦ_stat : ∀ t x, Φ (t, x) = x) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).homotopyHomInvId.hom p q =
      eN.homotopyHomInvId.hom p q :=
  smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyHomInvId_hom hj hr R _ _ eN heN
    (homotopySmoothDomination_hom_eq_zero hj hr hΦ hΦ₀ hΦ₁ hΦ_stat R) p q

/-- On the identity retract ($`j = \operatorname{id}`, $`r = \operatorname{id}`) with the stationary
homotopy $`\Phi (t, x) = x`, the $`\operatorname{inv} \gg \operatorname{hom} \sim \mathbb{1}`
homotopy of {name}`smoothSingularChainHomotopyEquivOfRetract` agrees componentwise with
{lean}`eN.homotopyInvHomId`. -/
theorem smoothSingularChainHomotopyEquivOfRetract_id_homotopyInvHomId_hom
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M))
    {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = x) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (hΦ_stat : ∀ t x, Φ (t, x) = x) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).homotopyInvHomId.hom p q =
      eN.homotopyInvHomId.hom p q :=
  smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyInvHomId_hom hj hr R _ _ eN heN
    (fun q ↦ (homotopyOfRealProd_apply hΦ.continuous hΦ₀ hΦ₁ q).trans (hΦ_stat q.1 q.2)) p q

end ContMDiff

end Retract
