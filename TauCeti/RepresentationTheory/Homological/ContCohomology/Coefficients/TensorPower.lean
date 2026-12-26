/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc
public import TauCeti.RepresentationTheory.Tensor.Pi.Discrete
public import TauCeti.RepresentationTheory.Tensor.Power
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor powers of a discrete $`G`-module as cup-product coefficients

Let $`M` be an abelian group on which a monoid $`G` acts by additive maps, and let
{forward}`TauCeti.DiagonalTensorPower` of $`G`, $`M` and $`h` be its $`h`-th tensor power
$`M^{\otimes h} = M \otimes_{\mathbb{Z}} \cdots \otimes_{\mathbb{Z}} M` with the diagonal action
$`g \cdot (x_0 \otimes \cdots \otimes x_{h-1}) = g \cdot x_0 \otimes \cdots \otimes g \cdot x_{h-1}`.
For $`M = \mu_n`, the $`n`-th roots of unity in a separable closure of a field, this is the Galois
module $`\mu_n^{\otimes h}`, the coefficients of the cohomological symbol on Milnor $`K`-theory; for
$`h \ge 1` it is the Tate twist $`\mathbb{Z}/n(h)`.

When $`G` is a monoid with a topology acting continuously on the discrete module $`M`,
$`M^{\otimes h}` with the discrete topology is again a discrete $`G`-module: the orbit maps
$`g \mapsto g \cdot t` on $`M^{\otimes h}` are locally constant, because on a pure tensor
$`x_0 \otimes \cdots \otimes x_{h-1}` the orbit map factors through the continuous map
$`g \mapsto (g \cdot x_0, \ldots, g \cdot x_{h-1})` to the discrete space $`M^h`, and every element
is a finite sum of pure tensors ({name}`Representation.isLocallyConstant_piTensorProduct_apply`).

The equivariant concatenation maps {name}`TauCeti.DiagonalTensorPower.mulPairing`,
{name}`TauCeti.DiagonalTensorPower.snocPairing` and {name}`TauCeti.DiagonalTensorPower.tmulPairing`
are then coefficient pairings $`M^{\otimes i} \times M^{\otimes j} \to M^{\otimes(i + j)}`
({forward}`TauCeti.DiagonalTensorPower.mulTopPairing`),
$`M^{\otimes h} \times M \to M^{\otimes(h + 1)}`
({forward}`TauCeti.DiagonalTensorPower.snocTopPairing`) and $`M \times M \to M^{\otimes2}`
({forward}`TauCeti.DiagonalTensorPower.tmulTopPairing`), along which cup products of continuous
cohomology classes with coefficients in tensor powers of $`M` are taken. Appending two factors one
at a time agrees with appending their tensor product
({name}`TauCeti.DiagonalTensorPower.snocPairing_snocPairing`). This is the coefficient identity that
{name}`TauCeti.TopPairing.cup_assoc` needs to reassociate an iterated cup product of degree-one
classes ({forward}`TauCeti.DiagonalTensorPower.cup_snocTopPairing_snocTopPairing`).

## Main definitions

* {forward}`TauCeti.DiagonalTensorPower.mulTopPairing`,
  {forward}`TauCeti.DiagonalTensorPower.snocTopPairing`,
  {forward}`TauCeti.DiagonalTensorPower.tmulTopPairing`: concatenation, appending a factor and the
  tensor product of two factors as coefficient pairings {name}`TauCeti.TopPairing` of discrete
  $`G`-modules.
* {forward}`TauCeti.DiagonalTensorPower.oneIso`: the identification $`M \cong M^{\otimes1}` of
  discrete $`G`-modules.

## Main results

* {forward}`TauCeti.DiagonalTensorPower.continuousSMul`: the tensor powers of a discrete $`G`-module
  are discrete $`G`-modules.
* {forward}`TauCeti.DiagonalTensorPower.cup_snocTopPairing_snocTopPairing`: for degree-one classes
  $`y`, $`z`, $`(x \smile y) \smile z = x \smile (y \smile z)` with
  $`y \smile z \in H^2(G, M^{\otimes 2})`.

## References

* J.-P. Serre, _Galois Cohomology_, Springer (1997), Chapter I, §2.2, for discrete $`G`-modules and
  their tensor products with the diagonal action.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  Chapter I, §4, for cup products along such pairings.
-/

public section

namespace TauCeti

universe u

namespace DiagonalTensorPower

variable {h : ℕ}

/-! ### Discreteness -/

section Topology

variable {M : Type u} [AddCommGroup M] {G : Type*} [Monoid G] [DistribMulAction G M]

instance : TopologicalSpace (DiagonalTensorPower G M h) := ⊥

instance : DiscreteTopology (DiagonalTensorPower G M h) := ⟨rfl⟩

variable [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- *The tensor powers of a discrete {lean}`G`-module are discrete {lean}`G`-modules*: the diagonal
action on $`M^{\otimes h}` is continuous when the action on the discrete module {lean}`M` is. -/
instance continuousSMul : ContinuousSMul G (DiagonalTensorPower G M h) := by
  refine ⟨continuous_prod_of_discrete_right.2 fun t ↦ ?_⟩
  -- the action is that of the tensor product of `h` copies of the action on `M`; on a pure tensor
  -- `x₀ ⊗ ⋯ ⊗ x_{h-1}` the orbit map factors through the continuous map
  -- `g ↦ (g • x₀, …, g • x_{h-1})` to the discrete space `M^h`
  have ht := Representation.isLocallyConstant_piTensorProduct_apply
    (fun _ : Fin h ↦ DistribMulAction.toModuleEnd ℤ (S := G) M)
    (fun _ _ ↦ continuous_id.smul continuous_const) ((equiv G M h).symm t)
  simp only [Representation.piTensorProduct_apply] at ht
  simp only [smul_def]
  exact (ht.comp (equiv G M h)).continuous

end Topology

/-! ### Coefficient pairings and the reassociation of cup products -/

section Cup

variable (G : Type u) [Monoid G] {M : Type u} [AddCommGroup M] [DistribMulAction G M]

variable (M) in
/-- Concatenation, $`M^{\otimes i} \times M^{\otimes j} \to M^{\otimes(i + j)}`, as a coefficient
pairing of discrete {lean}`G`-modules. -/
noncomputable def mulTopPairing (i j : ℕ) :
    TopPairing (ofDiscreteModule ℤ G (DiagonalTensorPower G M i))
      (ofDiscreteModule ℤ G (DiagonalTensorPower G M j))
      (ofDiscreteModule ℤ G (DiagonalTensorPower G M (i + j))) :=
  ofDiscreteModulePairing (mulPairing G M i j) smul_mulPairing

variable {G} in
@[simp]
theorem mulTopPairing_bil {i j : ℕ} (s : DiagonalTensorPower G M i)
    (t : DiagonalTensorPower G M j) :
    (mulTopPairing G M i j).bil s t = mulPairing G M i j s t :=
  ofDiscreteModulePairing_bil_apply _ _ s t

variable [TopologicalSpace M] [DiscreteTopology M]

variable (M) in
/-- Appending a factor, $`M^{\otimes h} \times M \to M^{\otimes(h + 1)}`, as a coefficient pairing
of discrete {lean}`G`-modules. -/
noncomputable def snocTopPairing (h : ℕ) :
    TopPairing (ofDiscreteModule ℤ G (DiagonalTensorPower G M h)) (ofDiscreteModule ℤ G M)
      (ofDiscreteModule ℤ G (DiagonalTensorPower G M (h + 1))) :=
  ofDiscreteModulePairing (snocPairing G M h) smul_snocPairing

variable (M) in
/-- The tensor product $`M \times M \to M^{\otimes2}`, $`(x, y) \mapsto x \otimes y`, as a
coefficient pairing of discrete {lean}`G`-modules. -/
noncomputable def tmulTopPairing :
    TopPairing (ofDiscreteModule ℤ G M) (ofDiscreteModule ℤ G M)
      (ofDiscreteModule ℤ G (DiagonalTensorPower G M 2)) :=
  ofDiscreteModulePairing (tmulPairing G M) smul_tmulPairing

variable {G}

@[simp]
theorem snocTopPairing_bil (t : DiagonalTensorPower G M h) (x : M) :
    (snocTopPairing G M h).bil t x = snocPairing G M h t x :=
  ofDiscreteModulePairing_bil_apply _ _ t x

@[simp]
theorem tmulTopPairing_bil (x y : M) : (tmulTopPairing G M).bil x y = tmulPairing G M x y :=
  ofDiscreteModulePairing_bil_apply _ _ x y

theorem tmulTopPairing_def :
    tmulTopPairing G M = ofDiscreteModulePairing (tmulPairing G M) smul_tmulPairing :=
  (rfl)

variable (G M) in
/-- The identification $`M \cong M^{\otimes1}` ({name}`TauCeti.DiagonalTensorPower.oneEquiv`) as an
isomorphism of discrete {lean}`G`-modules. -/
noncomputable def oneIso :
    ofDiscreteModule ℤ G M ≅ ofDiscreteModule ℤ G (DiagonalTensorPower G M 1) :=
  ofDiscreteModuleIso (oneEquiv G M).toIntLinearEquiv fun g x ↦ by
    rw [AddEquiv.coe_toIntLinearEquiv, oneEquiv_smul]

@[simp]
theorem oneIso_hom_apply (x : M) : (oneIso G M).hom x = oneEquiv G M x := by
  rw [oneIso, ofDiscreteModuleIso_hom]
  exact ofDiscreteModuleMap_hom_apply _ _ x

@[simp]
theorem oneIso_inv_apply (t : DiagonalTensorPower G M 1) :
    (oneIso G M).inv t = (oneEquiv G M).symm t :=
  ofDiscreteModuleIso_inv_hom_apply _ _ t

end Cup

section CupAssoc

variable {M : Type u} [AddCommGroup M] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]

/-- *Appending two degree-one classes one at a time is cupping with their tensor product*: for
$`x \in H^m(G, M^{\otimes h})` and $`y, z \in H^1(G, M)`,
$`(x \smile y) \smile z = x \smile (y \smile z)`, where $`y \smile z` lives in
$`H^2(G, M^{\otimes2})` and the right-hand side is transported from degree $`m + (1 + 1)` to
$`m + 1 + 1`. -/
theorem cup_snocTopPairing_snocTopPairing (m : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G (DiagonalTensorPower G M h)))
    (y z : continuousCohomology 1 (ofDiscreteModule ℤ G M)) :
    (snocTopPairing G M (h + 1)).cup (m + 1) 1 ((snocTopPairing G M h).cup m 1 x y) z =
      (ContinuousCohomology.degreeCast _ (Nat.add_assoc m 1 1).symm).hom
        ((mulTopPairing G M h 2).cup m (1 + 1) x ((tmulTopPairing G M).cup 1 1 y z)) :=
  TopPairing.cup_assoc _ _ _ _ (fun (t : DiagonalTensorPower G M h) (x y : M) ↦ by
    simp only [snocTopPairing_bil, mulTopPairing_bil, tmulTopPairing_bil]
    exact snocPairing_snocPairing t x y) m 1 1 x y z

end CupAssoc

end DiagonalTensorPower

end TauCeti
