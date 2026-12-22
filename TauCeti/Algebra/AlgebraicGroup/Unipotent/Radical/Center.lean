/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Center
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import scripts.DocRoles

set_option doc.verso true

/-!
# The centre of the unipotent radical

Let $`G` be a finite-type affine group over an algebraically closed field $`k`, with unipotent
radical $`U = R_u(G)`, and let $`N = Z(U)^\circ_{\mathrm{red}}` be the reduced connected centre of
$`U`, viewed as a closed subgroup of $`G` and cut out by
$`\operatorname{reducedConnectedCenter}(\operatorname{unipotentRadicalDefiningIdeal}(G))`. This file
shows that $`N` has the properties used to start the induction in the structure theory of connected
solvable groups:

* $`N` is nontrivial as soon as $`U` is
  ({forward (full := TauCeti.FiniteTypeCommHopfAlgCat.reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff)}`reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff`,
  a special case of
  {name}`TauCeti.HopfIdeal.reducedConnectedCenter_eq_augmentation_iff_of_geometricallyUnipotent`
  from {module}`TauCeti.Algebra.AlgebraicGroup.Unipotent.Center`);
* $`N` is smooth and unipotent ({name}`TauCeti.HopfIdeal.smoothUnipotent_reducedConnectedCenter`)
  and commutative ({name}`TauCeti.HopfIdeal.isCocomm_reducedConnectedCenter`), and it is central in
  $`U` by construction
  ({name}`TauCeti.FiniteTypeCommHopfAlgCat.isCentral_reducedConnectedCenterDefiningIdeal`);
* when $`G` is reduced, for instance in characteristic zero, $`N` is normal in $`G`, being
  characteristic in the normal subgroup $`U`
  ({forward (full := TauCeti.FiniteTypeCommHopfAlgCat.isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal)}`isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal`);
* in characteristic zero, $`N` is a vector group, the spectrum of the symmetric algebra on the
  primitive elements of its coordinate ring
  ({name}`TauCeti.HopfIdeal.liftBialgHom_primitive_bijective_reducedConnectedCenter`), and $`G` acts
  on it linearly by conjugation
  ({forward}`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenterConjLinearAut`).

The primitive elements of the coordinate ring of $`N` are its additive characters, the homomorphisms
$`N \to \mathbb{G}_a`, and a point $`n` of $`N` is read as the linear form $`p \mapsto n(p)` on
them.

## Main declarations

* {forward (full := TauCeti.FiniteTypeCommHopfAlgCat.reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff)}`reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff`:
  the reduced connected centre of the unipotent radical is trivial exactly when the unipotent
  radical is.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal`:
  for reduced $`G`, it is normal in $`G`.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal`:
  for reduced $`G`, it is a connected normal smooth unipotent subgroup.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenterVectorGroupEquiv`: in
  characteristic zero, the identification of the centre with the vector group on its primitive
  elements.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.finite_skewPrimitive_unipotentRadicalCenter`:
  in characteristic zero, the space of these primitive elements is finite-dimensional.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenterConjLinearAut`: in characteristic
  zero, the action of $`G` on the reduced connected centre of its unipotent radical by
  conjugation, as linear automorphisms.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Proposition 14.21 for the nilpotence of unipotent
  groups, §14.c for commutative unipotent groups in characteristic zero, and the proof of
  Theorem 16.33, which starts from the centre of the unipotent radical.
* A. Borel, _Linear Algebraic Groups_, 2nd ed. (1991), §10.6.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u x

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k]

namespace FiniteTypeCommHopfAlgCat

variable (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- *The centre of a nontrivial unipotent radical is nontrivial.* Over an algebraically closed
field, the reduced connected centre of the unipotent radical $`R_u(G)` of a finite-type affine
group {lean}`G`, as a closed subgroup of {lean}`G`, is trivial exactly when $`R_u(G)` is trivial. -/
theorem reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff :
    (unipotentRadicalDefiningIdeal G).reducedConnectedCenter = HopfIdeal.augmentation k G ↔
      unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G :=
  let _ : Algebra.Smooth k (unipotentRadical G) :=
    ((smoothUnipotentCommHopfAlgProperty_iff k _).mp (smoothUnipotent_unipotentRadical G)).1
  let _ : IsReduced (unipotentRadical G) := isReduced_of_smooth k _
  HopfIdeal.reducedConnectedCenter_eq_augmentation_iff_of_geometricallyUnipotent
    (geometricallyConnected_unipotentRadical G) (geometricallyUnipotent_unipotentRadical G)

/-- The reduced connected centre of the unipotent radical is normal in a reduced {lean}`G`, for
instance in characteristic zero ({name}`TauCeti.HopfAlgebra.isReduced_of_charZero`), being
characteristic in the normal subgroup $`R_u(G)`. -/
theorem isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal [IsReduced G] :
    (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.IsNormal :=
  (isNormal_unipotentRadicalDefiningIdeal G).reducedConnectedCenter

/-- The reduced connected centre of the unipotent radical of a reduced affine group {lean}`G` is a
connected normal smooth unipotent subgroup of {lean}`G`. -/
theorem isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal
    [IsReduced G] :
    HopfIdeal.IsUnipotentRadicalCandidate G
      (unipotentRadicalDefiningIdeal G).reducedConnectedCenter :=
  .mk (isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal G)
    (HopfIdeal.geometricallyConnected_reducedConnectedCenter _)
    (HopfIdeal.smoothUnipotent_reducedConnectedCenter (geometricallyUnipotent_unipotentRadical G))

variable [CharZero k]

/-- *The centre of the unipotent radical is a vector group.* In characteristic zero, the
identification of the coordinate Hopf algebra of the reduced connected centre of the unipotent
radical with the symmetric algebra on its primitive elements, which sends each primitive element
to itself ({forward}`unipotentRadicalCenterVectorGroupEquiv_ι`). -/
noncomputable def unipotentRadicalCenterVectorGroupEquiv :
    SymmetricAlgebra k (Coalgebra.skewPrimitive k
        (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1) ≃ₐc[k]
      G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal :=
  BialgEquiv.ofBijective _ (HopfIdeal.liftBialgHom_primitive_bijective_reducedConnectedCenter
    (geometricallyUnipotent_unipotentRadical G))

/-- The identification of the centre of the unipotent radical with a vector group sends each
generator of the symmetric algebra to the primitive element it is. -/
@[simp]
theorem unipotentRadicalCenterVectorGroupEquiv_ι
    (p : Coalgebra.skewPrimitive k
      (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1) :
    unipotentRadicalCenterVectorGroupEquiv G (SymmetricAlgebra.ι k _ p) = p := by
  rw [unipotentRadicalCenterVectorGroupEquiv, BialgEquiv.coe_ofBijective]
  exact SymmetricAlgebra.liftBialgHom_ι _ (fun p ↦ p.property) p

/-- In characteristic zero, the space of primitive elements of the coordinate Hopf algebra of the
reduced connected centre of the unipotent radical is finite-dimensional: the centre is the vector
group on this space, and it is of finite type. -/
instance finite_skewPrimitive_unipotentRadicalCenter :
    Module.Finite k (Coalgebra.skewPrimitive k
      (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1) := by
  have : Algebra.FiniteType k (SymmetricAlgebra k (Coalgebra.skewPrimitive k
      (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1)) :=
    Algebra.FiniteType.equiv inferInstance
      (unipotentRadicalCenterVectorGroupEquiv G).toAlgEquiv.symm
  exact SymmetricAlgebra.module_finite_of_finiteType k _

/-- *A group acts linearly on the centre of its unipotent radical.* Over an algebraically closed
field of characteristic zero, let $`N` be the reduced connected centre of the unipotent radical of a
finite-type affine group {lean}`G`, a vector group whose points are the linear forms on the space
$`P` of primitive elements of its coordinate Hopf algebra. Each point $`g \in G(A)` acts on these
linear forms by the {lean}`A`-linear automorphism induced by conjugation
$`n \mapsto g \cdot n \cdot g^{-1}` on $`N` ({forward}`unipotentRadicalCenterConjLinearAut_apply`),
naturally in {lean}`A` ({forward}`unipotentRadicalCenterConjLinearAut_mapValue`). -/
noncomputable def unipotentRadicalCenterConjLinearAut (A : Type x) [CommRing A] [Algebra k A] :
    WithConv (G →ₐ[k] A) →*
      ((Coalgebra.skewPrimitive k
          (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1 →ₗ[k] A)
        ≃ₗ[A] (Coalgebra.skewPrimitive k
          (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1 →ₗ[k] A)) :=
  let _ := HopfAlgebra.isReduced_of_charZero k G
  (isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal G).conjLinearAut
    (unipotentRadicalCenterVectorGroupEquiv G) A

/-- The linear automorphism through which a point {lean}`g` of {lean}`G` acts sends the linear form
$`p \mapsto n(p)` of a point {lean}`n` of the centre $`N` of the unipotent radical to the linear
form of the conjugate $`g \cdot n \cdot g^{-1}`, computed by
{name}`TauCeti.HopfIdeal.IsNormal.conjPoints` for any proof {lean}`hN` that $`N` is normal in
{lean}`G`. -/
theorem unipotentRadicalCenterConjLinearAut_apply
    (hN : (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.IsNormal) (A : Type x)
    [CommRing A] [Algebra k A] (g : WithConv (G →ₐ[k] A))
    (n : WithConv ((G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) →ₐ[k]
      A)) :
    unipotentRadicalCenterConjLinearAut G A g
        (n.ofConv.toLinearMap ∘ₗ (Coalgebra.skewPrimitive k
          (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1).subtype) =
      (hN.conjPoints A g n).ofConv.toLinearMap ∘ₗ (Coalgebra.skewPrimitive k
        (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1).subtype := by
  -- A point of `N`, read in the vector group, is its restriction to the primitive elements.
  have hlin (m : WithConv ((G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal)
      →ₐ[k] A)) :
      (BialgHom.mapDomain (unipotentRadicalCenterVectorGroupEquiv G).toBialgHom
          m).ofConv.toLinearMap ∘ₗ SymmetricAlgebra.ι k _ =
        m.ofConv.toLinearMap ∘ₗ (Coalgebra.skewPrimitive k
        (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1).subtype := by
    ext p
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, BialgHom.mapDomain_apply_apply]
    exact congrArg m.ofConv (unipotentRadicalCenterVectorGroupEquiv_ι G p)
  rw [← hlin, ← hlin]
  exact hN.conjLinearAut_apply (unipotentRadicalCenterVectorGroupEquiv G) A g n

/-- The linear automorphisms through which {lean}`G` acts on the centre of its unipotent radical are
natural in the value algebra. -/
theorem unipotentRadicalCenterConjLinearAut_mapValue (A B : Type x) [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (g : WithConv (G →ₐ[k] A))
    (f : Coalgebra.skewPrimitive k
      (1 : G ⧸ (unipotentRadicalDefiningIdeal G).reducedConnectedCenter.toIdeal) 1 →ₗ[k] A) :
    φ.toLinearMap ∘ₗ unipotentRadicalCenterConjLinearAut G A g f =
      unipotentRadicalCenterConjLinearAut G B (AlgHom.mapValue φ g) (φ.toLinearMap ∘ₗ f) :=
  HopfIdeal.IsNormal.conjLinearAut_mapValue _ _ A B φ g f

end FiniteTypeCommHopfAlgCat

end

end TauCeti
