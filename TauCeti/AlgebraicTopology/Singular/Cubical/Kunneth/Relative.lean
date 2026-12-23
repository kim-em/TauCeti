/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Projective
public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth
public import TauCeti.Topology.Category.TopPair
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative cubical Eilenberg–Zilber and Künneth theorems

For a space $`X` and a topological pair $`P = (Y, B)`, the cubical cross product
$`N(X) \otimes N(Y) \longrightarrow N(X \times Y)` carries $`N(X) \otimes N(B)` into
$`N(X \times B)`, so it descends to the *relative cubical cross product*
({forward}`TauCeti.cubicalCrossProductRel`)

$`N(X) \otimes N(Y, B) \longrightarrow N(X \times Y, X \times B)`,

on the relative normalized cubical chains of the pair $`X \times (Y, B) = (X \times Y, X \times B)`
({name}`TopPair.prodLeft`). It sends $`a \otimes [b]` to $`[a \times b]`
({forward}`TauCeti.cubicalCrossProductRel_f_ιTensorObj_tmul`) and is natural in $`X` and in maps of
pairs ({forward}`TauCeti.cubicalCrossProductRel_naturality`).

The normalized cubical chains are projective, hence flat, so tensoring with $`N(X)` preserves the
short exact sequence $`N(B) \longrightarrow N(Y) \longrightarrow N(Y, B)`. The three cross products
form a morphism from this tensored sequence to the sequence
$`N(X \times B) \longrightarrow N(X \times Y) \longrightarrow N(X \times Y, X \times B)` of the
product pair ({forward}`TauCeti.cubicalCrossProductShortComplexMap`). The absolute cross products
are quasi-isomorphisms by the cubical Eilenberg–Zilber theorem, so by the five lemma, applied to the
long exact homology sequences, so is the relative one
({forward}`TauCeti.quasiIso_cubicalCrossProductRel`). This is the *relative Eilenberg–Zilber
theorem*, with the pair in the second factor.

Consequently the relative Künneth map
$`\bigoplus_{p + q = n} H_p(X; k) \otimes H_q(Y, B; k) \longrightarrow H_n(X \times Y, X \times B; k)`
({forward}`TauCeti.cubicalHomologyKunnethRel`) is an isomorphism whenever the algebraic Künneth map
of the chain complexes is, for instance over a field
({forward}`TauCeti.isIso_cubicalHomologyKunnethRel`), or over any commutative ring when the relative
homology of the pair is projective
({forward}`TauCeti.isIso_cubicalHomologyKunnethRel_of_projective`), as it is for a cube modulo its
boundary. The connecting morphism of the pair $`X \times (Y, B)` sends $`x \times y` to
$`(-1)^p x \times \delta y` for $`x \in H_p(X)`
({forward}`TauCeti.homologyCross_comp_homologyMap_cubicalCrossProductRel_comp_cubicalHomologyδ`):
the boundary of a product with a relative class is the product with its boundary.

## Main definitions

* {forward}`TauCeti.cubicalCrossProductRel` applied to $`k`, $`X` and $`P`: the relative cross
  product $`N(X) \otimes N(Y, B) \longrightarrow N(X \times Y, X \times B)`.
* {forward}`TauCeti.cubicalCrossProductShortComplexMap` applied to $`k`, $`X` and $`P`: the morphism
  of short exact sequences given by the absolute and relative cross products.
* {forward}`TauCeti.cubicalHomologyKunnethRel` applied to $`k`, $`X`, $`P` and $`n`: the relative
  Künneth map of cubical homology.

## Main results

* {forward}`TauCeti.quasiIso_cubicalCrossProductRel`: the relative cross product is a
  quasi-isomorphism.
* {forward}`TauCeti.isIso_cubicalHomologyKunnethRel`: the relative Künneth theorem.
* {forward}`TauCeti.isIso_cubicalHomologyKunnethRel_of_projective`: the relative Künneth theorem for
  a pair with projective relative homology, over every commutative ring.
* {forward}`TauCeti.homologyCross_comp_homologyMap_cubicalCrossProductRel_comp_cubicalHomologyδ`:
  the connecting morphism of $`X \times (Y, B)` on a relative cross product.

## References

* W. S. Massey, _Singular Homology Theory_, GTM 70, Springer, 1980, Chapter VII.
* A. Hatcher, _Algebraic Topology_, Section 3.B, the relative cross product and the relative
  Künneth formula.
* E. H. Spanier, _Algebraic Topology_, Chapter 5, Section 3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Limits

universe u

namespace TauCeti

variable (k : Type u) [CommRing k] (X : TopCat.{u}) (P : TopPair.{u})

/-- Tensoring on the left with $`N(X)` preserves the short exact sequence
$`N(B) \longrightarrow N(Y) \longrightarrow N(Y, B)` of normalized cubical chains of a pair
$`(Y, B)`. -/
theorem shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex :
    (tensorLeftShortComplex ((normalizedCubicalChainComplex k).obj X)
      (P.cubicalChainComplexShortComplex k)).ShortExact :=
  shortExact_tensorLeftShortComplex_of_preservesFiniteLimits _
    (P.shortExact_cubicalChainComplexShortComplex k)

/-- The cross product carries $`N(X) \otimes N(B)` into the chains of $`X \times B`, which vanish in
the relative chains of $`X \times (Y, B)`. -/
private theorem cubicalCrossProduct_cokernel_condition :
    (normalizedCubicalChainComplex k).obj X ◁ (normalizedCubicalChainComplex k).map P.map ≫
        cubicalCrossProduct k X P.fst ≫ cokernel.π ((normalizedCubicalChainComplex k).map
          (P.prodLeft X).map) = 0 := by
  have h := cubicalCrossProduct_naturality (R := k) (𝟙 X) P.map
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  have hc := cokernel.condition ((normalizedCubicalChainComplex k).map (P.prodLeft X).map)
  exact ((reassoc_of% h) _).trans
    ((congrArg (cubicalCrossProduct k X P.snd ≫ ·) hc).trans Limits.comp_zero)

/-- *The relative cubical cross product*
$`N(X) \otimes N(Y, B) \longrightarrow N(X \times Y, X \times B)` of a space {name}`X` and a pair
$`P = (Y, B)`, induced by the cross product $`N(X) \otimes N(Y) \longrightarrow N(X \times Y)` on
the cokernels; it is characterized by {forward}`TauCeti.whiskerLeft_π_cubicalCrossProductRel`. -/
def cubicalCrossProductRel :
    (normalizedCubicalChainComplex k).obj X ⊗ P.cubicalChainComplex k ⟶
      (P.prodLeft X).cubicalChainComplex k :=
  have hS := shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P
  have := hS.epi_g
  hS.exact.gIsCokernel.desc (CokernelCofork.ofπ _ (cubicalCrossProduct_cokernel_condition k X P))

/-- The relative cross product is induced by the cross product: on $`N(X) \otimes N(Y)` it is the
cross product followed by the projection to the relative chains of $`X \times (Y, B)`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_π_cubicalCrossProductRel :
    (normalizedCubicalChainComplex k).obj X ◁ cokernel.π ((normalizedCubicalChainComplex k).map
        P.map) ≫ cubicalCrossProductRel k X P =
      cubicalCrossProduct k X P.fst ≫
        cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map) :=
  have hS := shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P
  have := hS.epi_g
  hS.exact.gIsCokernel.fac _ WalkingParallelPair.one

/-- On the summand of bidegree $`(p, q)`, the relative cross product of a chain of {name}`X` and the
class of a chain of $`Y` is the class of their cross product. -/
@[reassoc]
theorem whiskerLeft_π_f_ι_cubicalCrossProductRel_f {p q n : ℕ} (h : p + q = n) :
    (((normalizedCubicalChainComplex k).obj X).X p ◁
        (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f q) ≫
      ιTensorObj ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h ≫
        (cubicalCrossProductRel k X P).f n =
      cubicalCrossProductSummand k X P.fst p q n h ≫
        (cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map)).f n := by
  rw [← ι_whiskerLeft_assoc, ← comp_f]
  exact (congrArg (ιTensorObj _ _ p q n h ≫ ·)
    ((congrArg (fun φ ↦ φ.f n) (whiskerLeft_π_cubicalCrossProductRel k X P)).trans
      (comp_f _ _ n))).trans (ι_cubicalCrossProduct_f_assoc (R := k) (X := X) (Y := P.fst) h _)

/-- The relative cross product sends $`a \otimes [b]` to $`[a \times b]`, reindexed along
$`p + q = n`, for normalized chains {lean}`a` of {name}`X` and {lean}`b` of $`Y`. -/
theorem cubicalCrossProductRel_f_ιTensorObj_tmul {p q n : ℕ} (h : p + q = n)
    (a : NormalizedCubicalChain X k p) (b : NormalizedCubicalChain P.fst k q) :
    (cubicalCrossProductRel k X P).f n
        (ιTensorObj ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h
          (a ⊗ₜ (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f q b)) =
      (cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map)).f n
        (NormalizedCubicalChain.cast k h
          (NormalizedCubicalChain.crossProduct X P.fst k p q a b)) := by
  have := ConcreteCategory.congr_hom (whiskerLeft_π_f_ι_cubicalCrossProductRel_f k X P h)
    (a ⊗ₜ b)
  exact this.trans (congrArg _ (cubicalCrossProductSummand_apply k X P.fst p q n h a b))

/-- The relative cross product of a cycle {lean}`z` of {name}`X` and a relative cycle {lean}`w` of
$`(Y, B)`, the class $`[b]` of a chain {lean}`b` of $`Y`, is the relative cycle $`[z \times b]`,
reindexed along $`p + q = n`. -/
theorem iCycles_cyclesMap_cubicalCrossProductRel_cyclesCross {p q n : ℕ} (h : p + q = n)
    (z : ((normalizedCubicalChainComplex k).obj X).cycles p)
    (w : (P.cubicalChainComplex k).cycles q) (b : NormalizedCubicalChain P.fst k q)
    (hb : (P.cubicalChainComplex k).iCycles q w =
      (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f q b) :
    ((P.prodLeft X).cubicalChainComplex k).iCycles n
        ((cyclesMap (cubicalCrossProductRel k X P) n).hom
          ((cyclesCross ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k)
            p q n h).hom (z ⊗ₜ w))) =
      (cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map)).f n
        (NormalizedCubicalChain.cast k h
          (NormalizedCubicalChain.crossProduct X P.fst k p q
            (normalizedCubicalChainComplexXEquiv X p
              (((normalizedCubicalChainComplex k).obj X).iCycles p z)) b)) := by
  rw [moduleCat_iCycles_cyclesMap_apply]
  -- the underlying chain of the tensor product of the cycles `z` and `w`
  have hzw := ConcreteCategory.congr_hom (cyclesCross_iCycles
    ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h) (z ⊗ₜ w)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, hb] at hzw
  -- `hzw` names the cycles of the tensor product through `HomologicalComplex.tensorObj` and the
  -- goal through the monoidal `tensorObj`, which agree only after unfolding, so it is applied by
  -- transitivity rather than rewriting
  exact (congrArg ((cubicalCrossProductRel k X P).f n).hom hzw).trans
    (cubicalCrossProductRel_f_ιTensorObj_tmul k X P h _ b)

/-- The morphism of short exact sequences from
$`N(X) \otimes (N(B) \longrightarrow N(Y) \longrightarrow N(Y, B))` to
$`N(X \times B) \longrightarrow N(X \times Y) \longrightarrow N(X \times Y, X \times B)` given by
the absolute and relative cross products. -/
def cubicalCrossProductShortComplexMap :
    tensorLeftShortComplex ((normalizedCubicalChainComplex k).obj X)
        (P.cubicalChainComplexShortComplex k) ⟶
      (P.prodLeft X).cubicalChainComplexShortComplex k where
  τ₁ := cubicalCrossProduct k X P.snd
  τ₂ := cubicalCrossProduct k X P.fst
  τ₃ := cubicalCrossProductRel k X P
  comm₁₂ := by
    have h := cubicalCrossProduct_naturality (R := k) (𝟙 X) P.map
    rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
    exact h.symm
  comm₂₃ := (whiskerLeft_π_cubicalCrossProductRel k X P).symm

@[simp]
theorem cubicalCrossProductShortComplexMap_τ₁ :
    (cubicalCrossProductShortComplexMap k X P).τ₁ = cubicalCrossProduct k X P.snd :=
  (rfl)

@[simp]
theorem cubicalCrossProductShortComplexMap_τ₂ :
    (cubicalCrossProductShortComplexMap k X P).τ₂ = cubicalCrossProduct k X P.fst :=
  (rfl)

@[simp]
theorem cubicalCrossProductShortComplexMap_τ₃ :
    (cubicalCrossProductShortComplexMap k X P).τ₃ = cubicalCrossProductRel k X P :=
  (rfl)

/-- *Naturality of the relative cross product* in the space and in maps of pairs. -/
@[reassoc]
theorem cubicalCrossProductRel_naturality {X' : TopCat.{u}} {P' : TopPair.{u}} (g : X ⟶ X')
    (f : P ⟶ P') :
    ((normalizedCubicalChainComplex k).map g ⊗ₘ TopPair.cubicalChainComplexMap k f) ≫
        cubicalCrossProductRel k X' P' =
      cubicalCrossProductRel k X P ≫
        TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap f g) := by
  have hS := shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P
  have : Epi ((normalizedCubicalChainComplex k).obj X ◁
      cokernel.π ((normalizedCubicalChainComplex k).map P.map)) := hS.epi_g
  refine (cancel_epi ((normalizedCubicalChainComplex k).obj X ◁
      cokernel.π ((normalizedCubicalChainComplex k).map P.map))).1 ?_
  have h₁ : (normalizedCubicalChainComplex k).obj X ◁
        cokernel.π ((normalizedCubicalChainComplex k).map P.map) ≫
          ((normalizedCubicalChainComplex k).map g ⊗ₘ TopPair.cubicalChainComplexMap k f) =
      ((normalizedCubicalChainComplex k).map g ⊗ₘ
        (normalizedCubicalChainComplex k).map (TopPair.Hom.fst f)) ≫
          (normalizedCubicalChainComplex k).obj X' ◁
            cokernel.π ((normalizedCubicalChainComplex k).map P'.map) := by
    simp [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft]
  calc _ = ((normalizedCubicalChainComplex k).map g ⊗ₘ
        (normalizedCubicalChainComplex k).map (TopPair.Hom.fst f)) ≫
          cubicalCrossProduct k X' P'.fst ≫
            cokernel.π ((normalizedCubicalChainComplex k).map (P'.prodLeft X').map) := by
        rw [reassoc_of% h₁, whiskerLeft_π_cubicalCrossProductRel]
    _ = cubicalCrossProduct k X P.fst ≫
          (normalizedCubicalChainComplex k).map (g ⊗ₘ TopPair.Hom.fst f) ≫
            cokernel.π ((normalizedCubicalChainComplex k).map (P'.prodLeft X').map) :=
        cubicalCrossProduct_naturality_assoc _ _ _
    _ = cubicalCrossProduct k X P.fst ≫
          cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map) ≫
            TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap f g) :=
        congrArg (cubicalCrossProduct k X P.fst ≫ ·)
          (TopPair.π_cubicalChainComplexMap k (TopPair.prodLeftMap f g)).symm
    _ = _ := (whiskerLeft_π_cubicalCrossProductRel_assoc k X P _).symm

/-- *The relative cubical Eilenberg–Zilber theorem*: the relative cross product
$`N(X) \otimes N(Y, B) \longrightarrow N(X \times Y, X \times B)` is a quasi-isomorphism. By the
five lemma, this follows from the absolute Eilenberg–Zilber theorem for $`X \times B` and
$`X \times Y`. -/
instance quasiIso_cubicalCrossProductRel : QuasiIso (cubicalCrossProductRel k X P) :=
  HomologySequence.quasiIso_τ₃ (cubicalCrossProductShortComplexMap k X P)
    (shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P)
    ((P.prodLeft X).shortExact_cubicalChainComplexShortComplex k)
    (inferInstanceAs (QuasiIso (cubicalCrossProduct k X P.snd)))
    (inferInstanceAs (QuasiIso (cubicalCrossProduct k X P.fst)))

/-- *The relative Künneth map of cubical homology*,
$`\bigoplus_{p + q = n} H_p(X; k) \otimes H_q(Y, B; k) \longrightarrow H_n(X \times Y, X \times B; k)`:
the algebraic Künneth map of the chain complexes $`N(X)` and $`N(Y, B)` followed by the map induced
by the relative cross product. -/
def cubicalHomologyKunnethRel (n : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ ((normalizedCubicalChainComplex k).obj X).homology p)
        (fun q ↦ (P.cubicalChainComplex k).homology q) n ⟶
      ((P.prodLeft X).cubicalChainComplex k).homology n :=
  homologyKunneth ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) n ≫
    homologyMap (cubicalCrossProductRel k X P) n

/-- The relative Künneth map is the algebraic Künneth map followed by the map induced by the
relative cross product. -/
theorem cubicalHomologyKunnethRel_def (n : ℕ) :
    cubicalHomologyKunnethRel k X P n =
      homologyKunneth ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) n ≫
        homologyMap (cubicalCrossProductRel k X P) n :=
  (rfl)

/-- The relative Künneth map restricts to the homology cross product followed by the map induced
by the relative cross product on each summand. -/
@[reassoc (attr := simp)]
theorem ι_cubicalHomologyKunnethRel (p q n : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj
        (fun p ↦ ((normalizedCubicalChainComplex k).obj X).homology p)
        (fun q ↦ (P.cubicalChainComplex k).homology q) p q n h ≫
      cubicalHomologyKunnethRel k X P n =
      homologyCross ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h ≫
        homologyMap (cubicalCrossProductRel k X P) n := by
  rw [cubicalHomologyKunnethRel_def, ← Category.assoc, ι_homologyKunneth]

/-- *Naturality of the relative Künneth map* in the space and in maps of pairs. -/
@[reassoc]
theorem cubicalHomologyKunnethRel_naturality {X' : TopCat.{u}} {P' : TopPair.{u}} (g : X ⟶ X')
    (f : P ⟶ P') (n : ℕ) :
    GradedObject.Monoidal.tensorHom
        (fun p ↦ homologyMap ((normalizedCubicalChainComplex k).map g) p)
        (fun q ↦ homologyMap (TopPair.cubicalChainComplexMap k f) q) n ≫
      cubicalHomologyKunnethRel k X' P' n =
      cubicalHomologyKunnethRel k X P n ≫
        homologyMap (TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap f g)) n := by
  have h := congrArg (homologyMap · n) (cubicalCrossProductRel_naturality k X P g f)
  simp only [homologyMap_comp] at h
  simp only [cubicalHomologyKunnethRel_def, homologyKunneth_naturality_assoc, Category.assoc]
  exact congrArg (homologyKunneth _ _ n ≫ ·) h

/-- *The relative Künneth theorem for cubical homology*: if the cycles of $`N(X)` and $`N(Y, B)`
split off their terms and their homology splits off the cycles, the relative Künneth map
$`\bigoplus_{p + q = n} H_p(X; k) \otimes H_q(Y, B; k) \longrightarrow H_n(X \times Y, X \times B; k)`
is an isomorphism. -/
theorem isIso_cubicalHomologyKunnethRel
    [∀ p, IsSplitMono (((normalizedCubicalChainComplex k).obj X).iCycles p)]
    [∀ p, IsSplitEpi (((normalizedCubicalChainComplex k).obj X).homologyπ p)]
    [∀ q, IsSplitMono ((P.cubicalChainComplex k).iCycles q)]
    [∀ q, IsSplitEpi ((P.cubicalChainComplex k).homologyπ q)] (n : ℕ) :
    IsIso (cubicalHomologyKunnethRel k X P n) := by
  rw [cubicalHomologyKunnethRel_def]
  infer_instance

/-- *The relative Künneth theorem over a semisimple ring*, for instance a field:
$`\bigoplus_{p + q = n} H_p(X; k) \otimes H_q(Y, B; k) \cong H_n(X \times Y, X \times B; k)`. -/
instance isIso_cubicalHomologyKunnethRel_of_isSemisimpleRing [IsSemisimpleRing k] (n : ℕ) :
    IsIso (cubicalHomologyKunnethRel k X P n) :=
  isIso_cubicalHomologyKunnethRel k X P n

/-- *The relative Künneth theorem for a pair with projective relative homology*: if the relative
cubical homology modules of $`P = (Y, B)` are projective, for instance free, then for every space
{name}`X` the relative Künneth map
$`\bigoplus_{p + q = n} H_p(X; k) \otimes H_q(Y, B; k) \longrightarrow H_n(X \times Y, X \times B; k)`
is an isomorphism, over every commutative ring {lean}`k` and with no condition on {name}`X`. -/
theorem isIso_cubicalHomologyKunnethRel_of_projective
    [∀ q, Module.Projective k ((P.cubicalChainComplex k).homology q)] (n : ℕ) :
    IsIso (cubicalHomologyKunnethRel k X P n) := by
  have := isIso_homologyKunneth_of_projective_right (P.cubicalChainComplex k)
    ((normalizedCubicalChainComplex k).obj X) n
  rw [cubicalHomologyKunnethRel_def]
  infer_instance

/-- *The connecting morphism on a relative cross product*: the connecting morphism
$`H_n(X \times Y, X \times B) \longrightarrow H_{n-1}(X \times B)` of the pair $`X \times (Y, B)`
sends the relative cross product $`x \times y` of $`x \in H_p(X)` and $`y \in H_q(Y, B)` to
$`(-1)^p x \times \delta y`, where $`\delta y \in H_{q-1}(B)` is the connecting morphism of
$`(Y, B)`. -/
theorem homologyCross_comp_homologyMap_cubicalCrossProductRel_comp_cubicalHomologyδ
    {p q q' n n' : ℕ} (hq : q' + 1 = q) (h : p + q = n) (h' : p + q' = n') :
    homologyCross ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h ≫
        homologyMap (cubicalCrossProductRel k X P) n ≫
          (P.prodLeft X).cubicalHomologyδ k n n' (by omega) =
      ((-1 : ℤ) ^ p) • ((((normalizedCubicalChainComplex k).obj X).homology p ◁
          P.cubicalHomologyδ k q q' hq) ≫
        homologyCross ((normalizedCubicalChainComplex k).obj X)
          ((normalizedCubicalChainComplex k).obj P.snd) p q' n' h') ≫
          homologyMap (cubicalCrossProduct k X P.snd) n' := by
  have hS := shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P
  have hδ := HomologySequence.δ_naturality (cubicalCrossProductShortComplexMap k X P) hS
    ((P.prodLeft X).shortExact_cubicalChainComplexShortComplex k) n n' (by simp; omega)
  rw [TopPair.cubicalHomologyδ_def k (P.prodLeft X) n n' (by omega),
    TopPair.cubicalHomologyδ_def k P q q' hq]
  refine (congrArg (_ ≫ ·) hδ.symm).trans ?_
  have : (tensorLeft (((normalizedCubicalChainComplex k).obj X).cycles p)).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_isLeftAdjoint _
  rw [← Category.assoc, homologyCross_comp_δ _ (P.shortExact_cubicalChainComplexShortComplex k) hS
    (q' := q') hq h h']
  rw [cubicalCrossProductShortComplexMap_τ₁, ComplexShape.ε_down_ℕ, Preadditive.zsmul_comp]
  push_cast
  simp only [Category.assoc]

end TauCeti
