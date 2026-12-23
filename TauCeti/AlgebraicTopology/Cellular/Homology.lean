/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Coproduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the cellular chain complex

For a relative CW complex $`(X, A)` write $`X^n` for its $`n`-skeleton, so that $`X^{-1} = A`.  This
file proves the vanishing results on the relative singular homology of skeleta that drive the
comparison of cellular and singular homology, and the first half of that comparison: the
homology of the cellular chain complex in degree $`n` is the relative singular homology
$`H_n(X^{n+1}, X^{-1})` of the $`(n + 1)`-skeleton.

* $`H_k(X^n, X^{n-1}) = 0` for $`k \ne n`
  ({forward}`TauCeti.isZero_singularHomology_skeletonPair_of_ne`): the characteristic maps identify
  this group with the relative homology of a disjoint union of disk pairs $`(D^n, S^{n-1})`, which
  vanishes outside degree $`n`.
* $`H_k(X^n, X^{-1}) = 0` for $`n < k`
  ({forward}`TauCeti.isZero_singularHomology_skeletonBasePair_of_lt`), by induction on $`n` along
  the long exact sequences of the triples $`(X^{n+1}, X^n, X^{-1})`.
* The cellular differential $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n, X^{n-1})` factors as
  the connecting morphism {forward}`TauCeti.skeletonBaseTripleδ` of the triple
  $`(X^{n+1}, X^n, X^{-1})` followed by the map
  $`H_n(X^n, X^{-1}) \longrightarrow H_n(X^n, X^{n-1})` induced by the identity of $`X^n`
  ({forward}`TauCeti.cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap`). The
  second map is a monomorphism, because $`H_n(X^{n-1}, X^{-1}) = 0`.
* Hence the cellular cycles in degree $`n` are $`H_n(X^n, X^{-1})`
  ({forward}`TauCeti.cellularCyclesIso`) and the cellular boundaries are the image of
  {forward}`TauCeti.skeletonBaseTripleδ`. Since $`H_n(X^{n+1}, X^n) = 0`, the exact sequence of the
  triple ({forward}`TauCeti.skeletonBaseTriple_singularHomology_exact_inner`) identifies the
  cellular homology in degree $`n` with $`H_n(X^{n+1}, X^{-1})`
  ({forward}`TauCeti.cellularHomologyIso`). Both identifications come from a left homology datum of
  the short complex of the cellular chain complex in degree $`n`.

The base $`X^{-1}` is $`\operatorname{skeletonLT}(C, 0)`, which is the base of the complex by
{name}`TauCeti.range_skeletonBasePair_snd`; using it keeps the pair $`(X^0, X^{-1})` identical to
the skeletal pair {name}`TauCeti.skeletonPair` applied to $`C` and $`0`.

Coefficients are an object $`R` of an abelian category with coproducts in which coproducts indexed
by the cells of each dimension are exact, as for modules over a ring, or for any abelian category
when the complex has finitely many cells in each dimension.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Lemma 2.34 and the proof of Theorem 2.35.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- *The relative homology of consecutive skeleta vanishes outside the degree of their cells*:
$`H_k(X^n, X^{n-1}) = 0` for $`k \ne n`, when coproducts indexed by the {lean}`n`-cells are exact.
-/
theorem isZero_singularHomology_skeletonPair_of_ne {n k : ℕ}
    [HasExactColimitsOfShape (Discrete (cell C n)) A] (hk : k ≠ n) :
    IsZero ((skeletonPair C n).singularHomology R k) :=
  (isZero_singularHomology_sigmaDiskPair_of_ne R (cell C n) hk).of_iso
    (asIso ((sigmaDiskPair (cell C n) n).singularHomologyMap (characteristicPairMap C n) R k)).symm

/-- In degree $`0` the map $`H_k(X^0, X^{-1}) \longrightarrow H_k(X^0, X^{-1})` induced by
{name}`TauCeti.skeletonBasePairToSkeletonPair` is an isomorphism, being the identity. -/
instance isIso_singularHomologyMap_skeletonBasePairToSkeletonPair_zero (k : ℕ) :
    IsIso ((skeletonBasePair C 0).singularHomologyMap
      (skeletonBasePairToSkeletonPair C 0) R k) := by
  rw [skeletonBasePairToSkeletonPair_zero, TopPair.singularHomologyMap_id]
  infer_instance

/-- The map of triples $`(X^{n+1}, X^n, X^{-1}) \longrightarrow (X^{n+1}, X^n, X^{n-1})`, the
identity on the two larger skeleta. -/
private def skeletonBaseTripleToSkeletonTriple (n : ℕ) :
    skeletonBaseTriple C n ⟶ skeletonTriple C n :=
  TopTriple.homMk (TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_zero_subset_skeletonLT C n)))
    (𝟙 _) (𝟙 _) rfl rfl

/-- The connecting morphism $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n, X^{-1})` of the triple
$`(X^{n+1}, X^n, X^{-1})`. -/
def skeletonBaseTripleδ (n : ℕ) :
    cellularChainGroup C R (n + 1) ⟶ (skeletonBasePair C n).singularHomology R n :=
  (skeletonBaseTriple C n).singularHomologyδ R (n + 1) n

/-- {name}`TauCeti.skeletonBaseTripleδ` is the connecting morphism of the triple
{lean}`TauCeti.skeletonBaseTriple C n`. -/
lemma skeletonBaseTripleδ_def (n : ℕ) :
    skeletonBaseTripleδ C R n = (skeletonBaseTriple C n).singularHomologyδ R (n + 1) n := (rfl)

/-- The connecting morphism $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n, X^{-1})` followed by
the map $`H_n(X^n, X^{-1}) \longrightarrow H_n(X^{n+1}, X^{-1})` is zero. -/
@[reassoc (attr := simp)]
lemma skeletonBaseTripleδ_comp_singularHomologyMap_skeletonBasePairToSucc (n : ℕ) :
    skeletonBaseTripleδ C R n ≫
      (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSucc C n) R n = 0 := by
  rw [skeletonBasePairToSucc_def]
  exact (skeletonBaseTriple C n).singularHomologyδ_comp R (n + 1) n

/-- The map $`H_{n+1}(X^{n+1}, X^{-1}) \longrightarrow H_{n+1}(X^{n+1}, X^n)` followed by the
connecting morphism $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n, X^{-1})` is zero. -/
@[reassoc (attr := simp)]
lemma singularHomologyMap_skeletonBasePairToSkeletonPair_comp_skeletonBaseTripleδ (n : ℕ) :
    (skeletonBasePair C (n + 1)).singularHomologyMap (skeletonBasePairToSkeletonPair C (n + 1))
      R (n + 1) ≫ skeletonBaseTripleδ C R n = 0 := by
  rw [skeletonBasePairToSkeletonPair_succ]
  exact (skeletonBaseTriple C n).comp_singularHomologyδ R (n + 1) n

/-- The cellular differential $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n, X^{n-1})` is the
connecting morphism $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n, X^{-1})` of the triple
$`(X^{n+1}, X^n, X^{-1})` followed by the map $`H_n(X^n, X^{-1}) \longrightarrow H_n(X^n, X^{n-1})`.
-/
@[reassoc]
lemma cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap (n : ℕ) :
    cellularDifferential C R n = skeletonBaseTripleδ C R n ≫
      (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n) R n := by
  have h₁ : TopTriple.innerPair.map (skeletonBaseTripleToSkeletonTriple C n) =
      skeletonBasePairToSkeletonPair C n := by
    refine MorphismProperty.Arrow.Hom.ext ?_ ?_
    · ext x
      exact Subtype.ext (congrArg (fun g ↦ (g x).val) (skeletonBasePairToSkeletonPair_snd C n)).symm
    · ext x
      exact (congrArg (fun g ↦ g x) (skeletonBasePairToSkeletonPair_fst C n)).symm
  have h₂ : TopTriple.outerPair.map (skeletonBaseTripleToSkeletonTriple C n) = 𝟙 _ := by
    ext : 2 <;> rfl
  -- Naturality of the connecting morphism along the map of triples
  -- `(Xⁿ⁺¹, Xⁿ, X⁻¹) ⟶ (Xⁿ⁺¹, Xⁿ, Xⁿ⁻¹)`, which is the identity on the outer pair.
  have key := TopTriple.singularHomologyδ_naturality (skeletonBaseTripleToSkeletonTriple C n) R
    (n + 1) n
  rw [h₁, h₂, TopPair.singularHomologyMap_id, Category.id_comp] at key
  rw [cellularDifferential_eq_singularHomologyδ, skeletonBaseTripleδ_def]
  exact key.symm

/-- The map $`H_n(X^n, X^{-1}) \longrightarrow H_n(X^n, X^{n-1})`, read in the cellular chain
complex. -/
private def cellularCyclesι (n : ℕ) :
    (skeletonBasePair C n).singularHomology R n ⟶ (cellularChainComplex C R).X n :=
  (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n) R n ≫
    eqToHom (cellularChainComplex_X C R n).symm

/-- The differential of the cellular chain complex out of degree $`n + 1` factors through the
connecting morphism of the triple $`(X^{n+1}, X^n, X^{-1})`. -/
private lemma cellularChainComplex_d_eq (n : ℕ) :
    (cellularChainComplex C R).d (n + 1) n =
      eqToHom (cellularChainComplex_X C R (n + 1)) ≫ skeletonBaseTripleδ C R n ≫
        cellularCyclesι C R n := by
  rw [cellularChainComplex_d, cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap]
  simp only [cellularCyclesι, Category.assoc]

/-- The map $`H_n(X^n, X^{-1}) \longrightarrow H_n(X^n, X^{n-1})` followed by the outgoing cellular
differential is zero. -/
private lemma cellularCyclesι_comp_d (n : ℕ) :
    cellularCyclesι C R n ≫ (cellularChainComplex C R).d n (n - 1) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp [cellularCyclesι, cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap]

/-- Exactness at $`H_{n+1}(X^{n+1}, X^n)` in the long exact sequence of the triple
$`(X^{n+1}, X^n, X^{-1})`, stated with the maps of {name}`TauCeti.skeletonBasePair`. -/
lemma skeletonBaseTriple_singularHomology_exact_outer (n : ℕ) :
    (ShortComplex.mk _ _
      (singularHomologyMap_skeletonBasePairToSkeletonPair_comp_skeletonBaseTripleδ C R n)).Exact :=
  ShortComplex.exact_of_iso
    (S₁ := ShortComplex.mk _ _ ((skeletonBaseTriple C n).comp_singularHomologyδ R (n + 1) n))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [skeletonBasePairToSkeletonPair_succ])
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    ((skeletonBaseTriple C n).singularHomology_exact_outer R (n + 1) n)

/-- Exactness at $`H_n(X^n, X^{-1})` in the long exact sequence of the triple
$`(X^{n+1}, X^n, X^{-1})`, stated with the maps of {name}`TauCeti.skeletonBasePair`. -/
lemma skeletonBaseTriple_singularHomology_exact_inner (n : ℕ) :
    (ShortComplex.mk _ _
      (skeletonBaseTripleδ_comp_singularHomologyMap_skeletonBasePairToSucc C R n)).Exact :=
  ShortComplex.exact_of_iso
    (S₁ := ShortComplex.mk _ _ ((skeletonBaseTriple C n).singularHomologyδ_comp R (n + 1) n))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      (by simp [skeletonBasePairToSucc_def]))
    ((skeletonBaseTriple C n).singularHomology_exact_inner R (n + 1) n)

/-- The map $`H_n(X^n, X^{-1}) \longrightarrow H_n(X^{n+1}, X^{-1})` is an epimorphism: its cokernel
embeds in $`H_n(X^{n+1}, X^n) = 0`. -/
instance epi_singularHomologyMap_skeletonBasePairToSucc (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C (n + 1))) A] :
    Epi ((skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSucc C n) R n) := by
  rw [skeletonBasePairToSucc_def]
  exact ((skeletonBaseTriple C n).singularHomology_exact_total R n).epi_f
    ((isZero_singularHomology_skeletonPair_of_ne C R (by lia)).eq_of_tgt _ _)

section Base

variable [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]

/-- *The homology of a skeleton relative to the base vanishes above its dimension*:
$`H_k(X^n, X^{-1}) = 0` for $`n < k`. -/
theorem isZero_singularHomology_skeletonBasePair_of_lt {n k : ℕ} (hk : n < k) :
    IsZero ((skeletonBasePair C n).singularHomology R k) := by
  induction n with
  | zero => exact isZero_singularHomology_skeletonPair_of_ne C R hk.ne'
  | succ n ih =>
    exact ((skeletonBaseTriple C n).singularHomology_exact_total R k).isZero_X₂
      ((ih (by lia)).eq_of_src _ _)
      ((isZero_singularHomology_skeletonPair_of_ne C R (by lia)).eq_of_tgt _ _)

/-- The map $`H_n(X^n, X^{-1}) \longrightarrow H_n(X^n, X^{n-1})` is a monomorphism: its kernel is a
quotient of $`H_n(X^{n-1}, X^{-1}) = 0`. -/
instance mono_singularHomologyMap_skeletonBasePairToSkeletonPair (n : ℕ) :
    Mono ((skeletonBasePair C n).singularHomologyMap
      (skeletonBasePairToSkeletonPair C n) R n) := by
  cases n with
  | zero => infer_instance
  | succ n =>
    rw [skeletonBasePairToSkeletonPair_succ]
    exact ((skeletonBaseTriple C n).singularHomology_exact_total R (n + 1)).mono_g
      ((isZero_singularHomology_skeletonBasePair_of_lt C R (by lia)).eq_of_src _ _)

end Base

section Homology

variable [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]

private instance (n : ℕ) : Mono (cellularCyclesι C R n) := by
  unfold cellularCyclesι
  infer_instance

/-- The sequence
$`H_n(X^n, X^{-1}) \longrightarrow H_n(X^n, X^{n-1}) \longrightarrow H_{n-1}(X^{n-1}, X^{n-2})` is
exact. -/
private lemma cellularCycles_exact (n : ℕ) :
    (ShortComplex.mk _ _ (cellularCyclesι_comp_d C R n)).Exact := by
  cases n with
  | zero =>
    rw [ShortComplex.exact_iff_epi _ ((cellularChainComplex C R).shape 0 0 (by simp))]
    exact inferInstanceAs (Epi (_ ≫ _))
  | succ n =>
    refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk _ _
        (singularHomologyMap_skeletonBasePairToSkeletonPair_comp_skeletonBaseTripleδ C R n))
      (S₂ := ShortComplex.mk _ _ (cellularCyclesι_comp_d C R (n + 1)))
      { τ₁ := 𝟙 _
        τ₂ := eqToHom (cellularChainComplex_X C R (n + 1)).symm
        τ₃ := cellularCyclesι C R n
        comm₁₂ := by simp [cellularCyclesι]
        comm₂₃ := by
          simp [cellularCyclesι,
            cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap] }).1
      (skeletonBaseTriple_singularHomology_exact_outer C R n)

/-- The kernel lift of the incoming cellular differential through $`H_n(X^n, X^{-1})` is the
connecting morphism of the triple $`(X^{n+1}, X^n, X^{-1})`. -/
private lemma cellularCycles_lift_eq (n : ℕ) :
    (cellularCycles_exact C R n).fIsKernel.lift
        (KernelFork.ofι ((cellularChainComplex C R).d (n + 1) n)
          ((cellularChainComplex C R).d_comp_d (n + 1) n (n - 1))) =
      eqToHom (cellularChainComplex_X C R (n + 1)) ≫ skeletonBaseTripleδ C R n := by
  rw [← cancel_mono (cellularCyclesι C R n), Category.assoc, ← cellularChainComplex_d_eq]
  exact Fork.IsLimit.lift_ι _

/-- *The cellular homology as a left homology datum*: in degree {lean}`n` the cellular cycles are
$`H_n(X^n, X^{-1})`, included in $`H_n(X^n, X^{n-1})` by the map that is the identity on $`X^n`, and
the cellular homology is $`H_n(X^{n+1}, X^{-1})`, the quotient of the cycles by the image of the
connecting morphism $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n, X^{-1})` of the triple
$`(X^{n+1}, X^n, X^{-1})`. -/
private def cellularLeftHomologyData (n : ℕ) :
    ((cellularChainComplex C R).sc' (n + 1) n (n - 1)).LeftHomologyData where
  K := (skeletonBasePair C n).singularHomology R n
  H := (skeletonBasePair C (n + 1)).singularHomology R n
  i := cellularCyclesι C R n
  wi := cellularCyclesι_comp_d C R n
  hi := (cellularCycles_exact C R n).fIsKernel
  π := (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSucc C n) R n
  wπ := by
    refine (congrArg (· ≫ _) (cellularCycles_lift_eq C R n)).trans ?_
    rw [Category.assoc, skeletonBaseTripleδ_comp_singularHomologyMap_skeletonBasePairToSucc]
    exact comp_zero
  hπ := isCokernelEpiComp (skeletonBaseTriple_singularHomology_exact_inner C R n).gIsCokernel
    (eqToHom (cellularChainComplex_X C R (n + 1))) (cellularCycles_lift_eq C R n)

/-- The cycles of the cellular chain complex in degree {lean}`n` are $`H_n(X^n, X^{-1})`. -/
def cellularCyclesIso (n : ℕ) :
    (cellularChainComplex C R).cycles n ≅ (skeletonBasePair C n).singularHomology R n :=
  (cellularChainComplex C R).cyclesIsoSc' (n + 1) n (n - 1) (by simp) (by cases n <;> simp) ≪≫
    (cellularLeftHomologyData C R n).cyclesIso

/-- Under {name}`TauCeti.cellularCyclesIso`, the inclusion of the cellular cycles into the cellular
chain group $`H_n(X^n, X^{n-1})` is induced by the map of pairs
$`(X^n, X^{-1}) \longrightarrow (X^n, X^{n-1})`. -/
@[reassoc (attr := simp)]
lemma cellularCyclesIso_inv_comp_iCycles (n : ℕ) :
    (cellularCyclesIso C R n).inv ≫ (cellularChainComplex C R).iCycles n =
      (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n) R n ≫
        eqToHom (cellularChainComplex_X C R n).symm :=
  -- The cycles of the left homology datum are `Hₙ(Xⁿ, X⁻¹)` only up to unfolding, so
  -- `Iso.trans_inv` does not rewrite here; the two inclusion lemmas are chained instead.
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((cellularChainComplex C R).cyclesIsoSc'_inv_iCycles _ _ _ _ _)).trans
      (cellularLeftHomologyData C R n).cyclesIso_inv_comp_iCycles

/-- *The homology of the cellular chain complex* in degree {lean}`n` is the relative singular
homology $`H_n(X^{n+1}, X^{-1})` of the $`(n + 1)`-skeleton relative to the base. -/
def cellularHomologyIso (n : ℕ) :
    (cellularChainComplex C R).homology n ≅ (skeletonBasePair C (n + 1)).singularHomology R n :=
  (cellularChainComplex C R).homologyIsoSc' (n + 1) n (n - 1) (by simp) (by cases n <;> simp) ≪≫
    (cellularLeftHomologyData C R n).homologyIso

/-- Under {name}`TauCeti.cellularCyclesIso` and {name}`TauCeti.cellularHomologyIso`, the projection
from the cellular cycles to the cellular homology is induced by the inclusion
$`(X^n, X^{-1}) \longrightarrow (X^{n+1}, X^{-1})`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_cellularHomologyIso_hom (n : ℕ) :
    (cellularChainComplex C R).homologyπ n ≫ (cellularHomologyIso C R n).hom =
      (cellularCyclesIso C R n).hom ≫
        (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSucc C n) R n := by
  have h := (cellularChainComplex C R).π_homologyIsoSc'_hom_assoc (n + 1) n (n - 1) (by simp)
    (by cases n <;> simp) (cellularLeftHomologyData C R n).homologyIso.hom
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom] at h
  exact h.trans (Category.assoc _ _ _).symm

end Homology

end TauCeti
