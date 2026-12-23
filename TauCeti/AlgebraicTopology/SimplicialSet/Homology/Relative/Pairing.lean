/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient pairings on relative simplicial chains

Let $`C` be an abelian monoidal category with $`w`-small coproducts, and let $`M` be an object of
$`C` such that $`M \otimes -` preserves $`w`-small coproducts. A coefficient pairing
$`\mu : M \otimes S \longrightarrow N` induces the chain map
$`M \otimes C(Y; S) \longrightarrow C(Y; N)` of {name}`SSet.chainComplexPairing` on the chains of a
simplicial set $`Y`, which sends the summand of a simplex to the summand of the same simplex. For a
pair $`X \longrightarrow Y` of simplicial sets it therefore carries $`M \otimes C(X; S)` into
$`C(X; N)`, and descends to a chain map {forward}`SSetPair.chainComplexPairing`
$`: M \otimes C(Y, X; S) \longrightarrow C(Y, X; N)` on relative chains.

The descent uses that $`M \otimes -` preserves the cokernel $`C(Y, X; S)` of
$`C(X; S) \longrightarrow C(Y; S)`. No hypothesis on $`M` beyond the preservation of coproducts is
needed for this: in each degree the short exact sequence
$`0 \longrightarrow C(X) \longrightarrow C(Y) \longrightarrow C(Y, X) \longrightarrow 0` splits
({name}`SSetPair.chainComplexXSplitting`), since $`C(X) \longrightarrow C(Y)` is induced by the
injection of the simplices of $`X` into those of $`Y`, and the additive functor $`M \otimes -`
preserves split short exact sequences.

This is how the coefficients of an absolute cochain act on relative chains in the cap product
$`H^p(Y) \otimes H_n(Y, X) \longrightarrow H_q(Y, X)`.

## Main definitions and results

* {forward}`SSetPair.chainComplexPairing`: the chain map
  $`M \otimes C(Y, X; S) \longrightarrow C(Y, X; N)` induced by $`\mu`.
* {forward}`SSetPair.chainComplexπ_chainComplexPairing`: it is the descent of
  {name}`SSet.chainComplexPairing` for $`Y` and $`\mu` along the quotient maps to relative chains.
* {forward}`SSetPair.chainComplexPairing_naturality`: it is natural in the pair.
* {forward}`SSetPair.chainComplexPairing_leftUnitor_hom_f`: the tensor unit acts on relative chains
  by the left unitor.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace SSetPair

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {M S N : C}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

/-- The chain map $`M \otimes C(Y; S) \longrightarrow C(Y; N)` induced by a coefficient pairing,
followed by the quotient map to relative chains, vanishes on $`M \otimes C(X; S)`. -/
private lemma whiskerLeft_chainComplexMap_f_comp_chainComplexPairing_f_comp_chainComplexπ_f
    (P : SSetPair.{w}) (μ : M ⊗ S ⟶ N) (n : ℕ) :
    (M ◁ (SSet.chainComplexMap P.hom S).f n) ≫ (P.right.chainComplexPairing μ).f n ≫
      (P.chainComplexπ N).f n = 0 := by
  have h := congrArg (fun φ ↦ φ.f n) (SSet.chainComplexPairing_naturality P.hom μ)
  dsimp at h
  rw [reassoc_of% h, chainComplex_condition_f, comp_zero]

/-- The degree-{lean}`n` component of {forward}`SSetPair.chainComplexPairing`. -/
private def chainComplexPairingX (P : SSetPair.{w}) (μ : M ⊗ S ⟶ N) (n : ℕ) :
    M ⊗ (P.chainComplex S).X n ⟶ (P.chainComplex N).X n :=
  (CokernelCofork.IsColimit.desc'
    (((chainComplexXSplitting S P n).map (tensorLeft M)).gIsCokernel)
    ((P.right.chainComplexPairing μ).f n ≫ (P.chainComplexπ N).f n)
    (whiskerLeft_chainComplexMap_f_comp_chainComplexPairing_f_comp_chainComplexπ_f P μ n)).val

@[reassoc]
private lemma whiskerLeft_chainComplexπ_f_chainComplexPairingX (P : SSetPair.{w})
    (μ : M ⊗ S ⟶ N) (n : ℕ) :
    (M ◁ (P.chainComplexπ S).f n) ≫ chainComplexPairingX P μ n =
      (P.right.chainComplexPairing μ).f n ≫ (P.chainComplexπ N).f n :=
  (CokernelCofork.IsColimit.desc'
    (((chainComplexXSplitting S P n).map (tensorLeft M)).gIsCokernel) _
    (whiskerLeft_chainComplexMap_f_comp_chainComplexPairing_f_comp_chainComplexπ_f P μ n)).property

instance epi_whiskerLeft_chainComplexπ_f (P : SSetPair.{w}) (S : C) (n : ℕ) :
    Epi (M ◁ (P.chainComplexπ S).f n) :=
  ((chainComplexXSplitting S P n).map (tensorLeft M)).epi_g

/-- *The chain map induced by a coefficient pairing on relative chains*: for a pair
$`X \longrightarrow Y` of simplicial sets and $`\mu : M \otimes S \longrightarrow N`, the chain map
$`M \otimes C(Y, X; S) \longrightarrow C(Y, X; N)` through which the chain map
{lean}`P.right.chainComplexPairing μ` of $`Y`, followed by the quotient map to relative chains,
descends ({forward}`SSetPair.chainComplexπ_chainComplexPairing`). -/
def chainComplexPairing (P : SSetPair.{w}) (μ : M ⊗ S ⟶ N) :
    ((tensorLeft M).mapHomologicalComplex _).obj (P.chainComplex S) ⟶ P.chainComplex N where
  f n := chainComplexPairingX P μ n
  comm' i j _ := by
    have hπ : (M ◁ (P.chainComplexπ S).f i) ≫ (M ◁ (P.chainComplex S).d i j) =
        (M ◁ (P.right.chainComplex S).d i j) ≫ (M ◁ (P.chainComplexπ S).f j) := by
      simp only [← whiskerLeft_comp, HomologicalComplex.Hom.comm]
    have hμ := (P.right.chainComplexPairing μ).comm i j
    dsimp at hμ ⊢
    rw [← cancel_epi (M ◁ (P.chainComplexπ S).f i)]
    simp [whiskerLeft_chainComplexπ_f_chainComplexPairingX,
      whiskerLeft_chainComplexπ_f_chainComplexPairingX_assoc, reassoc_of% hπ, reassoc_of% hμ]

/-- The chain map induced by a coefficient pairing on relative chains is, in each degree, the
descent of the chain map {lean}`P.right.chainComplexPairing μ` of the ambient simplicial set,
followed by the quotient map to relative chains. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_chainComplexπ_f_chainComplexPairing_f (P : SSetPair.{w}) (μ : M ⊗ S ⟶ N)
    (n : ℕ) :
    (M ◁ (P.chainComplexπ S).f n) ≫ (P.chainComplexPairing μ).f n =
      (P.right.chainComplexPairing μ).f n ≫ (P.chainComplexπ N).f n :=
  whiskerLeft_chainComplexπ_f_chainComplexPairingX P μ n

/-- The chain map induced by a coefficient pairing on relative chains is the descent of the chain
map {lean}`P.right.chainComplexPairing μ` of the ambient simplicial set, followed by the quotient
map to relative chains. -/
@[reassoc]
lemma chainComplexπ_chainComplexPairing (P : SSetPair.{w}) (μ : M ⊗ S ⟶ N) :
    ((tensorLeft M).mapHomologicalComplex _).map (P.chainComplexπ S) ≫ P.chainComplexPairing μ =
      P.right.chainComplexPairing μ ≫ P.chainComplexπ N := by
  ext n : 1
  exact whiskerLeft_chainComplexπ_f_chainComplexPairing_f P μ n

/-- The chain map induced by a coefficient pairing on relative chains is natural in the pair. -/
@[reassoc]
lemma chainComplexPairing_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') (μ : M ⊗ S ⟶ N) :
    ((tensorLeft M).mapHomologicalComplex _).map (SSetPair.chainComplexMap f S) ≫
        P'.chainComplexPairing μ =
      P.chainComplexPairing μ ≫ SSetPair.chainComplexMap f N := by
  ext n : 1
  have hS : (M ◁ (P.chainComplexπ S).f n) ≫ (M ◁ (SSetPair.chainComplexMap f S).f n) =
      (M ◁ (SSet.chainComplexMap f.right S).f n) ≫ (M ◁ (P'.chainComplexπ S).f n) := by
    simp only [← whiskerLeft_comp, ← HomologicalComplex.comp_f, chainComplexπ_naturality]
  have hN := congrArg (fun φ ↦ φ.f n) (chainComplexπ_naturality N f)
  have hμ := congrArg (fun φ ↦ φ.f n) (SSet.chainComplexPairing_naturality f.right μ)
  dsimp at hN hμ ⊢
  rw [← cancel_epi (M ◁ (P.chainComplexπ S).f n)]
  simp [reassoc_of% hS, reassoc_of% hμ, hN]

/-- The chain map $`\mathbb{1} \otimes C(Y, X; S) \longrightarrow C(Y, X; S)` induced by the left
unitor of {lean}`S` is, in each degree, the left unitor of the object of relative chains: the
relative form of {name}`SSet.chainComplexPairing_leftUnitor_hom_f`. -/
@[simp]
lemma chainComplexPairing_leftUnitor_hom_f [∀ J : Type w,
      PreservesColimitsOfShape (Discrete J) (tensorLeft (𝟙_ C))] (P : SSetPair.{w}) (S : C)
    (n : ℕ) :
    (P.chainComplexPairing (λ_ S).hom).f n = (λ_ ((P.chainComplex S).X n)).hom := by
  rw [← cancel_epi (𝟙_ C ◁ (P.chainComplexπ S).f n),
    whiskerLeft_chainComplexπ_f_chainComplexPairing_f, SSet.chainComplexPairing_leftUnitor_hom_f,
    leftUnitor_naturality]

end SSetPair
