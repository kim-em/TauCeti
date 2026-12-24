/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Combinatorics.Brauer.Congr
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew-symmetric arc products of Brauer diagrams

When a Brauer diagram acts on the tensor power of a module carrying a symmetric bilinear form, an
arc carries no sign: the matrix entry of a diagram $`D` at a boundary labelling is $`1` when the
labelling is constant on the arcs of $`D` and $`0` otherwise
({module -checked}`TauCeti.Combinatorics.Brauer.Labelling`). For an alternating form, exchanging the
two endpoints of an arc negates its weight, and reordering two endpoints introduces a permutation
sign; the two sign changes cancel, so a diagram still has a canonical signed product over its arcs.
This file builds that signed product, the combinatorial counterpart of a Pfaffian term, for any
skew-symmetric matrix $`W` on the $`2 \cdot k` boundary points {forward_lean}`Fin k ⊕ Fin k`.

## Arc framings

Every Brauer diagram $`D` on $`k` strands is obtained from the identity diagram
{forward_lean (ns := TauCeti.BrauerDiagram)}`permToBrauer 1` by some permutation $`\pi` of the
boundary points {forward_lean}`Fin k ⊕ Fin k`: $`\pi` sends the $`r`-th identity strand
{forward_lean}`(Sum.inl r, Sum.inr r)` to an oriented arc
$`(\pi(\operatorname{inl}(r)), \pi(\operatorname{inr}(r)))` of $`D`. Such a permutation is an *arc
framing* of $`D` ({name}`TauCeti.BrauerDiagram.IsFraming`, defined together with the chosen framing
{name}`TauCeti.BrauerDiagram.framing` in {module}`TauCeti.Combinatorics.Brauer.Congr`). Two framings
of the same diagram differ on the right by an element of the centralizer of {name}`Sum.swap`, the
hyperoctahedral group permuting the $`k` pairs and reversing individual pairs:

* permuting the $`k` pairs by {forward_lean}`Equiv.Perm.sumCongr σ σ` has sign
  $`\operatorname{sign}(\sigma)^2 = 1` and reindexes the product over the $`k` arcs;
* reversing one pair by {forward_lean}`Equiv.swap (Sum.inl r : Fin k ⊕ Fin k) (Sum.inr r)` has sign
  $`-1` and replaces $`W(x, y)` by $`W(y, x) = -W(x, y)`.

Hence for any skew-symmetric matrix $`W` ($`\forall x\, y,\ W(y, x) = -W(x, y)`), the quantity
$`\operatorname{sign}(\pi) \cdot \prod_r W(\pi(\operatorname{inl}(r)), \pi(\operatorname{inr}(r)))`
depends only on $`D`, not on the framing $`\pi`
({forward}`TauCeti.BrauerDiagram.skewArcProd_eq_of_isFraming`).

## Main definitions

* {forward}`TauCeti.BrauerDiagram.skewArcProd`: the signed product of the entries of a
  skew-symmetric boundary matrix $`W` over the arcs of $`D`.

## Main results

* {forward}`TauCeti.BrauerDiagram.skewArcProd_eq_prod_isLowerEnd`: formula for
  {forward (full := TauCeti.BrauerDiagram.skewArcProd)}`skewArcProd` indexed by the lower ends of
  $`D`.
* {forward}`TauCeti.BrauerDiagram.skewArcProd_eq_of_isFraming`: *framing independence* of the signed
  arc product for skew-symmetric $`W`.
* {forward}`TauCeti.BrauerDiagram.skewArcProd_permToBrauer`,
  {forward}`TauCeti.BrauerDiagram.skewArcProd_capCup`,
  {forward}`TauCeti.BrauerDiagram.skewArcProd_congr` and
  {forward}`TauCeti.BrauerDiagram.skewArcProd_relabel`: values of the signed arc product on
  permutation diagrams, cap-cup diagrams and transported diagrams.

## References

* {cite "brauer1937"}[R. Brauer, _On algebras which are connected with the semisimple continuous
  groups_], Annals of Mathematics 38 (1937), 857-872.
* R. Goodman and N. R. Wallach, _Symmetry, Representations, and Invariants_, Springer GTM 255
  (2009), §10.1.
-/

public section

namespace TauCeti

variable {k : ℕ}

namespace BrauerDiagram

/-! ### Skew-symmetric arc products and framing independence -/

section SkewArcProd

variable {R : Type*} [CommRing R]

/-- The raw signed product of {lean}`W` along a boundary permutation {lean}`π`. -/
private def rawArcProd (W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R)
    (π : Equiv.Perm (Fin k ⊕ Fin k)) : R :=
  ((Equiv.Perm.sign π : ℤ) : R) * ∏ r : Fin k, W (π (Sum.inl r)) (π (Sum.inr r))

/-- Permuting the {lean}`k` arcs simultaneously on the right by {lean}`Equiv.Perm.sumCongr σ σ`
preserves {name}`rawArcProd`. -/
private theorem rawArcProd_mul_sumCongr (W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R)
    (φ : Equiv.Perm (Fin k ⊕ Fin k)) (σ : Equiv.Perm (Fin k)) :
    rawArcProd W (φ * Equiv.Perm.sumCongr σ σ) = rawArcProd W φ := by
  rw [rawArcProd, rawArcProd, map_mul, Equiv.Perm.sign_sumCongr, Int.units_mul_self, mul_one]
  exact congrArg _ (Equiv.prod_comp σ fun r => W (φ (Sum.inl r)) (φ (Sum.inr r)))

/-- Reversing a subset of arcs via {lean}`Equiv.prodCongrLeft τ` preserves {name}`rawArcProd` when
{lean}`W` is skew-symmetric: on each arc $`r`, the sign of $`\tau(r)`, a permutation of
{name}`Bool`, cancels any endpoint swap. -/
private theorem rawArcProd_mul_prodCongrLeft {W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R}
    (hW : ∀ x y, W y x = -W x y) (φ : Equiv.Perm (Fin k ⊕ Fin k))
    (τ : Fin k → Equiv.Perm Bool) :
    rawArcProd W
        (φ * (Equiv.boolProdEquivSum (Fin k)).permCongr (Equiv.prodCongrLeft τ)) =
      rawArcProd W φ := by
  let χ := (Equiv.boolProdEquivSum (Fin k)).permCongr (Equiv.prodCongrLeft τ)
  have hsign : ((Equiv.Perm.sign χ : ℤ) : R) = ∏ r : Fin k, ((Equiv.Perm.sign (τ r) : ℤ) : R) := by
    simp [χ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft]
  rw [rawArcProd, rawArcProd, map_mul, Units.val_mul, Int.cast_mul, mul_assoc, hsign,
    ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun r _ => ?_)
  rcases (by decide : ∀ e : Equiv.Perm Bool, e = 1 ∨ e = Equiv.swap false true) (τ r) with
    hτ | hτ
  · simp [Equiv.Perm.mul_apply, hτ, Equiv.boolProdEquivSum]
  · simp [Equiv.Perm.mul_apply, hτ, Equiv.boolProdEquivSum,
      Equiv.Perm.sign_swap (by decide : false ≠ true), hW (φ (Sum.inl r)) (φ (Sum.inr r))]

/-- *The signed arc product of a Brauer diagram* for a boundary matrix {lean}`W`: the product of
{lean}`W` over the oriented arcs of {lean}`D.framing`, multiplied by
{lean}`Equiv.Perm.sign D.framing`. When {lean}`W` is skew-symmetric, this is independent of the
framing ({forward}`TauCeti.BrauerDiagram.skewArcProd_eq_of_isFraming`). -/
noncomputable def skewArcProd (D : BrauerDiagram k)
    (W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) : R :=
  rawArcProd W D.framing

/-- Defining formula of {name}`TauCeti.BrauerDiagram.skewArcProd` in terms of {lean}`D.framing`. -/
theorem skewArcProd_def (D : BrauerDiagram k)
    (W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) :
    D.skewArcProd W = ((Equiv.Perm.sign D.framing : ℤ) : R) *
      ∏ r : Fin k, W (D.framing (Sum.inl r)) (D.framing (Sum.inr r)) := (rfl)

/-- *Signed arc product indexed by the lower ends of {lean}`D`*: {lean}`D.skewArcProd W` equals
{lean}`Equiv.Perm.sign D.framing` times the product of {lean}`fun x => W x (D.val x)` over the lower
ends $`x` of {lean}`D`. -/
theorem skewArcProd_eq_prod_isLowerEnd (D : BrauerDiagram k)
    (W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) :
    D.skewArcProd W = ((Equiv.Perm.sign D.framing : ℤ) : R) *
      ∏ x : {x // D.IsLowerEnd x}, W x (D.val x) := by
  let e : Fin k ≃ {x // D.IsLowerEnd x} := Equiv.ofBijective
    (fun r => ⟨D.framing (Sum.inl r), D.isLowerEnd_framing_inl r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Sum.inl_injective (D.framing.injective (congrArg Subtype.val h)), by simp⟩)
  rw [skewArcProd_def]
  refine congrArg _ (Eq.trans ?_ (Equiv.prod_comp e fun x : {x // D.IsLowerEnd x} => W x (D.val x)))
  exact Finset.prod_congr rfl fun r _ => by simp [e, D.isFraming_framing.val_inl r]

/-- Applying a ring homomorphism commutes with {name}`TauCeti.BrauerDiagram.skewArcProd`. -/
@[simp]
theorem map_skewArcProd {S : Type*} [CommRing S] (f : R →+* S) (D : BrauerDiagram k)
    (W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) :
    f (D.skewArcProd W) = D.skewArcProd (W.map f) := by
  simp [skewArcProd_def]

/-- *Framing independence of the signed arc product*: for a skew-symmetric matrix {lean}`W`,
{lean}`D.skewArcProd W` can be computed using _any_ framing {lean}`π` of {lean}`D`. -/
theorem skewArcProd_eq_of_isFraming (D : BrauerDiagram k)
    {W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R} (hW : ∀ x y, W y x = -W x y)
    {π : Equiv.Perm (Fin k ⊕ Fin k)} (hπ : D.IsFraming π) :
    D.skewArcProd W =
      ((Equiv.Perm.sign π : ℤ) : R) * ∏ r : Fin k, W (π (Sum.inl r)) (π (Sum.inr r)) := by
  obtain ⟨σ, τ, hdecomp⟩ := exists_mul_sumCongr_mul_of_isFraming hπ D.isFraming_framing
  rw [skewArcProd, hdecomp, rawArcProd_mul_prodCongrLeft hW, rawArcProd_mul_sumCongr]
  rfl

/-- *The signed arc product of a permutation diagram*: $`\operatorname{sign}(\sigma)` times the
product of the through weights {lean}`fun r => W (Sum.inl r) (Sum.inr (σ r))`. -/
theorem skewArcProd_permToBrauer (σ : Equiv.Perm (Fin k))
    {W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R} (hW : ∀ x y, W y x = -W x y) :
    (permToBrauer σ).skewArcProd W =
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ r : Fin k, W (Sum.inl r) (Sum.inr (σ r)) := by
  rw [skewArcProd_eq_of_isFraming _ hW (isFraming_permToBrauer σ), Equiv.Perm.sign_sumCongr,
    map_one, one_mul]
  rfl

/-- *The signed arc product of a cap-cup diagram* at $`a \ne b`: minus the cap weight
{lean}`W (Sum.inl a) (Sum.inl b)` times the cup weight {lean}`W (Sum.inr a) (Sum.inr b)` times the
through weights off {lean}`({a, b} : Finset (Fin k))`. -/
theorem skewArcProd_capCup {a b : Fin k} (hab : a ≠ b)
    {W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R} (hW : ∀ x y, W y x = -W x y) :
    (capCup a b).skewArcProd W =
      -(W (Sum.inl a) (Sum.inl b) * W (Sum.inr a) (Sum.inr b) *
        ∏ r ∈ (Finset.univ.erase a).erase b, W (Sum.inl r) (Sum.inr r)) := by
  rw [skewArcProd_eq_of_isFraming _ hW (((capCup a b).isFraming_def _).mpr (capCup_def a b).symm),
    Equiv.Perm.sign_swap Sum.inr_ne_inl, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_mul]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm,
      Finset.mem_univ b⟩), ← mul_assoc]
  congr 1
  · simp [Equiv.swap_apply_of_ne_of_ne, Sum.inl_injective.ne hab, Sum.inr_injective.ne hab.symm]
  · refine Finset.prod_congr rfl fun r hr => ?_
    have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
    have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
    simp [Equiv.swap_apply_of_ne_of_ne, Sum.inl_injective.ne hrb, Sum.inr_injective.ne hra]

/-- *Transporting a diagram along {lean}`ρ`* pulls {lean}`W` back along {lean}`ρ` and multiplies by
$`\operatorname{sign}(\rho)`. -/
theorem skewArcProd_congr (D : BrauerDiagram k) (ρ : Equiv.Perm (Fin k ⊕ Fin k))
    {W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R} (hW : ∀ x y, W y x = -W x y) :
    skewArcProd (PerfectMatching.congr ρ D) W =
      ((Equiv.Perm.sign ρ : ℤ) : R) * D.skewArcProd (W.submatrix ρ ρ) := by
  rw [skewArcProd_eq_of_isFraming _ hW (D.isFraming_framing.congr ρ), skewArcProd_def]
  simp only [map_mul, Units.val_mul, Int.cast_mul, mul_assoc, Matrix.submatrix_apply,
    Equiv.Perm.mul_apply]

/-- *Relabelling a diagram by $`(\sigma, \tau)`* pulls {lean}`W` back along {lean}`Sum.map σ τ` and
multiplies by $`\operatorname{sign}(\sigma) \cdot \operatorname{sign}(\tau)`. -/
theorem skewArcProd_relabel (D : BrauerDiagram k) (σ τ : Equiv.Perm (Fin k))
    {W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R} (hW : ∀ x y, W y x = -W x y) :
    (D.relabel σ τ).skewArcProd W =
      ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
        D.skewArcProd (W.submatrix (Sum.map σ τ) (Sum.map σ τ)) := by
  rw [relabel_def, skewArcProd_congr D _ hW, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
  congr 2

end SkewArcProd

end BrauerDiagram

end TauCeti
