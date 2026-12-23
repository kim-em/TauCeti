/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The convolution ⋆-algebra of a central multiplier cocycle

Let $`\alpha` be a point-norm continuous action of a locally compact group $`G` on a possibly
nonunital C⋆-algebra $`A`, let $`\omega` be a normalized continuous central multiplier cocycle for
$`\alpha` (a {name}`TauCeti.CStarAction.CentralCocycle`), and let $`\mu` be a left-invariant
measure on $`G`, finite on compact sets. The compactly supported continuous functions
$`C_c(G, A)` form a complex ⋆-algebra under the cocycle-twisted convolution and involution

$`(f *_\omega g)(s) = \int f(r)\, \alpha_r(g(r^{-1}s))\, \omega(r, r^{-1}s)\, d\mu(r)`,
$`f^{*_\omega}(s) = c(s)\, \omega(s, s^{-1})^* \alpha_s(f(s^{-1})^*)`,

where $`c` is Mathlib's modular character. This is the dense ⋆-algebra whose completion in the
supremum of the integrated forms of twisted covariant pairs is the twisted crossed product
$`A \rtimes_{\alpha, \omega} G`; for $`A = \mathbb{C}` with the trivial action it is the dense
subalgebra of the twisted group C⋆-algebra $`C^*(G, \omega)`.

As for the untwisted {name}`TauCeti.CStarAction.ConvolutionAlgebra`, the ⋆-algebra is a one-field
structure {forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra` (of $`\omega` and
$`\mu`) wrapping $`C_c(G, A)`, because $`C_c(G, A)` already carries the pointwise product and
star. The maps {forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.toConv` and
{forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.ofConv` pass between the two
types. Distributivity and the scalar compatibilities hold for any measure finite on compacts;
associativity and the reversal of products by the involution use left invariance. No unit,
separability, or σ-finiteness is assumed.

The identity of $`C_c(G, A)` is a complex linear equivalence
{forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.untwistLinearEquiv` from the
twisted convolution algebra of $`\omega` onto the untwisted algebra
{name}`TauCeti.CStarAction.ConvolutionAlgebra` of $`\alpha`. It is multiplicative for the trivial
cocycle, where it is the ⋆-isomorphism
{forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.oneStarAlgEquiv`; in general it is
only a linear equivalence.

## Main definitions

* {forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra`: the convolution ⋆-algebra of
  $`\omega` on $`C_c(G, A)`.
* {forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.untwistLinearEquiv`: the
  identity of $`C_c(G, A)` as a linear equivalence with the untwisted convolution algebra.
* {forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.oneStarAlgEquiv`: for
  $`\omega = 1`, the ⋆-isomorphism with the untwisted convolution algebra.

## Main statements

* {forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.instNonUnitalRing`:
  cocycle-twisted convolution makes the convolution algebra of $`\omega` and $`\mu` a nonunital
  ring, and a complex algebra in the sense of {name}`IsScalarTower` and {name}`SMulCommClass`.
* {forward}`TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.instStarRing`: the
  cocycle-twisted involution makes it a ⋆-ring, and it is a ⋆-module over $`\mathbb{C}`.

## References

* Judith A. Packer and Iain Raeburn, _Twisted crossed products of C\*-algebras_, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2.
* Dana Williams, _Crossed Products of C\*-Algebras_, Chapter 2, for the untwisted convolution
  algebra and the modular character convention $`c = \Delta^{-1}`.
-/

public section

noncomputable section

open MeasureTheory
open scoped CompactlySupported

namespace TauCeti.CStarAction.CentralCocycle

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [MeasurableSpace G] {α : CStarAction G A}

/-- The convolution ⋆-algebra of a central multiplier cocycle {lean}`ω` with respect to {lean}`μ`:
the compactly supported continuous functions $`G \to A`, with cocycle-twisted convolution
{name}`CentralCocycle.convolution` (against {lean}`μ`) as product and the cocycle-twisted
involution {name}`CentralCocycle.involution` as star. Use {forward}`ConvolutionAlgebra.toConv`
and {forward}`ConvolutionAlgebra.ofConv` to pass to and from $`C_c(G, A)`, whose own product and
star are pointwise. -/
structure ConvolutionAlgebra (ω : CentralCocycle α) (μ : Measure G) where
  /-- Regard a compactly supported function as an element of the convolution algebra. -/
  toConv ::
  /-- The compactly supported function underlying an element of the convolution algebra. -/
  ofConv : C_c(G, A)

namespace ConvolutionAlgebra

variable {ω : CentralCocycle α} {μ : Measure G}

@[simp]
theorem ofConv_toConv (f : C_c(G, A)) : (toConv f : ω.ConvolutionAlgebra μ).ofConv = f :=
  (rfl)

@[simp]
theorem toConv_ofConv (f : ω.ConvolutionAlgebra μ) : toConv f.ofConv = f :=
  (rfl)

theorem ofConv_injective : Function.Injective (ofConv : ω.ConvolutionAlgebra μ → C_c(G, A)) :=
  fun f g h => by rw [← toConv_ofConv f, h, toConv_ofConv]

theorem toConv_injective : Function.Injective (toConv : C_c(G, A) → ω.ConvolutionAlgebra μ) :=
  fun f g h => by rw [← ofConv_toConv (ω := ω) (μ := μ) f, h, ofConv_toConv]

@[ext]
theorem ext {f g : ω.ConvolutionAlgebra μ} (h : f.ofConv = g.ofConv) : f = g :=
  ofConv_injective h

variable (ω μ) in
/-- {name}`ConvolutionAlgebra.ofConv` and {name}`ConvolutionAlgebra.toConv` as an equivalence. -/
def equiv : ω.ConvolutionAlgebra μ ≃ C_c(G, A) where
  toFun := ofConv
  invFun := toConv
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (f : ω.ConvolutionAlgebra μ) : equiv ω μ f = f.ofConv :=
  (rfl)

@[simp]
theorem equiv_symm_apply (f : C_c(G, A)) : (equiv ω μ).symm f = toConv f :=
  (rfl)

instance : AddCommGroup (ω.ConvolutionAlgebra μ) :=
  (equiv ω μ).addCommGroup

variable (ω μ) in
/-- {name}`ConvolutionAlgebra.ofConv` as an additive equivalence with $`C_c(G, A)`. -/
def addEquiv : ω.ConvolutionAlgebra μ ≃+ C_c(G, A) where
  __ := equiv ω μ
  map_add' _ _ := (rfl)

@[simp]
theorem addEquiv_apply (f : ω.ConvolutionAlgebra μ) : addEquiv ω μ f = f.ofConv :=
  (rfl)

@[simp]
theorem addEquiv_symm_apply (f : C_c(G, A)) : (addEquiv ω μ).symm f = toConv f :=
  (rfl)

instance : Module ℂ (ω.ConvolutionAlgebra μ) :=
  (addEquiv ω μ).module ℂ

@[simp]
theorem ofConv_zero : (0 : ω.ConvolutionAlgebra μ).ofConv = 0 :=
  (rfl)

@[simp]
theorem ofConv_add (f g : ω.ConvolutionAlgebra μ) : (f + g).ofConv = f.ofConv + g.ofConv :=
  (rfl)

@[simp]
theorem ofConv_neg (f : ω.ConvolutionAlgebra μ) : (-f).ofConv = -f.ofConv :=
  (rfl)

@[simp]
theorem ofConv_sub (f g : ω.ConvolutionAlgebra μ) : (f - g).ofConv = f.ofConv - g.ofConv :=
  (rfl)

@[simp]
theorem ofConv_smul (c : ℂ) (f : ω.ConvolutionAlgebra μ) : (c • f).ofConv = c • f.ofConv :=
  (rfl)

@[simp]
theorem toConv_zero : (toConv 0 : ω.ConvolutionAlgebra μ) = 0 :=
  (rfl)

@[simp]
theorem toConv_add (f g : C_c(G, A)) :
    (toConv (f + g) : ω.ConvolutionAlgebra μ) = toConv f + toConv g :=
  (rfl)

@[simp]
theorem toConv_neg (f : C_c(G, A)) : (toConv (-f) : ω.ConvolutionAlgebra μ) = -toConv f :=
  (rfl)

@[simp]
theorem toConv_sub (f g : C_c(G, A)) :
    (toConv (f - g) : ω.ConvolutionAlgebra μ) = toConv f - toConv g :=
  (rfl)

@[simp]
theorem toConv_smul (c : ℂ) (f : C_c(G, A)) :
    (toConv (c • f) : ω.ConvolutionAlgebra μ) = c • toConv f :=
  (rfl)

variable (ω μ) in
/-- {name}`ConvolutionAlgebra.ofConv` as a complex linear equivalence with $`C_c(G, A)`. -/
def linearEquiv : ω.ConvolutionAlgebra μ ≃ₗ[ℂ] C_c(G, A) where
  __ := equiv ω μ
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

@[simp]
theorem linearEquiv_apply (f : ω.ConvolutionAlgebra μ) : linearEquiv ω μ f = f.ofConv :=
  (rfl)

@[simp]
theorem linearEquiv_symm_apply (f : C_c(G, A)) : (linearEquiv ω μ).symm f = toConv f :=
  (rfl)

variable (ω μ) in
/-- The identity of $`C_c(G, A)`, as a complex linear equivalence from the convolution algebra of
{lean}`ω` to the untwisted convolution algebra {lean}`α.ConvolutionAlgebra μ`. It is multiplicative
for the trivial cocycle, see {forward}`ConvolutionAlgebra.oneStarAlgEquiv`; in general it is only a
linear equivalence. -/
def untwistLinearEquiv : ω.ConvolutionAlgebra μ ≃ₗ[ℂ] α.ConvolutionAlgebra μ where
  toFun f := CStarAction.ConvolutionAlgebra.toConv f.ofConv
  invFun f := toConv f.ofConv
  map_add' f g := by simp
  map_smul' c f := by simp
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem ofConv_untwistLinearEquiv (f : ω.ConvolutionAlgebra μ) :
    (untwistLinearEquiv ω μ f).ofConv = f.ofConv :=
  (rfl)

@[simp]
theorem ofConv_untwistLinearEquiv_symm (f : α.ConvolutionAlgebra μ) :
    ((untwistLinearEquiv ω μ).symm f).ofConv = f.ofConv :=
  (rfl)

/-! # Convolution product -/

section Mul

variable [IsTopologicalGroup G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

instance : Mul (ω.ConvolutionAlgebra μ) where
  mul f g := toConv (ω.convolution μ f.ofConv g.ofConv)

@[simp]
theorem ofConv_mul (f g : ω.ConvolutionAlgebra μ) :
    (f * g).ofConv = ω.convolution μ f.ofConv g.ofConv :=
  (rfl)

@[simp]
theorem toConv_convolution (f g : C_c(G, A)) :
    (toConv (ω.convolution μ f g) : ω.ConvolutionAlgebra μ) = toConv f * toConv g :=
  (rfl)

instance : NonUnitalNonAssocRing (ω.ConvolutionAlgebra μ) where
  left_distrib f g h := by ext1; simp
  right_distrib f g h := by ext1; simp
  zero_mul f := by ext1; simp
  mul_zero f := by ext1; simp

instance : IsScalarTower ℂ (ω.ConvolutionAlgebra μ) (ω.ConvolutionAlgebra μ) where
  smul_assoc c f g := by ext1; simp

instance : SMulCommClass ℂ (ω.ConvolutionAlgebra μ) (ω.ConvolutionAlgebra μ) where
  smul_comm c f g := by ext1; simp

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

instance instNonUnitalRing : NonUnitalRing (ω.ConvolutionAlgebra μ) where
  mul_assoc f g h := by ext1; simp [convolution_assoc]

end Mul

/-! # Cocycle-twisted involution -/

section Star

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

instance : Star (ω.ConvolutionAlgebra μ) where
  star f := toConv (ω.involution f.ofConv)

@[simp]
theorem ofConv_star (f : ω.ConvolutionAlgebra μ) : (star f).ofConv = ω.involution f.ofConv :=
  (rfl)

@[simp]
theorem toConv_involution (f : C_c(G, A)) :
    (toConv (ω.involution f) : ω.ConvolutionAlgebra μ) = star (toConv f) :=
  (rfl)

instance : InvolutiveStar (ω.ConvolutionAlgebra μ) where
  star_involutive f := by ext1; simp

instance : StarModule ℂ (ω.ConvolutionAlgebra μ) where
  star_smul c f := by ext1; simp

variable [OpensMeasurableSpace G] [MeasurableMul G] [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant]

instance instStarRing : StarRing (ω.ConvolutionAlgebra μ) where
  star_mul f g := by ext1; simp [involution_convolution]
  star_add f g := by ext1; simp

end Star

/-! # The trivial cocycle -/

section One

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [OpensMeasurableSpace G]
  [IsFiniteMeasureOnCompacts μ]

variable (α μ) in
/-- For the trivial cocycle, the identity of $`C_c(G, A)` is a ⋆-isomorphism from the convolution
algebra of {lean}`1 : CentralCocycle α` onto the untwisted convolution algebra
{lean}`α.ConvolutionAlgebra μ`.
-/
def oneStarAlgEquiv :
    (1 : CentralCocycle α).ConvolutionAlgebra μ ≃⋆ₐ[ℂ] α.ConvolutionAlgebra μ where
  __ := untwistLinearEquiv (1 : CentralCocycle α) μ
  map_mul' f g := by ext1; simp
  map_star' f := by ext1; simp

@[simp]
theorem oneStarAlgEquiv_apply (f : (1 : CentralCocycle α).ConvolutionAlgebra μ) :
    oneStarAlgEquiv α μ f = untwistLinearEquiv (1 : CentralCocycle α) μ f :=
  (rfl)

@[simp]
theorem oneStarAlgEquiv_symm_apply (f : α.ConvolutionAlgebra μ) :
    (oneStarAlgEquiv α μ).symm f = (untwistLinearEquiv (1 : CentralCocycle α) μ).symm f :=
  (rfl)

end One

end ConvolutionAlgebra

end TauCeti.CStarAction.CentralCocycle
