/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.Refinements
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact sequence of a product of ideal sheaves

Let $`I` and $`J` be ideal sheaves on a scheme $`X`. The closed subscheme $`V(I \cdot J)` contains
$`V(J)`, and the kernel of the restriction
$`\mathcal{O}_{V(I \cdot J)} \longrightarrow \mathcal{O}_{V(J)}` is $`J / I J`, which is
$`J \otimes \mathcal{O}_X / I` because tensoring with $`J` is right exact. This gives the short
exact sequence of $`\mathcal{O}_X`-modules

$`0 \longrightarrow J \otimes \iota_* \mathcal{O}_{V(I)} \longrightarrow \iota_* \mathcal{O}_{V(I \cdot J)} \longrightarrow \iota_* \mathcal{O}_{V(J)} \longrightarrow 0`

({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.mulSequence)}`Scheme.IdealSheafData.mulSequence`
and
{forward (full := AlgebraicGeometry.Scheme.IdealSheafData.shortExact_mulSequence)}`Scheme.IdealSheafData.shortExact_mulSequence`),
whose first map is multiplication by local functions of $`J`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.mulPushforwardSubscheme)}`Scheme.IdealSheafData.mulPushforwardSubscheme`)
and whose second map is restriction of functions. The sequence is exact with no hypothesis on $`X`,
$`I` or $`J`.

When $`I` and $`J` are the ideal sheaves of effective Cartier divisors $`E` and $`D`, so that
$`V(I \cdot J)` is the possibly nonreduced divisor $`D + E` and $`J = \mathcal{O}_X(-D)` is
invertible, this is the sequence
$`0 \longrightarrow \mathcal{O}_E(-D) \longrightarrow \mathcal{O}_{D + E} \longrightarrow \mathcal{O}_D \longrightarrow 0`.
Over a field, twisting it by a vector bundle $`F` computes the Euler characteristic of $`F` on
$`D + E`, truncated at $`n`, as that of $`F` on $`D` plus that of the twist
$`F \otimes \mathcal{O}_X(-D)` on $`E`. This needs $`H^i` finite-dimensional for $`i < n` for both
of these restrictions, and $`H^n` to vanish for the twisted restriction to $`E` only
({name (scope := "TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology")}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.eulerCharBelow_pullback_subschemeι_mul`).

The first map is a monomorphism because multiplication $`I \otimes J \longrightarrow I \cdot J` is
an epimorphism
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.epi_sheafMul)}`Scheme.IdealSheafData.epi_sheafMul`):
a local function of $`J` restricting to zero on $`V(I \cdot J)` lies in $`I \cdot J`, hence comes
from $`J \otimes I`. The proofs work with morphisms up to refinements of their sources, as in an
arbitrary abelian category.

## References

* The Stacks Project, _Divisors_, Section _Effective Cartier divisors_ (Tag 01WQ): the sum
  $`D + E` is cut out by the product of the ideal sheaves.
* [The Stacks Project, Section 33.44, Tag 0AYQ](https://stacks.math.columbia.edu/tag/0AYQ):
  degrees on proper curves, computed through exact sequences of this kind.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I J : X.IdealSheafData)

/-- The ideal sequence
$`0 \longrightarrow I \longrightarrow \mathcal{O}_X \longrightarrow \iota_* \mathcal{O}_{V(I)} \longrightarrow 0`
tensored on the left with {lean}`J`. -/
private abbrev tensorIdealSequence : ShortComplex X.Modules :=
  (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft J.sheaf)

private lemma tensorIdealSequence_f :
    (tensorIdealSequence I J).f = J.sheaf ◁ I.sheafιUnit := by
  rw [sheafιUnit_def]
  rfl

private lemma tensorIdealSequence_g :
    (tensorIdealSequence I J).g = J.sheaf ◁ I.toPushforwardSubscheme :=
  rfl

/-- Multiplication $`J \otimes \mathcal{O}_X \longrightarrow \mathcal{O}_X` by the local functions
of {lean}`J`. -/
private abbrev tensorMul : J.sheaf ⊗ 𝟙_ X.Modules ⟶ 𝟙_ X.Modules :=
  (ρ_ J.sheaf).hom ≫ J.sheafιUnit

/-- Multiplication $`J \otimes I \longrightarrow \mathcal{O}_X` of local functions factors through
$`I \cdot J`. -/
private lemma braiding_sheafMul_sheafιUnit :
    (β_ J.sheaf I.sheaf).hom ≫ sheafMul I J ≫ (I * J).sheafιUnit =
      (tensorIdealSequence I J).f ≫ tensorMul J := by
  have h : sheafMul I J ≫ (I * J).sheafιUnit =
      (I.sheafιUnit ⊗ₘ J.sheafιUnit) ≫ (λ_ (𝟙_ X.Modules)).hom := by
    rw [sheafιUnit_def, sheafιUnit_def, sheafιUnit_def]
    exact sheafMul_sheafι I J
  rw [h, ← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor,
    tensorHom_def', Category.assoc, rightUnitor_naturality, tensorIdealSequence_f]

private lemma tensorIdealSequence_f_tensorMul_toPushforwardSubscheme :
    (tensorIdealSequence I J).f ≫ tensorMul J ≫ (I * J).toPushforwardSubscheme = 0 := by
  rw [← Category.assoc, ← braiding_sheafMul_sheafιUnit, Category.assoc, Category.assoc,
    sheafιUnit_def, sheafι_toPushforwardSubscheme, comp_zero, comp_zero]

/-- Tensoring with {lean}`J` preserves epimorphisms, so the tensored sequence ends in an
epimorphism. -/
private lemma epi_tensorIdealSequence_g : Epi (tensorIdealSequence I J).g :=
  Functor.map_epi (tensorLeft J.sheaf) I.toPushforwardSubscheme

/-- $`J \otimes \iota_* \mathcal{O}_{V(I)}` is the cokernel of
$`J \otimes I \longrightarrow J \otimes \mathcal{O}_X`: tensoring with {lean}`J` preserves
cokernels, being left adjoint to the internal Hom out of {lean}`J`. -/
private def tensorIdealSequenceIsCokernel :
    IsColimit (CokernelCofork.ofπ _ (tensorIdealSequence I J).zero) :=
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft J.sheaf) :=
    (ihom.adjunction J.sheaf).leftAdjoint_preservesColimits
  CokernelCofork.mapIsColimit _ I.shortExact_toPushforwardSubscheme.gIsCokernel (tensorLeft J.sheaf)

/-- Multiplication
$`J \otimes \iota_* \mathcal{O}_{V(I)} \longrightarrow \iota_* \mathcal{O}_{V(I \cdot J)}` by the
local functions of the ideal sheaf {lean}`J`: a function on $`V(I)` times a local function of
{lean}`J` is well defined on $`V(I \cdot J)`
({forward}`whiskerLeft_toPushforwardSubscheme_mulPushforwardSubscheme`). -/
def mulPushforwardSubscheme :
    J.sheaf ⊗ I.pushforwardSubscheme ⟶ (I * J).pushforwardSubscheme :=
  (CokernelCofork.IsColimit.desc' (tensorIdealSequenceIsCokernel I J)
    (tensorMul J ≫ (I * J).toPushforwardSubscheme)
    (tensorIdealSequence_f_tensorMul_toPushforwardSubscheme I J)).val

/-- Multiplying the restriction to $`V(I)` of a local function by a local function of {lean}`J` is
restricting their product to $`V(I \cdot J)`. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_toPushforwardSubscheme_mulPushforwardSubscheme :
    J.sheaf ◁ I.toPushforwardSubscheme ≫ I.mulPushforwardSubscheme J =
      (ρ_ J.sheaf).hom ≫ J.sheafιUnit ≫ (I * J).toPushforwardSubscheme := by
  rw [← Category.assoc]
  exact (CokernelCofork.IsColimit.desc' (tensorIdealSequenceIsCokernel I J)
    (tensorMul J ≫ (I * J).toPushforwardSubscheme)
    (tensorIdealSequence_f_tensorMul_toPushforwardSubscheme I J)).property

/-- *The exact sequence of a product of ideal sheaves*
$`J \otimes \iota_* \mathcal{O}_{V(I)} \longrightarrow \iota_* \mathcal{O}_{V(I \cdot J)} \longrightarrow \iota_* \mathcal{O}_{V(J)}`
of two ideal sheaves {lean}`I` and {lean}`J`. The first map multiplies by the local functions of
{lean}`J`, the second restricts functions to $`V(J)`. It is short exact
({forward}`shortExact_mulSequence`). -/
@[expose] def mulSequence : ShortComplex X.Modules where
  f := I.mulPushforwardSubscheme J
  g := pushforwardSubschemeMap (mul_le_of_le_one_left bot_le le_top)
  zero := by
    have := epi_tensorIdealSequence_g I J
    rw [← cancel_epi (tensorIdealSequence I J).g, comp_zero, tensorIdealSequence_g,
      whiskerLeft_toPushforwardSubscheme_mulPushforwardSubscheme_assoc,
      toPushforwardSubscheme_pushforwardSubschemeMap, sheafιUnit_def,
      sheafι_toPushforwardSubscheme, comp_zero]

/-- The first term of the sequence of a product of ideal sheaves is
$`J \otimes \iota_* \mathcal{O}_{V(I)}`. -/
@[simp]
lemma mulSequence_X₁ : (mulSequence I J).X₁ = J.sheaf ⊗ I.pushforwardSubscheme :=
  rfl

/-- The middle term of the sequence of a product of ideal sheaves is
$`\iota_* \mathcal{O}_{V(I \cdot J)}`. -/
@[simp]
lemma mulSequence_X₂ : (mulSequence I J).X₂ = (I * J).pushforwardSubscheme :=
  rfl

/-- The last term of the sequence of a product of ideal sheaves is $`\iota_* \mathcal{O}_{V(J)}`. -/
@[simp]
lemma mulSequence_X₃ : (mulSequence I J).X₃ = J.pushforwardSubscheme :=
  rfl

/-- The first map of the sequence of a product of ideal sheaves is multiplication by {lean}`J`. -/
@[simp]
lemma mulSequence_f : (mulSequence I J).f = I.mulPushforwardSubscheme J :=
  rfl

/-- The second map of the sequence of a product of ideal sheaves is the restriction to $`V(J)`. -/
@[simp]
lemma mulSequence_g :
    (mulSequence I J).g = pushforwardSubschemeMap (mul_le_of_le_one_left bot_le le_top) :=
  rfl

/-- Multiplication
$`J \otimes \iota_* \mathcal{O}_{V(I)} \longrightarrow \iota_* \mathcal{O}_{V(I \cdot J)}` is a
monomorphism, that is, the induced map $`J / I J \longrightarrow \mathcal{O}_X / I J` is injective.
It is the map of cokernels in the morphism from
$`J \otimes I \longrightarrow J \otimes \mathcal{O}_X \longrightarrow J \otimes \iota_* \mathcal{O}_{V(I)}`
to $`I \cdot J \longrightarrow \mathcal{O}_X \longrightarrow \iota_* \mathcal{O}_{V(I \cdot J)}`
given by multiplication, whose first component is an epimorphism ({name}`epi_sheafMul`) and second a
monomorphism. -/
instance mono_mulPushforwardSubscheme : Mono (I.mulPushforwardSubscheme J) := by
  have := epi_tensorIdealSequence_g I J
  have := epi_sheafMul I J
  let φ : tensorIdealSequence I J ⟶ ShortComplex.mk _ _ (I * J).sheafι_toPushforwardSubscheme :=
    { τ₁ := (β_ J.sheaf I.sheaf).hom ≫ sheafMul I J
      τ₂ := tensorMul J
      τ₃ := I.mulPushforwardSubscheme J
      comm₁₂ := by
        have h := braiding_sheafMul_sheafιUnit I J
        rw [sheafιUnit_def] at h
        rw [Category.assoc]
        exact h
      comm₂₃ := (whiskerLeft_toPushforwardSubscheme_mulPushforwardSubscheme I J).symm }
  exact ShortComplex.mono_of_epi_of_epi_of_mono φ
    (I * J).shortExact_toPushforwardSubscheme.exact inferInstance inferInstance
    (inferInstanceAs (Mono ((ρ_ J.sheaf).hom ≫ J.sheafιUnit)))

/-- The sequence of a product of ideal sheaves is exact in the middle: a function on $`V(I \cdot J)`
vanishing on $`V(J)` is, locally, a local function of {lean}`J`. -/
private lemma exact_mulSequence : (mulSequence I J).Exact := by
  have hJs := J.shortExact_toPushforwardSubscheme
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  dsimp only [mulSequence_X₁, mulSequence_X₂, mulSequence_X₃, mulSequence_f, mulSequence_g]
  intro A y hy
  -- Lift `y` to `𝒪_X` after refining `A`.
  obtain ⟨A₁, π₁, _, a, ha⟩ :=
    surjective_up_to_refinements_of_epi (I * J).toPushforwardSubscheme y
  -- The lift vanishes on `V(J)`, so it is a section of `J`.
  have ha' : a ≫ J.toPushforwardSubscheme = 0 := by
    rw [← toPushforwardSubscheme_pushforwardSubschemeMap (I := I * J) (J := J)
      (mul_le_of_le_one_left bot_le le_top), ← Category.assoc, ← ha, Category.assoc]
    exact (congrArg (π₁ ≫ ·) hy).trans comp_zero
  obtain ⟨c, hc⟩ : ∃ c : A₁ ⟶ J.sheaf, c ≫ J.sheafιUnit = a :=
    ⟨_, by rw [sheafιUnit_def]; exact hJs.exact.lift_f a ha'⟩
  refine ⟨A₁, π₁, inferInstance, c ≫ (ρ_ J.sheaf).inv ≫ J.sheaf ◁ I.toPushforwardSubscheme, ?_⟩
  rw [ha, Category.assoc, Category.assoc,
    whiskerLeft_toPushforwardSubscheme_mulPushforwardSubscheme, Iso.inv_hom_id_assoc,
    reassoc_of% hc]

/-- *The sequence of a product of ideal sheaves is short exact*:
$`0 \longrightarrow J \otimes \iota_* \mathcal{O}_{V(I)} \longrightarrow \iota_* \mathcal{O}_{V(I \cdot J)} \longrightarrow \iota_* \mathcal{O}_{V(J)} \longrightarrow 0`
for all ideal sheaves {lean}`I` and {lean}`J`. -/
theorem shortExact_mulSequence : (mulSequence I J).ShortExact where
  mono_f := I.mono_mulPushforwardSubscheme J
  epi_g := epi_pushforwardSubschemeMap _
  exact := exact_mulSequence I J

end

end AlgebraicGeometry.Scheme.IdealSheafData
