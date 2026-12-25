/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.NebentypusChar
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma0
import scripts.DocRoles

set_option doc.verso true

/-!
# The nebentypus-twisted slash sum over a double coset of $`\Gamma_0(N)`

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic` sums $`f \mid[k] a_v` over
representatives of the right cosets a double coset decomposes into, with no weights at all, and
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma0` instantiates that at $`\Gamma_0(N)`.
That instantiation stops short of the character on purpose: $`\Gamma_0(N)` is where the nebentypus
lives, so there is a second, weighted sum to be had, and this file is it. Each summand is multiplied
by {forward_lean (ns := HeckeRing.GL2)}`delta0NebentypusChar χ` of its own representative, which
$`\Delta_0(N)` contains.

## Which way the character goes

The weight is the character itself, not its inverse, and that is forced by the convention
{forward_lean (ns := HeckeRing.GL2)}`Delta0UpperUnit` was defined with rather than chosen here.
{forward_lean (ns := HeckeRing.GL2)}`Delta0UpperUnit` reads off the _upper-left_ unit, so on
$`\Gamma_0(N)` it is the inverse of the lower-right unit
{name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map` records
({name (full := HeckeRing.GL2.Delta0UpperUnit_mapGL)}`Delta0UpperUnit_mapGL`: $`ad \equiv 1` there),
and {name (full := HeckeRing.GL2.delta0NebentypusChar_mapGL)}`delta0NebentypusChar_mapGL` carries
that inverse through $`\chi`. Classically the twisted operator divides by the nebentypus; composing
the two inversions, dividing by $`\chi` composed with
{name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map` is multiplying by
{forward_lean (ns := HeckeRing.GL2)}`delta0NebentypusChar χ`, so the inverse appears nowhere in the
sum below. Reading the weight as the nebentypus extended along
{name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map` and adding an inverse to compensate would
negate the twist twice over.

⚠ The pay-off of the weighting is _not_ proved here. What makes the twisted sum the useful one is
that it is well defined on, and preserves, the character space
$`\operatorname{modFormCharSpace}(k, \chi)` — the weights cancel the eigenvalue $`\chi` that
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`mem_modFormCharSpace_iff_nebentypus`
records, which the unweighted {forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` cannot do. Like
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` before it, what is established below is only the
definition and its linearity in $`f`; every statement here holds for an arbitrary
$`f : \mathbb{H} \to \mathbb{C}`, and none of them mentions a character space.

## Main definitions

* {forward}`HeckeRing.GL2.nebentypusWeight`: the weight
  {forward_lean (ns := HeckeRing.GL2)}`delta0NebentypusChar χ aᵥ` a summand carries.
* {forward}`HeckeRing.GL2.twistedHeckeSlashSum`: the weighted sum
  $`\sum_v \operatorname{delta0NebentypusChar}(\chi, a_v) \cdot (f \mid_k a_v)`.
* {forward}`HeckeRing.GL2.twistedHeckeSlashSumEnd`: that sum bundled as a $`\mathbb{C}`-linear
  endomorphism of $`\mathbb{H} \to \mathbb{C}`, the form downstream constructions consume.

## Main results

* {forward}`HeckeRing.GL2.twistedHeckeSlashSum_add`,
  {forward}`HeckeRing.GL2.twistedHeckeSlashSum_zero`,
  {forward}`HeckeRing.GL2.twistedHeckeSlashSum_smul`: the twisted sum is $`\mathbb{C}`-linear in
  $`f`. Unlike the unweighted sum, homogeneity needs no positivity hypothesis from the caller: the
  representatives lie in $`\Delta_0(N)`, whose determinants are positive.
* {forward}`HeckeRing.GL2.twistedHeckeSlashSum_eq_heckeSlashSum`: at the trivial character the
  twisted sum is the unweighted {forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5 (Hecke operators with nebentypus).
* Adapted from the AINTLIB LeanModularForms project (Chris Birkbeck),
  [HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean](https://github.com/CBirkbeck/AINTLIB) at commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], declarations deltaRepGen,
  delta0NebentypusWeight, twistedHeckeSlashGen, twistedHeckeSlashGen\_add and
  twistedHeckeSlashGen\_smul. The source sums over adjugated representatives indexed by its own
  quotient and carries an explicit inverse on each weight; here the representatives are
  {module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic`'s
  {name (full := DoubleCoset.rightCosetRep)}`rightCosetRep`, and the inverse is absent for the
  reason above.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset
  HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

-- `[NeZero N]` is introduced further down, immediately before the first declaration that needs
-- it: the weight of a single representative does not ask `N` to be nonzero. `Gamma0/Basic.lean`
-- splits its own file at the same point and for the same reason. The two facts about the
-- representative itself that the weight rests on — `rightCosetRep_mem_Delta0` and
-- `det_rightCosetRep_pos_of_delta0` — carry no character data and live in `HeckeSlash/Gamma0.lean`.
variable {N : ℕ} (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
  (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))
  (v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
    (D.out : GL (Fin 2) ℚ)⁻¹)

/-- *The weight a summand carries*: the twisting character {forward_lean}`delta0NebentypusChar χ`
evaluated on the summand's own representative. Naming it keeps {name}`rightCosetRep_mem_Delta0` out
of every statement downstream, since the character is a homomorphism on the submonoid and so needs
the membership proof as data. -/
noncomputable def nebentypusWeight : ℂˣ :=
  delta0NebentypusChar N χ ⟨rightCosetRep D v, rightCosetRep_mem_Delta0 D v⟩

/-- Defining equation for {name}`nebentypusWeight`. Since the definition sits in a
{syntax command}`public section` without {attr}`@[expose]`, a downstream module rewrites with this
instead of unfolding the body. -/
lemma nebentypusWeight_def : nebentypusWeight χ D v =
    delta0NebentypusChar N χ ⟨rightCosetRep D v, rightCosetRep_mem_Delta0 D v⟩ := (rfl)

-- From here on the sum needs its index type to be finite, and `[NeZero N]` is what buys that:
-- it is the hypothesis the `Γ₀(N)` Hecke-triple instance of `Gamma0/Basic.lean` carries, and the
-- finiteness of the right-coset index comes with the triple.
variable [NeZero N]

/-- The enumeration $`\sum` needs, obtained from the ambient {name}`Finite` instance by choice. As
in {Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic` it is {lit}`local` and
{lit}`noncomputable`: nothing below depends on which enumeration is chosen, so no declaration
should carry one as data. -/
noncomputable local instance fintypeDecompQuotientGamma0 :
    Fintype (DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹) :=
  Fintype.ofFinite _

/-- *The nebentypus-twisted slash sum over a double coset of $`\Gamma_0(N)`*:
$`\sum_v \operatorname{delta0NebentypusChar}(\chi, a_v) \cdot (f \mid_k a_v)` over the same
representatives $`a_v = \delta \tau_v^{-1}` that the unweighted {name}`heckeSlashSum` runs over,
each summand weighted by the twisting character of its own representative.

⚠ Like {name}`heckeSlashSum`, the _definition_ depends on the chosen representatives {lean}`D.out`
and {name}`Quotient.out` of $`v`, and on a general $`f : \mathbb{H} \to \mathbb{C}` the value
changes with them; the weights are attached to the representatives, not to the cosets. What repairs
that is the twisted invariance of {lean}`f`, in the same way $`\Gamma_1`-invariance repairs the
unweighted sum, and it is not proved here. -/
noncomputable def twistedHeckeSlashSum (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
    (D.out : GL (Fin 2) ℚ)⁻¹, (nebentypusWeight χ D v : ℂ) • (f ∣[k] rightCosetRep D v)

/-- Defining equation for {name}`twistedHeckeSlashSum` at the level of functions. Since the
definition is not {attr}`@[expose]`, a downstream module rewrites with this instead of unfolding the
body; the pointwise {forward}`twistedHeckeSlashSum_apply` below is the companion for arguments that
work at a point. -/
lemma twistedHeckeSlashSum_def (f : ℍ → ℂ) : twistedHeckeSlashSum k χ D f =
    ∑ v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹, (nebentypusWeight χ D v : ℂ) • (f ∣[k] rightCosetRep D v) := (rfl)

/-- The pointwise value of the twisted slash sum: the weights scale the slashed values one by
one, so the scalar sits inside the sum and outside the evaluation. -/
lemma twistedHeckeSlashSum_apply (f : ℍ → ℂ) (τ : ℍ) : twistedHeckeSlashSum k χ D f τ =
    ∑ v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹, (nebentypusWeight χ D v : ℂ) • (f ∣[k] rightCosetRep D v) τ := by
  simp [twistedHeckeSlashSum]

/-- *At the trivial character the twisted slash sum is the unweighted one*: every weight
{forward_lean}`nebentypusWeight 1 D v` is $`1`, so the sum is {name}`heckeSlashSum` over the same
representatives. -/
@[simp]
lemma twistedHeckeSlashSum_eq_heckeSlashSum (f : ℍ → ℂ) :
    twistedHeckeSlashSum k (1 : (ZMod N)ˣ →* ℂˣ) D f = heckeSlashSum k D f := by
  simp [twistedHeckeSlashSum_def, heckeSlashSum_def, nebentypusWeight_def]

/-- The twisted slash sum is additive in {lean}`f`. -/
@[simp]
lemma twistedHeckeSlashSum_add (f g : ℍ → ℂ) : twistedHeckeSlashSum k χ D (f + g) =
    twistedHeckeSlashSum k χ D f + twistedHeckeSlashSum k χ D g := by
  simp [twistedHeckeSlashSum, smul_add, Finset.sum_add_distrib]

/-- The twisted slash sum kills the zero function. -/
@[simp]
lemma twistedHeckeSlashSum_zero : twistedHeckeSlashSum k χ D 0 = 0 := by
  rw [twistedHeckeSlashSum]
  exact Finset.sum_eq_zero fun v _ ↦ by rw [SlashAction.zero_slash k (rightCosetRep D v), smul_zero]

/-- *The twisted slash sum is homogeneous in {lean}`f`.* With {name}`twistedHeckeSlashSum_add` this
gives $`\mathbb{C}`-linearity.

The positivity the scalar needs to pass through the slash is
{name}`det_rightCosetRep_pos_of_delta0`, which holds outright at this level, so no hypothesis is
asked of the caller.

Stated for a complex scalar only, where {name}`heckeSlashSum_smul` admits any $`\alpha` acting on
$`\mathbb{C}` through the scalar tower. The weights here are complex, so such an $`\alpha`-scalar
would additionally have to commute past them — {forward_lean}`∀ [SMul α ℂ], SMulCommClass ℂ α ℂ`
does not follow from {forward_lean}`DistribSMul α ℂ` plus
{forward_lean}`∀ [SMul α ℂ], IsScalarTower α ℂ ℂ` — and
$`\mathbb{C}` is the field the character space is a module over, so nothing downstream asks for
more. -/
@[simp]
lemma twistedHeckeSlashSum_smul (c : ℂ) (f : ℍ → ℂ) :
    twistedHeckeSlashSum k χ D (c • f) = c • twistedHeckeSlashSum k χ D f := by
  rw [twistedHeckeSlashSum, twistedHeckeSlashSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ModularForm.rat_smul_slash_of_det_pos k (det_rightCosetRep_pos_of_delta0 D v) f c, smul_comm]

/-- *The twisted slash sum as a $`\mathbb{C}`-linear endomorphism of $`\mathbb{H} \to \mathbb{C}`.*
Bundling it as a {lean}`Module.End ℂ` is what lets a downstream construction consume the operator
directly, instead of re-bundling this map and re-proving its linearity; the two fields are exactly
{name}`twistedHeckeSlashSum_add` and {name}`twistedHeckeSlashSum_smul`.

⚠ This is an endomorphism of _all_ functions $`\mathbb{H} \to \mathbb{C}`, not of the character
space $`\operatorname{modFormCharSpace}(k, \chi)`. That the twisted sum is well defined on, and
preserves, that subspace is the pay-off of the weighting, and — as everywhere in this file — it is
not proved here. -/
noncomputable def twistedHeckeSlashSumEnd : Module.End ℂ (ℍ → ℂ) where
  toFun := twistedHeckeSlashSum k χ D
  map_add' := twistedHeckeSlashSum_add k χ D
  map_smul' c f := twistedHeckeSlashSum_smul k χ D c f

/-- The endomorphism is {name}`twistedHeckeSlashSum` on underlying functions. This characterises it
directly, without exposing the bundling. -/
@[simp] lemma coe_twistedHeckeSlashSumEnd :
    ⇑(twistedHeckeSlashSumEnd k χ D) = twistedHeckeSlashSum k χ D := (rfl)

end HeckeRing.GL2

end
