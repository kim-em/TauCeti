/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted slash sum preserves the character space

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Basic` defines
{forward_lean (ns := HeckeRing.GL2)}`twistedHeckeSlashSum`, weighting each summand of a double-coset
sum by {forward_lean (ns := HeckeRing.GL2)}`delta0NebentypusChar χ` of its own representative, and
says twice over that the point of the weighting is left unproved: the sum is meant to be well
defined on, and to preserve, the $`\chi`-invariant functions.
{module}`TauCeti.NumberTheory.ModularForms.DiamondOperators` names that subspace,
{name (full := TauCeti.functionCharSpace)}`functionCharSpace`, and
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Ring` repeats the omission
for the $`\mathbb{Z}`-linear extension. This file proves the invariance one double coset at a time:
the twisted slash sum of a single double coset preserves
{name (full := TauCeti.functionCharSpace)}`functionCharSpace`
({forward (full := HeckeRing.GL2.twistedHeckeSlashSum_mem_functionCharSpace)}`twistedHeckeSlashSum_mem_functionCharSpace`)
and so restricts to it
({forward (full := HeckeRing.GL2.twistedHeckeSlashSumCharEnd)}`twistedHeckeSlashSumCharEnd`). The
$`\mathbb{Z}`-linear extension of that restriction over the Hecke ring is
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CharRing")}`HeckeRing.GL2.twistedHeckeSlashRingCharLinearMap`,
in {module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CharRing`.

## Why the weights are exactly right

The whole proof rests on one observation. Write
$`\chi' = \operatorname{delta0NebentypusChar}(N, \chi)`, a monoid hom on $`\Delta_0(N)`, and read
the summands of the twisted sum as the _weighted slash_ $`\chi' x \cdot (f \mid[k] x)` at
$`x \in \Delta_0(N)`. For $`f` in the character space and $`\gamma \in \Gamma_0(N)` this quantity is
unchanged when $`x` is multiplied on the left by $`\gamma`: slashing by $`\gamma` scales $`f` by the
nebentypus $`\chi (d_{\gamma})`, while the weight picks up $`\chi' \gamma`, and
{name (full := HeckeRing.GL2.Delta0UpperUnit_mapGL)}`Delta0UpperUnit_mapGL` says the two are
mutually inverse. So the weighted slash is a function of the right coset $`\Gamma_0(N) x` alone —
which is precisely the representative-independence the unweighted
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` lacks on a $`\chi`-eigenfunction, and the reason
the character has to enter as $`\chi'` rather than as $`\chi \circ \operatorname{Gamma0Map}`.

Granted that, the argument is Shimura's Proposition 3.37 unchanged, exactly as in
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance`: right multiplication by $`\gamma`
permutes the right cosets, the permutation is {name}`MulAction.toPerm` at $`\gamma^{-1}`, and the
only new bookkeeping is that a _right_ factor of $`\gamma` scales the weight by
$`\chi (d_{\gamma})`, which comes back out of the sum as the eigenvalue the conclusion asserts.

## Main results

* {forward}`HeckeRing.GL2.delta0NebentypusChar_smul_slash_mapGL_mul`: the weighted slash absorbs a
  left factor from $`\Gamma_0(N)`.
* {forward}`HeckeRing.GL2.mul_inv_mem_Delta0`: the unnormalised representatives $`\delta h^{-1}` lie
  in $`\Delta_0(N)`.
* {forward}`HeckeRing.GL2.delta0NebentypusChar_smul_slash_eq_nebentypusWeight_smul_slash`: an
  unnormalised representative carries the same weighted slash as the chosen one.
* {forward}`HeckeRing.GL2.twistedHeckeSlashSum_mem_functionCharSpace`: *the twisted slash sum of a
  $`\chi`-invariant function is $`\chi`-invariant.*
* {forward}`HeckeRing.GL2.twistedHeckeSlashSumCharEnd`,
  {forward}`HeckeRing.GL2.coe_twistedHeckeSlashSumCharEnd`: the operator restricted to that
  invariant subspace, which is the carrier the composition results of
  {module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Composition` state their
  multiplicativity on.

## Provenance

Adapted from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean][TwistedHeckeRing], Chris Birkbeck,
Apache-2.0, {url}`https://github.com/CBirkbeck/AINTLIB` @
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]), whose
main invariance theorem (line 457) is the theorem below, with
the per-summand lemma (line 319) and the weight-transformation lemma (line 391)
its per-summand and weight-transformation steps — which are, respectively, the private
{forward}`HeckeRing.GL2.nebentypusWeight_smul_slash_slash_eq_char_smul` and
{forward}`HeckeRing.GL2.nebentypusWeight_eq_char_mul_delta0NebentypusChar` here.

Only the statements are taken. The source reaches them through some 210 lines of
adjugate-and-correction plumbing — a $`\Gamma_0(N)`-correction element, an adjugate decomposition
lemma, a triple construction in $`\Delta_0(N)`, a slash-by-adjugate lemma, a left-factor lemma for
that triple, a summand-permutation lemma and their helpers — which stands in for a substrate this
repository already has in stronger form: the permutation argument of
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance` at an arbitrary Hecke triple, the
per-summand step
{name (full := HeckeRing.GL2.slash_rightCosetRep_of_mem)}`slash_rightCosetRep_of_mem` of
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Reindex`, and above all
{forward_lean (ns := HeckeRing.GL2)}`Delta0UpperUnit` as a {name}`MonoidHom`, which makes the
multiplicativity the source proves by hand (a multiplicativity lemma for the upper unit, one for the
integral matrix) free here. None of that plumbing is transcribed, and the source's own the
weight-transformation lemma is re-derived from that {name}`MonoidHom` structure rather than ported.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5 (Hecke operators with nebentypus), and §3.4, Proposition 3.37 for the
  permutation argument.

[TwistedHeckeRing]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset TauCeti
  HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N : ℕ} (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)

/-- *The weighted slash absorbs a left factor from $`\Gamma_0(N)`.* For {lean}`f` in the character
space, $`\gamma \in \Gamma_0(N)` and $`x \in \Delta_0(N)`,
$`\chi'(\gamma x) \cdot (f \mid[k] \gamma x) = \chi'(x) \cdot (f \mid[k] x)`, where
$`\chi' = \operatorname{delta0NebentypusChar}(N, \chi)`.

This is the reason the twisting works: the weighted slash depends only on the right coset
$`\Gamma_0(N) x`, so the summands of {name}`twistedHeckeSlashSum` do not see the representative the
definition chooses, even though {lean}`f` is merely a {lean}`χ`-eigenfunction and not invariant. The
two factors that cancel are the eigenvalue $`\chi (d_{\gamma})` the slash picks up and the weight
$`\chi' \gamma`, which {name}`Delta0UpperUnit_mapGL` makes its inverse.

The product is taken as a separate variable {lean}`y` with {lean}`hxy` naming it, rather than
written into the statement, so that a caller which has the factorisation in hand does not have to
rewrite inside the $`\Delta_0(N)`-membership proof the character carries as data. -/
lemma delta0NebentypusChar_smul_slash_mapGL_mul (f : ℍ → ℂ) (hf : f ∈ functionCharSpace k χ)
    (γ : ↥(Gamma0 N)) {x y : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N) (hy : y ∈ Delta0 N)
    (hxy : y = (mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ) * x) :
    (delta0NebentypusChar N χ ⟨y, hy⟩ : ℂ) • (f ∣[k] y) =
      (delta0NebentypusChar N χ ⟨x, hx⟩ : ℂ) • (f ∣[k] x) := by
  subst hxy
  -- The weight of the product splits, and on `Γ₀(N)` the twisting character inverts `Gamma0Map`.
  have hweight : (delta0NebentypusChar N χ
      ⟨(mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ) * x, hy⟩ : ℂ) =
      (↑(χ ((Gamma0Map N).toHomUnits γ)) : ℂ)⁻¹ * (delta0NebentypusChar N χ ⟨x, hx⟩ : ℂ) := by
    rw [show (⟨(mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ) * x, hy⟩ : Delta0 N) =
        ⟨_, mapGL_mem_Delta0 N γ⟩ * ⟨x, hx⟩ from rfl,
      map_mul, Units.val_mul, delta0NebentypusChar_mapGL, Units.val_inv_eq_inv_val]
  -- Slashing by `γ` scales `f` by the nebentypus, and the scalar passes back out through `x`:
  -- every element of `Δ₀(N)` is an integral matrix of positive determinant.
  rw [hweight, SlashAction.slash_mul, ModularForm.rat_slash_mapGL,
    (mem_functionCharSpace_iff k χ f).mp hf γ,
    ModularForm.rat_smul_slash_of_det_pos k (posDetInt_le_glpos 2 (Delta0_le_posDetInt N hx)) f _,
    smul_smul, mul_comm, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]

variable (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))

/-- The unnormalised representatives $`\delta h^{-1}`, for {lean}`h` anywhere in $`\Gamma_0(N)`, lie
in $`\Delta_0(N)`. This is {name}`rightCosetRep_mem_Delta0` with the chosen representative $`\tau_v`
replaced by an arbitrary {lean}`h`, which is the generality the reindexing step below needs; that
lemma is the case $`h = \tau_v`. -/
lemma mul_inv_mem_Delta0 {h : GL (Fin 2) ℚ} (hh : h ∈ (Gamma0 N).map (mapGL ℚ)) :
    (D.out : GL (Fin 2) ℚ) * h⁻¹ ∈ Delta0 N :=
  mul_mem D.out.property (Gamma0Image_le_Delta0 N (by
    rw [Subgroup.mem_toSubmonoid, Gamma0Image_def]
    exact inv_mem hh))

/-- The chosen representative $`\tau_v` with any {lean}`g` attached on the right is
$`\delta (g^{-1} \tau_v)^{-1}`. Pure group algebra: no hypothesis on {lean}`g` is used, and at
$`g \in \Gamma_0(N)` the right-hand side is the unnormalised representative of the class
$`g^{-1} \cdot v`. -/
private lemma rightCosetRep_mul_eq_mul_inv (g : GL (Fin 2) ℚ)
    (v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹) :
    rightCosetRep D v * g = (D.out : GL (Fin 2) ℚ) * (g⁻¹ * (v.out : GL (Fin 2) ℚ))⁻¹ := by
  rw [rightCosetRep_def]
  group

/-- *A right factor from $`\Gamma_0(N)` scales the weight by $`\chi (d_{\gamma})^{-1}`.* By
{name}`rightCosetRep_mul_eq_mul_inv` the unnormalised representative of $`\gamma^{-1} \cdot v` is
$`\tau_v \gamma`, so its weight is $`W_v` divided by $`\chi (d_{\gamma})`:
{name}`delta0NebentypusChar` is multiplicative, and {name}`delta0NebentypusChar_mapGL` inverts the
nebentypus on $`\Gamma_0(N)`.

This is the weight-transformation lemma of the source. -/
private lemma nebentypusWeight_eq_char_mul_delta0NebentypusChar (γ : ↥(Gamma0 N))
    (v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹) :
    (nebentypusWeight χ D v : ℂ) = (↑(χ ((Gamma0Map N).toHomUnits γ)) : ℂ) *
      (delta0NebentypusChar N χ ⟨(D.out : GL (Fin 2) ℚ) *
        ((mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ)⁻¹ * (v.out : GL (Fin 2) ℚ))⁻¹,
        mul_inv_mem_Delta0 D
          (mul_mem (inv_mem (Subgroup.apply_coe_mem_map (mapGL ℚ) (Gamma0 N) γ)) v.out.property)⟩ :
        ℂ) := by
  -- `delta0NebentypusChar` is a `MonoidHom` on the subtype `Δ₀(N)`, so reaching `map_mul` needs
  -- the factorisation as an equality of *subtype* elements, not of matrices: the two sides carry
  -- different membership proofs, which `rw` on the carrier alone cannot reconcile. `Subtype.ext`
  -- discharges the proof field and leaves exactly `rightCosetRep_mul_eq_mul_inv`.
  have hfactor : (⟨(D.out : GL (Fin 2) ℚ) *
        ((mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ)⁻¹ * (v.out : GL (Fin 2) ℚ))⁻¹,
      mul_inv_mem_Delta0 D
        (mul_mem (inv_mem (Subgroup.apply_coe_mem_map (mapGL ℚ) (Gamma0 N) γ)) v.out.property)⟩ :
      Delta0 N) =
      ⟨rightCosetRep D v, rightCosetRep_mem_Delta0 D v⟩ * ⟨_, mapGL_mem_Delta0 N γ⟩ :=
    Subtype.ext (rightCosetRep_mul_eq_mul_inv D (mapGL ℚ (γ : SL(2, ℤ))) v).symm
  rw [hfactor, map_mul, Units.val_mul, delta0NebentypusChar_mapGL, Units.val_inv_eq_inv_val,
    nebentypusWeight_def]
  field_simp

/-- *An unnormalised representative carries the same weighted slash as the chosen one.* If {lean}`h`
in $`\Gamma_0(N)` has class {lean}`w`, then the weighted slash at $`\delta h^{-1}` is the
{lean}`w`-th summand of {name}`twistedHeckeSlashSum`.

This is the twisted counterpart of {name}`slash_rightCosetRep_of_mem_right` in
{Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Reindex`: there the _unweighted_
slash is unchanged because {lean}`f` is $`\Gamma_0(N)`-invariant, here the weight supplies exactly
the character factor that invariance would otherwise have given. The two representatives differ on
the left by $`\delta (h^{-1} \tau_w) \delta^{-1}`, which {name}`conj_mem_of_mk_eq` puts in
$`\Gamma_0(N)`, so {name}`delta0NebentypusChar_smul_slash_mapGL_mul` applies.

The class is taken as a variable {lean}`w` named by {lean}`hcls`, rather than written as
{lean}`⟦h⟧`, because that is how the reindexing consumes it: there {lean}`w` arrives as
$`g^{-1} \cdot v` and {lean}`hcls` is {name}`MulAction.Quotient.mk_smul_out`. -/
lemma delta0NebentypusChar_smul_slash_eq_nebentypusWeight_smul_slash (f : ℍ → ℂ)
    (hf : f ∈ functionCharSpace k χ) {h : GL (Fin 2) ℚ} (hh : h ∈ (Gamma0 N).map (mapGL ℚ))
    {w : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹}
    (hcls : (⟦⟨h, hh⟩⟧ : DecompQuotient ((Gamma0 N).map (mapGL ℚ))
      ((Gamma0 N).map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹) = w) :
    (delta0NebentypusChar N χ ⟨(D.out : GL (Fin 2) ℚ) * h⁻¹, mul_inv_mem_Delta0 D hh⟩ : ℂ) •
        (f ∣[k] ((D.out : GL (Fin 2) ℚ) * h⁻¹)) =
      (nebentypusWeight χ D w : ℂ) • (f ∣[k] rightCosetRep D w) := by
  subst hcls
  rw [nebentypusWeight_def]
  -- `h` and the chosen `τ_w` have the same class, so `δ (h⁻¹ τ_w) δ⁻¹` lies in `Γ₀(N)`; name an
  -- integral witness for it, since the absorption lemma is stated at `mapGL ℚ`.
  have hX : (D.out : GL (Fin 2) ℚ) * (h⁻¹ *
      (((⟦⟨h, hh⟩⟧ : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
        (D.out : GL (Fin 2) ℚ)⁻¹).out : ↥((Gamma0 N).map (mapGL ℚ))) : GL (Fin 2) ℚ)) *
      (D.out : GL (Fin 2) ℚ)⁻¹ ∈ (Gamma0 N).map (mapGL ℚ) := by
    -- `simpa` is wrong here: it rewrites the `Subgroup.map` membership into an existential and
    -- then cannot match. Only `inv_inv` is needed, and the class must be pinned explicitly or the
    -- `Quotient.out_eq` argument is left as a metavariable.
    have hconj := conj_mem_of_mk_eq ((D.out : GL (Fin 2) ℚ)⁻¹)
      (Quotient.out_eq (⟦⟨h, hh⟩⟧ : DecompQuotient ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)).symm
    rwa [inv_inv] at hconj
  obtain ⟨σ, hσ, hσX⟩ := Subgroup.mem_map.mp hX
  refine delta0NebentypusChar_smul_slash_mapGL_mul k χ f hf ⟨σ, hσ⟩
    (rightCosetRep_mem_Delta0 D _) (mul_inv_mem_Delta0 D hh) ?_
  rw [rightCosetRep_def,
    show (mapGL ℚ ((⟨σ, hσ⟩ : ↥(Gamma0 N)) : SL(2, ℤ)) : GL (Fin 2) ℚ) = mapGL ℚ σ from rfl, hσX]
  group

/-- *Slashing a weighted summand by {lean}`γ` gives $`\chi (d_{\gamma})` times the summand at
$`\gamma^{-1} \cdot v`.* The per-summand step of
{forward}`twistedHeckeSlashSum_mem_functionCharSpace`, and the per-summand lemma
of the source. -/
private lemma nebentypusWeight_smul_slash_slash_eq_char_smul (f : ℍ → ℂ)
    (hf : f ∈ functionCharSpace k χ) (γ : ↥(Gamma0 N))
    (v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹) :
    ((nebentypusWeight χ D v : ℂ) • (f ∣[k] rightCosetRep D v)) ∣[k]
        (mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ) =
      (↑(χ ((Gamma0Map N).toHomUnits γ)) : ℂ) •
        ((nebentypusWeight χ D ((⟨_, Subgroup.apply_coe_mem_map (mapGL ℚ) (Gamma0 N) γ⟩ :
            ↥((Gamma0 N).map (mapGL ℚ)))⁻¹ • v) : ℂ) •
          (f ∣[k] rightCosetRep D ((⟨_, Subgroup.apply_coe_mem_map (mapGL ℚ) (Gamma0 N) γ⟩ :
            ↥((Gamma0 N).map (mapGL ℚ)))⁻¹ • v))) := by
  have hh : ((mapGL ℚ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ)⁻¹ * (v.out : GL (Fin 2) ℚ)) ∈
      (Gamma0 N).map (mapGL ℚ) :=
    mul_mem (inv_mem (Subgroup.apply_coe_mem_map (mapGL ℚ) (Gamma0 N) γ)) v.out.property
  -- pull `γ` out of the slash on the right, rewrite the product of representatives as the
  -- unnormalised representative of `γ⁻¹ • v`, then take `χ (d_γ)` out of the weight
  rw [ModularForm.rat_smul_slash_of_det_pos k
      (posDetInt_le_glpos 2 (Delta0_le_posDetInt N (mapGL_mem_Delta0 N γ))) _ _,
    ← SlashAction.slash_mul, rightCosetRep_mul_eq_mul_inv D (mapGL ℚ (γ : SL(2, ℤ))) v,
    nebentypusWeight_eq_char_mul_delta0NebentypusChar χ D γ v, mul_smul]
  -- what remains is that the unnormalised representative has the same weighted slash as `τ`
  exact congrArg _ (delta0NebentypusChar_smul_slash_eq_nebentypusWeight_smul_slash k χ D f hf hh
    (MulAction.Quotient.mk_smul_out _ (⟨_, Subgroup.apply_coe_mem_map (mapGL ℚ) (Gamma0 N) γ⟩ :
      ↥((Gamma0 N).map (mapGL ℚ)))⁻¹ v))

variable [NeZero N]

attribute [local instance] fintypeDecompQuotientGamma0

/-- *The twisted slash sum of a {lean}`χ`-invariant function is {lean}`χ`-invariant.* This is the
pay-off of the weighting, which
{Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Basic` and
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Ring` both state
and defer: {lean}`twistedHeckeSlashSum k χ D` maps {lean}`functionCharSpace k χ` into itself, so the
twisted operators live on the character space where the unweighted {name}`heckeSlashSum` does not.

This is Shimura's Proposition 3.37 with the character carried through. Right multiplication by
$`\gamma` permutes the right cosets, exactly as in
{Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance`; what the weighting
adds is that a right factor of $`\gamma` multiplies a summand's weight by
$`\chi (d_{\gamma})^{-1}`. That eigenvalue is common to every summand, so it comes back out of the
sum, and it is what the conclusion asserts. -/
theorem twistedHeckeSlashSum_mem_functionCharSpace (f : ℍ → ℂ)
    (hf : f ∈ functionCharSpace k χ) :
    twistedHeckeSlashSum k χ D f ∈ functionCharSpace k χ := by
  -- Membership is the nebentypus relation, but `Submodule` membership does not present the `∀` to
  -- `intro` on its own.
  rw [mem_functionCharSpace_iff]
  intro γ
  rw [← ModularForm.rat_slash_mapGL, twistedHeckeSlashSum_def, SlashAction.sum_slash,
    Finset.smul_sum]
  -- right multiplication by `γ` permutes the right cosets; the permutation is `γ⁻¹` acting on
  -- the index, and the per-summand identity then matches the two sums term by term
  exact Fintype.sum_equiv
    (MulAction.toPerm (⟨_, Subgroup.apply_coe_mem_map (mapGL ℚ) (Gamma0 N) γ⟩ :
      ↥((Gamma0 N).map (mapGL ℚ)))⁻¹) _ _
    fun v ↦ by
      simpa only [MulAction.toPerm_apply] using
        nebentypusWeight_smul_slash_slash_eq_char_smul k χ D f hf γ v

/-- *The twisted slash sum as an endomorphism of the character space.*
{name}`twistedHeckeSlashSumEnd` is an endomorphism of _all_ of $`\mathbb{H} \to \mathbb{C}`, and its
own docstring records that this is the wrong carrier: the point of the weighting is that the twisted
sum preserves the {lean}`χ`-eigenspace. It does, by
{name}`twistedHeckeSlashSum_mem_functionCharSpace`, so it restricts — and on this carrier, unlike on
$`\mathbb{H} \to \mathbb{C}`, the operators multiply. -/
noncomputable def twistedHeckeSlashSumCharEnd
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))) :
    Module.End ℂ (functionCharSpace k χ) :=
  (twistedHeckeSlashSumEnd k χ D).restrict fun f hf ↦ by
    simpa using twistedHeckeSlashSum_mem_functionCharSpace k χ D f hf

/-- The restricted endomorphism is the twisted slash sum on underlying functions. -/
@[simp] lemma coe_twistedHeckeSlashSumCharEnd
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))
    (f : functionCharSpace k χ) :
    (twistedHeckeSlashSumCharEnd k χ D f : ℍ → ℂ) = twistedHeckeSlashSum k χ D f := by
  -- `twistedHeckeSlashSumEnd`'s body is sealed to this module, so the coercion is unfolded through
  -- its own interface lemma rather than by `rfl`.
  simp [twistedHeckeSlashSumCharEnd]

end HeckeRing.GL2

end
