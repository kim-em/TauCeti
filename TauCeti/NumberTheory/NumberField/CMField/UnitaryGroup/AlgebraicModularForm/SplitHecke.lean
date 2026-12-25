/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Parahoric
import scripts.DocRoles

set_option doc.verso true

/-!
# Split Hecke operators on algebraic modular forms at class representatives

Let $`V` be a hermitian space with an adelic frame, $`\Gamma_{V,f}` its finite rational points, $`J`
a subgroup of $`G_f` and $`c` a family of representatives of the classes
$`\Gamma_{V,f} \backslash G_f / J`. Every point $`g \in G_f` factors, not uniquely, as
$`g = \gamma_f \cdot c(y) \cdot \eta`, with $`\gamma` a rational point, $`y` the class of $`g` and
$`\eta \in J` ({name}`TauCeti.FramedHermitianSpace.classRationalPart`), and a form $`\varphi` of
level $`(J, 1)` (that is, $`J`-invariant with trivial character) has
$`\varphi(g) = \rho(\gamma_{\infty}) \varphi(c(y))`.

At a split place $`w`, write $`T_{w,j}` for the Hecke operator of
$`\operatorname{GL}_n(\mathcal{O}_w) \eta_j \operatorname{GL}_n(\mathcal{O}_w)`,
$`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n-j})` for a uniformizer $`\pi`. An *edge* $`(x, b)` is
a class $`x` and a member $`b` of a coset system $`t` of this double coset chosen for $`x`; its
point is $`c(x) \cdot \iota_w(t(b))`. The *origin* of the edge is the class of that point, and a
chosen factorisation of the point gives a *rational part* $`\gamma_{x,b}` and a *level part*
$`\eta_{x,b} \in J`. If $`J` contains $`K_w = \iota_w(\operatorname{GL}_n(\mathcal{O}_w))`, then for
a form $`\varphi` of level $`(J, 1)`,
$`(T_{w,j}(\varphi))(c(x)) = \Sigma_b(\gamma_{x,b}) \cdot \varphi(c(\operatorname{origin}(x, b)))`,
with $`\gamma_{x,b}` acting in the weight.

If moreover $`c(x)` is integral at $`w`, the parahoric cosets $`b` of
$`\operatorname{GL}_n(\mathcal{O}_w)` with integral representatives $`\beta_b` give the coset system
$`t(b) = c(x)_w^{-1} \beta_b \eta_j`: the point of $`(x, b)` is $`c(x)` with its component at $`w`
replaced by $`\beta_b \eta_j` (and the component at $`\operatorname{conj}(w)` accordingly). If $`J`
and the representative $`c(\operatorname{origin}(x, b))` are integral at $`w`, then
$`(\gamma_{x,b})_w^{-1} \beta_b \eta_j` is integral at $`w`, that is
$`\gamma_{x,b}^{-1} = g \eta_j^{-1} \beta_b^{-1}` at $`w` with
$`g \in \operatorname{GL}_n(\mathcal{O}_w)`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.splitEdgeOrigin`,
  {forward}`TauCeti.FramedHermitianSpace.splitEdgeRationalPart`,
  {forward}`TauCeti.FramedHermitianSpace.splitEdgeLevelPart`: the origin and chosen rational and
  level parts of an edge, characterised by
  {forward (full := TauCeti.FramedHermitianSpace.splitEdgeOrigin_def)}`splitEdgeOrigin_def`,
  {forward (full := TauCeti.FramedHermitianSpace.splitEdgeRationalPart_def)}`splitEdgeRationalPart_def`,
  {forward (full := TauCeti.FramedHermitianSpace.splitEdgeLevelPart_def)}`splitEdgeLevelPart_def`
  and
  {forward (full := TauCeti.FramedHermitianSpace.rep_mul_ofSplitPlace_eq)}`rep_mul_ofSplitPlace_eq`.
* {forward}`TauCeti.FramedHermitianSpace.splitEdgeOriginChange`: the change of basis
  $`g \in \operatorname{GL}_n(\mathcal{O}_w)` at the origin of an edge, characterised by
  {forward (full := TauCeti.FramedHermitianSpace.map_splitEdgeOriginChange)}`map_splitEdgeOriginChange`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum`: the Hecke operator
  at a representative is the sum over the edges into it, for any coset system.
* {forward}`TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum_parahoric`: the same
  sum over the parahoric cosets, with the points obtained by replacing the component at $`w`.
* {forward}`TauCeti.FramedHermitianSpace.proj_splitEdgeRationalPart_inv_mul_mem`: the rational part
  of an edge differs from the component at $`w` of its point by a matrix integral at $`w`.

## Attribution

The statements follow the source's lemma on the split Hecke operator applied to a representative and
the structure of Hecke edges (with its fields for the basis change at the origin and for the inverse
of the rational part) in [grh/src/New/UpperBound/Divisibility/HeckeEdges.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/HeckeEdges.lean) of grh-lean (revision
72fead1, Copyright 2026 Anthropic, PBC, released under the Apache 2.0 license). The proofs here are
independent. There the representatives are integral at every place above a prime and the level is
contained in $`K_0`; here only integrality at $`w` is assumed.
-/

public section
noncomputable section

open IsDedekindDomain HeckeRing.GLn IsLocalRing Matrix NumberField Representation
  TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti

namespace FramedHermitianSpace

/-! ### Edges of a split Hecke operator -/

section Edge

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  (J : Subgroup (finiteAdelicUnitaryGroup E ι))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (J : Set (finiteAdelicUnitaryGroup E ι)) → finiteAdelicUnitaryGroup E ι)
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  (x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (J : Set (finiteAdelicUnitaryGroup E ι))) {β : Type*} (t : β → GL ι (w.adicCompletion E))
  (b : β)

/-- The *origin* of the edge $`(x, b)`: the class of its point $`c(x) \cdot \iota_w(t(b))`. -/
def splitEdgeOrigin :
    DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (J : Set (finiteAdelicUnitaryGroup E ι)) :=
  DoubleCoset.mk V.finiteRationalPoints J (c x * ofSplitPlace E ι w hw (t b))

theorem splitEdgeOrigin_def : V.splitEdgeOrigin J c hw x t b =
    DoubleCoset.mk V.finiteRationalPoints J (c x * ofSplitPlace E ι w hw (t b)) :=
  (rfl)

/-- A chosen *rational part* $`\gamma_{x,b}` of the edge $`(x, b)`: the {name}`classRationalPart` of
its point. -/
def splitEdgeRationalPart : unitaryGroupOf V.gram :=
  V.classRationalPart J hc (c x * ofSplitPlace E ι w hw (t b))

theorem splitEdgeRationalPart_def : V.splitEdgeRationalPart J c hc hw x t b =
    V.classRationalPart J hc (c x * ofSplitPlace E ι w hw (t b)) :=
  (rfl)

/-- A chosen *level part* $`\eta_{x,b} \in J` of the edge $`(x, b)`: the {name}`classLevelPart` of
its point. -/
def splitEdgeLevelPart : J :=
  V.classLevelPart J hc (c x * ofSplitPlace E ι w hw (t b))

theorem splitEdgeLevelPart_def : V.splitEdgeLevelPart J c hc hw x t b =
    V.classLevelPart J hc (c x * ofSplitPlace E ι w hw (t b)) :=
  (rfl)

/-- The point of an edge is $`\gamma_{x,b} \cdot c(\operatorname{origin}(x, b)) \cdot \eta_{x,b}`.
-/
theorem rep_mul_ofSplitPlace_eq :
    c x * ofSplitPlace E ι w hw (t b) =
      V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b) *
        c (V.splitEdgeOrigin J c hw x t b) * V.splitEdgeLevelPart J c hc hw x t b :=
  (V.finiteRationalEmbedding_classRationalPart_mul_rep_mul J hc _).symm

/-- *The rational part at {lean}`w`.* If {lean}`J` and the representative
$`c(\operatorname{origin}(x, b))` of the origin are integral at {lean}`w`, then
$`\gamma_{x,b}^{-1} \cdot c(x)_w \cdot t(b)` is integral at {lean}`w`: the rational part of an edge
is the component at {lean}`w` of its point up to right multiplication by
$`\operatorname{GL}_n(\mathcal{O}_w)`. For the coset systems of
{forward}`splitHeckeOperator_apply_rep_eq_finsum_parahoric`, $`c(x)_w \cdot t(b) = \beta_b \eta_j`.
-/
theorem proj_splitEdgeRationalPart_inv_mul_mem
    (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E ι {w})
    (hJw : J ≤ integralOn E ι {w}) :
    (proj E ι w (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b)))⁻¹ *
        (proj E ι w (c x) * t b) ∈
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  rw [← proj_ofSplitPlace_self hw (t b), ← map_mul, V.rep_mul_ofSplitPlace_eq J c hc hw x t b,
    map_mul, map_mul, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (mem_integralOn_iff.mp hco w rfl)
    (mem_integralOn_iff.mp (hJw (V.splitEdgeLevelPart J c hc hw x t b).property) w rfl)

/-- The *change of basis at the origin* of the edge $`(x, b)`, for a level {lean}`J` and a
representative $`c(\operatorname{origin}(x, b))` of the origin that are integral at {lean}`w`: the
matrix in $`\operatorname{GL}_n(\mathcal{O}_w)` by which the rational part of the edge differs from
the component at {lean}`w` of its point. -/
def splitEdgeOriginChange (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E ι {w})
    (hJw : J ≤ integralOn E ι {w}) : GL ι (w.adicCompletionIntegers E) :=
  (MonoidHom.mem_range.mp (V.proj_splitEdgeRationalPart_inv_mul_mem J c hc hw x t b hco hJw)).choose

/-- The change of basis at the origin of the edge $`(x, b)` is
$`\gamma_{x,b}^{-1} \cdot c(x)_w \cdot t(b)`. -/
theorem map_splitEdgeOriginChange
    (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E ι {w})
    (hJw : J ≤ integralOn E ι {w}) :
    GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
        (V.splitEdgeOriginChange J c hc hw x t b hco hJw) =
      (proj E ι w (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b)))⁻¹ *
        (proj E ι w (c x) * t b) :=
  (MonoidHom.mem_range.mp
    (V.proj_splitEdgeRationalPart_inv_mul_mem J c hc hw x t b hco hJw)).choose_spec

end Edge

/-! ### The split Hecke operator at a class representative -/

section Hecke

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {A W : Type*} [CommSemiring A]
  [AddCommMonoid W] [Module A W] {n : ℕ} {s : Fin n → ℤˣ} (V : FramedHermitianSpace E s)
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) {β : Type*}
  (t : β → GL (Fin n) (w.adicCompletion E))

/-- *The split Hecke operator at a class representative.* Let {lean}`J` contain $`K_w`, let
{lean}`x` be a class and let {lean}`t` be a coset system of
$`\operatorname{GL}_n(\mathcal{O}_w) \eta_j \operatorname{GL}_n(\mathcal{O}_w)`,
$`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n-j})` for a uniformizer {lean}`π`. For a form {lean}`φ`
of level $`(J, 1)`,
$`(T_{w,j}(\varphi))(c(x)) = \Sigma_b(\gamma_{x,b}) \cdot \varphi(c(\operatorname{origin}(x, b)))`.
-/
theorem splitHeckeOperator_apply_rep_eq_finsum {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} {x : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))}
    (ht : Subgroup.IsCosetSystem
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (minusculeDiag π n j) t)
    (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) :
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ).val
        (c x) =
      ∑ᶠ b, V.coefficientRep ρ (V.splitEdgeRationalPart J c hc hw x t b)
        (φ.val (c (V.splitEdgeOrigin J c hw x t b))) := by
  have hsph := weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le hw hJ
    (Submodule.mem_inf.mp (V.algebraicModularFormsOfLevel_def ρ ▸ hφ)).2
  obtain ⟨e, -⟩ := ht.exists_equiv (Subgroup.isCosetSystem_out_mul _ _ _)
  have : Fintype β := @Fintype.ofFinite _ (Finite.of_equiv _ e.symm)
  rw [splitHeckeOperator_apply_eq_finsum_of_isCosetSystem hw hϖ hπ ht hsph,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coe_coind_apply]
  exact V.apply_eq_coefficientRep_classRationalPart ρ J hc hφ _

/-- *The split Hecke operator at a class representative, over parahoric cosets.* Let {lean}`J`
contain $`K_w`, let the representative $`c(x)` be integral at {lean}`w`, let {lean}`π` be a
uniformizer, and let $`\beta_b` be integral representatives of the cosets $`b` of the two-block
parahoric subgroup of $`\operatorname{GL}_n(\mathcal{O}_w)`. The point of the edge $`(x, b)`, for
the coset system $`t(b) = c(x)_w^{-1} \beta_b \eta_j`, is $`c(x)` with its component at {lean}`w`
replaced by $`\beta_b \eta_j` ({name}`TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlace_self`), and
for a form {lean}`φ` of level $`(J, 1)`,
$`(T_{w,j}(\varphi))(c(x)) = \Sigma_b(\gamma_{x,b}) \cdot \varphi(c(\operatorname{origin}(x, b)))`.
-/
theorem splitHeckeOperator_apply_rep_eq_finsum_parahoric {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (g : GL (Fin n) (w.adicCompletionIntegers E) ⧸
      parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E)) →
        GL (Fin n) (w.adicCompletionIntegers E)) (hg : ∀ q, QuotientGroup.mk (g q) = q)
    {x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))} (hcw : c x ∈ integralOn E (Fin n) {w})
    (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) :
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ).val
        (c x) =
      ∑ᶠ b, V.coefficientRep ρ (V.splitEdgeRationalPart J c hc hw x (fun b ↦
          (proj E (Fin n) w (c x))⁻¹ *
            (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) b)
        (φ.val (c (V.splitEdgeOrigin J c hw x (fun b ↦ (proj E (Fin n) w (c x))⁻¹ *
          (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) b))) := by
  refine V.splitHeckeOperator_apply_rep_eq_finsum ρ J c hc hw _ hϖ hπ ?_ hJ hφ
  -- Left translation by `c(x)_w⁻¹ ∈ GL_n(𝒪_w)` permutes the cosets of the double coset.
  have hd : (proj E (Fin n) w (c x))⁻¹ ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    inv_mem (mem_integralOn_iff.mp hcw w rfl)
  refine (Subgroup.isCosetSystem_congr_of_mem ?_).mp <|
    Subgroup.IsCosetSystem.mul_left_of_mem_normalizer (Subgroup.le_normalizer hd)
      (isCosetSystem_minusculeDiag_of_parahoric hϖ hπ hg)
  exact DoubleCoset.mem_doubleCoset.mpr ⟨_, hd, 1, one_mem _, (mul_one _).symm⟩

end Hecke

end FramedHermitianSpace

end TauCeti
