/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Smooth.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic modular forms on a hermitian space with an adelic frame

Let $`E` be a CM field, $`V = (J, x)` a hermitian space with an adelic frame of signs $`s`
({name}`TauCeti.FramedHermitianSpace`), $`G_f` the finite adelic unitary group, $`G_{\infty}(s)` the
archimedean one and $`G(s) = G_{\infty}(s) \times G_f`. Let $`\rho` be a representation of
$`G_{\infty}(s)` on a module $`W` over a commutative semiring $`A`. The group $`U(J)(E^+)` of
rational points acts on $`W` through $`\gamma \mapsto \rho((x^{-1} \gamma x)_{\infty})`, the
*coefficient representation* ({forward}`TauCeti.FramedHermitianSpace.coefficientRep`).

An *algebraic modular form* of coefficients $`\rho` on $`V` is a function $`\varphi : G_f \to W`
with $`\varphi(\gamma_f g) = \rho(\gamma_{\infty}) \varphi(g)` for every rational point
$`\gamma \in \Gamma_V`, with components $`\gamma_{\infty}` and $`\gamma_f`, and every $`g \in G_f`,
whose stabilizer under right translation is open. The functions satisfying the first condition form
Mathlib's representation {name}`Representation.coind` of $`G_f` coinduced from the coefficient
representation along $`\gamma \mapsto (x^{-1} \gamma x)_f`, on which $`G_f` acts by right
translation, and the algebraic modular forms are its smooth vectors
({forward}`TauCeti.FramedHermitianSpace.algebraicModularForms`). For a subgroup $`K` of $`G_f` and a
character $`\chi` of $`K`, the forms of level $`(K, \chi)` are those with
$`\varphi(g k) = \chi(k) \varphi(g)`.

For a definite space ($`s = (1, \ldots, 1)`), $`G_{\infty}(s) = U(n)^{\Phi}` is compact, and with
$`\rho` the algebraic representation of a weight $`(\kappa, e)` read through the conjugate
embeddings, these are the algebraic modular forms of Gross: at a fixed level $`K`, the functions of
Gross's rational model $`F(\gamma g) = \rho(\gamma) F(g)`, $`F(g k) = F(g)`, for the unitary group
of $`(E^n, h_J)` over $`E^+`. The definitions here make sense for every sign vector and every
coefficient representation.

For a linear form $`L` on $`W`, the function $`\varphi_L(z, g) = L(\rho(z)^{-1} \varphi(g))` on
$`G(s)` ({forward}`Representation.adelicFunction`) is left invariant under $`\Gamma_V`, right
invariant under the stabilizer of $`\varphi`, and continuous when $`\varphi` is a form and the
matrix coefficients $`z \mapsto L(\rho(z) w)` are continuous. It recovers $`L(\varphi(g))` through
$`\varphi_L(1, g) = L(\varphi(g))`, so the $`\varphi_L` for all $`L` determine $`\varphi` when $`W`
is projective. This is how algebraic modular forms are compared with automorphic functions on
$`G(s)`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.coefficientRep` V ρ: the representation
  $`\gamma \mapsto \rho((x^{-1} \gamma x)_{\infty})` of $`U(J)(E^+)`.
* {forward}`TauCeti.FramedHermitianSpace.algebraicModularForms` V ρ: the algebraic modular forms,
  the subrepresentation of smooth vectors of the coinduced representation of $`G_f`.
* {forward}`TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel` V ρ K χ: the forms of level
  $`(K, \chi)`.
* {forward}`Representation.adelicFunction` ρ L: the linear map $`\varphi \mapsto \varphi_L`.
* {forward}`TauCeti.FramedHermitianSpace.classRationalPart`,
  {forward}`TauCeti.FramedHermitianSpace.classLevelPart`: for a level subgroup $`J` of $`G_f` (the
  variable $`J` of the code, not the hermitian form of $`V`) and representatives $`c` of the classes
  $`\Gamma_{V,f} \backslash G_f / J`, a chosen factorisation $`g = \gamma_f \cdot c(y) \cdot \eta`
  of a point $`g` of class $`y`, with $`\gamma` rational and $`\eta \in J`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.mem_coindV_finiteRationalEmbedding_iff`: the coinduced
  functions are the $`\varphi` with $`\varphi(\gamma_f g) = \rho(\gamma_{\infty}) \varphi(g)` for
  $`\gamma \in \Gamma_V`.
* {forward}`TauCeti.FramedHermitianSpace.mem_algebraicModularForms_iff`: a coinduced function is a
  form exactly when it is invariant under right translation by an open subgroup of $`G_f`, and
  {forward}`TauCeti.FramedHermitianSpace.mem_algebraicModularForms_iff_exists_isUnitaryLevel`:
  exactly when it has some level $`K \subseteq K_0` with trivial character.
* {forward}`TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_one_of_isOpen`: for an open
  $`K`, the forms of level $`(K, 1)` are all the $`K`-invariant coinduced functions.
* {forward}`Representation.adelicFunction_rationalPoint_mul`,
  {forward}`Representation.adelicFunction_mul_ofFinite`,
  {forward}`Representation.adelicFunction_mul_ofInfinite`,
  {forward}`Representation.continuous_adelicFunction`,
  {forward}`Representation.forall_adelicFunction_eq_iff`: the properties of $`\varphi_L`.
* {forward}`TauCeti.FramedHermitianSpace.apply_eq_coefficientRep_classRationalPart`: for a level
  subgroup $`J` of $`G_f`, as above, a form of level $`(J, 1)` satisfies
  $`\varphi(g) = \rho(\gamma_{\infty}) \varphi(c(y))`.

## References

* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), 61–93, §§2, 4.

## Attribution

The objects defined here, the coefficient representation, the algebraic modular forms with their
action of $`G_f`, and the function $`\varphi_L`, follow New.Space.weightRep, New.AlgForm,
New.algFormRep and New.ofAlgForm in
[src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean)
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the
formalization here, through coinduced representations and their smooth vectors, is independent of
that code.
-/

public section
noncomputable section

open Matrix NumberField Representation Topology

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)

/-! ### The coefficient representation -/

/-- The *coefficient representation* of a space $`V = (J, x)` with an adelic frame and a
representation {lean}`ρ` of $`G_{\infty}(s)`: the representation
$`\gamma \mapsto \rho((x^{-1} \gamma x)_{\infty})` of the rational points $`U(J)(E^+)`, through the
archimedean rational embedding. -/
def coefficientRep : Representation A (unitaryGroupOf V.gram) W :=
  ρ.comp V.infiniteRationalEmbedding

/-- The coefficient representation is $`\gamma \mapsto \rho((x^{-1} \gamma x)_{\infty})`. -/
@[simp]
theorem coefficientRep_apply (γ : unitaryGroupOf V.gram) :
    V.coefficientRep ρ γ = ρ (V.infiniteRationalEmbedding γ) :=
  (rfl)

/-- *The coinduced functions.* A function $`\varphi : G_f \to W` lies in the representation
coinduced from the coefficient representation along $`\gamma \mapsto (x^{-1} \gamma x)_f` exactly
when $`\varphi(\gamma_f g) = \rho(\gamma_{\infty}) \varphi(g)` for every rational point
$`\gamma \in \Gamma_V` and every $`g \in G_f`. -/
theorem mem_coindV_finiteRationalEmbedding_iff {φ : finiteAdelicUnitaryGroup E ι → W} :
    φ ∈ coindV V.finiteRationalEmbedding (V.coefficientRep ρ) ↔
      ∀ γ ∈ V.rationalPoints, ∀ g, φ (adelicUnitaryGroup.finitePart E s γ * g) =
        ρ (adelicUnitaryGroup.infinitePart E s γ) (φ g) := by
  simp only [mem_coindV, coefficientRep_apply, rationalPoints_def, MonoidHom.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, finitePart_rationalEmbedding,
    infinitePart_rationalEmbedding]

/-! ### Algebraic modular forms -/

/-- The *algebraic modular forms* of coefficients {lean}`ρ` on a space {lean}`V` with an adelic
frame: the functions $`\varphi : G_f \to W` with
$`\varphi(\gamma_f g) = \rho(\gamma_{\infty}) \varphi(g)` for every rational point
$`\gamma \in \Gamma_V` ({name}`mem_coindV_finiteRationalEmbedding_iff`), whose stabilizer under
right translation is open ({forward}`mem_algebraicModularForms_iff`). They are the smooth vectors of
the representation of $`G_f` coinduced from the coefficient representation along
$`\gamma \mapsto (x^{-1} \gamma x)_f`, a subrepresentation for the action of $`G_f` by right
translation. -/
def algebraicModularForms :
    Subrepresentation (coind V.finiteRationalEmbedding (V.coefficientRep ρ)) :=
  (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).smoothVectors

/-- The algebraic modular forms are the smooth vectors of the coinduced representation. -/
theorem algebraicModularForms_def :
    V.algebraicModularForms ρ =
      (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).smoothVectors :=
  (rfl)

/-- A coinduced function is an algebraic modular form exactly when the right-translation stabilizer
$`\{u \mid \forall g,\ \varphi(g u) = \varphi(g)\}` of its underlying function is open. -/
theorem mem_algebraicModularForms_iff_isOpen
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularForms ρ ↔
      IsOpen (rightTranslationStabilizer φ.val : Set (finiteAdelicUnitaryGroup E ι)) := by
  rw [algebraicModularForms, mem_smoothVectors_iff, stabilizer_coind_eq]

/-- A coinduced function is an algebraic modular form exactly when it is invariant under right
translation by some open subgroup of $`G_f`. -/
theorem mem_algebraicModularForms_iff
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularForms ρ ↔
      ∃ U : OpenSubgroup (finiteAdelicUnitaryGroup E ι), ∀ u ∈ U, ∀ g, φ.val (g * u) = φ.val g := by
  rw [algebraicModularForms, mem_smoothVectors_iff_exists_openSubgroup]
  simp only [stabilizer_coind_eq]
  exact exists_congr fun U ↦ ⟨fun h u hu ↦ mem_rightTranslationStabilizer.1 (h hu),
    fun h u hu ↦ mem_rightTranslationStabilizer.2 (h u hu)⟩

/-- *Algebraic modular forms are locally constant* functions on $`G_f`. -/
theorem isLocallyConstant_val_of_mem_algebraicModularForms
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularForms ρ) : IsLocallyConstant φ.val :=
  isLocallyConstant_of_isOpen_rightTranslationStabilizer <|
    (V.mem_algebraicModularForms_iff_isOpen ρ).1 hφ

/-! ### Forms of a level -/

/-- The *algebraic modular forms of level $`(K, \chi)`*, for a subgroup {lean}`K` of $`G_f` and a
character {lean}`χ` of {lean}`K`: the forms with $`\varphi(g k) = \chi(k) \varphi(g)` for $`k \in K`
and $`g \in G_f` ({forward}`mem_algebraicModularFormsOfLevel_iff`), the forms in the
{lean}`χ`-weight space of the restriction to {lean}`K` of the coinduced representation. -/
def algebraicModularFormsOfLevel (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* A) :
    Submodule A (coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) :=
  (V.algebraicModularForms ρ).toSubmodule ⊓
    weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χ

/-- A coinduced function is a form of level $`(K, \chi)` exactly when it is an algebraic modular
form with $`\varphi(g k) = \chi(k) \varphi(g)` for $`k \in K` and $`g \in G_f`. -/
theorem mem_algebraicModularFormsOfLevel_iff {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {χ : K →* A} {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularFormsOfLevel ρ K χ ↔
      φ ∈ V.algebraicModularForms ρ ∧ ∀ (k : K) g, φ.val (g * k) = χ k • φ.val g := by
  simp only [algebraicModularFormsOfLevel, Submodule.mem_inf, Subrepresentation.mem_toSubmodule,
    mem_weightSpace_coind_comp_subtype_iff]

/-- A character level is the intersection of the smooth vectors with the ambient character
weight space. -/
theorem algebraicModularFormsOfLevel_def {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {χ : K →* A} :
    V.algebraicModularFormsOfLevel ρ K χ = (V.algebraicModularForms ρ).toSubmodule ⊓
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χ := by
  ext φ
  simp only [mem_algebraicModularFormsOfLevel_iff, Submodule.mem_inf,
    Subrepresentation.mem_toSubmodule, mem_weightSpace_coind_comp_subtype_iff]

/-- Algebraic modular forms at the same character level are determined by their values at any
family of representatives of the finite rational double cosets. The class set need not be
finite for this extensionality statement. -/
theorem algebraicModularFormsOfLevel_ext
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {χ : K →* A}
    (c : DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set _) → finiteAdelicUnitaryGroup E ι)
    (hc : ∀ q : DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set _),
      DoubleCoset.mk V.finiteRationalPoints K (c q) = q)
    {f g : V.algebraicModularFormsOfLevel ρ K χ}
    (hfg : ∀ q, f.val.val (c q) = g.val.val (c q)) : f = g := by
  -- Rewrite the class set before introducing its dependent family of representatives.
  revert c
  rw [finiteRationalPoints_def]
  intro c hc hfg
  have hf := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp f.property
  have hg := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp g.property
  have h := weightSpace_coind_ext (V.coefficientRep ρ) V.finiteRationalEmbedding χ c hc
    (f := ⟨f.val, mem_weightSpace_coind_comp_subtype_iff.mpr hf.2⟩)
    (g := ⟨g.val, mem_weightSpace_coind_comp_subtype_iff.mpr hg.2⟩) hfg
  exact Subtype.ext (congrArg
    (fun u : weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp
      K.subtype) χ ↦ u.val) h)

/-- *Forms of an open level.* For an open subgroup {lean}`K` of $`G_f`, the forms of level $`(K, 1)`
are all the coinduced functions invariant under right translation by {lean}`K`: these are
automatically smooth. -/
theorem algebraicModularFormsOfLevel_one_of_isOpen {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι))) :
    V.algebraicModularFormsOfLevel ρ K 1 =
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) 1 := by
  refine inf_eq_right.2 fun φ hφ ↦ (V.mem_algebraicModularForms_iff ρ).2 ⟨⟨K, hK⟩, fun u hu g ↦ ?_⟩
  simpa only [MonoidHom.one_apply, one_smul] using
    mem_weightSpace_coind_comp_subtype_iff.1 hφ ⟨u, hu⟩ g

/-- Forms of level $`(K, \chi)` are forms of level $`(K', \chi|_{K'})` for every $`K' \le K`. -/
theorem algebraicModularFormsOfLevel_mono {K K' : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : K' ≤ K) (χ : K →* A) :
    V.algebraicModularFormsOfLevel ρ K χ ≤
      V.algebraicModularFormsOfLevel ρ K' (χ.comp (Subgroup.inclusion hK)) := fun φ hφ ↦ by
  rw [mem_algebraicModularFormsOfLevel_iff] at hφ ⊢
  exact ⟨hφ.1, fun k g ↦ hφ.2 (Subgroup.inclusion hK k) g⟩

/-- *Every algebraic modular form has a level.* A coinduced function is an algebraic modular form
exactly when it is a form of level $`(K, 1)` for some level $`K`, an open subgroup of
$`K_0 = G_f \cap \operatorname{GL}_n(\hat{O})`. -/
theorem mem_algebraicModularForms_iff_exists_isUnitaryLevel
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularForms ρ ↔
      ∃ K, IsUnitaryLevel K ∧ φ ∈ V.algebraicModularFormsOfLevel ρ K 1 := by
  refine ⟨fun hφ ↦ ?_, fun ⟨K, _, hK⟩ ↦ ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 hK).1⟩
  obtain ⟨U, hU⟩ := (V.mem_algebraicModularForms_iff ρ).1 hφ
  have hK : IsUnitaryLevel (U ⊓ integralAdelicUnitaryGroup E ι) :=
    ⟨inf_le_right, U.isOpen.inter (isOpen_integralAdelicUnitaryGroup E ι)⟩
  refine ⟨_, hK, (V.mem_algebraicModularFormsOfLevel_iff ρ).2 ⟨hφ, fun k g ↦ ?_⟩⟩
  simpa using hU k (Subgroup.mem_inf.1 k.property).1 g

/-! ### The factorisation of a point through its class representative -/

section Class

variable (J : Subgroup (finiteAdelicUnitaryGroup E ι))
  {c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (J : Set (finiteAdelicUnitaryGroup E ι)) → finiteAdelicUnitaryGroup E ι}
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)

include hc in
/-- A point is $`\gamma_f \cdot c(y) \cdot \eta` for some rational $`\gamma` and $`\eta \in J`,
where $`y` is the class of the point: {name}`Subgroup.exists_eq_mul_doubleCosetRep_mul`, with the
left factor lifted to the rational points through {name}`finiteRationalPoints_def`. -/
private theorem exists_eq_finiteRationalEmbedding_mul_rep_mul (g : finiteAdelicUnitaryGroup E ι) :
    ∃ p : unitaryGroupOf V.gram × J,
      g = V.finiteRationalEmbedding p.1 * c (DoubleCoset.mk V.finiteRationalPoints J g) * p.2 := by
  obtain ⟨⟨⟨_, hγ⟩, k⟩, hg⟩ := V.finiteRationalPoints.exists_eq_mul_doubleCosetRep_mul hc g
  rw [finiteRationalPoints_def] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  exact ⟨(γ, k), hg⟩

/-- A chosen *rational part* $`\gamma` of a point $`g = \gamma_f \cdot c(y) \cdot \eta`, where $`y`
is the class of {lean}`g`, $`c(y)` its representative and $`\eta \in J`. The factorisation is not
unique, so only {forward}`finiteRationalEmbedding_classRationalPart_mul_rep_mul` should be relied
on. -/
def classRationalPart (g : finiteAdelicUnitaryGroup E ι) : unitaryGroupOf V.gram :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose.1

/-- A chosen *level part* $`\eta \in J` of a point $`g = \gamma_f \cdot c(y) \cdot \eta`, where $`y`
is the class of {lean}`g` and $`c(y)` its representative, matching {name}`classRationalPart`. The
factorisation is not unique, so only
{forward}`finiteRationalEmbedding_classRationalPart_mul_rep_mul` should be relied on. -/
def classLevelPart (g : finiteAdelicUnitaryGroup E ι) : J :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose.2

/-- A point is its rational part, times the representative of its class, times its level part. -/
theorem finiteRationalEmbedding_classRationalPart_mul_rep_mul (g : finiteAdelicUnitaryGroup E ι) :
    V.finiteRationalEmbedding (V.classRationalPart J hc g) *
        c (DoubleCoset.mk V.finiteRationalPoints J g) * V.classLevelPart J hc g = g :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose_spec.symm

/-- *A form at a point* is its value at the representative of the class of the point, acted on by
the rational part: $`\varphi(g) = \rho(\gamma_{\infty}) \varphi(c(y))` for
$`g = \gamma_f \cdot c(y) \cdot \eta` and {lean}`φ` of level $`(J, 1)`, that is {lean}`J`-invariant
with trivial character. -/
theorem apply_eq_coefficientRep_classRationalPart
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) (g : finiteAdelicUnitaryGroup E ι) :
    φ.val g = V.coefficientRep ρ (V.classRationalPart J hc g)
      (φ.val (c (DoubleCoset.mk V.finiteRationalPoints J g))) := by
  conv_lhs => rw [← V.finiteRationalEmbedding_classRationalPart_mul_rep_mul J hc g]
  rw [((V.mem_algebraicModularFormsOfLevel_iff ρ).mp hφ).2, MonoidHom.one_apply, one_smul]
  exact mem_coindV.mp φ.property _ _

end Class

end FramedHermitianSpace

end TauCeti

/-! ### The adelic function of a form -/

namespace Representation

open TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)

/-- For a linear form {lean}`L` on {lean}`W`, the linear map $`\varphi \mapsto \varphi_L` from
functions $`\varphi : G_f \to W` to functions on $`G(s)`,
$`\varphi_L(g) = L(\rho(g_{\infty})^{-1} \varphi(g_f))`. For an algebraic modular form $`\varphi`,
$`\varphi_L` is left invariant under the rational points
({forward}`adelicFunction_rationalPoint_mul`) and right invariant under the stabilizer of $`\varphi`
({forward}`adelicFunction_mul_ofFinite`). -/
def adelicFunction (L : W →ₗ[A] A) :
    (finiteAdelicUnitaryGroup E ι → W) →ₗ[A] adelicUnitaryGroup E s → A :=
  LinearMap.pi fun g ↦ L ∘ₗ ρ (adelicUnitaryGroup.infinitePart E s g)⁻¹ ∘ₗ
    LinearMap.proj (adelicUnitaryGroup.finitePart E s g)

/-- $`\varphi_L(g) = L(\rho(g_{\infty})^{-1} \varphi(g_f))`. -/
@[simp]
theorem adelicFunction_apply (L : W →ₗ[A] A) (φ : finiteAdelicUnitaryGroup E ι → W)
    (g : adelicUnitaryGroup E s) :
    adelicFunction ρ L φ g =
      L (ρ (adelicUnitaryGroup.infinitePart E s g)⁻¹ (φ (adelicUnitaryGroup.finitePart E s g))) :=
  (rfl)

/-- On the finite adelic points, $`\varphi_L(1, g) = L(\varphi(g))`. -/
theorem adelicFunction_ofFinite (L : W →ₗ[A] A) (φ : finiteAdelicUnitaryGroup E ι → W)
    (g : finiteAdelicUnitaryGroup E ι) :
    adelicFunction ρ L φ (adelicUnitaryGroup.ofFinite E s g) = L (φ g) := by
  simp

/-- *$`\varphi_L` is invariant under the rational points*: $`\varphi_L(\gamma g) = \varphi_L(g)` for
$`\gamma \in \Gamma_V`, when {lean}`φ` satisfies
$`\varphi(\gamma_f g) = \rho(\gamma_{\infty}) \varphi(g)`. -/
theorem adelicFunction_rationalPoint_mul (L : W →ₗ[A] A)
    {V : FramedHermitianSpace E s} {φ : finiteAdelicUnitaryGroup E ι → W}
    (hφ : φ ∈ coindV V.finiteRationalEmbedding (V.coefficientRep ρ))
    {γ : adelicUnitaryGroup E s} (hγ : γ ∈ V.rationalPoints) (g : adelicUnitaryGroup E s) :
    adelicFunction ρ L φ (γ * g) = adelicFunction ρ L φ g := by
  simp [(V.mem_coindV_finiteRationalEmbedding_iff ρ).1 hφ γ hγ, map_mul, _root_.mul_inv_rev]

/-- Right translation by $`(1, u)` on $`\varphi_L` is right translation by {lean}`u` on {lean}`φ`:
$`\varphi_L(g (1, u)) = \psi_L(g)` for $`\psi(h) = \varphi(h u)`. -/
theorem adelicFunction_mul_ofFinite (L : W →ₗ[A] A) (φ : finiteAdelicUnitaryGroup E ι → W)
    (g : adelicUnitaryGroup E s) (u : finiteAdelicUnitaryGroup E ι) :
    adelicFunction ρ L φ (g * adelicUnitaryGroup.ofFinite E s u) =
      adelicFunction ρ L (fun h ↦ φ (h * u)) g := by
  simp

/-- Right translation by $`(z, 1)` on $`\varphi_L` replaces {lean}`L` by $`L \circ \rho(z)^{-1}`:
$`\varphi_L(g (z, 1)) = \varphi_{L \circ \rho(z)^{-1}}(g)`. -/
theorem adelicFunction_mul_ofInfinite (L : W →ₗ[A] A) (φ : finiteAdelicUnitaryGroup E ι → W)
    (g : adelicUnitaryGroup E s) (z : infiniteAdelicUnitaryGroup E s) :
    adelicFunction ρ L φ (g * adelicUnitaryGroup.ofInfinite E s z) =
      adelicFunction ρ (L ∘ₗ ρ z⁻¹) φ g := by
  simp [_root_.mul_inv_rev, map_mul]

/-- *$`\varphi_L` is continuous* when {lean}`φ` is locally constant (for instance an algebraic
modular form,
{name}`TauCeti.FramedHermitianSpace.isLocallyConstant_val_of_mem_algebraicModularForms`) and the
matrix coefficients $`z \mapsto L(\rho(z) w)` of {lean}`ρ` are continuous on $`G_{\infty}(s)`. -/
theorem continuous_adelicFunction [TopologicalSpace A] (L : W →ₗ[A] A)
    (hL : ∀ w, Continuous fun z ↦ L (ρ z w)) {φ : finiteAdelicUnitaryGroup E ι → W}
    (hφ : IsLocallyConstant φ) : Continuous (adelicFunction ρ L φ) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  -- near `g`, the finite component stays where `φ` takes the value `φ(g_f)`
  have hev : adelicFunction ρ L φ =ᶠ[𝓝 g] fun h ↦
      L (ρ (adelicUnitaryGroup.infinitePart E s h)⁻¹ (φ (adelicUnitaryGroup.finitePart E s g))) :=
    ((adelicUnitaryGroup.continuous_finitePart s).continuousAt.eventually
      (hφ.eventually_eq _)).mono fun h hh ↦ by simp [hh]
  refine ContinuousAt.congr ?_ hev.symm
  exact ((hL _).comp ((adelicUnitaryGroup.continuous_infinitePart s).inv)).continuousAt

/-- *The $`\varphi_L` determine {lean}`φ`*: for a projective module {lean}`W` over a commutative
semiring, two functions $`\varphi, \psi : G_f \to W` are equal exactly when $`\varphi_L = \psi_L`
for every linear form $`L`, as $`\varphi_L(1, g) = L(\varphi(g))` and linear forms separate points
of a projective module. -/
theorem forall_adelicFunction_eq_iff [Module.Projective A W]
    {φ ψ : finiteAdelicUnitaryGroup E ι → W} :
    (∀ L : W →ₗ[A] A, adelicFunction ρ L φ = adelicFunction ρ L ψ) ↔ φ = ψ := by
  refine ⟨fun h ↦ funext fun g ↦ Module.eval_apply_injective A <| LinearMap.ext fun L ↦ ?_,
    fun h _ ↦ h ▸ rfl⟩
  simpa only [Module.Dual.eval_apply, adelicFunction_ofFinite] using
    congrFun (h L) (adelicUnitaryGroup.ofFinite E s g)

end Representation
