/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Reflection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Signed frames, moduli points and their isomorphisms at a level

Let $`E` be a CM field, $`\mathbb{A}_f` its finite adeles, {forward_lean}`Ô` the integral ones,
$`\Phi` a CM type of $`E` with a base embedding $`\varphi_0 \in \Phi`, and $`n` a finite index set.
The space $`(E \otimes \mathbb{R})^n` is written in the coordinates $`\Phi \to n \to \mathbb{C}`
given by $`\Phi`, where $`E^n` sits diagonally ({name}`TauCeti.CMType.vecEmbedding`) and
$`z \in M_n(E)` acts by $`\varphi(z)` in the coordinate $`\varphi`
({name}`TauCeti.CMType.matrixAction`).

* $`(x, J)`, with $`x \in \operatorname{GL}_n(\mathbb{A}_f)` and $`J \in M_n(\mathbb{C})`, is a
  _signed frame_ if $`x` is a frame for some $`\beta \in M_n(E)` ({name}`TauCeti.IsFrameFor`:
  $`x^* \beta x = \varepsilon\cdot1` with $`\varepsilon \in \hat{O}_{\mathbb{Q}}^\times`) such that
  $`\varphi_0(\beta) J` is positive definite and $`\varphi(\beta)` is positive definite for every
  $`\varphi \in \Phi` other than $`\varphi_0`. When $`J` is a negative reflection $`u w^T - 1`
  ({name}`Matrix.IsNegReflection`, $`1` on a line and $`-1` on a complement), the hermitian matrix
  $`\varphi_0(\beta) = (\varphi_0(\beta) J) J` is congruent to a conjugate of $`J`, so the form of
  $`\beta` has signature $`(1, n - 1)` at $`\varphi_0` and is definite at the other embeddings.
* A _moduli point_ with marked vectors indexed by $`\iota` is $`a = (x, J, P)` with $`(x, J)` a
  signed frame, $`J` a negative reflection and $`P : \iota \to (E \otimes \mathbb{R})^n`. It is a
  datum of linear algebra, not a point of a moduli space: the complex torus
  $`(E \otimes \mathbb{R})^n / (E^n \cap x \hat{O}^n)` with the complex structure of a period map
  for $`J` ({name}`TauCeti.CMType.IsPeriodMap`), the points $`P` marked on it.
* The monoid $`\operatorname{GU}^+` of unitary similitudes with integral inverse
  ({name}`TauCeti.unitarySimilitudesPlus`) and the integers $`\alpha \in \mathcal{O}_E^\iota` act on
  the right: $`a\cdot(g, \alpha) = (x g, J, (\alpha_i P_i)_i)`.
* For a subgroup $`K \subseteq \operatorname{GL}_n(\mathbb{A}_f)`, $`z \in \operatorname{GL}_n(E)`
  is an _isomorphism $`a \cong_K b` at level $`K`_ if $`x_b^{-1} z x_a \in K`,
  $`\varphi_0(z) J_a \varphi_0(z)^{-1} = J_b` and $`z P_{a,i} - P_{b,i}` lies in the image of
  $`E^n \cap x_b \hat{O}^n` for every $`i`. When $`K \subseteq \operatorname{GL}_n(\hat{O})`, so
  that $`K` preserves $`\hat{O}^n`, being isomorphic at level $`K` is an equivalence relation, and
  the action of $`(g, \alpha)` turns an isomorphism at level $`K` into one at level $`g^{-1} K g`.

## Main definitions

* {forward}`TauCeti.IsSignedFrame` applied to $`\Phi`, $`\varphi_0`, $`x`, $`J`: $`(x, J)` is a
  signed frame.
* {forward}`TauCeti.ModuliPoint` applied to $`\Phi`, $`\varphi_0`, $`n`, $`\iota`: moduli points
  with marked vectors indexed by $`\iota`.
* {forward}`TauCeti.ModuliPoint.act`: the right action $`a\cdot(g, \alpha)`.
* {forward}`TauCeti.ModuliPoint.IsLevelIso` applied to $`K`, $`z`, $`a`, $`b`: $`z` is an
  isomorphism $`a \cong_K b` at level $`K`.

## Main results

* {forward}`TauCeti.IsSignedFrame.mul`, {forward}`TauCeti.IsSignedFrame.map_mul`: signed frames are
  preserved by unitary similitudes on the right and, conjugating $`J` by $`\varphi_0(z)`, by
  $`z \in \operatorname{GL}_n(E)` on the left.
* {forward}`TauCeti.ModuliPoint.exists_isPeriodMap`: the reflection of a moduli point has a period
  map.
* {forward}`TauCeti.ModuliPoint.act_one`, {forward}`TauCeti.ModuliPoint.act_act`: the action is a
  right action.
* {forward}`TauCeti.ModuliPoint.isLevelIso_equivalence`: for
  $`K \subseteq \operatorname{GL}_n(\hat{O})`, being isomorphic at level $`K` is an equivalence
  relation.
* {forward}`TauCeti.ModuliPoint.IsLevelIso.act`: an isomorphism at level $`K` is one between the
  moved points at level $`g^{-1} K g`.

## References

* the folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file
  [Lib/Shimura/Uniformisation/AdelicFrames](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/Lib/Shimura/Uniformisation/AdelicFrames.lean)
  (the source's New.Variety.IsSignedFrame, the source's New.Variety.IsSignedFrame.mul, the source's
  New.Variety.ModuliPoint, the source's New.Variety.ModuliPoint.act, the source's
  New.Variety.ModuliPoint.IsLevelIso); Apache 2.0, Copyright 2026 Anthropic, PBC. The definitions
  follow those declarations, with the marked vectors indexed by any type, the coordinates
  $`\Phi \to n \to \mathbb{C}` in place of the infinite places, and the signed-frame lemma split
  into its left and right halves.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

universe u v

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E) (φ₀ : Φ)
  {n : Type v} [Fintype n] [DecidableEq n]

/-- $`(x, J)` is a *signed frame* if $`x \in \operatorname{GL}_n(\mathbb{A}_f)` is a frame for some
$`\beta \in M_n(E)` such that $`\varphi_0(\beta) J` is positive definite and $`\varphi(\beta)` is
positive definite for every $`\varphi \in \Phi` other than the base embedding {lean}`φ₀`. -/
def IsSignedFrame (x : GL n 𝔸ᶠ[E]) (J : Matrix n n ℂ) : Prop :=
  ∃ β : Matrix n n E, IsFrameFor E β x ∧ (β.map (φ₀ : E →+* ℂ) * J).PosDef ∧
    ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef

variable {Φ φ₀}

theorem isSignedFrame_iff {x : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} :
    IsSignedFrame Φ φ₀ x J ↔ ∃ β : Matrix n n E, IsFrameFor E β x ∧
      (β.map (φ₀ : E →+* ℂ) * J).PosDef ∧ ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef :=
  Iff.rfl

/-- $`(1, 1)` is a signed frame, for the matrix $`\beta = 1`. -/
theorem isSignedFrame_one : IsSignedFrame Φ φ₀ (1 : GL n 𝔸ᶠ[E]) 1 :=
  ⟨1, isFrameFor_one, by simpa using PosDef.one, fun _ _ ↦ by simpa using PosDef.one⟩

/-- *Signed frames under unitary similitudes*: if $`(x, J)` is a signed frame and
$`g \in \operatorname{GU}`, then $`(x g, J)` is a signed frame, for a positive rational multiple of
the matrix of {lean}`x`. -/
theorem IsSignedFrame.mul {x g : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} (h : IsSignedFrame Φ φ₀ x J)
    (hg : g ∈ unitarySimilitudes E n) : IsSignedFrame Φ φ₀ (x * g) J := by
  obtain ⟨β, hβ, h₀, hφ⟩ := h
  obtain ⟨c, hc, hβc⟩ := hβ.exists_pos_isFrameFor_mul hg
  have hc' : (0 : ℂ) < c := by
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_lt_real.2 (by exact_mod_cast hc)
  have hmap (φ : E →+* ℂ) : ((c : E) • β).map φ = (c : ℂ) • β.map φ := by
    ext i j
    simp
  refine ⟨(c : E) • β, hβc, ?_, fun φ hne ↦ ?_⟩
  · rw [hmap, Matrix.smul_mul]
    exact h₀.smul hc'
  · rw [hmap]
    exact (hφ φ hne).smul hc'

/-- *Signed frames under a rational change of basis*: if $`(x, J)` is a signed frame and
$`z \in \operatorname{GL}_n(E)`, then $`(z x, \varphi_0(z) J \varphi_0(z)^{-1})` is a signed frame,
for the matrix $`(z^{-1})^* \beta z^{-1}`. -/
theorem IsSignedFrame.map_mul {x : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} (h : IsSignedFrame Φ φ₀ x J)
    (z : GL n E) :
    IsSignedFrame Φ φ₀ (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x)
      (ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J) := by
  obtain ⟨β, hβ, h₀, hφ⟩ := h
  -- every complex embedding of the CM field `E` commutes with conjugation
  have hmap (φ : E →+* ℂ) : (star ((z⁻¹ : GL n E) : Matrix n n E) * β * (z⁻¹ : GL n E)).map φ =
      star (((GeneralLinearGroup.map φ z)⁻¹ : GL n ℂ) : Matrix n n ℂ) * β.map φ *
        (((GeneralLinearGroup.map φ z)⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    simp only [Matrix.map_mul, ← map_inv, GeneralLinearGroup.val_map_apply, star_eq_conjTranspose,
      conjTranspose_map φ fun e ↦ by simp [complexEmbedding_complexConj]]
  refine ⟨star ((z⁻¹ : GL n E) : Matrix n n E) * β * (z⁻¹ : GL n E), ?_, ?_, fun φ hne ↦ ?_⟩
  · have hx : GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z⁻¹ *
        (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x) = x := by
      rw [map_inv, inv_mul_cancel_left]
    rw [← isFrameFor_map_mul_iff, hx]
    exact hβ
  · -- the factor `φ₀(z)⁻¹` of the new matrix cancels the conjugation of `J` by `φ₀(z)`
    rw [hmap, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (β.map _) J, ← Matrix.mul_assoc]
    exact (GeneralLinearGroup.map _ z)⁻¹.isUnit.posDef_star_left_conjugate_iff.2 h₀
  · rw [hmap]
    exact (GeneralLinearGroup.map _ z)⁻¹.isUnit.posDef_star_left_conjugate_iff.2 (hφ φ hne)

variable (Φ φ₀ n) in
/-- A *moduli point* with marked vectors indexed by {lean}`ι`: a signed frame $`(x, J)` whose matrix
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` is a negative reflection,
together with vectors $`P_i` of $`(E \otimes \mathbb{R})^n`, written in the coordinates
$`\Phi \to n \to \mathbb{C}`. -/
@[ext]
structure ModuliPoint (ι : Type*) where
  /-- The finite adelic frame $`x`, which gives the lattice $`E^n \cap x \hat{O}^n`. -/
  frame : GL n 𝔸ᶠ[E]
  /-- The matrix {name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J`, which gives
  the complex structure at the base embedding {lean}`φ₀`. -/
  reflection : Matrix n n ℂ
  /-- The marked vectors $`P_i`. -/
  markedPoint : ι → Φ → n → ℂ
  /-- $`(x, J)` is a signed frame. -/
  isSignedFrame : IsSignedFrame Φ φ₀ frame reflection
  /-- {name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` is a negative reflection,
  $`1` on a line and $`-1` on a complement. -/
  isNegReflection : reflection.IsNegReflection

namespace ModuliPoint

variable {ι : Type*} (a b c : ModuliPoint Φ φ₀ n ι)

/-- The reflection of a moduli point is an involution. -/
theorem reflection_mul_self : a.reflection * a.reflection = 1 :=
  a.isNegReflection.mul_self

/-- The reflection of a moduli point has a period map: a complex structure on
$`(E \otimes \mathbb{R})^n` that is $`i J` at {lean}`φ₀` and $`i` at the other embeddings of
{lean}`Φ`. -/
theorem exists_isPeriodMap :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module ℝ W) (_ : Module ℂ W)
      (_ : IsScalarTower ℝ ℂ W) (Q : (Φ → n → ℂ) ≃ₗ[ℝ] W), CMType.IsPeriodMap Φ φ₀ a.reflection Q :=
  CMType.exists_isPeriodMap (Φ := Φ) (φ₀ := φ₀) a.reflection_mul_self

/-- The *right action* $`a\cdot(g, \alpha) = (x g, J, (\alpha_i P_i)_i)` of
$`g \in \operatorname{GU}^+` and of integers $`\alpha \in \mathcal{O}_E^\iota`, where $`\alpha_i`
acts on $`(E \otimes \mathbb{R})^n` as the scalar matrix $`\alpha_i`. -/
def act (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E) : ModuliPoint Φ φ₀ n ι where
  frame := a.frame * g
  reflection := a.reflection
  markedPoint i := Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i))) (a.markedPoint i)
  isSignedFrame := a.isSignedFrame.mul (unitarySimilitudesPlus_le g.property)
  isNegReflection := a.isNegReflection

@[simp]
theorem act_frame (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E) :
    (a.act g α).frame = a.frame * g :=
  (rfl)

@[simp]
theorem act_reflection (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E) :
    (a.act g α).reflection = a.reflection :=
  (rfl)

@[simp]
theorem act_markedPoint (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E) (i : ι) :
    (a.act g α).markedPoint i =
      Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i))) (a.markedPoint i) :=
  (rfl)

@[simp]
theorem act_one : a.act 1 1 = a := by
  ext : 1
  · simp
  · simp
  · funext i
    simp

/-- The action is a right action:
$`(a\cdot(g, \alpha))\cdot(g', \alpha') = a\cdot(g g', \alpha' \alpha)`. -/
theorem act_act (g g' : unitarySimilitudesPlus E n) (α α' : ι → 𝓞 E) :
    (a.act g α).act g' α' = a.act (g * g') (α' * α) := by
  ext : 1
  · simp [mul_assoc]
  · simp
  · funext i
    simp only [act_markedPoint, Pi.mul_apply, map_mul, CMType.matrixAction_mul_apply]

variable (K : Subgroup (GL n 𝔸ᶠ[E]))

/-- $`z \in \operatorname{GL}_n(E)` is an *isomorphism $`a \cong_K b` at level {lean}`K`* between
moduli points $`a = (x, J, P)` and $`b = (x', J', P')`: $`x'^{-1} z x \in K`,
$`\varphi_0(z) J \varphi_0(z)^{-1} = J'`, and every $`z P_i - P'_i` lies in the image of
$`E^n \cap x' \hat{O}^n` in $`(E \otimes \mathbb{R})^n`. -/
@[mk_iff]
structure IsLevelIso (z : GL n E) (a b : ModuliPoint Φ φ₀ n ι) : Prop where
  /-- $`x'^{-1} z x` lies in the level {lean}`K`. -/
  mem_level : b.frame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame ∈ K
  /-- {lean}`z` conjugates {name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` to
  $`J'` at {lean}`φ₀`. -/
  reflection_eq :
    ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • a.reflection = b.reflection
  /-- {lean}`z` carries each marked vector of {lean}`a` to that of {lean}`b`, modulo the lattice of
  $`x'`. -/
  sub_mem (i : ι) : Φ.matrixAction z (a.markedPoint i) - b.markedPoint i ∈
    b.frame.frameLattice.toAddSubgroup.map Φ.vecEmbedding

variable {K a b c}

omit [IsCMField E] in
/-- If $`x'^{-1} z x \in \operatorname{GL}_n(\hat{O})`, then {lean}`z` carries the image of
$`E^n \cap x \hat{O}^n` into that of $`E^n \cap x' \hat{O}^n`. -/
private theorem matrixAction_mem_map_frameLattice {x x' : GL n 𝔸ᶠ[E]} {z : GL n E}
    (hz : x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x ∈
      (integralGL E n).range)
    {P : Φ → n → ℂ} (hP : P ∈ x.frameLattice.toAddSubgroup.map Φ.vecEmbedding) :
    Φ.matrixAction z P ∈ x'.frameLattice.toAddSubgroup.map Φ.vecEmbedding := by
  obtain ⟨y, hy, rfl⟩ := hP
  refine ⟨(z : Matrix n n E) *ᵥ y, GeneralLinearGroup.mulVec_mem_frameLattice (fun i j ↦ ?_) hy,
    (Φ.matrixAction_vecEmbedding _ _).symm⟩
  simpa using (mem_range_integralGL_iff.1 hz).1 i j

/-- Every moduli point is isomorphic to itself at every level, through $`z = 1`. -/
theorem IsLevelIso.refl (K : Subgroup (GL n 𝔸ᶠ[E])) (a : ModuliPoint Φ φ₀ n ι) :
    IsLevelIso K 1 a a where
  mem_level := by simp
  reflection_eq := by simp
  sub_mem i := by simp

/-- At a level $`K \subseteq \operatorname{GL}_n(\hat{O})`, the inverse of an isomorphism
$`a \cong_K b` is an isomorphism $`b \cong_K a`. -/
theorem IsLevelIso.symm (hK : K ≤ (integralGL E n).range) {z : GL n E} (h : IsLevelIso K z a b) :
    IsLevelIso K z⁻¹ b a := by
  have hk : a.frame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z⁻¹ * b.frame ∈ K := by
    simpa [mul_assoc] using inv_mem h.mem_level
  refine ⟨hk, ?_, fun i ↦ ?_⟩
  · rw [← h.reflection_eq, map_inv, map_inv, inv_smul_smul]
  · -- `z⁻¹ P'_i - P_i = -z⁻¹ (z P_i - P'_i)`
    have e : Φ.matrixAction ↑z⁻¹ (b.markedPoint i) - a.markedPoint i =
        -Φ.matrixAction ↑z⁻¹ (Φ.matrixAction z (a.markedPoint i) - b.markedPoint i) := by
      rw [map_sub, Matrix.coe_units_inv, CMType.matrixAction_inv_matrixAction, neg_sub]
    rw [e]
    exact neg_mem (matrixAction_mem_map_frameLattice (hK hk) (h.sub_mem i))

/-- At a level $`K \subseteq \operatorname{GL}_n(\hat{O})`, isomorphisms $`a \cong_K b` and
$`b \cong_K c` compose to an isomorphism $`a \cong_K c`. -/
theorem IsLevelIso.trans (hK : K ≤ (integralGL E n).range) {z z' : GL n E}
    (h : IsLevelIso K z a b) (h' : IsLevelIso K z' b c) : IsLevelIso K (z' * z) a c := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa [mul_assoc] using mul_mem h'.mem_level h.mem_level
  · rw [map_mul, map_mul, mul_smul, h.reflection_eq, h'.reflection_eq]
  · -- `z' z P_i - P''_i = z' (z P_i - P'_i) + (z' P'_i - P''_i)`
    have e : Φ.matrixAction ↑(z' * z) (a.markedPoint i) - c.markedPoint i =
        Φ.matrixAction z' (Φ.matrixAction z (a.markedPoint i) - b.markedPoint i) +
          (Φ.matrixAction z' (b.markedPoint i) - c.markedPoint i) := by
      rw [Units.val_mul, CMType.matrixAction_mul_apply, map_sub, sub_add_sub_cancel]
    rw [e]
    exact add_mem (matrixAction_mem_map_frameLattice (hK h'.mem_level) (h.sub_mem i))
      (h'.sub_mem i)

/-- *Isomorphism at a level is an equivalence relation* on moduli points, for a level
$`K \subseteq \operatorname{GL}_n(\hat{O})`. -/
theorem isLevelIso_equivalence (hK : K ≤ (integralGL E n).range) :
    Equivalence fun a b : ModuliPoint Φ φ₀ n ι ↦ ∃ z, IsLevelIso K z a b :=
  ⟨fun a ↦ ⟨1, .refl K a⟩, fun ⟨z, h⟩ ↦ ⟨z⁻¹, h.symm hK⟩,
    fun ⟨z, h⟩ ⟨z', h'⟩ ↦ ⟨z' * z, h.trans hK h'⟩⟩

/-- *Isomorphisms under the action*: an isomorphism $`a \cong_K b` at level {lean}`K` is an
isomorphism $`a\cdot(g, \alpha) \cong b\cdot(g, \alpha)` at level $`g^{-1} K g`, the subgroup of the
$`k` with $`g k g^{-1} \in K`. -/
theorem IsLevelIso.act {z : GL n E} (h : IsLevelIso K z a b) (g : unitarySimilitudesPlus E n)
    (α : ι → 𝓞 E) :
    IsLevelIso (K.comap (MulAut.conj (g : GL n 𝔸ᶠ[E])).toMonoidHom) z (a.act g α) (b.act g α) := by
  refine ⟨?_, h.reflection_eq, fun i ↦ ?_⟩
  · simpa [mul_assoc] using h.mem_level
  · -- `α_i` commutes with `z`, and `α_i (Eⁿ ∩ x' Ôⁿ) ⊆ Eⁿ ∩ x' g Ôⁿ` as `g⁻¹` is integral
    obtain ⟨y, hy, hyP⟩ := h.sub_mem i
    refine ⟨algebraMap (𝓞 E) E (α i) • y, GeneralLinearGroup.frameLattice_le_frameLattice_mul
      (mem_unitarySimilitudesPlus_iff.1 g.property).2 ?_, ?_⟩
    · simpa only [algebraMap_smul] using Submodule.smul_mem _ (α i) hy
    · have hcomm : (z : Matrix n n E) * scalar n (algebraMap (𝓞 E) E (α i)) =
          scalar n (algebraMap (𝓞 E) E (α i)) * (z : Matrix n n E) :=
        (scalar_commute _ (fun _ ↦ Commute.all _ _) _).symm
      calc Φ.vecEmbedding (algebraMap (𝓞 E) E (α i) • y)
          = Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i))) (Φ.vecEmbedding y) := by
            rw [CMType.matrixAction_vecEmbedding]
            congr 1
            ext j
            simp [Matrix.scalar_apply, mulVec_diagonal]
        _ = Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i)) * (z : Matrix n n E))
                (a.markedPoint i) -
              Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i))) (b.markedPoint i) := by
            rw [hyP, map_sub, CMType.matrixAction_mul_apply]
        _ = _ := by rw [← hcomm, CMType.matrixAction_mul_apply, act_markedPoint, act_markedPoint]

end ModuliPoint

end TauCeti
