/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.FrameScaling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
import TauCeti.Algebra.Lie.Orthogonal.Basic
import TauCeti.Analysis.Matrix.Hermitian.Signature.Sign
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.Block.Submatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Adapted points of an isotropic splitting

Let $`E` be a CM field, $`V = (J, x)` and $`V_0 = (J_0, x_0)` hermitian spaces with adelic frames of
signs $`s` and $`s_0`, and $`D = (k, l, \iota)` an isotropic splitting of $`J` over $`J_0` along
$`p`, with adelic frames $`(x^{-1} l, x^{-1} k, x^{-1} \iota x_0)`
({name}`TauCeti.IsotropicSplitting.adelicFrames`). For $`g` in the adelic unitary group $`G(s)` and
$`t = (t_{\infty}, t_f)` in $`\operatorname{GL}_p(\mathbb{A})`, the frames *seen from $`g` and
scaled by $`t`* are $`g^{-1} (x^{-1} l (t^{-1})^*, x^{-1} k t, x^{-1} \iota x_0)`
({forward}`TauCeti.IsotropicSplitting.adelicFramesAt`, with the scaling matrix
{name}`TauCeti.IsotropicSplitting.frameScaling`): this is how the Levi element $`m(t, 1)` moves the
frames. The point $`g` is *adapted* to $`t` ({forward}`TauCeti.IsotropicSplitting.IsAdapted`) if
these frames are orthonormal at the infinite places and integral at the finite places
({name}`TauCeti.IsOrthoIntegral`); at $`g = 1`, $`t = 1` this is base-adaptedness
({forward}`TauCeti.IsotropicSplitting.isAdapted_one_one_iff`).

## Main results

* {forward}`TauCeti.IsotropicSplitting.adelicFramesAt_mul_left`,
  {forward}`TauCeti.IsotropicSplitting.adelicFramesAt_mul_right`: seen from $`g h`, the frames are
  those seen from $`g` moved by $`h^{-1}`; scaled by $`t u`, they are those scaled by $`t` and then
  by $`\operatorname{diag}((u^{-1})^*, u, 1)`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.mul_of_mem_maxCompact`: adapted points stay adapted
  under right multiplication by the standard compact subgroup $`K_{\max}`, since the elements of
  $`K_{\max}` are orthonormal and integral
  ({name}`TauCeti.adelicUnitaryGroup.mem_maxCompact_iff_isOrthoIntegral`).
* {forward}`TauCeti.IsotropicSplitting.conjTranspose_mul_mul_adelicFramesAt_fst`,
  {forward}`TauCeti.IsotropicSplitting.conjTranspose_mul_adelicFramesAt_snd`: the frames seen from
  any $`g` and scaled by any $`t` have the Gram matrix
  $`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \operatorname{diag}(s_0)\right)`
  at the infinite places and
  $`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, 1\right)` at the finite
  places.
* {forward}`TauCeti.IsotropicSplitting.exists_isAdapted`: *adapted points exist.* For every
  $`t \in \operatorname{GL}_p(\mathbb{A})` there are $`\gamma \in G(s)` adapted to $`t` and a
  bijection $`e : (p \oplus p) \oplus n_0 \simeq n` carrying the signs $`s` to the signs of
  $`H_p \oplus V_0`, under which the matrix of $`\gamma` is the frames scaled by $`t` followed by
  the frame of the hyperbolic space $`H_p` ({name}`TauCeti.FramedHermitianSpace.hyperbolic`).

The frame of $`H_p` depends on integral finite adeles $`c` with
$`\operatorname{conj}(c) \cdot c = -1` and $`\varepsilon` with
$`\varepsilon + \operatorname{conj}(\varepsilon) = 1`, as in
{name}`TauCeti.IsotropicSplitting.isBaseAdapted_hyperbolic`.

## Attribution

Ported from the source's frame definition frameAt, the source's Gram matrix lemma for frameAt, the
source's definition of adapted points and
[New.Space.Splitting.exists\_isAdapted\_and\_frame\_eq][IsotropicSplitting-986] in
[src/Lib/Weil/MixedModel/IsotropicSplitting.lean][IsotropicSplitting] of
leanprover-community/riemann-hypothesis at
[bc0e48a9c6](https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c6) (Apache
2.0; descended from https://github.com/lsernau/grh-lean), where the adele ring is a single ring;
here the archimedean and finite components are treated separately.
{forward}`TauCeti.IsotropicSplitting.IsAdapted.mul_of_mem_maxCompact` is ported from
[New.Space.Splitting.IsAdapted.mul\_of\_mem\_maxCompact][IwasawaDecomposition-362] in
[src/Lib/Adelic/Witt/IwasawaDecomposition.lean][IwasawaDecomposition] of grh-lean
(https://github.com/lsernau/grh-lean, revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright
2026 Anthropic, PBC), with the same separation of components.

[IsotropicSplitting]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/MixedModel/IsotropicSplitting.lean
[IwasawaDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[IsotropicSplitting-986]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/IsotropicSplitting.lean#L986
[IwasawaDecomposition-362]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean#L362
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField LieAlgebra.Orthogonal
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

/-! ### Adapted points -/

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀}

/-- The adelic frames of a splitting {lean}`D` *seen from $`g \in G(s)` and scaled by
$`t \in \operatorname{GL}_p(\mathbb{A})`*:
$`g^{-1} (x^{-1} l (t^{-1})^*, x^{-1} k t, x^{-1} \iota x_0)`, by archimedean and finite components.
-/
def adelicFramesAt (D : IsotropicSplitting V.gram V₀.gram p) (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E] :=
  ((↑(g⁻¹ : adelicUnitaryGroup E s).val.1 : Matrix n n (InfiniteAdeleRing E)) *
      (adelicFrames V V₀ D).1 * frameScaling n₀ t.1,
    (↑(g⁻¹ : adelicUnitaryGroup E s).val.2 : Matrix n n 𝔸ᶠ[E]) *
      (adelicFrames V V₀ D).2 * frameScaling n₀ t.2)

/-- A point $`g \in G(s)` is *adapted* to $`t \in \operatorname{GL}_p(\mathbb{A})` if the frames of
{lean}`D` seen from {lean}`g` and scaled by {lean}`t`,
$`g^{-1} (x^{-1} l (t^{-1})^*, x^{-1} k t, x^{-1} \iota x_0)`, are orthonormal at the infinite
places and integral at the finite places. -/
def IsAdapted (D : IsotropicSplitting V.gram V₀.gram p) (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) : Prop :=
  IsOrthoIntegral (D.adelicFramesAt g t)

/-- The archimedean component of the frames of {lean}`D` seen from {lean}`g` and scaled by {lean}`t`
is
$`g_\infty^{-1} (x^{-1} l, x^{-1} k, x^{-1} \iota x_0) \operatorname{diag}((t_\infty^{-1})^*, t_\infty, 1)`.
-/
@[simp]
theorem adelicFramesAt_fst (D : IsotropicSplitting V.gram V₀.gram p) (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).1 =
      (↑(g⁻¹ : adelicUnitaryGroup E s).val.1 : Matrix n n (InfiniteAdeleRing E)) *
        (adelicFrames V V₀ D).1 * frameScaling n₀ t.1 :=
  (rfl)

/-- The finite component of the frames of {lean}`D` seen from {lean}`g` and scaled by {lean}`t` is
$`g_f^{-1} (x^{-1} l, x^{-1} k, x^{-1} \iota x_0) \operatorname{diag}((t_f^{-1})^*, t_f, 1)`. -/
@[simp]
theorem adelicFramesAt_snd (D : IsotropicSplitting V.gram V₀.gram p) (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).2 =
      (↑(g⁻¹ : adelicUnitaryGroup E s).val.2 : Matrix n n 𝔸ᶠ[E]) *
        (adelicFrames V V₀ D).2 * frameScaling n₀ t.2 :=
  (rfl)

/-- A point {lean}`g` is adapted to {lean}`t` if and only if the frames of {lean}`D` seen from
{lean}`g` and scaled by {lean}`t` are orthonormal at the infinite places and integral at the finite
places ({name}`TauCeti.IsOrthoIntegral`). -/
theorem isAdapted_iff {D : IsotropicSplitting V.gram V₀.gram p} {g : adelicUnitaryGroup E s}
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} :
    D.IsAdapted g t ↔ IsOrthoIntegral (D.adelicFramesAt g t) :=
  Iff.rfl

variable (D : IsotropicSplitting V.gram V₀.gram p)

/-- At $`g = 1` and $`t = 1`, the frames of {lean}`D` seen from $`g` and scaled by $`t` are its
adelic frames. -/
@[simp]
theorem adelicFramesAt_one_one : D.adelicFramesAt 1 1 = adelicFrames V V₀ D :=
  Prod.ext (by simp [-adelicFrames_fst]) (by simp [-adelicFrames_snd])

/-- Seen from $`g h`, the frames of {lean}`D` scaled by {lean}`t` are those seen from {lean}`g`,
moved by $`h^{-1}`. -/
theorem adelicFramesAt_mul_left (g h : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    D.adelicFramesAt (g * h) t =
      ((↑(h⁻¹ : adelicUnitaryGroup E s).val.1 : Matrix n n (InfiniteAdeleRing E)) *
          (D.adelicFramesAt g t).1,
        (↑(h⁻¹ : adelicUnitaryGroup E s).val.2 : Matrix n n 𝔸ᶠ[E]) *
          (D.adelicFramesAt g t).2) :=
  Prod.ext (by simp [-adelicFrames_fst, Matrix.mul_assoc])
    (by simp [-adelicFrames_snd, Matrix.mul_assoc])

/-- Scaling the frames of {lean}`D` seen from {lean}`g` by $`t u` is scaling them by {lean}`t` and
then by {lean}`u`. -/
theorem adelicFramesAt_mul_right (g : adelicUnitaryGroup E s)
    (t u : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    D.adelicFramesAt g (t * u) =
      ((D.adelicFramesAt g t).1 * frameScaling n₀ u.1,
        (D.adelicFramesAt g t).2 * frameScaling n₀ u.2) :=
  Prod.ext (by simp [-adelicFrames_fst, frameScaling_mul, Matrix.mul_assoc])
    (by simp [-adelicFrames_snd, frameScaling_mul, Matrix.mul_assoc])

/-- The point $`1` is adapted to $`1` exactly when the splitting is base-adapted. -/
@[simp]
theorem isAdapted_one_one_iff : D.IsAdapted 1 1 ↔ IsBaseAdapted V V₀ D := by
  rw [isAdapted_iff, adelicFramesAt_one_one, isBaseAdapted_iff]

variable {D} in
/-- A point adapted to {lean}`D` and {lean}`t` stays adapted to {lean}`D` and {lean}`t` after right
multiplication by an element of the standard compact subgroup $`K_{\max}`. -/
theorem IsAdapted.mul_of_mem_maxCompact {g κ : adelicUnitaryGroup E s}
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hg : D.IsAdapted g t)
    (hκ : κ ∈ adelicUnitaryGroup.maxCompact E s) : D.IsAdapted (g * κ) t := by
  rw [isAdapted_iff, adelicFramesAt_mul_left]
  exact (adelicUnitaryGroup.mem_maxCompact_iff_isOrthoIntegral.mp (inv_mem hκ)).mul
    (isAdapted_iff.mp hg)

/-- At the infinite places, the frames of {lean}`D` seen from any {lean}`g` and scaled by any
{lean}`t` have the Gram matrix
$`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \operatorname{diag}(s_0)\right)`
for the form $`\operatorname{diag}(s)`.
-/
theorem conjTranspose_mul_mul_adelicFramesAt_fst (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (D.adelicFramesAt g t).1 =
      fromBlocks (JD p _) 0 0 (diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) := by
  rw [adelicFramesAt_fst, adelicFrames_fst_eq_fromCols_infiniteSplitting]
  refine D.infiniteSplitting.conjTranspose_mul_mul_frameScaling ?_ t.1
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroupOf_iff.1 (g⁻¹).property.1

/-- At the finite places, the frames of {lean}`D` seen from any {lean}`g` and scaled by any
{lean}`t` have the Gram matrix
$`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, 1\right)`. -/
theorem conjTranspose_mul_adelicFramesAt_snd (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).2ᴴ * (D.adelicFramesAt g t).2 = fromBlocks (JD p _) 0 0 1 := by
  rw [← Matrix.mul_one (D.adelicFramesAt g t).2ᴴ, adelicFramesAt_snd,
    adelicFrames_snd_eq_fromCols_finiteSplitting]
  refine D.finiteSplitting.conjTranspose_mul_mul_frameScaling ?_ t.2
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroupOf_iff.1 (unitaryGroupOf_one.ge (g⁻¹).property.2)

/-- *Sylvester's law of inertia over the infinite adeles.* If
$`M^H \operatorname{diag}(s) M = \operatorname{diag}(\sigma)` for sign vectors {lean}`s` on
{lean}`n` and {lean}`σ` on {lean}`m`, with $`|n| = |m|`, then some bijection $`e : m \simeq n` has
$`s(e(j)) = \sigma(j)` for every $`j`. -/
private theorem exists_equiv_of_conjTranspose_mul_diagonal_mul_eq_infiniteAdeleRing
    {m : Type*} [Fintype m] [DecidableEq m] {σ : m → ℤˣ} {M : Matrix n m (InfiniteAdeleRing E)}
    (hcard : Fintype.card n = Fintype.card m)
    (hM : Mᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M =
      diagonal fun j ↦ ((σ j : ℤ) : InfiniteAdeleRing E)) :
    ∃ e : m ≃ n, ∀ j, s (e j) = σ j := by
  -- Evaluate at one infinite place `w`, where the adeles embed into `ℂ`.
  let w : InfinitePlace E := Classical.ofNonempty
  let ψ : InfiniteAdeleRing E →+* ℂ :=
    (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
  have hψ (a : InfiniteAdeleRing E) : ψ (star a) = star (ψ a) :=
    InfiniteAdeleRing.extensionEmbedding_star_apply a w
  refine exists_equiv_of_conjTranspose_mul_diagonal_mul_eq (h := M.map ψ) hcard ?_
  simpa [Matrix.map_mul, conjTranspose_map ψ hψ, diagonal_map] using congrArg (·.map ψ) hM

/-- A pair of matrices whose columns have the Gram matrix $`\operatorname{diag}(\sigma)` at the
infinite places and $`1` at the finite places, for a sign vector $`\sigma = s \circ e`, is the
matrix of a point of $`G(s)` with columns reordered by {lean}`e`. -/
private theorem exists_val_submatrix_eq {m : Type*} [DecidableEq m] (e : m ≃ n)
    {M₁ : Matrix n m (InfiniteAdeleRing E)} {M₂ : Matrix n m 𝔸ᶠ[E]}
    (hM₁ : M₁ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M₁ =
      diagonal fun j ↦ ((s (e j) : ℤ) : InfiniteAdeleRing E))
    (hM₂ : M₂ᴴ * M₂ = 1) :
    ∃ γ : adelicUnitaryGroup E s,
      (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e = M₁ ∧
        (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e = M₂ := by
  have hγ₁ : star (M₁.submatrix id e.symm) *
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M₁.submatrix id e.symm =
        diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E) := by
    rw [star_eq_conjTranspose, conjTranspose_submatrix_id_mul_mul_submatrix_id, hM₁,
      submatrix_diagonal_equiv]
    simp [Function.comp_def]
  have hγ₂ : star (M₂.submatrix id e.symm) * M₂.submatrix id e.symm = 1 := by
    rw [star_eq_conjTranspose, ← Matrix.mul_one (M₂.submatrix id e.symm)ᴴ,
      conjTranspose_submatrix_id_mul_mul_submatrix_id, Matrix.mul_one, hM₂, submatrix_one_equiv]
  refine ⟨adelicUnitaryGroup.ofMatrix _ hγ₁ _ hγ₂, ?_, ?_⟩
  · rw [adelicUnitaryGroup.val_fst_ofMatrix, submatrix_submatrix, Function.comp_id,
      e.symm_comp_self, submatrix_id_id]
  · rw [adelicUnitaryGroup.val_snd_ofMatrix, submatrix_submatrix, Function.comp_id,
      e.symm_comp_self, submatrix_id_id]

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
include hcO hεO

/-- *Adapted points exist.* Let {lean}`D` split {lean}`V` over {lean}`V₀` along {lean}`p`. For every
$`t \in \operatorname{GL}_p(\mathbb{A})` there are $`\gamma \in G(s)` adapted to {lean}`t` and a
bijection $`e : (p \oplus p) \oplus n_0 \simeq n` such that $`s \circ e` is the sign vector of
$`H_p \oplus V_0` ($`+1`, $`-1` on the two copies of {lean}`p`, then {lean}`s₀`), and the matrix of
$`\gamma` with columns reordered by $`e` is
$`(x^{-1} l (t^{-1})^*, x^{-1} k t, x^{-1} \iota x_0) \cdot \operatorname{diag}(x_H, 1)`, with
$`x_H` the adelic frame of the hyperbolic space $`H_p` of {lean}`c` and {lean}`ε`. -/
theorem exists_isAdapted (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ∃ γ : adelicUnitaryGroup E s, D.IsAdapted γ t ∧
      ∃ e : (p ⊕ p) ⊕ n₀ ≃ n, s ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀ ∧
        (D.adelicFramesAt 1 t).1 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.1 0 0
              (1 : Matrix n₀ n₀ (InfiniteAdeleRing E)) =
          (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e ∧
        (D.adelicFramesAt 1 t).2 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.2 0 0
              (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) =
          (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e := by
  set H := FramedHermitianSpace.hyperbolic (E := E) p hc hε
  set σ : (p ⊕ p) ⊕ n₀ → ℤˣ := Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀
  set m₁ := (D.adelicFramesAt 1 t).1 *
    fromBlocks (H.frame.1 : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 (1 : Matrix n₀ n₀ (InfiniteAdeleRing E))
  set m₂ := (D.adelicFramesAt 1 t).2 *
    fromBlocks (H.frame.2 : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 (1 : Matrix n₀ n₀ 𝔸ᶠ[E])
  -- The columns `m` have the Gram matrix `diag(σ)` at the infinite places and `1` at the finite
  -- places.
  have hH₁ := H.star_mul_gram_mul_fst
  have hH₂ := H.star_mul_gram_mul_snd
  rw [FramedHermitianSpace.gram_hyperbolic, JD_map, star_eq_conjTranspose] at hH₁ hH₂
  have hm₁ : m₁ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * m₁ =
      diagonal fun j ↦ ((σ j : ℤ) : InfiniteAdeleRing E) :=
    (conjTranspose_mul_fromBlocks_mul_mul_fromBlocks
      (D.conjTranspose_mul_mul_adelicFramesAt_fst 1 t) hH₁).trans (by simp [σ, fromBlocks_diagonal])
  have hm₂ : m₂ᴴ * m₂ = 1 := by
    have h := conjTranspose_mul_fromBlocks_mul_mul_fromBlocks (B := 1)
      (F := (D.adelicFramesAt 1 t).2)
      (by rw [Matrix.mul_one]; exact D.conjTranspose_mul_adelicFramesAt_snd 1 t) hH₂
    rw [Matrix.mul_one, fromBlocks_one] at h
    exact h
  -- Sylvester's law of inertia reorders `σ` into `s`, and the columns of `m` reordered by `e` are
  -- the matrix of some `γ ∈ G(s)`.
  obtain ⟨e, he⟩ := exists_equiv_of_conjTranspose_mul_diagonal_mul_eq_infiniteAdeleRing
    (by rw [D.card_eq, Fintype.card_sum, Fintype.card_sum]; ring) hm₁
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_val_submatrix_eq (s := s) e (M₁ := m₁)
    (by simpa only [he] using hm₁) hm₂
  refine ⟨γ, ?_, e, funext he, hγ₁.symm, hγ₂.symm⟩
  -- The frames seen from `γ` are `diag(x_H⁻¹, 1)` with its rows reordered by `e`.
  have h₁ : (D.adelicFramesAt γ t).1 = (1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e *
      fromBlocks (↑H.frame.1⁻¹ : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 1 := by
    rw [adelicFramesAt_fst, InvMemClass.coe_inv, Prod.fst_inv, Matrix.mul_assoc,
      ← inv_mul_eq_submatrix_one_mul_fromBlocks γ.val.1 H.frame.1
        (F := (D.adelicFramesAt 1 t).1) hγ₁]
    simp [-adelicFrames_fst]
  have h₂ : (D.adelicFramesAt γ t).2 = (1 : Matrix n n 𝔸ᶠ[E]).submatrix id e *
      fromBlocks (↑H.frame.2⁻¹ : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 1 := by
    rw [adelicFramesAt_snd, InvMemClass.coe_inv, Prod.snd_inv, Matrix.mul_assoc,
      ← inv_mul_eq_submatrix_one_mul_fromBlocks γ.val.2 H.frame.2
        (F := (D.adelicFramesAt 1 t).2) hγ₂]
    simp [-adelicFrames_snd]
  rw [isAdapted_iff, ← Prod.mk.eta (p := D.adelicFramesAt γ t), h₁, h₂]
  simpa only [Equiv.coe_refl] using
    ((IsOrthoIntegral.one (E := E) (n := n)).submatrix (Equiv.refl n) e.injective).mul
      ((FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO hεO).fromBlocks
        (IsOrthoIntegral.one (n := n₀)))

end TauCeti.IsotropicSplitting
