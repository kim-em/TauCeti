/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.LinearAlgebra.Complex.Orientation
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Real and complex orthonormality on Hermitian inner product spaces

Let $`E` be a seminormed group carrying both an {name}`RCLike` inner product over $`\mathbb{k}` (in
particular $`\mathbb{C}`) and a real inner product for the same norm. Because
$`\langle x, y\rangle_{\mathbb{R}} = \operatorname{re} \langle x, y\rangle_{\mathbb{k}}`
({name}`TauCeti.inner_real_eq_re_inner`), unit length is the same over $`\mathbb{R}` and over
$`\mathbb{k}`, while over $`\mathbb{C}` orthogonality $`\langle x, y\rangle_{\mathbb{C}} = 0` splits
into $`\langle x, y\rangle_{\mathbb{R}} = 0` and
$`\operatorname{Im} \langle x, y\rangle_{\mathbb{C}} = 0`.

Consequently, every $`\mathbb{k}`-orthonormal family is $`\mathbb{R}`-orthonormal
({forward}`Orthonormal.real`), and an $`\mathbb{R}`-orthonormal family $`v` is
$`\mathbb{C}`-orthonormal (unitary) if and only if the imaginary parts of its complex inner products
vanish ({forward}`Orthonormal.complex_iff`). Since
$`\operatorname{Im} \langle x, x\rangle_{\mathbb{C}} = 0` holds unconditionally by Hermitian
symmetry, the imaginary condition may be written either pairwise for $`i \ne j` or for all $`i, j`
({forward}`Orthonormal.complex_iff_forall_im_inner_eq_zero`).

Over $`\mathbb{C}`, a complex orthonormal family $`v` moreover gives the real orthonormal family
$`(v i, I \cdot v i)` ({forward}`Orthonormal.complexToReal`), indexed by {forward_lean}`ι × Fin 2`
as the real basis {name}`Module.Basis.complexToReal` underlying a complex basis. For a complex
orthonormal basis $`b` this is the real orthonormal basis {forward}`OrthonormalBasis.complexToReal`
of $`b`, whose underlying basis is {name}`Module.Basis.complexToReal` of the basis
{name}`OrthonormalBasis.toBasis` of $`b` ({forward}`OrthonormalBasis.toBasis_complexToReal`).

## Main definitions

* {forward}`OrthonormalBasis.complexToReal`: the real orthonormal basis $`(b i, I \cdot b i)`
  underlying a complex orthonormal basis $`b`.

## Main results

* {forward}`Orthonormal.real`: every $`\mathbb{k}`-orthonormal family (for
  {forward_lean}`[RCLike 𝕜]`) is $`\mathbb{R}`-orthonormal.
* {forward}`Orthonormal.complex_iff`, {forward}`Orthonormal.complex_iff_forall_im_inner_eq_zero`: an
  $`\mathbb{R}`-orthonormal family is $`\mathbb{C}`-orthonormal if and only if
  $`\operatorname{Im} \langle v(i), v(j)\rangle_{\mathbb{C}} = 0` (pairwise for $`i \ne j`, or for
  all $`i, j`).
* {forward}`Orthonormal.complex_iff_forall_real_inner_I_smul_eq_zero`: equivalently,
  $`\langle I \cdot v(i), v(j)\rangle_{\mathbb{R}} = 0` for all $`i, j`; for a
  $`\mathbb{C}`-orthonormal family this is {forward}`Orthonormal.real_inner_I_smul_eq_zero`, or
  {forward}`Orthonormal.real_inner_ofComplexModule_eq_zero` with the complex structure
  {name}`TauCeti.AlmostComplexStructure.ofComplexModule` of $`E` in place of $`I \cdot \cdot`.
* {forward}`Orthonormal.complexToReal`: the family $`(v i, I \cdot v i)` of a complex orthonormal
  family $`v` is real orthonormal.
* {forward}`OrthonormalBasis.complexToReal_apply`,
  {forward}`OrthonormalBasis.complexToReal_repr_apply`: the vectors and coordinates of
  {forward}`OrthonormalBasis.complexToReal` of a complex orthonormal basis $`b`.
-/

public section

open Module
open scoped InnerProductSpace

namespace Orthonormal

/-- Every {lean}`𝕜`-orthonormal family (over an {name}`RCLike` field {lean}`𝕜`, in particular
$`\mathbb{C}`) is $`\mathbb{R}`-orthonormal for any real inner product sharing the same norm. -/
theorem real {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal 𝕜 v) : Orthonormal ℝ v :=
  ⟨hv.1, fun {_ _} hij ↦ by
    dsimp only
    rw [TauCeti.inner_real_eq_re_inner 𝕜, hv.2 hij, map_zero]⟩

section Complex

variable {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]

/-- An $`\mathbb{R}`-orthonormal family is $`\mathbb{C}`-orthonormal if and only if the off-diagonal
imaginary parts $`\operatorname{Im} \langle v(i), v(j)\rangle_{\mathbb{C}}` vanish. -/
theorem complex_iff {v : ι → E} (hv : Orthonormal ℝ v) :
    Orthonormal ℂ v ↔ Pairwise fun i j ↦ (⟪v i, v j⟫_ℂ).im = 0 := by
  refine ⟨fun hc _ _ hij ↦ by dsimp only; rw [hc.2 hij, Complex.zero_im],
    fun him ↦ ⟨hv.1, fun {_ _} hij ↦ ?_⟩⟩
  dsimp only
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← TauCeti.inner_real_eq_re_inner ℂ, hv.2 hij, Complex.zero_re]
  · rw [him hij, Complex.zero_im]

/-- An $`\mathbb{R}`-orthonormal family is $`\mathbb{C}`-orthonormal if and only if
$`\operatorname{Im} \langle v(i), v(j)\rangle_{\mathbb{C}} = 0` for all $`i, j`, including $`i = j`.
-/
theorem complex_iff_forall_im_inner_eq_zero {v : ι → E} (hv : Orthonormal ℝ v) :
    Orthonormal ℂ v ↔ ∀ i j, (⟪v i, v j⟫_ℂ).im = 0 := by
  rw [hv.complex_iff]
  refine ⟨fun hp i j ↦ ?_, fun hall _ _ _ ↦ hall _ _⟩
  by_cases hij : i = j
  · subst hij; exact inner_self_im (𝕜 := ℂ) (v i)
  · exact hp hij

/-- An $`\mathbb{R}`-orthonormal family {lean}`v` is $`\mathbb{C}`-orthonormal if and only if every
$`I \cdot v i` is $`\mathbb{R}`-orthogonal to every $`v(j)`: the real frame $`(v i, I \cdot v i)` is
then orthonormal. -/
theorem complex_iff_forall_real_inner_I_smul_eq_zero {v : ι → E} (hv : Orthonormal ℝ v) :
    Orthonormal ℂ v ↔ ∀ i j, ⟪Complex.I • v i, v j⟫_ℝ = 0 := by
  rw [hv.complex_iff_forall_im_inner_eq_zero]
  simp [TauCeti.inner_real_eq_re_inner ℂ, inner_smul_left]

/-- In a $`\mathbb{C}`-orthonormal family {lean}`v`, every $`I \cdot v i` is
$`\mathbb{R}`-orthogonal to every {lean}`v j`. -/
theorem real_inner_I_smul_eq_zero {v : ι → E} (hv : Orthonormal ℂ v) (i j : ι) :
    ⟪Complex.I • v i, v j⟫_ℝ = 0 :=
  (hv.real.complex_iff_forall_real_inner_I_smul_eq_zero).1 hv i j

/-- In a $`\mathbb{C}`-orthonormal family {lean}`v`, the image of every {lean}`v i` under the
complex structure of multiplication by {lean}`i` is $`\mathbb{R}`-orthogonal to every {lean}`v j`.
-/
theorem real_inner_ofComplexModule_eq_zero [IsScalarTower ℝ ℂ E] {v : ι → E}
    (hv : Orthonormal ℂ v) (i j : ι) :
    ⟪TauCeti.AlmostComplexStructure.ofComplexModule E (v i), v j⟫_ℝ = 0 := by
  simpa using hv.real_inner_I_smul_eq_zero i j

end Complex

end Orthonormal

section ComplexToReal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]

/-- The family $`(v i, I \cdot v i)`, indexed by {lean}`ι × Fin 2` as in
{name}`Module.Basis.complexToReal`, of a complex orthonormal family {lean}`v` is orthonormal for any
real inner product with the same norm. -/
theorem Orthonormal.complexToReal {v : ι → E} (hv : Orthonormal ℂ v) :
    Orthonormal ℝ fun p : ι × Fin 2 ↦ Complex.basisOneI p.2 • v p.1 := by
  classical
  rw [orthonormal_iff_ite] at hv ⊢
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [TauCeti.inner_real_eq_re_inner ℂ]
  fin_cases k <;> fin_cases l <;>
    simp [inner_smul_left, inner_smul_right, hv, apply_ite]

namespace OrthonormalBasis

variable [Fintype ι] [IsScalarTower ℝ ℂ E]

/-- The real orthonormal basis underlying a complex orthonormal basis {lean}`b`: its vectors are
$`b(i)` at index $`(i, 0)` and $`I \cdot b i` at index $`(i, 1)`. -/
noncomputable def complexToReal (b : OrthonormalBasis ι ℂ E) : OrthonormalBasis (ι × Fin 2) ℝ E :=
  b.toBasis.complexToReal.toOrthonormalBasis <| by
    convert b.orthonormal.complexToReal using 1
    funext ⟨i, k⟩
    simp

/-- The basis underlying {lean}`b.complexToReal` is the real basis {lean}`b.toBasis.complexToReal`.
-/
@[simp]
theorem toBasis_complexToReal (b : OrthonormalBasis ι ℂ E) :
    b.complexToReal.toBasis = b.toBasis.complexToReal :=
  Basis.toBasis_toOrthonormalBasis _ _

/-- The vectors of {lean}`b.complexToReal` are {lean}`Complex.basisOneI k • b i`, that is,
{lean}`b i` and $`I \cdot b i`. -/
@[simp]
theorem complexToReal_apply (b : OrthonormalBasis ι ℂ E) (i : ι) (k : Fin 2) :
    b.complexToReal (i, k) = Complex.basisOneI k • b i := by
  rw [← OrthonormalBasis.coe_toBasis, toBasis_complexToReal, Basis.complexToReal_apply,
    OrthonormalBasis.coe_toBasis]

/-- The real coordinates of a vector in {lean}`b.complexToReal` are the real and imaginary parts of
its complex coordinates in {lean}`b`. -/
@[simp]
theorem complexToReal_repr_apply (b : OrthonormalBasis ι ℂ E) (x : E) (i : ι) (k : Fin 2) :
    b.complexToReal.repr x (i, k) = Complex.basisOneI.repr (b.repr x i) k := by
  rw [← OrthonormalBasis.coe_toBasis_repr_apply, toBasis_complexToReal,
    Basis.complexToReal_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply]

end OrthonormalBasis

end ComplexToReal
