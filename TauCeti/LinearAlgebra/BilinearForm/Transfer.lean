/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.Algebra.Algebra.Frobenius.DivisionRing
public import TauCeti.LinearAlgebra.BilinearForm.PiSimilitude
import scripts.DocRoles

set_option doc.verso true

/-!
# Transfer of bilinear forms along a linear functional

Let $`K` be an $`F`-algebra and $`M` a $`K`-module which is also an $`F`-module compatibly. For a
$`K`-bilinear form $`B` on $`M` and an $`F`-linear functional $`f` from $`K` to $`F`, Mathlib's
{name}`LinearMap.compBilinForm` applied to $`f` and $`B` is the $`F`-bilinear form $`f \circ B` on
$`M`. It is the bilinear counterpart of the Scharlau transfer
{name (scope := "TauCeti.LinearAlgebra.QuadraticForm.Transfer.Basic")}`QuadraticMap.scharlauTransfer`
of quadratic forms. For the trace $`f` equal to {name}`Algebra.trace` for $`F` and $`K` of a finite
extension of fields it restricts a symplectic space over $`K` to a symplectic space over $`F`.

More generally, for a Frobenius functional $`f` between commutative semirings, transfer
preserves the orthogonal of every $`K`-submodule. Indeed, testing on all multiples of a
vector tests the value of the original form against the entire multiplication pairing
of $`f`. Taking the whole module and flipping the form recovers both separation conditions.

When $`K` is a field and $`f` is nonzero, transfer loses no information. Every nonzero $`x : K` has
a multiple $`a \cdot x` outside the kernel of $`f`, since a nonzero functional on a division ring is
a Frobenius functional ({name}`LinearMap.isFrobeniusFunctional_iff_ne_zero`). So transfer is
injective on bilinear forms, and it preserves and reflects left and right separation and
nondegeneracy. A $`K`-linear endomorphism scales the transferred form by $`c : F` exactly when it
scales $`B` by {name}`algebraMap` from $`F` to $`K` applied to $`c`. None of this needs finiteness
or separability. Transfer along any functional preserves alternation, but need not reflect it in
characteristic two: for $`K = F_2(s)` over $`F = F_2(s^2)` every square lies in $`F`, so a
functional vanishing on $`F` transfers the non-alternating form $`x \cdot y` on $`K` to an
alternating one.

For the trace of a finite extension of fields $`K / F`, the transfer of a nondegenerate form on a
nonzero space is nondegenerate exactly when $`K / F` is separable: the trace of an inseparable
extension vanishes, and so does every form transferred along it.

For a finite separable extension $`K / F`, applied to the orthogonal sum
{name}`LinearMap.BilinForm.pi` of a family $`\psi i` of nondegenerate alternating forms, for
instance of $`r` copies of one form $`\psi` on $`V`, this gives the nondegenerate alternating
$`F`-bilinear form $`\Psi((v_i), (w_i)) = \operatorname{Tr}_{K/F}(\sum_i \psi(v_i, w_i))` on $`V^r`.
This is the symplectic form through which a symplectic representation over $`K` is restricted to
$`F`. A family $`(g_i)` of $`K`-linear endomorphisms is an $`F`-similitude of $`\Psi` with
multiplier $`c : F` exactly when every $`g_i` is a similitude of $`\psi i` with the common
multiplier {name}`algebraMap` from $`F` to $`K` applied to $`c`; so independent multipliers in $`K`
do not give similitudes of $`\Psi`.

On groups, regarding a $`K`-linear automorphism as an $`F`-linear one embeds the similitudes of $`B`
with multipliers in $`F^x` into the similitude group of the transfer $`f \circ B`, keeping the
multiplier. Along a nonzero functional its image consists of the $`K`-linear similitudes. Composed
with the block-diagonal embedding {name}`LinearMap.BilinForm.piSimilitudeHom`, this embeds the group
of families $`(g_i)` of similitudes of the $`\psi i` with one common multiplier $`c \in F^x` into
the similitude group of $`\Psi`, with image the similitudes of $`\Psi` acting block-diagonally by
$`K`-linear automorphisms. For the trace of a finite separable extension and nondegenerate
alternating $`\psi i` this is the restriction-of-scalars embedding of a product of symplectic
similitude groups with a common multiplier into the symplectic similitude group of $`\Psi`. The
multiplier is part of an element of these groups, so the embedding is injective also for the empty
family and the zero space.

## Main declarations

* {forward}`LinearMap.compBilinForm_injective`: transfer along a nonzero functional is injective.
* {forward}`LinearMap.BilinForm.IsAlt.compBilinForm`: transfer preserves alternation.
* {forward}`LinearMap.compBilinForm_transpose`: a transpose of a form is a transpose of every
  transfer.
* {forward}`LinearMap.compBilinForm_prod`: transfer of an orthogonal sum is the orthogonal sum of
  the transfers.
* {forward}`LinearMap.separatingLeft_compBilinForm_iff`,
  {forward}`LinearMap.separatingRight_compBilinForm_iff`,
  {forward}`LinearMap.nondegenerate_compBilinForm_iff`: transfer along a nonzero functional
  preserves and reflects separation and nondegeneracy.
* {forward}`LinearMap.injective_flip_compBilinForm_iff`: transfer along a nonzero functional
  preserves and reflects injectivity of $`y \mapsto B (\cdot, y)`.
* {forward}`LinearMap.compl₁₂_compBilinForm_eq_smul_iff`: for a nonzero functional, the $`K`-linear
  similitudes of the transferred form are the similitudes of the original form with a multiplier
  from $`F`.
* {forward}`LinearMap.nondegenerate_trace_compBilinForm_iff`: the trace transfer of a nondegenerate
  form on a nonzero space is nondegenerate exactly for separable extensions.
* {forward}`LinearMap.BilinForm.Nondegenerate.trace_compBilinForm`: for a finite separable
  extension, the trace transfer of a nondegenerate form is nondegenerate.
* {forward}`LinearMap.compl₁₂_compBilinForm_pi_piMap_eq_smul_iff`: for a nonzero functional, the
  similitudes of the transferred orthogonal sum given by families of $`K`-linear maps are the
  families of similitudes with one common multiplier from $`F`.
* {forward}`LinearMap.compl₁₂_compBilinForm_pi_piMap_eq_smul_iff_eq_algebraMap`: a family of
  similitudes of nonzero forms with multipliers $`d(i) : K` is a similitude of the transferred
  orthogonal sum with multiplier $`c : F` exactly when every $`d(i)` equals $`c`.
* {forward}`LinearMap.compBilinFormSimilitudeHom`: restriction of scalars from the similitudes of
  $`B` with multipliers in $`F^x` to the similitude group of $`f \circ B`, injective
  ({forward}`LinearMap.compBilinFormSimilitudeHom_injective`), with image the $`K`-linear
  similitudes along a nonzero functional
  ({forward}`LinearMap.mem_range_compBilinFormSimilitudeHom_iff`).
* {forward}`LinearMap.mem_range_compBilinFormSimilitudeHom_comp_piSimilitudeHom_iff`: the image of
  the restriction-of-scalars embedding of the common-multiplier similitudes of a family consists of
  the block-diagonal $`K`-linear similitudes of the transferred orthogonal sum.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, Proposition 3.1.12.
* W. Scharlau, _Quadratic and Hermitian Forms_ (1985), Chapter 2, §5.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap

section Semiring

variable {F K M : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K] [AddCommMonoid M]
  [Module K M] [Module F M] [IsScalarTower F K M]

/-- The transfer of an alternating form is alternating. -/
theorem BilinForm.IsAlt.compBilinForm {B : BilinForm K M} (hB : B.IsAlt) (f : K →ₗ[F] F) :
    (f.compBilinForm B).IsAlt := fun x ↦ by
  simp [hB.self_eq_zero x]

/-- A transpose {lean}`τ` of {lean}`B`, that is {lean}`B (τ x) y = B y x`, is a transpose of every
transfer $`f \circ B`. -/
theorem compBilinForm_transpose (f : K →ₗ[F] F) {B : BilinForm K M} {τ : M → M}
    (hτ : ∀ x y, B (τ x) y = B y x) (x y : M) :
    f.compBilinForm B (τ x) y = f.compBilinForm B y x := by
  simp only [compBilinForm_apply_apply, hτ]

/-- Transfer along the zero functional is zero. -/
@[simp]
theorem zero_compBilinForm (B : BilinForm K M) : (0 : K →ₗ[F] F).compBilinForm B = 0 := by
  ext x y
  simp

/-- Transfer along the identity of the scalars is the identity. -/
@[simp]
theorem id_compBilinForm (B : BilinForm K M) : (LinearMap.id : K →ₗ[K] K).compBilinForm B = B := by
  ext x y
  simp

/-- Flipping commutes with transfer. -/
@[simp]
theorem flip_compBilinForm (f : K →ₗ[F] F) (B : BilinForm K M) :
    LinearMap.flip (f.compBilinForm B) = f.compBilinForm (LinearMap.flip B) := by
  ext x y
  simp

/-- Transfer commutes with multiplication by a scalar from {lean}`F`. -/
@[simp]
theorem compBilinForm_smul (f : K →ₗ[F] F) (c : F) (B : BilinForm K M) :
    f.compBilinForm (c • B) = c • f.compBilinForm B := by
  ext x y
  simp [-smul_eq_mul]

/-- Transfer of the orthogonal sum {lean}`B.prod C` is the orthogonal sum of the transfers:
{lean}`f.compBilinForm (B.prod C) = (f.compBilinForm B).prod (f.compBilinForm C)`. -/
@[simp]
theorem compBilinForm_prod {N : Type*} [AddCommMonoid N] [Module K N] [Module F N]
    [IsScalarTower F K N] (f : K →ₗ[F] F) (B : BilinForm K M) (C : BilinForm K N) :
    f.compBilinForm (B.prod C) = (f.compBilinForm B).prod (f.compBilinForm C) :=
  LinearMap.ext₂ fun x y ↦ by simp

/-- Precomposing a transferred form with {lean}`K`-linear maps transfers the precomposed form. -/
@[simp]
theorem compl₁₂_compBilinForm {N : Type*} [AddCommMonoid N] [Module K N] [Module F N]
    [IsScalarTower F K N] (f : K →ₗ[F] F) (B : BilinForm K M) (g h : N →ₗ[K] M) :
    (f.compBilinForm B).compl₁₂ (g.restrictScalars F) (h.restrictScalars F) =
      f.compBilinForm (B.compl₁₂ g h) := by
  ext x y
  simp

/-- A similitude $`(g, c)` of {lean}`B` with multiplier $`c \in F^x` is, after restriction of
scalars to {lean}`F`, a similitude of every transfer $`f \circ B` with the same multiplier. -/
theorem restrictScalars_mem_similitudeGroup_compBilinForm (f : K →ₗ[F] F) {B : BilinForm K M}
    (p : B.similitudeGroup F) :
    (((p : (M ≃ₗ[K] M) × Fˣ).1.restrictScalars F, (p : (M ≃ₗ[K] M) × Fˣ).2) ∈
      (f.compBilinForm B).similitudeGroup F) :=
  mem_similitudeGroup_iff.2 fun x y ↦ by
    simp [similitudeGroup_map_app, Units.smul_def]

/-- *Restriction of scalars of similitudes.* The embedding $`(g, c) \mapsto (g, c)` of the
similitudes of {lean}`B` with multipliers in $`F^x` into the similitude group of the transfer
$`f \circ B`, regarding a {lean}`K`-linear automorphism as an {lean}`F`-linear one. -/
def compBilinFormSimilitudeHom (f : K →ₗ[F] F) (B : BilinForm K M) :
    B.similitudeGroup F →* (f.compBilinForm B).similitudeGroup F where
  toFun p := ⟨_, restrictScalars_mem_similitudeGroup_compBilinForm f p⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_compBilinFormSimilitudeHom (f : K →ₗ[F] F) (B : BilinForm K M)
    (p : B.similitudeGroup F) :
    (f.compBilinFormSimilitudeHom B p : (M ≃ₗ[F] M) × Fˣ) =
      ((p : (M ≃ₗ[K] M) × Fˣ).1.restrictScalars F, (p : (M ≃ₗ[K] M) × Fˣ).2) := (rfl)

/-- Restriction of scalars of similitudes into the similitude group of a transfer is injective. -/
theorem compBilinFormSimilitudeHom_injective (f : K →ₗ[F] F) (B : BilinForm K M) :
    Function.Injective (f.compBilinFormSimilitudeHom B) := by
  intro p q h
  have h' := congrArg (fun e : (f.compBilinForm B).similitudeGroup F ↦
    (e : (M ≃ₗ[F] M) × Fˣ)) h
  simp only [coe_compBilinFormSimilitudeHom, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (LinearEquiv.restrictScalars_injective F h'.1) h'.2)

namespace IsFrobeniusFunctional

variable {f : K →ₗ[F] F}

/-- Transfer along a Frobenius functional preserves orthogonals of submodules over the
coefficient algebra. -/
theorem orthogonal_compBilinForm (hf : f.IsFrobeniusFunctional) (B : BilinForm K M)
    (W : Submodule K M) :
    (f.compBilinForm B).orthogonal (W.restrictScalars F) =
      (B.orthogonal W).restrictScalars F := by
  ext y
  rw [BilinForm.mem_orthogonal_iff, Submodule.restrictScalars_mem, BilinForm.mem_orthogonal_iff]
  refine ⟨fun hy x hx ↦ hf.eq_zero_of_forall_right fun e ↦ ?_, fun hy x hx ↦ by simp [hy x hx]⟩
  simpa using hy (e • x) (W.smul_mem e hx)

/-- Transfer along a Frobenius functional preserves and reflects right separation. -/
theorem separatingRight_compBilinForm_iff (hf : f.IsFrobeniusFunctional) {B : BilinForm K M} :
    (f.compBilinForm B).SeparatingRight ↔ B.SeparatingRight := by
  refine forall_congr' fun y ↦ imp_congr ?_ Iff.rfl
  simpa only [BilinForm.mem_orthogonal_iff, Submodule.restrictScalars_mem, Submodule.mem_top,
    forall_const] using SetLike.ext_iff.mp (hf.orthogonal_compBilinForm B ⊤) y

/-- Transfer along a Frobenius functional preserves and reflects left separation. -/
theorem separatingLeft_compBilinForm_iff (hf : f.IsFrobeniusFunctional) {B : BilinForm K M} :
    (f.compBilinForm B).SeparatingLeft ↔ B.SeparatingLeft := by
  rw [← flip_separatingRight, flip_compBilinForm, hf.separatingRight_compBilinForm_iff,
    flip_separatingRight]

/-- Transfer along a Frobenius functional preserves and reflects nondegeneracy. -/
theorem nondegenerate_compBilinForm_iff (hf : f.IsFrobeniusFunctional) {B : BilinForm K M} :
    (f.compBilinForm B).Nondegenerate ↔ B.Nondegenerate :=
  and_congr hf.separatingLeft_compBilinForm_iff hf.separatingRight_compBilinForm_iff

end IsFrobeniusFunctional

end Semiring

section Field

variable {F K M : Type*} [CommSemiring F] [Field K] [Algebra F K] [AddCommMonoid M] [Module K M]
  [Module F M] [IsScalarTower F K M] {f : K →ₗ[F] F}

/-- Transfer along a nonzero functional is injective on bilinear forms. -/
theorem compBilinForm_injective (hf : f ≠ 0) :
    Function.Injective (f.compBilinForm : BilinForm K M → BilinForm F M) := by
  intro B C h
  ext x y
  exact ((isFrobeniusFunctional_iff_ne_zero f).2 hf).eq_of_forall_apply_mul_eq fun a ↦ by
    simpa using congr($h x (a • y))

@[simp]
theorem compBilinForm_inj (hf : f ≠ 0) {B C : BilinForm K M} :
    f.compBilinForm B = f.compBilinForm C ↔ B = C :=
  (compBilinForm_injective hf).eq_iff

/-- The transfer along a nonzero functional is left-separating exactly when the form is. -/
theorem separatingLeft_compBilinForm_iff (hf : f ≠ 0) {B : BilinForm K M} :
    (f.compBilinForm B).SeparatingLeft ↔ B.SeparatingLeft :=
  ((isFrobeniusFunctional_iff_ne_zero f).2 hf).separatingLeft_compBilinForm_iff

/-- The transfer along a nonzero functional is right-separating exactly when the form is. -/
theorem separatingRight_compBilinForm_iff (hf : f ≠ 0) {B : BilinForm K M} :
    (f.compBilinForm B).SeparatingRight ↔ B.SeparatingRight :=
  ((isFrobeniusFunctional_iff_ne_zero f).2 hf).separatingRight_compBilinForm_iff

/-- The transfer along a nonzero functional is nondegenerate exactly when the form is. -/
theorem nondegenerate_compBilinForm_iff (hf : f ≠ 0) {B : BilinForm K M} :
    (f.compBilinForm B).Nondegenerate ↔ B.Nondegenerate :=
  ((isFrobeniusFunctional_iff_ne_zero f).2 hf).nondegenerate_compBilinForm_iff

/-- *Similitudes of a transferred form.* A {lean}`K`-linear endomorphism {lean}`g` scales the
transfer of {lean}`B` along a nonzero functional by $`c : F` exactly when it scales {lean}`B` by
{lean}`algebraMap F K c`. -/
theorem compl₁₂_compBilinForm_eq_smul_iff (hf : f ≠ 0) {B : BilinForm K M} {g : M →ₗ[K] M}
    {c : F} :
    (f.compBilinForm B).compl₁₂ (g.restrictScalars F) (g.restrictScalars F) =
        c • f.compBilinForm B ↔
      B.compl₁₂ g g = algebraMap F K c • B := by
  rw [compl₁₂_compBilinForm, algebraMap_smul, ← compBilinForm_smul, compBilinForm_inj hf]

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
  [∀ i, Module F (V i)] [∀ i, IsScalarTower F K (V i)]

/-- *Similitudes of a transferred orthogonal sum.* A family $`(g_i)` of {lean}`K`-linear
endomorphisms scales the transfer of the orthogonal sum of the $`\psi i` along a nonzero functional
by $`c : F` exactly when every $`g_i` scales $`\psi i` by the common multiplier
{lean}`algebraMap F K c`. -/
theorem compl₁₂_compBilinForm_pi_piMap_eq_smul_iff (hf : f ≠ 0) {ψ : ∀ i, BilinForm K (V i)}
    {g : ∀ i, V i →ₗ[K] V i} {c : F} :
    (f.compBilinForm (BilinForm.pi ψ)).compl₁₂ ((LinearMap.piMap g).restrictScalars F)
        ((LinearMap.piMap g).restrictScalars F) = c • f.compBilinForm (BilinForm.pi ψ) ↔
      ∀ i, (ψ i).compl₁₂ (g i) (g i) = algebraMap F K c • ψ i := by
  rw [compl₁₂_compBilinForm_eq_smul_iff hf, BilinForm.compl₁₂_pi_piMap,
    ← BilinForm.pi_smul, BilinForm.pi_inj, funext_iff]
  simp only [Pi.smul_apply]

/-- *Independent multipliers.* Let each $`g_i` be a similitude of a nonzero form $`\psi i` with
multiplier $`d(i) : K`. Then the family $`(g_i)` scales the transfer of the orthogonal sum along a
nonzero functional by $`c : F` exactly when every $`d(i)` is {lean}`algebraMap F K c`. So families
of similitudes with independent multipliers in {lean}`K` are not similitudes of the transfer. -/
theorem compl₁₂_compBilinForm_pi_piMap_eq_smul_iff_eq_algebraMap (hf : f ≠ 0)
    {ψ : ∀ i, BilinForm K (V i)} (hψ : ∀ i, ψ i ≠ 0) {g : ∀ i, V i →ₗ[K] V i} {d : ι → K}
    (hg : ∀ i, (ψ i).compl₁₂ (g i) (g i) = d i • ψ i) {c : F} :
    (f.compBilinForm (BilinForm.pi ψ)).compl₁₂ ((LinearMap.piMap g).restrictScalars F)
        ((LinearMap.piMap g).restrictScalars F) = c • f.compBilinForm (BilinForm.pi ψ) ↔
      ∀ i, d i = algebraMap F K c := by
  rw [compl₁₂_compBilinForm_pi_piMap_eq_smul_iff hf]
  refine forall_congr' fun i ↦ ?_
  rw [hg]
  exact (smul_left_injective K (M := BilinForm K (V i)) (hψ i)).eq_iff

/-- *Similitudes of a transfer that come from {lean}`K`.* Along a nonzero functional, a similitude
of the transfer $`f \circ B` comes from a similitude of {lean}`B` with a multiplier in $`F^x`
exactly when it is {lean}`K`-linear. -/
theorem mem_range_compBilinFormSimilitudeHom_iff (hf : f ≠ 0) {B : BilinForm K M}
    {p : (f.compBilinForm B).similitudeGroup F} :
    p ∈ (f.compBilinFormSimilitudeHom B).range ↔
      ∃ g : M ≃ₗ[K] M, (p : (M ≃ₗ[F] M) × Fˣ).1 = g.restrictScalars F := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  have h : (f.compBilinForm B).compl₁₂ (g.toLinearMap.restrictScalars F)
      (g.toLinearMap.restrictScalars F) =
        ((p : (M ≃ₗ[F] M) × Fˣ).2 : F) • f.compBilinForm B := by
    ext x y
    simpa [hg, Units.smul_def] using similitudeGroup_map_app _ F p x y
  rw [compl₁₂_compBilinForm_eq_smul_iff hf] at h
  refine ⟨⟨(g, (p : (M ≃ₗ[F] M) × Fˣ).2), mem_similitudeGroup_iff.2 fun x y ↦ ?_⟩,
    Subtype.ext (Prod.ext hg.symm rfl)⟩
  simpa [Units.smul_def] using LinearMap.congr_fun₂ h x y

/-- *The restriction-of-scalars similitude embedding.* Along a nonzero functional, for instance the
trace of a finite separable extension, the composite of the block-diagonal embedding
{name}`LinearMap.BilinForm.piSimilitudeHom` with restriction of scalars embeds the similitudes of
the family {lean}`ψ` with one common multiplier in $`F^x` into the similitude group of the transfer
of the orthogonal sum. Its image consists of the similitudes of the transfer acting block-diagonally
by {lean}`K`-linear automorphisms. -/
theorem mem_range_compBilinFormSimilitudeHom_comp_piSimilitudeHom_iff (hf : f ≠ 0)
    {ψ : ∀ i, BilinForm K (V i)} {p : (f.compBilinForm (BilinForm.pi ψ)).similitudeGroup F} :
    p ∈ ((f.compBilinFormSimilitudeHom (BilinForm.pi ψ)).comp
        (BilinForm.piSimilitudeHom ψ F)).range ↔
      ∃ g : ∀ i, V i ≃ₗ[K] V i,
        (p : ((∀ i, V i) ≃ₗ[F] (∀ i, V i)) × Fˣ).1 =
          (LinearEquiv.piCongrRight g).restrictScalars F := by
  rw [MonoidHom.range_comp]
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rintro ⟨q, ⟨r, rfl⟩, rfl⟩
    exact ⟨(r : (∀ i, V i ≃ₗ[K] V i) × Fˣ).1, by simp⟩
  obtain ⟨q, rfl⟩ := (mem_range_compBilinFormSimilitudeHom_iff hf).2 ⟨_, hg⟩
  refine ⟨q, (BilinForm.mem_range_piSimilitudeHom_iff ψ F).2 ⟨g, ?_⟩, rfl⟩
  simp only [coe_compBilinFormSimilitudeHom] at hg
  exact LinearEquiv.restrictScalars_injective F hg

end Field

section Ring

variable {F K M : Type*} [CommRing F] [Field K] [Algebra F K] [AddCommGroup M] [Module K M]
  [Module F M] [IsScalarTower F K M] {f : K →ₗ[F] F}

/-- Along a nonzero functional, $`y \mapsto (f \circ B) (\cdot, y)` is injective exactly when
$`y \mapsto B (\cdot, y)` is: this is right separation, which transfer preserves and reflects. -/
theorem injective_flip_compBilinForm_iff (hf : f ≠ 0) {B : BilinForm K M} :
    Function.Injective (LinearMap.flip (f.compBilinForm B)) ↔
      Function.Injective (LinearMap.flip B) := by
  rw [← ker_eq_bot, ← separatingRight_iff_flip_ker_eq_bot, separatingRight_compBilinForm_iff hf,
    separatingRight_iff_flip_ker_eq_bot, ker_eq_bot]

end Ring

section Trace

variable {F K M : Type*} [Field F] [Field K] [Algebra F K] [AddCommMonoid M] [Module K M]
  [Module F M] [IsScalarTower F K M]

/-- *Trace transfer and separability.* For a finite extension of fields $`K / F` and a nondegenerate
{lean}`K`-bilinear form {lean}`B` on a nonzero space, the {lean}`F`-bilinear form
$`\operatorname{Tr}_{K/F} \circ B` is nondegenerate exactly when $`K / F` is separable. For an
inseparable extension the trace, and so the transferred form, vanishes. -/
theorem nondegenerate_trace_compBilinForm_iff [FiniteDimensional F K] [Nontrivial M]
    {B : BilinForm K M} (hB : B.Nondegenerate) :
    ((Algebra.trace F K).compBilinForm B).Nondegenerate ↔ Algebra.IsSeparable F K := by
  refine ⟨fun h ↦ ?_, fun _ ↦ (nondegenerate_compBilinForm_iff (Algebra.trace_ne_zero F K)).2 hB⟩
  by_contra hsep
  rw [Algebra.trace_eq_zero_of_not_isSeparable hsep, zero_compBilinForm] at h
  exact BilinForm.not_nondegenerate_zero F M h

/-- For a finite separable extension $`K / F`, the trace transfer $`\operatorname{Tr}_{K/F} \circ B`
of a nondegenerate form is nondegenerate. -/
theorem BilinForm.Nondegenerate.trace_compBilinForm [FiniteDimensional F K]
    [Algebra.IsSeparable F K] {B : BilinForm K M} (hB : B.Nondegenerate) :
    ((Algebra.trace F K).compBilinForm B).Nondegenerate :=
  (nondegenerate_compBilinForm_iff (Algebra.trace_ne_zero F K)).2 hB

end Trace

end LinearMap
