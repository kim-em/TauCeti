/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Infinite
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Components
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Star.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite and infinite idelic reflex norms of a CM type and of its complementary type

Let $`\Phi` be a CM type on a number field $`E`, $`\iota\Phi` its complementary type, and
$`k \subseteq \mathbb{C}` a number field containing the reflex field. The identity
$`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = N_{k/\mathbb{Q}}(a)` on ideles
({name}`TauCeti.CMType.idelicReflexNorm_mul_idelicReflexNorm_star`) holds separately on finite and
on infinite ideles: for $`a \in \mathbb{A}_{k,f}^x`,

$`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = N_{k/\mathbb{Q}}(a)`,

with the finite adele norm $`\mathbb{A}_{k,f} \to \mathbb{A}_{\mathbb{Q},f}`
({name}`TauCeti.GlobalNumberFields.finiteAdeleNorm`) on the right, read in $`\mathbb{A}_{E,f}`
through $`\mathbb{A}_{\mathbb{Q},f} \to \mathbb{A}_{E,f}`; and the same on
$`\mathbb{A}_{k,\infty}^x` with the infinite adele norm. Both follow from the idelic identity by
taking components ({name}`TauCeti.CMType.toFiniteIdele_idelicReflexNorm`,
{name}`TauCeti.CMType.fst_idelicReflexNorm`). This is identity (b) of Milne (_Complex
Multiplication_, Remark 1.24(b), p.16) on the finite ideles, which carry the reflex norm of the
reciprocity laws, and on the infinite ideles.

## Main results

* {forward}`TauCeti.CMType.finiteIdelicReflexNorm_mul_finiteIdelicReflexNorm_star`:
  $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = N_{k/\mathbb{Q}}(a)` on finite ideles.
* {forward}`TauCeti.CMType.infiniteIdelicReflexNorm_mul_infiniteIdelicReflexNorm_star`:
  $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = N_{k/\mathbb{Q}}(a)` on infinite ideles.

## References

* J. S. Milne, _Complex Multiplication_, Remark 1.24(b), p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *The finite idelic reflex norms of {lean}`Φ` and $`\iota\Phi` multiply to the norm.* For a
finite idele $`a \in \mathbb{A}_{k,f}^x`, $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a)` is the finite
adele norm $`N_{k/\mathbb{Q}}(a) \in \mathbb{A}_{\mathbb{Q},f}^x`, extended to
$`\mathbb{A}_{E,f}^x`. -/
theorem finiteIdelicReflexNorm_mul_finiteIdelicReflexNorm_star (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    Φ.finiteIdelicReflexNorm hk a * (star Φ).finiteIdelicReflexNorm (reflexField_star Φ ▸ hk) a =
      Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E).toMonoidHom
        (Units.map (finiteAdeleNorm ℚ k) a) := by
  have h := congrArg (IdeleGroup.toFiniteIdele (𝓞 E) E)
    (idelicReflexNorm_mul_idelicReflexNorm_star Φ hk (IdeleGroup.ofFiniteIdele (𝓞 k) k a))
  rw [map_mul, toFiniteIdele_idelicReflexNorm, toFiniteIdele_idelicReflexNorm,
    IdeleGroup.toFiniteIdele_ofFiniteIdele, toFiniteIdele_ideleExtension] at h
  rw [h]
  ext1
  simp

/-- *The infinite idelic reflex norms of {lean}`Φ` and $`\iota\Phi` multiply to the norm.* For an
infinite idele $`a \in \mathbb{A}_{k,\infty}^x`, $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a)` is the
infinite adele norm $`N_{k/\mathbb{Q}}(a) \in \mathbb{A}_{\mathbb{Q},\infty}^x`, extended to
$`\mathbb{A}_{E,\infty}^x`.
-/
theorem infiniteIdelicReflexNorm_mul_infiniteIdelicReflexNorm_star (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : (InfiniteAdeleRing k)ˣ) :
    Φ.infiniteIdelicReflexNorm hk a *
        (star Φ).infiniteIdelicReflexNorm (reflexField_star Φ ▸ hk) a =
      Units.map (infiniteAdeleExtension ℚ E).toMonoidHom
        (Units.map (infiniteAdeleNorm ℚ k) a) := by
  set b := IdeleGroup.ofInfiniteIdele (𝓞 k) k a
  have hb : Units.map (MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)) b = a :=
    Units.ext (by simp [b])
  have h₁ := fst_idelicReflexNorm Φ hk b
  have h₂ := fst_idelicReflexNorm (star Φ) (reflexField_star Φ ▸ hk) b
  rw [hb] at h₁ h₂
  ext1
  rw [Units.val_mul, ← h₁, ← h₂]
  -- The infinite component of the idelic identity at `b = (a, 1)`.
  refine (congrArg (fun x : IdeleGroup (𝓞 E) E ↦ (x : AdeleRing (𝓞 E) E).1)
    (idelicReflexNorm_mul_idelicReflexNorm_star Φ hk b)).trans ?_
  simp [b]

end CMType

end TauCeti
