/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.AuslanderReiten.DualPresentation
public import TauCeti.Algebra.Module.AuslanderReiten.Torsionfree
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# $`k`-torsionfree right modules are $`k`-th syzygies

A right $`A`-module is a left $`A^{mop}`-module, so the left-module theory applied over $`A^{mop}`
describes right modules. Its transposes are then modules over the double opposite $`A^{mopmop}`,
with $`\operatorname{Ext}` computed into $`A^{mop}`. The natural transpose of a right module $`N` is
instead the left $`A`-module {name}`TauCeti.FiniteProjectivePresentation.rightTranspose` of $`Q`,
dualizing a finite projective presentation $`Q` into $`A`
({name}`TauCeti.FiniteProjectivePresentation.rightTranspose`). This file compares the two on
$`\operatorname{Ext}`: restriction of scalars along $`A \simeq_{+*} A^{mopmop}` is an equivalence of
module categories carrying the first transpose to the right transpose and $`A^{mop}` to $`A`, so the
two $`\operatorname{Ext}` groups vanish together.

With this comparison, Auslander–Bridger's theorem that $`k`-torsionfree modules are $`k`-th syzygies
({name}`TauCeti.AuslanderReitenTranspose.isSyzygy_of_ext_eq_zero`) applies to right modules: if
$`\operatorname{Ext}^i(\operatorname{Tr} N, A) = 0` for $`1 \le i \le k`, where
$`\operatorname{Tr} N` is the right transpose, then $`N` is a $`k`-th syzygy of right modules.

## Main definitions

* {forward}`TauCeti.FiniteProjectivePresentation.restrictScalarsTransposeIso`: restricting scalars
  carries the transpose over $`A^{mop}` to the right transpose. The regular module is handled by
  {name}`ModuleCat.restrictScalarsOpOpIso`.

## Main results

* {forward}`TauCeti.FiniteProjectivePresentation.ext_transpose_eq_zero_iff_ext_rightTranspose_eq_zero`:
  the two transposes have the same vanishing of $`\operatorname{Ext}` into the ring.
* {forward}`TauCeti.FiniteProjectivePresentation.isSyzygy_of_ext_rightTranspose_eq_zero`:
  $`k`-torsionfree right modules are $`k`-th syzygies.

## References

* M. Auslander, M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969), Theorem 2.17.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe w u

namespace TauCeti.FiniteProjectivePresentation

variable {A : Type u} [Ring A] {N : ModuleCat.{u} Aᵐᵒᵖ} (Q : FiniteProjectivePresentation N)

/-- Restricting scalars along {lean}`A ≃+* Aᵐᵒᵖᵐᵒᵖ` carries the transpose of {lean}`Q` over
$`A^{mop}` to the right transpose of {lean}`Q`. -/
noncomputable def restrictScalarsTransposeIso :
    (ModuleCat.restrictScalars.{u} (RingEquiv.opOp A).toRingHom).obj
      (ModuleCat.of Aᵐᵒᵖᵐᵒᵖ (AuslanderReitenTranspose Q.p)) ≅ Q.rightTranspose :=
  let X := (ModuleCat.restrictScalars.{u} (RingEquiv.opOp A).toRingHom).obj
    (ModuleCat.of Aᵐᵒᵖᵐᵒᵖ (AuslanderReitenTranspose Q.p))
  let e : X ≃ₗ[A] Q.rightTranspose :=
    { Q.rightTransposeEquiv.symm.toAddEquiv with
      map_smul' := fun a (x : AuslanderReitenTranspose Q.p) ↦
        (Q.rightTransposeEquiv.symm.map_smulₛₗ (RingEquiv.opOp A a) x).trans (by simp) }
  e.toModuleIso

variable [HasExt.{w} (ModuleCat.{u} Aᵐᵒᵖᵐᵒᵖ)] [HasExt.{w} (ModuleCat.{u} A)]

/-- *Comparing the two transposes of a right module on {name}`Ext`*: $`\operatorname{Ext}^n` of the
transpose of {lean}`Q` over $`A^{mop}` into $`A^{mop}`, computed over the double opposite, vanishes
exactly when $`\operatorname{Ext}^n` of the right transpose of {lean}`Q` into {lean}`A` vanishes. -/
theorem ext_transpose_eq_zero_iff_ext_rightTranspose_eq_zero (n : ℕ) :
    (∀ e : Ext.{w} (ModuleCat.of Aᵐᵒᵖᵐᵒᵖ (AuslanderReitenTranspose Q.p))
      (ModuleCat.of Aᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖ) n, e = 0) ↔
      ∀ e : Ext.{w} Q.rightTranspose (ModuleCat.of A A) n, e = 0 := by
  -- Restriction of scalars along `A ≃+* Aᵐᵒᵖᵐᵒᵖ` is an equivalence, which preserves `Ext`.
  let E := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.opOp A)).extAddEquiv.{w, w}
    (ModuleCat.of Aᵐᵒᵖᵐᵒᵖ (AuslanderReitenTranspose Q.p)) (ModuleCat.of Aᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖ) n |>.trans
    (extAddEquivOfIso Q.restrictScalarsTransposeIso (ModuleCat.restrictScalarsOpOpIso A) n)
  exact ⟨fun h e ↦ by simpa using congrArg E (h (E.symm e)),
    fun h e ↦ E.injective (by rw [h (E e), map_zero])⟩

end TauCeti.FiniteProjectivePresentation

namespace TauCeti

variable {A : Type u} [Ring A] [HasExt.{w} (ModuleCat.{u} Aᵐᵒᵖᵐᵒᵖ)] [HasExt.{w} (ModuleCat.{u} A)]

/-- *{lean}`k`-torsionfree right modules are {lean}`k`-th syzygies* (Auslander-Bridger): over a left
Noetherian ring {lean}`A`, if a right module {lean}`N` has a finite projective presentation
{lean}`Q` whose right transpose $`\operatorname{Tr} N` satisfies
$`\operatorname{Ext}^i(\operatorname{Tr} N, A) = 0` for $`1 \le i \le k`, then there is an exact
sequence $`0 \longrightarrow N \longrightarrow Q_1 \longrightarrow \cdots \longrightarrow Q_k` of
right modules with every $`Q_i` finitely generated projective. -/
theorem FiniteProjectivePresentation.isSyzygy_of_ext_rightTranspose_eq_zero [IsNoetherianRing A]
    {N : ModuleCat.{u} Aᵐᵒᵖ} (Q : FiniteProjectivePresentation N) (k : ℕ)
    (hext : ∀ i, 0 < i → i ≤ k → ∀ e : Ext.{w} Q.rightTranspose (ModuleCat.of A A) i, e = 0) :
    ObjectProperty.IsSyzygy
      (fun X : ModuleCat.{u} Aᵐᵒᵖ ↦ Module.Finite Aᵐᵒᵖ X ∧ Module.Projective Aᵐᵒᵖ X) k N := by
  have : IsNoetherianRing Aᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv A (RingEquiv.opOp A)
  have := Q.finite₀
  have := Q.finite₁
  have := Q.projective₀
  have := Q.projective₁
  -- Auslander–Bridger over `Aᵐᵒᵖ`, with its hypothesis read through the comparison of transposes.
  exact AuslanderReitenTranspose.isSyzygy_of_ext_eq_zero Q.exact Q.surjective k
    fun i hi hik ↦ (Q.ext_transpose_eq_zero_iff_ext_rightTranspose_eq_zero i).2 (hext i hi hik)

end TauCeti
