/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The comparison theorem for spectral objects indexed by {name}`EInt`

A morphism $`\varphi : X \longrightarrow Y` of spectral objects induces maps on the objects
$`\operatorname{opZ}^n(f, g)` ({name}`CategoryTheory.Abelian.SpectralObject.opcyclesMapOfHom`),
compatible with Mathlib's short exact sequences
$`0 \longrightarrow \operatorname{opZ}^n(f_1, f_2 \gg f_3) \longrightarrow \operatorname{opZ}^n(f_1 \gg f_2, f_3) \longrightarrow E^n(f_1, f_2, f_3) \longrightarrow 0`
({name (full := CategoryTheory.Abelian.SpectralObject.isIso_opcyclesMapOfHom_of_isIso)}`isIso_opcyclesMapOfHom_of_isIso`).
For {name}`EInt`, these are the extensions
$`0 \longrightarrow F_q H^n \longrightarrow F_{q+1} H^n \longrightarrow E_\infty \longrightarrow 0`
of the filtration of the abutment $`H^n(\bot \le \top)`; by induction on $`q` and the three-lemma,
an isomorphism on $`E_\infty` gives one on the abutment when the filtration vanishes at $`a` and is
the whole abutment at $`b`. The comparison theorem on a page, under convergence bounds, is
{name (scope := "TauCeti.Algebra.Homology.SpectralObject.ConvergingComparison")}`CategoryTheory.Abelian.SpectralObject.isIso_hom_app_abutment_of_isIso_page`
in {module -checked}`TauCeti.Algebra.Homology.SpectralObject.ConvergingComparison`.

## Main results

* {forward}`CategoryTheory.Abelian.SpectralObject.isIso_hom_app_abutment`: the comparison theorem on
  $`E_\infty`.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Theorem 5.2.12 (comparison theorem).
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y : SpectralObject C EInt} (φ : X ⟶ Y)

/-- *The comparison theorem on $`E_\infty`.* Let $`\varphi : X \longrightarrow Y` be a morphism of
spectral objects indexed by {name}`EInt` and integers {lean}`a`, {lean}`b` such that, for {lean}`X`
and {lean}`Y`, the filtration $`F_a H^n` of the abutment in degree {lean}`n` vanishes and
$`F_b H^n \longrightarrow H^n` is an isomorphism (if $`b < a` the abutments vanish). If {lean}`φ` is
an isomorphism on {name}`EInfty` in bidegree $`(q, n)` for $`a \le q < b`, then it is an isomorphism
on the abutment $`H^n(\bot \le \top)`. -/
theorem isIso_hom_app_abutment {a b n : ℤ}
    (hXa : IsZero (X.abutmentFiltration a n)) (hYa : IsZero (Y.abutmentFiltration a n))
    (hXb : IsIso (X.abutmentFiltrationι b n)) (hYb : IsIso (Y.abutmentFiltrationι b n))
    (hE : ∀ q : ℤ, a ≤ q → q < b → IsIso (EInftyMap φ q n)) :
    IsIso ((φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  by_cases hab : a ≤ b
  swap
  · -- If `b < a`, the abutments vanish: `F_b H^n` is a subobject of `F_a H^n = 0`.
    have hba := (not_le.1 hab).le
    exact ⟨⟨0, (X.isZero_abutment_of_isZero_abutmentFiltration hba hXa hXb).eq_of_src _ _,
      (Y.isZero_abutment_of_isZero_abutmentFiltration hba hYa hYb).eq_of_src _ _⟩⟩
  have key : ∀ q, a ≤ q → q ≤ b → IsIso (opcyclesMapOfHom φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n) := by
    intro q hq
    induction q, hq using Int.leInduction with
    | base =>
      intro _
      exact ⟨0, hXa.eq_of_src _ _, hYa.eq_of_src _ _⟩
    | succ q hq ih =>
      intro hqb
      have := ih (by lia)
      have := hE q hq (by lia)
      exact isIso_opcyclesMapOfHom_of_isIso φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (coe_le_coe_add_one q)) (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE bot_le) (Subsingleton.elim _ _) (n - 1) n (n + 1) (sub_add_cancel n 1) rfl
        (homOfLE le_top) (Subsingleton.elim _ _)
  have := key b hab le_rfl
  rw [abutmentFiltrationι_eq] at hXb hYb
  rw [(IsIso.eq_inv_comp _).mpr
    (opcyclesMapOfHom_fromOpcycles φ (homOfLE (bot_le : (⊥ : EInt) ≤ b))
      (homOfLE (le_top : (b : EInt) ≤ ⊤)) n (homOfLE bot_le) (Subsingleton.elim _ _)).symm]
  infer_instance

end CategoryTheory.Abelian.SpectralObject
