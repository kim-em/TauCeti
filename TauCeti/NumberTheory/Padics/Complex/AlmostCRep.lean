/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RepresentationTheory.Continuous.BanachRep.AlmostIso
import TauCeti.LinearAlgebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost $`\mathbb{C}_p`-representations

Let $`K` be a field between $`\mathbb{Q}_p` and its algebraic closure {name}`PadicAlgCl` $`p`, and
let $`G_K = \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / K)` act on $`\mathbb{C}_p` by the
continuous extension of its action on {name}`PadicAlgCl` $`p`. Following Fontaine, a Banach
representation $`W` of $`G_K` over $`\mathbb{Q}_p` (a {name}`TauCeti.BanachRep` over $`\mathbb{Q}_p`
for $`G_K`) is an _almost $`\mathbb{C}_p`-representation_ when it is almost isomorphic to
$`\mathbb{C}_p^d` for some $`d`, with $`G_K` acting coordinatewise: there are finite-dimensional
$`G_K`-stable $`\mathbb{Q}_p`-subspaces $`V_2 \subseteq W` and $`V_1 \subseteq \mathbb{C}_p^d` and
an isomorphism $`W / V_2 \cong \mathbb{C}_p^d / V_1` of Banach representations (a
{name}`TauCeti.BanachRep.AlmostIso`). The integers $`d` and $`\dim V_2 - \dim V_1` are the dimension
and the height of the presentation. For a finite extension $`K` of $`\mathbb{Q}_p` Fontaine shows
that they depend only on $`W`; this file does not use that.

The almost $`\mathbb{C}_p`-representations form a full subcategory {forward}`TauCeti.AlmostCRep`
$`p` $`K` of the Banach representations, closed under isomorphisms and under almost isomorphisms. It
contains every finite-dimensional Banach representation and every $`\mathbb{C}_p^d`. The basic
presentations behave as Fontaine's height predicts: $`\mathbb{Q}_p` with the trivial action has a
presentation of dimension $`0` and height $`1`, and the quotient $`\mathbb{C}_p / \mathbb{Q}_p` one
of dimension $`1` and height $`-1`.

## Main definitions

* {forward}`TauCeti.padicComplexPow` $`p` $`K` $`d`: the Banach representation $`\mathbb{C}_p^d` of
  $`G_K`.
* {forward}`TauCeti.IsAlmostCRep` $`p` $`K`: the property of being an almost
  $`\mathbb{C}_p`-representation.
* {forward}`TauCeti.AlmostCRep` $`p` $`K`: the full subcategory of almost
  $`\mathbb{C}_p`-representations.

## Main results

* {forward}`TauCeti.IsAlmostCRep.of_almostIso`: a Banach representation almost isomorphic to an
  almost $`\mathbb{C}_p`-representation is one.
* {forward}`TauCeti.IsAlmostCRep.prod` gives closure under binary products.
* {forward}`TauCeti.isAlmostCRep_of_finiteDimensional`: finite-dimensional Banach representations
  are almost $`\mathbb{C}_p`-representations.
* {forward}`TauCeti.exists_almostIso_padicComplexPow_zero_height_eq`: a finite-dimensional Banach
  representation $`W` has a presentation of dimension $`0` and height $`\dim W`.
* {forward}`TauCeti.exists_almostIso_padicComplexPow_one_height_eq_neg_one`:
  $`\mathbb{C}_p / \mathbb{Q}_p` has a presentation of dimension $`1` and height $`-1`.

## References

* J.-M. Fontaine, _Presque $`C_p`-représentations_, Documenta Mathematica, Extra Volume Kato
  (2003), 285–385, §1.4.
* P. Colmez and W. Nizioł, *On the cohomology of $`p`-adic analytic spaces, II: The
  $`C_{\mathrm{st}}`-conjecture* (2025), §2.2.1 and Remark 2.3.
-/

public section

open CategoryTheory Module

namespace TauCeti

open BanachRep

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- *The Banach representation $`\mathbb{C}_p^d`* of
$`G_K = \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / K)` over $`\mathbb{Q}_p`: the Galois group
acts on each coordinate by the continuous extension of its action on {lean}`PadicAlgCl p`. -/
noncomputable abbrev padicComplexPow (d : ℕ) :
    BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :=
  BanachRep.of (ContinuousRep.ofDistribMulAction _ ℚ_[p] (Fin d → ℂ_[p]))

/-- The Galois group acts on $`\mathbb{C}_p^d` coordinatewise. -/
theorem padicComplexPow_ρ_apply (d : ℕ) (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : Fin d → ℂ_[p]) (i : Fin d) : (padicComplexPow p K d).ρ σ x i = σ • x i :=
  congrFun (ContinuousRep.ofDistribMulAction_apply (A := ℚ_[p]) σ x) i

/-- Splitting the coordinates of $`\mathbb{C}_p^{m+n}` gives the product of the two smaller Galois
representations. -/
noncomputable def padicComplexPowAddIso (m n : ℕ) :
    padicComplexPow p K (m + n) ≅ prod (padicComplexPow p K m) (padicComplexPow p K n) :=
  let e := LinearEquiv.piFinAppend ℚ_[p] ℂ_[p] m n
  let f : padicComplexPow p K (m + n) ⟶ prod (padicComplexPow p K m) (padicComplexPow p K n) :=
    ⟨⟨e.toLinearMap, (Fin.appendHomeomorph (X := ℂ_[p]) m n).symm.continuous.congr
        fun x => (LinearEquiv.piFinAppend_apply ℚ_[p] ℂ_[p] m n x).symm⟩,
      fun σ x => by
        ext <;> simp [e, ContinuousRep.prod_apply, ContinuousRep.ofDistribMulAction_apply]⟩
  have := isIso_of_bijective f e.bijective
  asIso f

@[simp]
theorem padicComplexPowAddIso_hom_apply (m n : ℕ) (x : Fin (m + n) → ℂ_[p]) :
    (padicComplexPowAddIso p K m n).hom.hom x =
      (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd m i)) :=
  LinearEquiv.piFinAppend_apply ℚ_[p] ℂ_[p] m n x

@[simp]
theorem padicComplexPowAddIso_inv_apply (m n : ℕ) (x : (Fin m → ℂ_[p]) × (Fin n → ℂ_[p])) :
    (padicComplexPowAddIso p K m n).inv.hom x = Fin.append x.1 x.2 := by
  let e := padicComplexPowAddIso p K m n
  apply (bijective_of_isIso e.hom).1
  have hx : e.hom.hom (e.inv.hom x) = x := congr($(e.inv_hom_id).hom x)
  rw [hx, padicComplexPowAddIso_hom_apply]
  simp

/-- *Almost $`\mathbb{C}_p`-representations*: the Banach representations of $`G_K` over
$`\mathbb{Q}_p` that are almost isomorphic to $`\mathbb{C}_p^d` for some $`d`. -/
def IsAlmostCRep : ObjectProperty (BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) :=
  fun W => ∃ d : ℕ, Nonempty (AlmostIso W (padicComplexPow p K d))

variable {p K}

theorem isAlmostCRep_iff (W : BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) :
    IsAlmostCRep p K W ↔ ∃ d : ℕ, Nonempty (AlmostIso W (padicComplexPow p K d)) :=
  Iff.rfl

/-- *Almost $`\mathbb{C}_p`-representations are closed under almost isomorphism.* -/
theorem IsAlmostCRep.of_almostIso {W W' : BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)}
    (e : AlmostIso W W') (h : IsAlmostCRep p K W') : IsAlmostCRep p K W := by
  obtain ⟨d, ⟨f⟩⟩ := h
  exact ⟨d, ⟨e.trans f⟩⟩

/-- Almost $`\mathbb{C}_p`-representations are closed under binary products. -/
theorem IsAlmostCRep.prod {X Z : BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)}
    (hX : IsAlmostCRep p K X) (hZ : IsAlmostCRep p K Z) :
    IsAlmostCRep p K (BanachRep.prod X Z) := by
  obtain ⟨m, ⟨a⟩⟩ := (isAlmostCRep_iff X).mp hX
  obtain ⟨n, ⟨b⟩⟩ := (isAlmostCRep_iff Z).mp hZ
  exact ⟨m + n, ⟨(a.prod b).trans (.ofIso (padicComplexPowAddIso p K m n).symm)⟩⟩

instance : (IsAlmostCRep p K).IsClosedUnderIsomorphisms where
  of_iso e h := h.of_almostIso (AlmostIso.ofIso e.symm)

variable (p K) in
/-- $`\mathbb{C}_p^d` is an almost $`\mathbb{C}_p`-representation. -/
theorem isAlmostCRep_padicComplexPow (d : ℕ) : IsAlmostCRep p K (padicComplexPow p K d) :=
  ⟨d, ⟨AlmostIso.refl _⟩⟩

instance : FiniteDimensional ℚ_[p] (padicComplexPow p K 0) :=
  inferInstanceAs (FiniteDimensional ℚ_[p] (Fin 0 → ℂ_[p]))

/-- *A finite-dimensional Banach representation {lean}`W` has a presentation of dimension $`0` and
height $`\dim W`*: divide out all of {lean}`W`. -/
theorem exists_almostIso_padicComplexPow_zero_height_eq
    (W : BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) [FiniteDimensional ℚ_[p] W] :
    ∃ e : AlmostIso W (padicComplexPow p K 0), e.height = finrank ℚ_[p] W :=
  ⟨AlmostIso.ofFiniteDimensional _ _, by simp [Module.finrank_zero_of_subsingleton]⟩

/-- Finite-dimensional Banach representations are almost $`\mathbb{C}_p`-representations. -/
theorem isAlmostCRep_of_finiteDimensional
    (W : BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) [FiniteDimensional ℚ_[p] W] :
    IsAlmostCRep p K W :=
  ⟨0, ⟨AlmostIso.ofFiniteDimensional _ _⟩⟩

variable (p K) in
/-- $`\mathbb{Q}_p` with the trivial action of $`G_K` has a presentation of dimension $`0` and
height $`1`. -/
theorem exists_almostIso_trivial_height_eq_one :
    ∃ e : AlmostIso (BanachRep.of (ContinuousRep.trivial (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
      ℚ_[p] ℚ_[p])) (padicComplexPow p K 0), e.height = 1 := by
  simpa using exists_almostIso_padicComplexPow_zero_height_eq (K := K)
    (BanachRep.of (ContinuousRep.trivial (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℚ_[p] ℚ_[p]))

variable (p K) in
/-- The diagonal line $`\mathbb{Q}_p \subseteq \mathbb{C}_p^d` spanned by $`(1, \ldots, 1)` is
stable under $`G_K`, which fixes $`\mathbb{Q}_p`. -/
theorem padicComplexPow_span_one_invariant (d : ℕ) :
    ∀ (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p), ∀ x ∈ ℚ_[p] ∙ (1 : Fin d → ℂ_[p]),
      (padicComplexPow p K d).ρ σ x ∈ ℚ_[p] ∙ (1 : Fin d → ℂ_[p]) := by
  intro σ x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  refine Submodule.mem_span_singleton.mpr ⟨c, funext fun i => ?_⟩
  simp

variable (p K) in
/-- $`\mathbb{C}_p / \mathbb{Q}_p` has a presentation of dimension $`1` and height $`-1`: it is
isomorphic to $`\mathbb{C}_p^1 / \mathbb{Q}_p` with nothing divided out of it. -/
theorem exists_almostIso_padicComplexPow_one_height_eq_neg_one :
    ∃ e : AlmostIso (quotient (padicComplexPow p K 1) (ℚ_[p] ∙ (1 : Fin 1 → ℂ_[p]))
      (padicComplexPow_span_one_invariant p K 1) (Submodule.isClosed_of_finiteDimensional _))
      (padicComplexPow p K 1), e.height = -1 := by
  refine ⟨(AlmostIso.toQuotient _ _ (padicComplexPow_span_one_invariant p K 1)).symm, ?_⟩
  rw [AlmostIso.height_symm, AlmostIso.height_toQuotient, finrank_span_singleton one_ne_zero,
    Nat.cast_one]

/-- *The category of almost $`\mathbb{C}_p`-representations* of $`G_K`: the full subcategory of the
Banach representations of $`G_K` over $`\mathbb{Q}_p` almost isomorphic to some $`\mathbb{C}_p^d`.
-/
abbrev AlmostCRep := (IsAlmostCRep p K).FullSubcategory

end TauCeti
