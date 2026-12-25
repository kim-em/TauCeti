/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Duals of lattices for a sesquilinear form

Let $`R` be a domain with fraction field $`K`, $`\sigma` a ring endomorphism of $`K` mapping $`R`
into itself ($`\sigma = id` is allowed), $`V` a finite-dimensional $`K`-space and $`B` a form on
$`V`, $`\sigma`-semilinear in its first variable and $`K`-linear in its second, which is
$`\varepsilon`-hermitian, $`B(w, v) = \varepsilon \sigma(B(v, w))` for a sign $`\varepsilon = \pm1`,
and nondegenerate; the symmetry then forces $`\sigma` to be an involution
({name}`TauCeti.SignedHermitianSpace.map_map_eq_of_nontrivial`). The dual of an $`R`-submodule $`L`
is $`L^\vee = \{x \in V \mid B(x, y) \in R \text{ for all } y \in L\}`
({name}`LinearMap.dualSubmodule`). This file proves that duality is an involution on the full
lattices of $`V` when $`R` is a Dedekind domain: the dual of a full lattice is a full lattice
({forward}`LinearMap.isFullLattice_dualSubmodule`) and $`(L^\vee)^\vee = L`
({forward}`LinearMap.dualSubmodule_dualSubmodule`). Consequently duality exchanges sums and
intersections of full lattices ({name}`LinearMap.dualSubmodule_sup` and
{forward}`LinearMap.dualSubmodule_inf`).

No freeness and no integrality of $`L` are assumed, which is the point: over the ring of integers of
a number field, lattices need not be free, and the dual of a hermitian or skew-hermitian lattice is
taken for lattices on which the form need not be integral.

The route goes through linear forms. The vector $`x` gives the $`K`-linear form $`B(x)`, and
$`x \mapsto B x` is a $`\sigma`-semilinear bijection of $`V` onto its dual space
({name}`TauCeti.SignedHermitianSpace.form_bijective`). Every $`R`-linear form on a full lattice $`L`
extends uniquely to a $`K`-linear form on $`V` ({name}`Submodule.exists_dual_apply_eq_algebraMap`),
so $`L^\vee` is identified with the forms mapping $`L` into $`R`
({forward}`LinearMap.exists_mem_dualSubmodule_apply_eq`). A vector $`y` with $`B x y \in R` for all
$`x \in L^\vee` therefore evaluates every $`R`-linear form on $`L` into $`R`, and reflexivity of the
finite projective module $`L` (every finitely generated torsion-free module over a Dedekind domain
is projective) produces a vector of $`L` with the same evaluations, which is $`y`
({forward}`LinearMap.dualSubmodule_dualSubmodule_of_projective`). Finite generation of $`L^\vee`
comes from a basis of $`V` inside $`L` and its dual basis for $`B`
({name}`TauCeti.SignedHermitianSpace.exists_form_apply_eq_ite`): over a noetherian $`R`, the dual of
the span of the basis lies in the span of the dual basis. The hermitian facts used throughout (right
separation, $`\sigma` an involution, nondegeneracy of $`B` on a complemented subspace) are those of
the signed hermitian space $`\langle B, \mathit{hB}, \mathit{hnd} \rangle`, an element of
{name}`TauCeti.SignedHermitianSpace` for $`K`, $`V`, $`\sigma` and $`\varepsilon`.

## Main statements

* {forward}`LinearMap.exists_mem_dualSubmodule_apply_eq`: for $`B` onto the dual space, an
  $`R`-linear form on an $`R`-submodule $`L` is $`B(x)` restricted to $`L` for some $`x \in L^\vee`.
* {forward}`LinearMap.isFullLattice_dualSubmodule`: the dual of a full lattice is a full lattice.
* {forward}`LinearMap.dualSubmodule_dualSubmodule_of_projective`: $`(L^\vee)^\vee = L` for a
  projective full lattice $`L`.
* {forward}`LinearMap.dualSubmodule_dualSubmodule`: $`(L^\vee)^\vee = L` for every full lattice over
  a Dedekind domain.
* {forward}`LinearMap.dualSubmodule_inf`: over a Dedekind domain,
  $`(L \sqcap M)^\vee = L^\vee \sqcup M^\vee` for full lattices.
* {forward}`LinearMap.dualSubmodule_comap_subtype`: for $`V = Z \oplus Z^\perp` with projection $`P`
  onto $`Z`, the dual of $`M \cap Z` inside $`Z` is $`P(M^\vee)`. (That $`M \cap Z` is a full
  lattice of $`Z` is the special case {name}`Submodule.isFullLattice_comap` applied to $`M`,
  {name}`Submodule.subtype` of $`Z` and {name}`Submodule.injective_subtype` of $`Z`.)
-/

public section

open Module

namespace LinearMap

section Lattice

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))

/-- *Linear forms on a submodule come from its dual.* Let {lean}`B` map {lean}`V` onto its dual
space, as a nondegenerate form on a finite-dimensional space does for surjective {lean}`σ`
({name}`TauCeti.SignedHermitianSpace.form_bijective`). Every {lean}`R`-linear form {lean}`f` on an
{lean}`R`-submodule {lean}`L` is the restriction of $`B(x)` for a vector $`x` of the dual $`L^\vee`.
-/
theorem exists_mem_dualSubmodule_apply_eq (hB : Function.Surjective B) (L : Submodule R V)
    (f : L →ₗ[R] R) : ∃ x ∈ B.dualSubmodule hσ L, ∀ y : L, B x y = algebraMap R K (f y) := by
  obtain ⟨fK, hfK⟩ := L.exists_dual_apply_eq_algebraMap K (nonZeroDivisors R) f
  obtain ⟨x, hx⟩ := hB fK
  refine ⟨x, mem_dualSubmodule.2 fun y hy ↦ ?_, fun y ↦ by rw [hx, hfK]⟩
  rw [hx]
  exact Submodule.mem_one.2 ⟨f ⟨y, hy⟩, (hfK ⟨y, hy⟩).symm⟩

end Lattice

section DualLattice

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)} {ε : ℤˣ}

omit [IsFractionRing R K] in
/-- The dual of the {lean}`R`-span of a basis {lean}`b` lies in the {lean}`R`-span of a dual basis
{lean}`e` for {lean}`B`. -/
theorem dualSubmodule_span_le_span_dualBasis (hσ₂ : ∀ a, σ (σ a) = a)
    (hB : B.SeparatingLeft) {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι K V)
    {e : ι → V} (he : ∀ i j, B (e i) (b j) = if i = j then 1 else 0) :
    B.dualSubmodule hσ (Submodule.span R (Set.range b)) ≤ Submodule.span R (Set.range e) := by
  have := Fintype.ofFinite ι
  intro x hx
  rw [eq_sum_dualBasis B hσ₂ hB b he x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  obtain ⟨r, hr⟩ :=
    Submodule.mem_one.1 (mem_dualSubmodule.1 hx (b j) (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨t, ht⟩ := Submodule.mem_one.1 (hσ r)
  rw [← hr, ← ht, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

variable [IsNoetherianRing R]

/-- *The dual of a full lattice is a full lattice.* Let {lean}`R` be a noetherian domain with
fraction field {lean}`K`, {lean}`σ` a ring endomorphism of {lean}`K` with $`\sigma(R) \subseteq R`
and {lean}`B` an {lean}`ε`-hermitian form, separating in its first variable. Then the dual $`L^\vee`
of a full lattice {lean}`L` is a full lattice. -/
theorem isFullLattice_dualSubmodule (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (L : Submodule R V) [L.IsFullLattice K] :
    (B.dualSubmodule hσ L).IsFullLattice K := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim L (B.dualSubmodule hσ L) ▸ inferInstance
  let H : TauCeti.SignedHermitianSpace K V σ ε := ⟨B, hB, hnd⟩
  have hσ₂ : Function.Involutive σ := H.map_map_eq_of_nontrivial
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).2 (Field.toIsField K)
  have := Module.Finite.of_isFullLattice (A := K) L
  -- a basis of `V` inside `L`
  have hspan : Submodule.span K (L : Set V) = ⊤ := Submodule.IsFullLattice.span_eq_top (A := K)
  let b := Basis.ofSpan hspan.ge
  have hb (i) : b i ∈ L := Basis.ofSpan_subset hspan.ge ⟨i, rfl⟩
  have := Module.Finite.finite_basis b
  classical
  have : RingHomSurjective σ := ⟨hσ₂.surjective⟩
  choose e he using H.exists_form_apply_eq_ite b.linearIndependent
  have hle : B.dualSubmodule hσ L ≤ Submodule.span R (Set.range e) :=
    (dualSubmodule_anti B hσ (Submodule.span_le.2 (Set.range_subset_iff.2 hb))).trans
      (dualSubmodule_span_le_span_dualBasis hσ₂ hnd b fun i j ↦ (he i j).trans (by simp [eq_comm]))
  have : (Submodule.span R (Set.range e)).IsLattice K :=
    Submodule.IsLattice.of_fg K (Submodule.fg_span (Set.finite_range e))
  have : (B.dualSubmodule hσ L).IsLattice K := Submodule.IsLattice.mono K hle
  refine ⟨eq_top_iff.2 fun v _ ↦ ?_⟩
  obtain ⟨c, hc, hcL⟩ := ((Submodule.IsLattice.fg (A := K) L).map
    ((B v).restrictScalars R)).exists_smul_mem_of_le_span (F := K) (nonZeroDivisors R) (M := 1)
    fun x _ ↦ by
      simpa using Submodule.smul_mem _ x
        (Submodule.subset_span (Submodule.mem_one.2 ⟨(1 : R), map_one (algebraMap R K)⟩))
  have hc0 : algebraMap R K c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  have hmem : σ (algebraMap R K c) • v ∈ B.dualSubmodule hσ L :=
    mem_dualSubmodule.2 fun y hy ↦ by
      rw [map_smulₛₗ, LinearMap.smul_apply, hσ₂, smul_eq_mul, ← Algebra.smul_def]
      exact hcL _ (Submodule.mem_map_of_mem hy)
  have hσc : σ (algebraMap R K c) ≠ 0 := (map_ne_zero σ).2 hc0
  have := Submodule.smul_mem (Submodule.span K (B.dualSubmodule hσ L : Set V))
    (σ (algebraMap R K c))⁻¹ (Submodule.subset_span hmem)
  rwa [smul_smul, inv_mul_cancel₀ hσc, one_smul] at this

omit [IsNoetherianRing R] in
/-- *Double duality for projective lattices.* Let {lean}`R` be a domain with fraction field
{lean}`K`, {lean}`σ` a ring endomorphism of {lean}`K` with $`\sigma(R) \subseteq R` and {lean}`B` an
{lean}`ε`-hermitian form, separating in its first variable. A full lattice {lean}`L` that is
projective as an {lean}`R`-module satisfies $`(L^\vee)^\vee = L`. -/
theorem dualSubmodule_dualSubmodule_of_projective (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (L : Submodule R V) [L.IsFullLattice K] [Module.Projective R L] :
    B.dualSubmodule hσ (B.dualSubmodule hσ L) = L := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim _ _
  let H : TauCeti.SignedHermitianSpace K V σ ε := ⟨B, hB, hnd⟩
  have hσ₂ : Function.Involutive σ := H.map_map_eq_of_nontrivial
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).2 (Field.toIsField K)
  have : Module.Finite R L := Submodule.IsLattice.finite (A := K) L
  have := Module.Finite.of_isFullLattice (A := K) L
  have : RingHomSurjective σ := ⟨hσ₂.surjective⟩
  have hspan : Submodule.span K (L : Set V) = ⊤ := Submodule.IsFullLattice.span_eq_top (A := K)
  have hloc := L.isLocalizedModule_subtype_of_span_eq_top (nonZeroDivisors R) hspan
  refine le_antisymm (fun y hy ↦ ?_) fun x hx ↦
    (mem_dualSubmodule_iff_flip hB).2 fun z hz ↦ mem_dualSubmodule.1 hz x hx
  have hy' := (mem_dualSubmodule_iff_flip hB).1 hy
  -- extension of `R`-linear forms on `L` to `K`-linear forms on `V`
  let ext : Dual R L →ₗ[R] Dual K V :=
    IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) L.subtype (Algebra.linearMap R K) K
  have hext (g : Dual R L) (l : L) : ext g l = algebraMap R K (g l) :=
    IsLocalizedModule.map_apply (nonZeroDivisors R) L.subtype (Algebra.linearMap R K) g l
  -- the extension of an `R`-linear form is `B x` for some `x ∈ L^∨`, so it is integral at `y`
  have hint (g : Dual R L) : ext g y ∈ (1 : Submodule R K) := by
    obtain ⟨x, hx, hxg⟩ := exists_mem_dualSubmodule_apply_eq B hσ H.form_bijective.2 L g
    have : B x = ext g := LinearMap.ext_on hspan fun v hv ↦
      (hxg ⟨v, hv⟩).trans (hext g ⟨v, hv⟩).symm
    exact this ▸ hy' x hx
  let φ : Dual R L →ₗ[R] K := (LinearMap.applyₗ y).restrictScalars R ∘ₗ ext
  let ev := φ.codLift (Algebra.linearMap R K) (IsFractionRing.injective R K)
    fun g ↦ Submodule.mem_one.1 (hint g)
  -- reflexivity of the projective module `L`
  let l : L := (Module.evalEquiv R L).symm ev
  have hl (g : Dual R L) : g l = ev g :=
    LinearMap.congr_fun ((Module.evalEquiv R L).apply_symm_apply ev) g
  -- `y - l` is killed by every linear form, hence is zero
  have hzero : y - l = 0 := by
    by_contra hne
    obtain ⟨F, hF, hFv⟩ := (Submodule.IsLattice.fg (A := K) L).exists_dual_ne_zero K
      (nonZeroDivisors R) hne
    refine hFv ?_
    let G : L →ₗ[R] K := F.restrictScalars R ∘ₗ L.subtype
    let g := G.codLift (Algebra.linearMap R K) (IsFractionRing.injective R K)
      fun v ↦ hF v v.property
    have hgF : ext g = F := LinearMap.ext_on hspan fun v hv ↦
      (hext g ⟨v, hv⟩).trans
        (LinearMap.congr_fun (G.comp_codLift (Algebra.linearMap R K) _ _) ⟨v, hv⟩)
    have h1 : ext g y = algebraMap R K (g l) := by
      rw [hl]
      exact (LinearMap.congr_fun (φ.comp_codLift (Algebra.linearMap R K) _ _) g).symm
    rw [← hgF, map_sub, h1, hext, sub_self]
  rw [sub_eq_zero.1 hzero]
  exact l.property

end DualLattice

section Dedekind

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {σ : K →+* K} {B : V →ₛₗ[σ] V →ₗ[K] K}
  {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)} {ε : ℤˣ}

/-- *Double duality for lattices over a Dedekind domain.* Let {lean}`R` be a Dedekind domain with
fraction field {lean}`K`, {lean}`σ` a ring endomorphism of {lean}`K` with $`\sigma(R) \subseteq R`
and {lean}`B` an {lean}`ε`-hermitian form, separating in its first variable. Every full lattice
{lean}`L`, free or not, integral or not, satisfies $`(L^\vee)^\vee = L`. -/
theorem dualSubmodule_dualSubmodule (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (L : Submodule R V) [L.IsFullLattice K] :
    B.dualSubmodule hσ (B.dualSubmodule hσ L) = L := by
  -- `L` is finitely generated and torsion-free, hence flat and finitely presented, so projective
  have : Module.Finite R L := Submodule.IsLattice.finite (A := K) L
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  have := Module.finitePresentation_of_finite R L
  have : Module.Projective R L := Module.Flat.projective_of_finitePresentation
  exact dualSubmodule_dualSubmodule_of_projective hB hnd L

/-- Over a Dedekind domain the dual of an intersection of full lattices is the sum of their
duals: $`(L \sqcap M)^\vee = L^\vee \sqcup M^\vee`. -/
theorem dualSubmodule_inf (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K] :
    B.dualSubmodule hσ (L ⊓ M) = B.dualSubmodule hσ L ⊔ B.dualSubmodule hσ M := by
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd L
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd M
  rw [← dualSubmodule_dualSubmodule (hσ := hσ) hB hnd
    (B.dualSubmodule hσ L ⊔ B.dualSubmodule hσ M), dualSubmodule_sup,
    dualSubmodule_dualSubmodule hB hnd, dualSubmodule_dualSubmodule hB hnd]

/-- *Projection and intersection, the second duality.* Let {lean}`R` be a Dedekind domain, {lean}`B`
an {lean}`ε`-hermitian form separating in its first variable, and {lean}`Z` a subspace with
$`V = Z \oplus Z^\perp`, $`P` the projection onto {lean}`Z` along $`Z^\perp`. For a full lattice
{lean}`M` of {lean}`V`, the dual of $`M \cap Z` taken inside {lean}`Z` for the restricted form is
$`P(M^\vee)`. The first duality, $`(P(M))^\vee = M^\vee \cap Z` for every submodule {lean}`M`, is
{name}`LinearMap.dualSubmodule_map_projectionOnto_orthogonalBilin`. -/
theorem dualSubmodule_comap_subtype (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) {Z : Submodule K V} (h : IsCompl Z (Z.orthogonalBilin B))
    (M : Submodule R V) [M.IsFullLattice K] :
    (B.domRestrict₁₂ Z Z).dualSubmodule hσ (M.comap (Z.subtype.restrictScalars R)) =
      (B.dualSubmodule hσ M).map ((Z.projectionOnto _ h).restrictScalars R) := by
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd M
  have hP := Submodule.isFullLattice_map (A := K) (B.dualSubmodule hσ M) (Z.projectionOnto _ h)
    (Submodule.projectionOnto_surjective h)
  have hZB : ∀ v w : Z, B.domRestrict₁₂ Z Z w v = ε • σ (B.domRestrict₁₂ Z Z v w) :=
    fun v w ↦ hB v w
  have hZnd := ((⟨B, hB, hnd⟩ : TauCeti.SignedHermitianSpace K V σ ε).separatingLeft_domRestrict_iff
    Z).2 h.disjoint
  rw [← dualSubmodule_dualSubmodule (hσ := hσ) hZB hZnd
      ((B.dualSubmodule hσ M).map ((Z.projectionOnto _ h).restrictScalars R)),
    dualSubmodule_map_projectionOnto_orthogonalBilin, dualSubmodule_dualSubmodule hB hnd]

end Dedekind

end LinearMap
