/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear-map cutouts and linear maps with equivariant composition

This file models submodules cut out by families of linear maps and proves their
functoriality along intertwining linear maps, as used in the construction and functoriality of
Kisin-type lattices. It provides three general constructions:

* {forward}`TauCeti.linearMapsWithEquivariantComp`: $`R`-linear maps $`\mu` from $`X` to $`Y` whose
  composition $`\mu \circ \iota` with a map $`\iota : L \to X` is $`G`-equivariant, together with
  pullback along intertwining maps.
* {forward}`TauCeti.linearMapFamilyCutout`: the $`R`-submodule of elements whose images under an
  indexed family of semilinear endomorphisms $`\psi(i)` of $`X`, semilinear with respect to
  $`\sigma(i)`, are mapped into $`W(i)` by every $`\mu \in \Phi`.
* {forward}`Submodule.restrictScalarsLinearMapCutout`: for a scalar tower $`S \to R`, the
  $`S`-submodule of an $`R`-submodule $`Q` consisting of elements mapped into an $`S`-submodule $`V`
  by every $`\mu \in \Phi`.

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/Modules.lean][Modules] (forms, kisinAinf,
valueFieldPoints, frobKisinAinf, Hom.comp\_wittMap\_mem\_forms, Hom.wittMap\_mem\_kisinAinf,
Hom.wittMap\_mem\_kisinModule, and Hom.wittMap\_mem\_frobKisinAinf).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Modules]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Modules.lean
-/

public section

namespace TauCeti

section LinearMapsWithEquivariantComp

variable {R X Y L : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- {lean}`R`-linear maps $`\mu` from $`X` to $`Y` such that $`\mu \circ \iota : L \to Y` is
{lean}`G`-equivariant. -/
def linearMapsWithEquivariantComp (G : Type*) [SMul G L] [SMul G Y] (ι : L → X) : Set (X →ₗ[R] Y) :=
  {μ | ∀ (t : L) (g : G), μ (ι (g • t)) = g • μ (ι t)}

@[simp]
theorem mem_linearMapsWithEquivariantComp {G : Type*} [SMul G L] [SMul G Y] {ι : L → X}
    {μ : X →ₗ[R] Y} :
    μ ∈ linearMapsWithEquivariantComp G ι ↔
      ∀ (t : L) (g : G), μ (ι (g • t)) = g • μ (ι t) :=
  Iff.rfl

/-- Pullback along an intertwining linear map preserves having {lean}`G`-equivariant composition. -/
theorem comp_mem_linearMapsWithEquivariantComp {X' L' G : Type*} [AddCommMonoid X'] [Module R X']
    [SMul G L] [SMul G L'] [SMul G Y] {ι : L → X} {ι' : L' → X'} {F : L → L'}
    (hF : ∀ (g : G) (t : L), F (g • t) = g • F t) {f : X →ₗ[R] X'}
    (hf : ∀ t : L, f (ι t) = ι' (F t)) {μ : X' →ₗ[R] Y}
    (hμ : μ ∈ linearMapsWithEquivariantComp G ι') :
    μ.comp f ∈ linearMapsWithEquivariantComp G ι := fun t g ↦ by
  simp only [LinearMap.comp_apply, hf, hF]; exact hμ (F t) g

end LinearMapsWithEquivariantComp

section LinearMapFamilyCutout

variable {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- The {lean}`R`-submodule of $`x : X` with $`\mu(\psi(i, x)) \in W(i)` for all $`i` and
$`\mu \in \Phi`. -/
def linearMapFamilyCutout {ι : Sort*} {σ : ι → R →+* R} (ψ : (i : ι) → X →ₛₗ[σ i] X)
    (Φ : Set (X →ₗ[R] Y)) (W : ι → Submodule R Y) : Submodule R X :=
  ⨅ (i : ι) (μ ∈ Φ), (W i).comap (μ.comp (ψ i))

@[simp]
theorem mem_linearMapFamilyCutout {ι : Sort*} {σ : ι → R →+* R} {ψ : (i : ι) → X →ₛₗ[σ i] X}
    {Φ : Set (X →ₗ[R] Y)} {W : ι → Submodule R Y} {x : X} :
    x ∈ linearMapFamilyCutout ψ Φ W ↔ ∀ i, ∀ μ ∈ Φ, μ (ψ i x) ∈ W i := by
  simp [linearMapFamilyCutout]

/-- {name}`Submodule.comap` of {name}`linearMapFamilyCutout` along {lean}`η` composes the family
{lean}`ψ` with {lean}`η`. -/
@[simp]
theorem comap_linearMapFamilyCutout {ι : Sort*} {σ σ' : ι → R →+* R} {τ : R →+* R}
    [∀ i, RingHomCompTriple τ (σ i) (σ' i)] (ψ : (i : ι) → X →ₛₗ[σ i] X) (Φ : Set (X →ₗ[R] Y))
    (W : ι → Submodule R Y) (η : X →ₛₗ[τ] X) :
    (linearMapFamilyCutout ψ Φ W).comap η =
      linearMapFamilyCutout (σ := σ') (fun i ↦ (ψ i).comp η) Φ W := by
  ext x; simp

/-- Functoriality of {name}`linearMapFamilyCutout` along an intertwining linear map. -/
theorem map_linearMapFamilyCutout_le {X' : Type*} [AddCommMonoid X'] [Module R X'] {ι : Sort*}
    {σ : ι → R →+* R} {ψ : (i : ι) → X →ₛₗ[σ i] X} {ψ' : (i : ι) → X' →ₛₗ[σ i] X'}
    {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)} {W : ι → Submodule R Y}
    {f : X →ₗ[R] X'} (hψ : ∀ i x, f (ψ i x) = ψ' i (f x)) (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (linearMapFamilyCutout ψ Φ W).map f ≤ linearMapFamilyCutout ψ' Φ' W := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_linearMapFamilyCutout]
  intro i μ hμ
  rw [← hψ]; exact (mem_linearMapFamilyCutout.mp hx) i (μ.comp f) (hΦ μ hμ)

end LinearMapFamilyCutout

end TauCeti

namespace Submodule

section RestrictScalarsLinearMapCutout

variable {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- For a scalar tower $`S \to R`, the {lean}`S`-submodule of $`x \in Q` with $`\mu x \in V` for all
$`\mu \in \Phi`. -/
def restrictScalarsLinearMapCutout (S : Type*) [Semiring S] [Module S X] [Module S Y] [SMul S R]
    [IsScalarTower S R X] [IsScalarTower S R Y] (Q : Submodule R X) (Φ : Set (X →ₗ[R] Y))
    (V : Submodule S Y) : Submodule S X :=
  Q.restrictScalars S ⊓ ⨅ μ ∈ Φ, V.comap (μ.restrictScalars S)

@[simp]
theorem mem_restrictScalarsLinearMapCutout {S : Type*} [Semiring S] [Module S X] [Module S Y]
    [SMul S R] [IsScalarTower S R X] [IsScalarTower S R Y] {Q : Submodule R X}
    {Φ : Set (X →ₗ[R] Y)}
    {V : Submodule S Y} {x : X} :
    x ∈ restrictScalarsLinearMapCutout S Q Φ V ↔ x ∈ Q ∧ ∀ μ ∈ Φ, μ x ∈ V := by
  simp [restrictScalarsLinearMapCutout]

/-- Functoriality of {name}`restrictScalarsLinearMapCutout` along an {lean}`R`-linear map
{lean}`f : X →ₗ[R] X'`. -/
theorem map_restrictScalarsLinearMapCutout_le {S X' : Type*} [Semiring S] [Module S X]
    [Module S Y]
    [AddCommMonoid X'] [Module S X'] [Module R X'] [SMul S R] [IsScalarTower S R X]
    [IsScalarTower S R X'] [IsScalarTower S R Y] {Q : Submodule R X} {Q' : Submodule R X'}
    {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)} {V : Submodule S Y} {f : X →ₗ[R] X'}
    (hQ : Q.map f ≤ Q') (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (restrictScalarsLinearMapCutout S Q Φ V).map (f.restrictScalars S) ≤
      restrictScalarsLinearMapCutout S Q' Φ' V := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxQ, hxΦ⟩ := mem_restrictScalarsLinearMapCutout.mp hx
  exact mem_restrictScalarsLinearMapCutout.mpr
    ⟨hQ ⟨x, hxQ, rfl⟩, fun μ hμ ↦ hxΦ (μ.comp f) (hΦ μ hμ)⟩

end RestrictScalarsLinearMapCutout

end Submodule

end
