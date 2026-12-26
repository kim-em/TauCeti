/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Orientation.Prod
public import TauCeti.Topology.VectorBundle.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical orientation of a complex vector bundle

A complex vector bundle $`E \to B` with finite-dimensional model fibre $`F` is canonically oriented
as a real vector bundle: every fibre $`E(b)` carries the canonical real orientation
$`\operatorname{complexOrientation}(E(b))` of a complex vector space, the orientation of the real
basis $`(v_1, i v_1, \ldots, v_r, i v_r)` for any complex basis $`(v_1, \ldots, v_r)`. A
complex-linear trivialization reads each of these fibre orientations as the canonical orientation of
$`F` ({forward}`Bundle.Trivialization.mapOrientation_complexOrientation`), so they are constant in
every trivialization of the atlas and form an orientation
{forward}`TauCeti.VectorBundleOrientation.complex` of the underlying real bundle, indexed by
$`\operatorname{Fin}(2 \cdot \operatorname{finrank}_{\mathbb{C}}(F))`.

The real structure of the fibres is an ambient one compatible with the complex structure
({lean}`IsScalarTower ℝ ℂ`), and the real vector bundle structure is the one obtained by restricting
scalars ({name}`VectorBundle.restrictScalars`); since a vector bundle structure is a proposition,
every real vector bundle structure on $`E` agrees with it.

The canonical orientation is natural under pullback
({forward}`TauCeti.VectorBundleOrientation.pullback_complex`), is the constant canonical orientation
on a trivial bundle ({forward}`TauCeti.VectorBundleOrientation.complex_trivial`), and on a direct
sum it is the direct-sum orientation of the canonical orientations of the summands, up to the
identification of index types $`2 \cdot r_1 + 2 \cdot r_2 = 2 \cdot (r_1 + r_2)`
({forward}`TauCeti.VectorBundleOrientation.prod_complex`). A complex-linear isomorphism of fibres,
possibly of bundles with different model fibres, preserves the canonical orientations
({forward}`TauCeti.VectorBundleOrientation.map_complex`), while a conjugate-linear one multiplies
them by $`(-1)^n`, $`n` the complex rank
({forward}`TauCeti.VectorBundleOrientation.map_restrictScalarsₛₗ_complex`).

## Main definitions

* {forward}`TauCeti.VectorBundleOrientation.complex`: the canonical orientation of a complex vector
  bundle.

## Main results

* {forward}`Bundle.Trivialization.mapOrientation_complexOrientation`: a complex-linear
  trivialization reads the canonical orientation of a fibre as the canonical orientation of the
  model fibre.
* {forward}`TauCeti.VectorBundleOrientation.mapOrientation_complex` and
  {forward}`TauCeti.VectorBundleOrientation.mapOrientation_reindex_complex`: a complex-linear
  trivialization reads the canonical orientation, possibly reindexed, as that of the model fibre.
* {forward}`TauCeti.VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation`: for a
  complex line bundle with fibre $`\mathbb{C}`, a complex-linear trivialization reads the canonical
  orientation, indexed by {lean}`Fin 2`, as {name}`Complex.orientation`; likewise every
  complex-linear isomorphism $`\mathbb{C} \simeq L b` carries {name}`Complex.orientation` to it
  ({forward}`TauCeti.VectorBundleOrientation.map_orientation_eq_reindex_complex`).
* {forward}`TauCeti.VectorBundleOrientation.pullback_complex`: the canonical orientation of a
  pullback bundle is the pullback of the canonical orientation.
* {forward}`TauCeti.VectorBundleOrientation.complex_trivial`: the canonical orientation of the
  trivial bundle $`B \times F` is the constant orientation $`\operatorname{complexOrientation}(F)`.
* {forward}`TauCeti.VectorBundleOrientation.prod_complex`: the direct-sum orientation of the
  canonical orientations is the canonical orientation of the direct sum;
  {forward}`TauCeti.VectorBundleOrientation.reindex_prod_reindex_complex` is the same statement with
  the index types recast to arbitrary {forward_lean}`Fin m`, {forward_lean}`Fin n` and
  {forward_lean}`Fin k`.
* {forward}`TauCeti.VectorBundleOrientation.map_complex`: a complex-linear isomorphism of fibres
  carries the canonical orientation to the canonical orientation;
  {forward (full := TauCeti.VectorBundleOrientation.map_complex_same)}`map_complex_same` is the simp
  form for bundles with the same model fibre.
* {forward}`TauCeti.VectorBundleOrientation.map_restrictScalarsₛₗ_complex`: a conjugate-linear
  isomorphism of fibres multiplies the canonical orientation by $`(-1)^n`, $`n` the complex rank;
  {forward (full := TauCeti.VectorBundleOrientation.map_restrictScalarsₛₗ_complex_same)}`map_restrictScalarsₛₗ_complex_same`
  is the simp form for bundles with the same model fibre.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the canonical orientation of a complex vector bundle).
-/

public section

noncomputable section

open Bundle Filter Module

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]

/-- A complex-linear trivialization reads the canonical real orientation of a fibre as the canonical
real orientation of the model fibre, after identifying the index types with {lean}`Fin n`. -/
theorem mapOrientation_complexOrientation (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) [FiniteDimensional ℂ (E b)] {n : ℕ}
    (hE : 2 * finrank ℂ (E b) = n) (hF : 2 * finrank ℂ F = n) :
    e.mapOrientation (Fin n) hb
        (Orientation.reindex ℝ (E b) (finCongr hE) (TauCeti.complexOrientation (E b))) =
      Orientation.reindex ℝ F (finCongr hF) (TauCeti.complexOrientation F) := by
  have he : e.linearEquivAt ℝ b hb = (e.linearEquivAt ℂ b hb).restrictScalars ℝ :=
    LinearEquiv.ext fun _ ↦ by
      simp only [LinearEquiv.restrictScalars_apply, linearEquivAt_apply]
  rw [mapOrientation_apply, Orientation.map_reindex, he, LinearEquiv.map_complexOrientation,
    ← Orientation.reindex_trans]
  exact congrArg (Orientation.reindex ℝ F · _) (Equiv.ext fun _ ↦ by simp)

end Bundle.Trivialization

namespace TauCeti.VectorBundleOrientation

variable {B : Type*} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]

local instance : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E

/-- *The canonical orientation of a complex vector bundle*: every fibre $`E(b)` of the underlying
real bundle is oriented by its canonical real orientation
$`\operatorname{complexOrientation}(E(b))`, the orientation of $`(v_1, i v_1, \ldots, v_r, i v_r)`
for any complex basis $`(v_1, \ldots, v_r)` of $`E(b)`. -/
def complex : VectorBundleOrientation F E (Fin (2 * finrank ℂ F)) :=
  haveI : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  haveI := fun b ↦ VectorBundle.finiteDimensional ℂ F E b
  ofEventually (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex])
    (fun b ↦ Orientation.reindex ℝ (E b) (finCongr (by rw [VectorBundle.finrank_eq ℂ F E b]))
      (complexOrientation (E b)))
    (fun b ↦ trivializationAt F E b) (fun b ↦ FiberBundle.mem_baseSet_trivializationAt' b)
    (fun _ ↦ Eventually.of_forall fun _ _ ↦ by
      rw [Trivialization.mapOrientation_complexOrientation _ _ _ rfl,
        Trivialization.mapOrientation_complexOrientation _ _ _ rfl])

/-- The canonical orientation of each fibre is its canonical real orientation as a complex vector
space. -/
theorem complex_apply (b : B) :
    haveI := VectorBundle.finiteDimensional ℂ F E b
    complex F E b = Orientation.reindex ℝ (E b)
      (finCongr (by rw [VectorBundle.finrank_eq ℂ F E b])) (complexOrientation (E b)) := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  unfold complex
  exact congrFun (coe_ofEventually _ _ _ _ _) b

/-- A complex-linear trivialization reads the canonical orientation of every fibre over its base
set as the canonical orientation of the model fibre. -/
@[simp]
theorem mapOrientation_complex (e : Trivialization F (π F E)) [e.IsLinear ℂ] [e.IsLinear ℝ]
    {b : B} (hb : b ∈ e.baseSet) :
    e.mapOrientation _ hb (complex F E b) = complexOrientation F := by
  have := VectorBundle.finiteDimensional ℂ F E b
  rw [complex_apply, Trivialization.mapOrientation_complexOrientation _ _ _ rfl, finCongr_refl,
    Orientation.reindex_refl, Equiv.refl_apply]

/-- A complex-linear trivialization reads the canonical orientation, reindexed along {lean}`f`, as
the canonical orientation of the model fibre reindexed along {lean}`f`. -/
theorem mapOrientation_reindex_complex {ι : Type*} (f : Fin (2 * finrank ℂ F) ≃ ι)
    (e : Trivialization F (π F E)) [e.IsLinear ℂ] [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    e.mapOrientation ι hb (reindex f (complex F E) b) =
      Orientation.reindex ℝ F f (complexOrientation F) := by
  rw [reindex_apply, Trivialization.mapOrientation_reindex, mapOrientation_complex]

/-- *Naturality of the canonical orientation.* The canonical orientation of the pullback $`f\cdot E`
of a complex vector bundle along a continuous map {lean}`f` is the pullback of the canonical
orientation of {lean}`E`. -/
@[simp]
theorem pullback_complex {B' : Type*} [TopologicalSpace B'] (f : C(B', B)) :
    (complex F E).pullback f = complex F ((⇑f) *ᵖ E) := by
  ext b
  rw [pullback_apply, complex_apply, complex_apply]
  -- The fibre `(f *ᵖ E) b` is by definition `E (f b)`, and its group, module and scalar tower
  -- instances are those of `E (f b)` via `inferInstanceAs`, so both sides are the same reindexed
  -- canonical orientation.
  rfl

/-- The canonical orientation of the trivial bundle $`B \times F` is the constant orientation given
by the canonical orientation of {lean}`F`. -/
@[simp]
theorem complex_trivial : complex F (Bundle.Trivial B F) = trivial B (complexOrientation F) := by
  ext b
  rw [complex_apply, finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply, trivial_apply]

section FiberwiseEquiv

variable {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [FiniteDimensional ℂ F']
  {E' : B' → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℂ F' E']

local instance instVectorBundleRealComplexFiberwiseSource : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E
local instance instVectorBundleRealComplexFiberwiseTarget : VectorBundle ℝ F' E' :=
  VectorBundle.restrictScalars ℝ ℂ F' E'

/-- A complex-linear isomorphism $`E'_{b'} \simeq E_b` of fibres of complex vector bundles carries
the canonical orientation of $`E'_{b'}` to that of $`E_b`, after identifying the index types
$`2 \cdot \dim F = 2 \cdot \dim F'` of the model fibres. -/
theorem map_complex {b' : B'} {b : B} (f : E' b' ≃ₗ[ℂ] E b) :
    Orientation.map _ (f.restrictScalars ℝ) (complex F' E' b') =
      Orientation.reindex ℝ (E b)
        (finCongr (by rw [← VectorBundle.finrank_eq ℂ F E b, ← VectorBundle.finrank_eq ℂ F' E' b',
          f.finrank_eq]))
        (complex F E b) := by
  have := VectorBundle.finiteDimensional ℂ F E b
  have := VectorBundle.finiteDimensional ℂ F' E' b'
  rw [complex_apply, complex_apply, Orientation.map_reindex, f.map_complexOrientation,
    ← Orientation.reindex_trans, ← Orientation.reindex_trans]
  exact congrArg (Orientation.reindex ℝ (E b) · _) (Equiv.ext fun _ ↦ by simp)

/-- A conjugate-linear isomorphism $`E'_{b'} \simeq E_b` of fibres of complex vector bundles carries
the canonical orientation of $`E'_{b'}` to $`(-1)^n` times that of $`E_b`, after identifying the
index types $`2 \cdot \dim F = 2 \cdot \dim F'` of the model fibres, where $`n` is the complex
dimension of the model fibre {lean}`F'` of {lean}`E'`. -/
theorem map_restrictScalarsₛₗ_complex {b' : B'} {b : B} (f : E' b' ≃ₛₗ[starRingEnd ℂ] E b) :
    Orientation.map _ (f.restrictScalarsₛₗ ℝ) (complex F' E' b') =
      (-1 : ℝˣ) ^ finrank ℂ F' •
        Orientation.reindex ℝ (E b)
          (finCongr (by rw [← VectorBundle.finrank_eq ℂ F E b,
            ← VectorBundle.finrank_eq ℂ F' E' b', ← finrank_real_eq_two_mul_finrank_complex,
            ← finrank_real_eq_two_mul_finrank_complex, (f.restrictScalarsₛₗ ℝ).finrank_eq]))
          (complex F E b) := by
  have := VectorBundle.finiteDimensional ℂ F E b
  have := VectorBundle.finiteDimensional ℂ F' E' b'
  have hn : (-1 : ℝˣ) ^ finrank ℂ (E' b') = (-1) ^ finrank ℂ F' := by
    rw [VectorBundle.finrank_eq ℂ F' E' b']
  rw [complex_apply, complex_apply, Orientation.map_reindex,
    f.map_restrictScalarsₛₗ_complexOrientation, hn, Orientation.reindex_units_smul,
    ← Orientation.reindex_trans, ← Orientation.reindex_trans]
  exact congrArg (fun e ↦ _ • Orientation.reindex ℝ (E b) e _) (Equiv.ext fun _ ↦ by simp)

/-- A complex-linear isomorphism $`E'_{b'} \simeq E_b` of fibres of complex vector bundles with the
same model fibre {lean}`F` carries the canonical orientation of $`E'_{b'}` to that of $`E_b`. -/
@[simp]
theorem map_complex_same {E' : B' → Type*} [TopologicalSpace (TotalSpace F E')]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)]
    [∀ b, IsScalarTower ℝ ℂ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F E']
    [VectorBundle ℂ F E'] {b' : B'} {b : B} (f : E' b' ≃ₗ[ℂ] E b) :
    Orientation.map _ (f.restrictScalars ℝ) (complex F E' b') = complex F E b := by
  rw [map_complex (F := F), finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]

/-- A conjugate-linear isomorphism $`E'_{b'} \simeq E_b` of fibres of complex vector bundles with
the same model fibre {lean}`F` carries the canonical orientation of $`E'_{b'}` to $`(-1)^n` times
that of $`E_b`, where $`n` is the complex dimension of {lean}`F`. -/
@[simp]
theorem map_restrictScalarsₛₗ_complex_same {E' : B' → Type*} [TopologicalSpace (TotalSpace F E')]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)]
    [∀ b, IsScalarTower ℝ ℂ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F E']
    [VectorBundle ℂ F E'] {b' : B'} {b : B} (f : E' b' ≃ₛₗ[starRingEnd ℂ] E b) :
    Orientation.map _ (f.restrictScalarsₛₗ ℝ) (complex F E' b') =
      (-1 : ℝˣ) ^ finrank ℂ F • complex F E b := by
  rw [map_restrictScalarsₛₗ_complex (F := F), finCongr_refl, Orientation.reindex_refl,
    Equiv.refl_apply]

end FiberwiseEquiv

section Prod

variable {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℂ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommGroup (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, Module ℂ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
  [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommGroup (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, Module ℂ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
  [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]

local instance : VectorBundle ℝ F₁ E₁ := VectorBundle.restrictScalars ℝ ℂ F₁ E₁
local instance : VectorBundle ℝ F₂ E₂ := VectorBundle.restrictScalars ℝ ℂ F₂ E₂
local instance : FiniteDimensional ℝ F₁ := Module.Finite.trans ℂ F₁
local instance : FiniteDimensional ℝ F₂ := Module.Finite.trans ℂ F₂

/-- *The canonical orientation of a direct sum* of complex vector bundles is the direct-sum
orientation of the canonical orientations of the summands, {lean}`E₁` before {lean}`E₂`, after
identifying the index types through $`2 \cdot r_1 + 2 \cdot r_2 = 2 \cdot (r_1 + r_2)`. -/
theorem prod_complex (b : B) :
    prod (complex F₁ E₁) (complex F₂ E₂) finrank_real_eq_two_mul_finrank_complex
        finrank_real_eq_two_mul_finrank_complex b =
      Orientation.reindex ℝ (E₁ b × E₂ b) (finCongr (by rw [finrank_prod]; ring))
        (complex (F₁ × F₂) (E₁ ×ᵇ E₂) b) := by
  have := VectorBundle.finiteDimensional ℂ F₁ E₁ b
  have := VectorBundle.finiteDimensional ℂ F₂ E₂ b
  have : Module.Finite ℝ (E₁ b) := Module.Finite.trans ℂ (E₁ b)
  have : Module.Finite ℝ (E₂ b) := Module.Finite.trans ℂ (E₂ b)
  -- The fibre `(E₁ ×ᵇ E₂) b` is by definition `E₁ b × E₂ b` with the product instances, so after
  -- rewriting only the composite casts of the index types differ.
  rw [prod_apply, complex_apply, complex_apply, complex_apply, Orientation.prod_reindex_finCongr,
    prod_complexOrientation, ← Orientation.reindex_trans, ← Orientation.reindex_trans]
  exact congrArg (Orientation.reindex ℝ _ · _) (Equiv.ext fun _ ↦ by simp)

/-- *The canonical orientation of a direct sum, with recast index types.* The direct-sum orientation
of the canonical orientations of {lean}`E₁` and {lean}`E₂`, each indexed by {lean}`Fin m` and
{lean}`Fin n` along {lean}`2 * finrank ℂ F₁ = m` and {lean}`2 * finrank ℂ F₂ = n`, and recast to
{lean}`Fin k` along $`m + n = k`, is the canonical orientation of {lean}`E₁ ×ᵇ E₂` indexed by
{lean}`Fin k`. -/
theorem reindex_prod_reindex_complex {m n k : ℕ} (h₁ : 2 * finrank ℂ F₁ = m)
    (h₂ : 2 * finrank ℂ F₂ = n) (h : m + n = k) (h' : 2 * finrank ℂ (F₁ × F₂) = k)
    (hm : finrank ℝ F₁ = m) (hn : finrank ℝ F₂ = n) :
    reindex (finCongr h) (prod (reindex (finCongr h₁) (complex F₁ E₁))
        (reindex (finCongr h₂) (complex F₂ E₂)) hm hn) =
      reindex (finCongr h') (complex (F₁ × F₂) (E₁ ×ᵇ E₂)) := by
  subst h₁ h₂ h
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]
  refine ext fun b ↦ ?_
  rw [reindex_apply]
  exact prod_complex b

end Prod

section Line

variable {B : Type*} [TopologicalSpace B] {L : B → Type*} [TopologicalSpace (TotalSpace ℂ L)]
  [∀ b, AddCommGroup (L b)] [∀ b, Module ℝ (L b)] [∀ b, Module ℂ (L b)]
  [∀ b, IsScalarTower ℝ ℂ (L b)] [∀ b, TopologicalSpace (L b)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L]

local instance : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L

/-- *A trivialization reads the orientation of a complex line bundle as that of $`\mathbb{C}`.* For
a complex line bundle with model fibre $`\mathbb{C}`, a complex-linear trivialization reads the
canonical orientation, indexed by {lean}`Fin 2`, as the standard orientation
{name}`Complex.orientation`. -/
theorem mapOrientation_reindex_complex_eq_orientation (h : 2 * finrank ℂ ℂ = 2)
    (e : Trivialization ℂ (π ℂ L)) [e.IsLinear ℂ] [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    e.mapOrientation (Fin 2) hb (reindex (finCongr h) (complex ℂ L) b) = Complex.orientation :=
  (mapOrientation_reindex_complex ℂ L _ e hb).trans reindex_complexOrientation_complex

/-- *A complex frame reads the orientation of a complex line bundle as that of $`\mathbb{C}`.* For a
complex line bundle with model fibre $`\mathbb{C}`, every complex-linear isomorphism
{lean}`f : ℂ ≃ L b` carries the standard orientation {name}`Complex.orientation` to the canonical
orientation of the fibre, indexed by {lean}`Fin 2`. -/
theorem map_orientation_eq_reindex_complex (h : 2 * finrank ℂ ℂ = 2) {b : B}
    (f : ℂ ≃ₗ[ℂ] L b) :
    Complex.orientation.map (Fin 2) (f.restrictScalars ℝ) =
      reindex (finCongr h) (complex ℂ L) b := by
  have := VectorBundle.finiteDimensional ℂ ℂ L b
  rw [reindex_apply, complex_apply, Orientation.reindex_finCongr_reindex_finCongr,
    ← reindex_complexOrientation_complex, Orientation.map_reindex, f.map_complexOrientation,
    Orientation.reindex_finCongr_reindex_finCongr]

end Line

end TauCeti.VectorBundleOrientation
