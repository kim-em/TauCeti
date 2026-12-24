/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Symplectic.BottSamelson.Ambient
public import TauCeti.Geometry.Symplectic.BottSamelson.Submanifold
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic form of the word $`121` Bott–Samelson variety

The Bott–Samelson variety of the word $`121`,

$`X = \{(L_1, P, L) \mid L_1 \subseteq P_0,\ L_1 \subseteq P,\ L \subseteq P\}`,

is a compact complex threefold in $`\mathbb{C}P^2 \times \mathbb{C}P^2 \times \mathbb{C}P^2`, where
a line $`L` is a point $`[v]` of the projectivization
$`\mathbb{P}\,\mathbb{C}(\operatorname{Fin} 3 \to \mathbb{C})` and a plane $`P = \ker m` is the
point $`[m]` ({name}`TauCeti.BottSamelson.variety`, with the complex manifold structure of
{module}`TauCeti.Geometry.Symplectic.BottSamelson.Submanifold`). The ambient Hamiltonian
$`U(3)`-space of {module}`TauCeti.Geometry.Symplectic.BottSamelson.Ambient` models the same triples
differently: as points $`(L_1, L', L)` of three copies of the sphere-quotient model
$`\mathrm{CP}^2`, with the plane $`P = L'^{\perp}` given by its orthogonal line. It carries the form
$`a \sigma_1 + b \sigma_2 + c \sigma_1` ({name}`TauCeti.BottSamelson.ambientForm`), with
$`\sigma_1 = -2\pi\, \omega_{FS}` on the lines and $`\sigma_2 = 2\pi\, \omega_{FS}` on the planes.
This file restricts that form to $`X` and proves that the restriction is symplectic for positive
weights.

*The ambient point.* The two models are related by the map
({forward}`TauCeti.BottSamelson.ambientPoint`)

$`([v_1], [m], [v]) \mapsto ([v_1], [\operatorname{conj}(m)], [v])`,

read through the identification
$`\mathrm{CP}^2 \simeq \mathbb{P}\,\mathbb{C}(\operatorname{Fin} 3 \to \mathbb{C})` of
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` and complex conjugation of
$`\mathrm{CP}^2` ({name}`TauCeti.ComplexProjectiveSpace.conjugation`): the orthogonal line of
$`\ker m` is spanned by $`\operatorname{conj}(m)`, since
$`\langle \operatorname{conj}(m), v \rangle = m \cdot v`. In Euclidean terms it sends
$`([v_1], [m], [v])` to the lines $`\mathbb{C} \cdot v_1`,
$`\mathbb{C} \cdot \operatorname{conj}(m)` and $`\mathbb{C} \cdot v`, by
{name (full := TauCeti.ComplexProjectiveSpace.toEuclidean_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm_mk)}`ComplexProjectiveSpace.toEuclidean_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm_mk`
and {name}`TauCeti.ComplexProjectiveSpace.conjugation_homeomorphProjectivization_symm_mk`. It is
surjective ({forward}`TauCeti.BottSamelson.ambientPoint_surjective`), and a triple lies in $`X`
exactly when its ambient point satisfies the incidence conditions $`L_1 \subseteq P_0`,
$`L_1 \subseteq L'^{\perp}`, $`L \subseteq L'^{\perp}` of the ambient model
({forward}`TauCeti.BottSamelson.mem_variety_iff_ambientPoint`). Hence the values of the ambient
torus moment map
$`a \operatorname{diag}(\Pi_{L_1}) + b \operatorname{diag}(\Pi_P) + c \operatorname{diag}(\Pi_L)` at
the points of $`X` form exactly the hexagon {name}`TauCeti.BottSamelson.momentPolygon`, for
nonnegative weights ({forward}`TauCeti.BottSamelson.moment_ambientPoint_range`).

The restricted form is the pullback of $`a \sigma_1 + b \sigma_2 + c \sigma_1` along the composite
of the inclusion of $`X` with the ambient point ({forward}`TauCeti.BottSamelson.varietyForm`).

*Positivity.* Conjugation is antiholomorphic and reverses the Fubini–Study form, so the ambient
point pulls $`a \sigma_1 + b \sigma_2 + c \sigma_1` back to the negative of the form

$`2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})`
({forward}`TauCeti.BottSamelson.kahlerAmbientForm`)

on $`\mathbb{C}P^2 \times \mathbb{C}P^2 \times \mathbb{C}P^2`, built from the Fubini–Study forms of
the three projectivizations ({forward}`TauCeti.BottSamelson.mpullback_ambientPoint_ambientForm`).
For $`a, b, c > 0` that form is a positive combination of Kähler forms on the factors, so it is
closed and compatible with the product complex structure. The inclusion of $`X` is holomorphic with
injective real derivative, so its restriction is a Kähler form on $`X`
({forward}`TauCeti.BottSamelson.isKahler_neg_varietyForm`). Hence the restriction of
$`a \sigma_1 + b \sigma_2 + c \sigma_1` to $`X` is closed and nondegenerate, a symplectic form
({forward}`TauCeti.BottSamelson.isSymplectic_varietyForm`), whose negative is Kähler.

This positivity argument adapts the Kähler form of the blown-up plane
({module -checked}`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Kahler`): there too a
positive combination of Fubini–Study forms is compatible with the product complex structure, and its
restriction along the pseudoholomorphic inclusion of a complex submanifold is Kähler
({name}`TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`,
{name}`TauCeti.SmoothTwoForm.Compatible.mpullback`).

## Main definitions

* {forward}`TauCeti.BottSamelson.ambientPoint`: the map
  $`([v_1], [m], [v]) \mapsto ([v_1], [\operatorname{conj}(m)], [v])` from
  $`\mathbb{P}\,\mathbb{C}(\operatorname{Fin} 3 \to \mathbb{C})^3` to the ambient model
  $`\mathrm{CP}^2 \times \mathrm{CP}^2 \times \mathrm{CP}^2`.
* {forward}`TauCeti.BottSamelson.ambientPointInv`: its smooth inverse
  ({forward}`TauCeti.BottSamelson.contMDiff_ambientPointInv`).
* {forward}`TauCeti.BottSamelson.kahlerAmbientForm`: the form
  $`2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})` on
  $`\mathbb{P}\,\mathbb{C}(\operatorname{Fin} 3 \to \mathbb{C})^3`.
* {forward}`TauCeti.BottSamelson.varietyForm`: the restriction of
  $`a \sigma_1 + b \sigma_2 + c \sigma_1` to $`X`.

## Main results

* {forward}`TauCeti.BottSamelson.mem_variety_iff_ambientPoint`: the ambient point identifies $`X`
  with the incidence locus of the ambient model.
* {forward}`TauCeti.BottSamelson.moment_ambientPoint_range`: the ambient torus moment map takes
  exactly the values of the hexagon on $`X`.
* {forward}`TauCeti.BottSamelson.mpullback_ambientPoint_ambientForm`: the ambient point pulls
  $`a \sigma_1 + b \sigma_2 + c \sigma_1` back to
  $`-2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})`.
* {forward}`TauCeti.BottSamelson.varietyForm_eq_neg_mpullback_kahlerAmbientForm`: the restricted
  form is the negative of the restriction of
  $`2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})`.
* {forward}`TauCeti.BottSamelson.isKahler_neg_varietyForm`: for positive weights, its negative is a
  Kähler form for the complex structure of $`X`.
* {forward}`TauCeti.BottSamelson.isSymplectic_varietyForm`: for positive weights, the restricted
  form is symplectic.

## References

* L. Escobar, _Brick manifolds and toric varieties of brick polytopes_, Electron. J. Combin. 23
  (2016), §3.2 (Bott–Samelson varieties inside products of Grassmannians).
* Daniel Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005,
  Section 3.1 (complex submanifolds of Kähler manifolds are Kähler).
-/

public section

noncomputable section

open Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace TauCeti.BottSamelson

open ComplexProjectiveSpace SmoothAlmostComplexStructure

variable {a b c : ℝ}

/-! ### The ambient point -/

/-- The *ambient point* of a triple $`([v_1], [m], [v])` of points of {lean}`ℙ ℂ (Fin 3 → ℂ)`: the
point $`([v_1], [\operatorname{conj}(m)], [v])` of the ambient model
$`\mathrm{CP}^2 \times \mathrm{CP}^2 \times \mathrm{CP}^2`, read through the identification
$`\mathrm{CP}^2 \simeq \mathbb{P}\,\mathbb{C}(\operatorname{Fin} 3 \to \mathbb{C})` of
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. It sends a triple $`(L_1, P, L)`
of lines $`L_1, L` and a plane $`P = \ker m` to $`(L_1, P^{\perp}, L)`, since the orthogonal line of
$`\ker m` is spanned by $`\operatorname{conj}(m)`. -/
def ambientPoint (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 :=
  Prod.map (homeomorphProjectivization 2).symm
    (Prod.map (conjugation 2 ∘ (homeomorphProjectivization 2).symm)
      (homeomorphProjectivization 2).symm) x

/-- The ambient point is the product of the inverse identification
$`\mathbb{P}\,\mathbb{C}(\operatorname{Fin} 3 \to \mathbb{C}) \simeq \mathrm{CP}^2` on the two line
factors and of conjugation after it on the plane factor. -/
theorem ambientPoint_def :
    ambientPoint = Prod.map (homeomorphProjectivization 2).symm
      (Prod.map (conjugation 2 ∘ (homeomorphProjectivization 2).symm)
        (homeomorphProjectivization 2).symm) :=
  (rfl)

@[simp]
theorem ambientPoint_apply (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    ambientPoint x =
      ((homeomorphProjectivization 2).symm x.1,
        conjugation 2 ((homeomorphProjectivization 2).symm x.2.1),
        (homeomorphProjectivization 2).symm x.2.2) :=
  (rfl)

/-- The ambient point is smooth for the underlying real manifolds. -/
theorem contMDiff_ambientPoint :
    ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
      (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) ∞ ambientPoint :=
  (contMDiff_homeomorphProjectivization_symm_real 2 ∞).prodMap
    ((contMDiff_conjugation.comp (contMDiff_homeomorphProjectivization_symm_real 2 ∞)).prodMap
      (contMDiff_homeomorphProjectivization_symm_real 2 ∞))

/-- The *inverse of the ambient point*: the map $`(L_1, P^{\perp}, L) \mapsto (L_1, P, L)` from the
ambient model $`\mathrm{CP}^2 \times \mathrm{CP}^2 \times \mathrm{CP}^2` back to triples of points
of {lean}`ℙ ℂ (Fin 3 → ℂ)`. It reads each factor through the identification
$`\mathrm{CP}^2 \simeq \mathbb{P}\,\mathbb{C}(\operatorname{Fin} 3 \to \mathbb{C})`, after
conjugation on the plane factor. -/
def ambientPointInv
    (y : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) :=
  Prod.map (homeomorphProjectivization 2)
    (Prod.map (homeomorphProjectivization 2 ∘ conjugation 2) (homeomorphProjectivization 2)) y

/-- The inverse of the ambient point, factor by factor. -/
@[simp]
theorem ambientPointInv_apply
    (y : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    ambientPointInv y =
      (homeomorphProjectivization 2 y.1, homeomorphProjectivization 2 (conjugation 2 y.2.1),
        homeomorphProjectivization 2 y.2.2) :=
  (rfl)

/-- The inverse of the ambient point undoes it. -/
theorem ambientPointInv_ambientPoint
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    ambientPointInv (ambientPoint x) = x := by
  simp

/-- The ambient point undoes its inverse. -/
theorem ambientPoint_ambientPointInv
    (y : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    ambientPoint (ambientPointInv y) = y := by
  simp

/-- The inverse of the ambient point is smooth for the underlying real manifolds. -/
theorem contMDiff_ambientPointInv :
    ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
      (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) ∞ ambientPointInv :=
  (contMDiff_homeomorphProjectivization_real 2 ∞).prodMap
    (((contMDiff_homeomorphProjectivization_real 2 ∞).comp contMDiff_conjugation).prodMap
      (contMDiff_homeomorphProjectivization_real 2 ∞))

/-- The ambient point is surjective, since the identification
$`\mathbb{P}\,\mathbb{C}(\operatorname{Fin} 3 \to \mathbb{C}) \simeq \mathrm{CP}^2` is a
homeomorphism and conjugation is an involution. -/
theorem ambientPoint_surjective : Function.Surjective ambientPoint := fun y ↦
  ⟨(homeomorphProjectivization 2 y.1, homeomorphProjectivization 2 (conjugation 2 y.2.1),
    homeomorphProjectivization 2 y.2.2), by simp⟩

/-- *The ambient point identifies the variety with the incidence locus.* A triple of points of
{lean}`ℙ ℂ (Fin 3 → ℂ)` lies in the variety $`X` exactly when its ambient point $`(L_1, L', L)`
satisfies $`L_1 \subseteq P_0`, $`L_1 \subseteq L'^{\perp}` and $`L \subseteq L'^{\perp}`: these are
the incidence conditions $`L_1 \subseteq P_0`, $`L_1 \subseteq P` and $`L \subseteq P` for the plane
$`P = L'^{\perp}`. -/
theorem mem_variety_iff_ambientPoint
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    x ∈ variety ↔
      (homeomorphFiniteGrassmannian 2 (ambientPoint x).1).toEuclidean ≤ initialPlane ∧
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).1).toEuclidean ≤
          (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.1).toEuclideanᗮ ∧
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.2).toEuclidean ≤
          (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.1).toEuclideanᗮ := by
  obtain ⟨x₁, y, x₃⟩ := x
  induction x₁ with | h v₁ hv₁ => ?_
  induction y with | h m hm => ?_
  induction x₃ with | h v hv => ?_
  -- The orthogonal complement of `ℂ ∙ conj m` is the plane `ker m`, as `⟪conj m, w⟫ = m ⬝ w`.
  have hP (w : EuclideanSpace ℂ (Fin 3)) :
      w ∈ (ℂ ∙ WithLp.toLp 2 (star m))ᗮ ↔ m ⬝ᵥ WithLp.ofLp w = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_star, dotProduct_comm]
  simp only [ambientPoint_apply, conjugation_homeomorphProjectivization_symm_mk,
    toEuclidean_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm_mk]
  rw [mk_mem_variety_iff, Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem,
    mem_initialPlane_iff, hP, hP, WithLp.ofLp_toLp, WithLp.ofLp_toLp]

/-- *The torus moment image of the variety is the hexagon.* For nonnegative weights, the values of
the torus moment map
$`a \operatorname{diag}(\Pi_{L_1}) + b \operatorname{diag}(\Pi_P) + c \operatorname{diag}(\Pi_L)` of
the ambient space at the ambient points $`(L_1, P^{\perp}, L)` of the points of $`X` form exactly
the hexagon {name}`TauCeti.BottSamelson.momentPolygon`. -/
theorem moment_ambientPoint_range (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    {μ | ∃ x ∈ variety,
      moment a b c (homeomorphFiniteGrassmannian 2 (ambientPoint x).1).toEuclidean
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.1).toEuclideanᗮ
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.2).toEuclidean = μ} =
      momentPolygon a b c := by
  rw [← ambient_moment_range ha hb hc]
  ext μ
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_variety_iff_ambientPoint x).1 hx
    exact ⟨ambientPoint x, h₁, h₂, h₃, rfl⟩
  · rintro ⟨y, h₁, h₂, h₃, rfl⟩
    obtain ⟨x, rfl⟩ := ambientPoint_surjective y
    exact ⟨x, (mem_variety_iff_ambientPoint x).2 ⟨h₁, h₂, h₃⟩, rfl⟩

/-! ### The positive product form -/

variable (a b c) in
/-- The form $`2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})` on
$`\mathbb{C}P^2 \times \mathbb{C}P^2 \times \mathbb{C}P^2`, the product of $`2\pi a`, $`2\pi b` and
$`2\pi c` times the Fubini–Study forms of the three projectivizations
({name}`TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm`). -/
def kahlerAmbientForm :
    SmoothTwoForm (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
      (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :=
  (2 * Real.pi) • ((a • projectivizationFubiniStudyForm 2).prod
    ((b • projectivizationFubiniStudyForm 2).prod (c • projectivizationFubiniStudyForm 2)))

variable (a b c) in
theorem kahlerAmbientForm_def :
    kahlerAmbientForm a b c =
      (2 * Real.pi) • ((a • projectivizationFubiniStudyForm 2).prod
        ((b • projectivizationFubiniStudyForm 2).prod (c • projectivizationFubiniStudyForm 2))) :=
  (rfl)

variable (a b c) in
/-- The form $`2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})` is closed. -/
theorem isClosed_kahlerAmbientForm : (kahlerAmbientForm a b c).IsClosed :=
  (SmoothTwoForm.isClosed_prod ((isKahler_projectivizationFubiniStudyForm 2).isClosed.smul a)
    (SmoothTwoForm.isClosed_prod ((isKahler_projectivizationFubiniStudyForm 2).isClosed.smul b)
      ((isKahler_projectivizationFubiniStudyForm 2).isClosed.smul c))).smul _

/-- *The form $`2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})` is compatible
with the complex structure of $`\mathbb{C}P^2 \times \mathbb{C}P^2 \times \mathbb{C}P^2`* for
positive weights: it is a positive combination of the Kähler forms of the three factors. -/
theorem compatible_kahlerAmbientForm (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (kahlerAmbientForm a b c).Compatible
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
          (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))))) :=
  (compatible_prod ((isKahler_projectivizationFubiniStudyForm 2).compatible.smul ha)
    (compatible_prod ((isKahler_projectivizationFubiniStudyForm 2).compatible.smul hb)
      ((isKahler_projectivizationFubiniStudyForm 2).compatible.smul hc))).smul
        (mul_pos two_pos Real.pi_pos)

variable (a b c) in
/-- *The ambient point reverses the sign of the positive product form.* Pulled back along
$`([v_1], [m], [v]) \mapsto ([v_1], [\operatorname{conj}(m)], [v])`, the ambient form
$`a \sigma_1 + b \sigma_2 + c \sigma_1` of
$`\mathrm{CP}^2 \times \mathrm{CP}^2 \times \mathrm{CP}^2`, with $`\sigma_1 = -2\pi\, \omega_{FS}`
and $`\sigma_2 = 2\pi\, \omega_{FS}`, is
$`-2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})`: on the line factors
$`\sigma_1` is already negative, and on the plane factor conjugation reverses $`\omega_{FS}`. -/
theorem mpullback_ambientPoint_ambientForm :
    SmoothForm.mpullback ambientPoint contMDiff_ambientPoint (ambientForm a b c) =
      -kahlerAmbientForm a b c := by
  have hs := contMDiff_homeomorphProjectivization_symm_real 2 ∞
  have hcs := contMDiff_conjugation.comp hs
  -- On a line factor, `(ℙ ≃ CP²)^* (s ω_FS)` is `s ω_FS` on the projectivization.
  have hline (s : ℝ) : SmoothForm.mpullback _ hs (s • fubiniStudyForm 2) =
      s • projectivizationFubiniStudyForm 2 := by
    rw [map_smul, projectivizationFubiniStudyForm_def]
  -- On the plane factor, conjugation reverses `ω_FS`.
  have hplane (s : ℝ) : SmoothForm.mpullback _ hcs (s • fubiniStudyForm 2) =
      -(s • projectivizationFubiniStudyForm 2) := by
    rw [← SmoothForm.mpullback_mpullback (homeomorphProjectivization 2).symm (conjugation 2) hs
      contMDiff_conjugation, map_smul, mpullback_conjugation_fubiniStudyForm, smul_neg, map_neg,
      ← hline]
  have hl (s : ℝ) : (s * -(2 * Real.pi)) • projectivizationFubiniStudyForm 2 =
      (-(2 * Real.pi)) • (s • projectivizationFubiniStudyForm 2) := by
    module
  have hp : -((b * (2 * Real.pi)) • projectivizationFubiniStudyForm 2) =
      (-(2 * Real.pi)) • (b • projectivizationFubiniStudyForm 2) := by
    module
  rw [ambientForm_def]
  -- By definition `ambientPoint` is the product map of `hs`, `hcs` and `hs`.
  refine (SmoothTwoForm.mpullback_prodMap_prod hs (hcs.prodMap hs) _ _).trans ?_
  rw [SmoothTwoForm.mpullback_prodMap_prod hcs hs, smul_smul, smul_smul, smul_smul, hline,
    hplane, hline, hl, hl, hp, SmoothTwoForm.smul_prod_smul,
    SmoothTwoForm.smul_prod_smul, kahlerAmbientForm_def]
  module

/-! ### The restricted form -/

variable (a b c) in
/-- *The symplectic form of the word $`121` Bott–Samelson variety*: the restriction to $`X` of the
ambient form $`a \sigma_1 + b \sigma_2 + c \sigma_1`, its pullback along the inclusion of $`X`
followed by the ambient point $`(L_1, P, L) \mapsto (L_1, P^{\perp}, L)`. It is symplectic for
positive weights ({forward}`TauCeti.BottSamelson.isSymplectic_varietyForm`). -/
def varietyForm : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) variety :=
  SmoothForm.mpullback (ambientPoint ∘ Subtype.val)
    (contMDiff_ambientPoint.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff)
    (ambientForm a b c)

variable (a b c) in
theorem varietyForm_def :
    varietyForm a b c =
      SmoothForm.mpullback (ambientPoint ∘ Subtype.val)
        (contMDiff_ambientPoint.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff)
        (ambientForm a b c) :=
  (rfl)

variable (a b c) in
/-- The restricted form evaluates as the ambient form $`a \sigma_1 + b \sigma_2 + c \sigma_1` on the
images of tangent vectors under the derivative of the composite of the inclusion with the ambient
point. -/
theorem eval₂_varietyForm (x : variety) (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x) :
    (varietyForm a b c).eval₂ x v w =
      (ambientForm a b c).eval₂ (ambientPoint x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
          (ambientPoint ∘ Subtype.val) x v)
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
          (ambientPoint ∘ Subtype.val) x w) :=
  SmoothForm.eval₂_mpullback _ _ _ x v w

variable (a b c) in
/-- *The restricted form is the negative of a restricted product form*: the restriction of
$`a \sigma_1 + b \sigma_2 + c \sigma_1` to $`X` is minus the restriction of
$`2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})` along the inclusion
$`X \subseteq \mathbb{C}P^2 \times \mathbb{C}P^2 \times \mathbb{C}P^2`. -/
theorem varietyForm_eq_neg_mpullback_kahlerAmbientForm :
    varietyForm a b c =
      -SmoothForm.mpullback Subtype.val (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff
        (kahlerAmbientForm a b c) := by
  rw [varietyForm_def, ← SmoothForm.mpullback_mpullback Subtype.val ambientPoint
    (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff contMDiff_ambientPoint,
    mpullback_ambientPoint_ambientForm, map_neg]

variable (a b c) in
/-- The restricted form is closed, for all weights. -/
theorem isClosed_varietyForm : (varietyForm a b c).IsClosed := by
  rw [varietyForm_eq_neg_mpullback_kahlerAmbientForm]
  exact ((isClosed_kahlerAmbientForm a b c).mpullback _ _).neg

/-- The inclusion of $`X` into $`\mathbb{C}P^2 \times \mathbb{C}P^2 \times \mathbb{C}P^2` is
pseudoholomorphic for the complex structure of $`X` and the product complex structure: its three
components are holomorphic. -/
theorem isPseudoholomorphic_subtypeVal_variety :
    IsPseudoholomorphic (ofComplexManifold (Fin 3 → ℂ) variety)
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
          (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)))))
      (Subtype.val : variety → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) := by
  have hval := (isSmoothEmbedding_subtypeVal_variety ∞).contMDiff
  have hsnd := contMDiff_snd.comp hval
  exact isPseudoholomorphic_prod_iff.2
    ⟨isPseudoholomorphic_ofComplexManifold_iff.2
      ((contMDiff_fst.comp hval).mdifferentiable (by simp)),
      isPseudoholomorphic_prod_iff.2
        ⟨isPseudoholomorphic_ofComplexManifold_iff.2
          ((contMDiff_fst.comp hsnd).mdifferentiable (by simp)),
          isPseudoholomorphic_ofComplexManifold_iff.2
            ((contMDiff_snd.comp hsnd).mdifferentiable (by simp))⟩⟩

/-- *The negative of the restricted form is Kähler.* For positive weights, minus the restriction of
$`a \sigma_1 + b \sigma_2 + c \sigma_1` to $`X` is a Kähler form for the complex structure of $`X`:
it is the restriction of the form
$`2\pi (a\, \omega_{FS} \oplus b\, \omega_{FS} \oplus c\, \omega_{FS})`, which is closed and
positive on the complex lines of $`\mathbb{C}P^2 \times \mathbb{C}P^2 \times \mathbb{C}P^2`, along a
holomorphic embedding. -/
theorem isKahler_neg_varietyForm (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (-varietyForm a b c).IsKahler (ofComplexManifold (Fin 3 → ℂ) variety) := by
  rw [varietyForm_eq_neg_mpullback_kahlerAmbientForm, _root_.neg_neg]
  exact SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨(isClosed_kahlerAmbientForm a b c).mpullback _ _,
      (compatible_kahlerAmbientForm ha hb hc).mpullback _ isPseudoholomorphic_subtypeVal_variety
        ((isSmoothEmbedding_subtypeVal_variety_real ∞).isImmersion.mfderiv_injective (by simp))⟩

/-- *The word $`121` Bott–Samelson variety is symplectic.* For positive weights, the restriction to
$`X` of the ambient form $`a \sigma_1 + b \sigma_2 + c \sigma_1` is closed and nondegenerate. -/
theorem isSymplectic_varietyForm (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (varietyForm a b c).IsSymplectic := by
  exact SmoothTwoForm.isSymplectic_neg_iff.1 (isKahler_neg_varietyForm ha hb hc).isSymplectic

end TauCeti.BottSamelson
