/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.Stable.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Algebra.Homology.ModuleCat.Bilinear
import TauCeti.Geometry.Manifold.Morse.Stable.Diffeomorph
import TauCeti.LinearAlgebra.Finsupp.LSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The mod-two Morse cup product of the real projective plane

The mod-two cohomology ring of the real projective plane is $`\mathbb{F}_2[x] / (x^3)`, with $`x` of
degree one: the square of the generator of $`H^1(\mathbb{RP}^2; \mathbb{F}_2)` is the generator of
$`H^2(\mathbb{RP}^2; \mathbb{F}_2)`. This file proves the Morse-theoretic counterpart of
$`x^2 \ne 0` with the mod-two Morse cup product
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct`), which counts
Y-shaped flow lines $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` of three Morse–Smale
pseudo-gradients.

*The Morse data.* Let $`f` be the moment function
$`[v] \mapsto (\sum_i w(i) v(i)^2) / \sum_i v(i)^2` on
$`\mathbb{RP}^2 = \mathbb{P}(\mathbb{R}, \operatorname{Fin} 3 \to \mathbb{R})`, with increasing
weights $`w(0) < w(1) < w(2)`, so that $`[e_0]`, $`[e_1]` and $`[e_2]` are its minimum, saddle and
maximum, and $`X` an adapted pseudo-gradient commuting with the sign changes of the homogeneous
coordinates ({name}`TauCeti.exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul`).
Three such data with the same critical points never form a Morse–Smale triple: a common critical
point $`y` is its own Y-slice, transverse only if
$`\operatorname{ind}_0(y) \ge \operatorname{ind}_1(y) + \operatorname{ind}_2(y)`, and summed over
the three critical points this reads $`3 \ge 6`. So the root is $`(f, X)`, and the two leaves are
its pullbacks along the projective shears $`\sigma_a` ({forward}`TauCeti.shearDiffeomorph`), induced
by the linear maps $`v \mapsto (v 0 + a v 1, v 1 + a v 2, v 2)` ({forward}`TauCeti.shearFinThree`),
for $`a = 1` and $`a = -1`: the functions $`f \circ \sigma_a` with the pseudo-gradients
$`\sigma_a^* X`.

*The stable and unstable manifolds.* By
{name}`TauCeti.IsAdaptedPseudoGradient.stableSet_mk_single_projectiveMomentFunction_real` and its
unstable counterpart, the stable manifold of the minimum of $`X` is the affine open $`v 0 \ne 0` and
its unstable manifold of the maximum is the affine open $`v 2 \ne 0`. Pulling back, a point $`[v]`
flowing under $`\sigma_a^* X` to the saddle or the maximum of $`f \circ \sigma_a` lies on the line
$`v(0) + a\,v(1) = 0`, and a point coming under $`X` from the saddle or the minimum of $`f` lies on
the line $`v(2) = 0`.

*Transversality.* These three lines are not concurrent, and the critical points of the three data
avoid the lines of the other two except where they are forced to meet them. The two lines of the
leaves meet at the maximum $`[e_2]` of the root, in the open unstable manifold of the root; there
their stable manifolds are the two lines, whose tangent lines in the affine chart at $`[e_2]` are
$`z(0) + a\,z(1) = 0`, transverse for $`a = \pm1`. The line of the root meets the line of the leaf
$`\sigma_a^* X` only at the saddle of $`f \circ \sigma_a`; there the unstable manifold of the root
and the unstable manifold of that saddle lie on the same line, so the stable and unstable manifolds
of the saddle, transverse at their critical point, give the transversality. Hence the three
pseudo-gradients form a Morse–Smale triple
({forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_mpullback_shearDiffeomorph`).

*The square.* The only Y-flow line from the maximum $`[e_2]` of $`f` to the saddles of the leaves is
the constant one at $`[e_2]`, the intersection of the two lines
({forward}`TauCeti.IsAdaptedPseudoGradient.morseYSlice_mpullback_shearDiffeomorph_eq_singleton`). A
nonzero cocycle of degree one takes the value $`1` at the only saddle, and the mod-two Morse
boundary of $`f` vanishes, so no coboundary of degree two is nonzero at $`[e_2]`. Hence the cup
product of nonzero classes of degree one is nonzero
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_ne_zero_shearDiffeomorph)}`IsMorseSmaleTriple.morseCohomologyCupProduct_ne_zero_shearDiffeomorph`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`): this is the Morse-theoretic counterpart
of $`x^2 \ne 0`. The two factors are classes of the Morse cohomologies of the two leaves
$`f \circ \sigma_1` and $`f \circ \sigma_{-1}`, and the product lies in that of the root $`f`;
identifying these three groups with each other and with the singular cohomology
$`H^*(\mathbb{RP}^2; \mathbb{F}_2)`, so that both factors become the generator $`x`, needs a
comparison between Morse and singular cohomology that is not yet available. In the same
Morse-theoretic sense, the cube $`x^3` lies in degree $`3`, above the dimension, where every cup
product vanishes
({name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_eq_zero_of_finrank_lt)}`IsMorseSmaleTriple.morseCohomologyCupProduct_eq_zero_of_finrank_lt`,
in the same namespace).

*The integral torsion comparison.* The statements of this paragraph are in the namespace
{name}`TauCeti.IsAdaptedPseudoGradient`. For orientations $`\mathfrak{o}` of the unstable manifolds
of $`X`, the integral Morse cohomology $`H^2(f, X; \mathbb{Z})` is $`\mathbb{Z}/2`, its nonzero
class is a torsion class, and the reduction modulo two
$`\rho : H^2(f, X; \mathbb{Z}) \to H^2(f, X; \mathbb{Z}/2)` is bijective
({name (full := TauCeti.IsAdaptedPseudoGradient.bijective_signedMorseCohomologyCoeffMap_two_projectiveMomentFunction_real)}`bijective_signedMorseCohomologyCoeffMap_two_projectiveMomentFunction_real`).
So $`H^2(f, X; \mathbb{Z}/2)`, identified with the mod-two Morse cohomology of $`(f, X)`
({name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex)}`IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex`),
has a single nonzero class, and the nonzero cup product of two nonzero classes of degree one is the
reduction of the nonzero integral torsion class
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseCohomologyCoeffMap)}`IsMorseSmaleTriple.morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseCohomologyCoeffMap`).
The Bockstein map $`\beta : H^1(f, X; \mathbb{Z}/2) \to H^2(f, X; \mathbb{Z})` of
$`0 \to \mathbb{Z} --2-\to \mathbb{Z} \to \mathbb{Z}/2 \to 0` is bijective
({name (full := TauCeti.IsAdaptedPseudoGradient.bijective_signedMorseBockstein_one_projectiveMomentFunction_real)}`bijective_signedMorseBockstein_one_projectiveMomentFunction_real`),
so the cup product is also $`\rho(\beta(x_0))` for the nonzero class $`x_0` of degree one of the
root
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseBockstein)}`IsMorseSmaleTriple.morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseBockstein`).
This is the Morse-theoretic counterpart of the relation
$`x^2 = \rho(\beta(x)) = \operatorname{Sq}^1(x)` in $`H^2(\mathbb{RP}^2; \mathbb{F}_2)`, with the
same caveat that the three classes of degree one live in the Morse cohomologies of three different
functions.

## Main declarations

* {forward}`TauCeti.shearFinThree`: the shear $`v \mapsto (v 0 + a v 1, v 1 + a v 2, v 2)` of
  $`\mathbb{R}^3`.
* {forward}`TauCeti.shearDiffeomorph`: the projective shear of $`\mathbb{RP}^2` it induces.
* {forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_mpullback_shearDiffeomorph`: the
  root $`X` and its pullbacks along the shears for $`a = 1` and $`a = -1` form a Morse–Smale triple.
* {forward}`TauCeti.IsAdaptedPseudoGradient.morseYSlice_mpullback_shearDiffeomorph_eq_singleton`:
  the Y-slice from the maximum to the two saddles is the maximum.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_ne_zero_shearDiffeomorph)}`IsMorseSmaleTriple.morseCohomologyCupProduct_ne_zero_shearDiffeomorph`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`: the cup product of nonzero classes of
  degree one is nonzero.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseCohomologyCoeffMap)}`IsMorseSmaleTriple.morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseCohomologyCoeffMap`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseBockstein)}`IsMorseSmaleTriple.morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseBockstein`,
  in the same namespace: this cup product is the reduction modulo two of the nonzero integral
  torsion class of degree two, and the reduction of the Bockstein of the nonzero class of degree one
  of the root.

## References

* K. Fukaya, _Morse homotopy, A∞-category, and Floer homologies_, Proceedings of GARC Workshop on
  Geometry and Topology '93, Lecture Notes Ser. 18, Seoul Nat. Univ., 1993, 1–102 (the Morse cup
  product by counting Y-shaped flow lines of three Morse functions).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Theorem 3.12 (the cohomology
  ring $`H^*(\mathbb{RP}^n; \mathbb{Z}/2) = \mathbb{Z}/2[x] / (x^{n+1})`).
-/

public section

open Function Set Filter Projectivization Module
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

/-! ### Shears of $`\mathbb{R}^3` -/

/-- *The shear* $`v \mapsto (v 0 + a v 1, v 1 + a v 2, v 2)` of $`\mathbb{R}^3`, a linear
automorphism with inverse $`u \mapsto (u 0 - a u 1 + a^2 u 2, u 1 - a u 2, u 2)`. It induces a
projective transformation of $`\mathbb{RP}^2` fixing $`[e_0]` and preserving the line $`v(2) = 0`.
-/
noncomputable def shearFinThree (a : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ where
  toFun v := ![v 0 + a * v 1, v 1 + a * v 2, v 2]
  invFun u := ![u 0 - a * u 1 + a ^ 2 * u 2, u 1 - a * u 2, u 2]
  map_add' v v' := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [mul_add, mul_left_comm]
  left_inv v := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  right_inv u := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

@[simp]
theorem shearFinThree_apply (a : ℝ) (v : Fin 3 → ℝ) :
    shearFinThree a v = ![v 0 + a * v 1, v 1 + a * v 2, v 2] :=
  (rfl)

@[simp]
theorem shearFinThree_symm_apply (a : ℝ) (u : Fin 3 → ℝ) :
    (shearFinThree a).symm u = ![u 0 - a * u 1 + a ^ 2 * u 2, u 1 - a * u 2, u 2] :=
  (rfl)

/-- *The projective shear* of $`\mathbb{RP}^2`, the diffeomorphism $`[v] \mapsto [\sigma_a v]`
induced by the shear {forward_lean}`σₐ = TauCeti.shearFinThree a`. -/
noncomputable def shearDiffeomorph (a : ℝ) :
    ℙ ℝ (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ ℙ ℝ (Fin 3 → ℝ) :=
  mapDiffeomorph (shearFinThree a) ∞

/-- The projective shear sends $`[v]` to $`[\sigma_a v]`. -/
@[simp]
theorem shearDiffeomorph_mk (a : ℝ) (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    shearDiffeomorph a (mk ℝ v hv) =
      mk ℝ (shearFinThree a v) ((shearFinThree a).map_ne_zero_iff.2 hv) := by
  unfold shearDiffeomorph
  rw [coe_mapDiffeomorph, map_mk]
  simp only [LinearEquiv.coe_toLinearMap]

/-- The inverse of the projective shear sends $`[u]` to $`[\sigma_a^{-1} u]`. -/
@[simp]
theorem shearDiffeomorph_symm_mk (a : ℝ) (u : Fin 3 → ℝ) (hu : u ≠ 0) :
    (shearDiffeomorph a).symm (mk ℝ u hu) =
      mk ℝ ((shearFinThree a).symm u) ((shearFinThree a).symm.map_ne_zero_iff.2 hu) := by
  unfold shearDiffeomorph
  rw [mapDiffeomorph_symm, coe_mapDiffeomorph, map_mk]
  simp only [LinearEquiv.coe_toLinearMap]

/-- The shears fix $`[e_0]`. -/
private theorem shearDiffeomorph_mk_single_zero (a : ℝ) :
    shearDiffeomorph a (mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp)) =
      mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp) := by
  rw [shearDiffeomorph_mk, mk_eq_mk_iff']
  exact ⟨1, by ext i; fin_cases i <;> simp⟩

/-- The shears preserve the line $`v(2) = 0`. -/
private theorem shearDiffeomorph_mem_affineOpen_two_iff (a : ℝ)
    (x : ℙ ℝ (Fin 3 → ℝ)) :
    shearDiffeomorph a x ∈ affineOpen 2 ↔ x ∈ affineOpen 2 := by
  induction x using ind with | h v hv =>
  rw [shearDiffeomorph_mk, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff]
  simp

/-- The shear $`\sigma_a` sends $`[v]` off the affine open at $`0` exactly when
$`v(0) + a\,v(1) = 0`.
-/
private theorem shearDiffeomorph_mk_notMem_affineOpen_zero_iff (a : ℝ)
    (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    shearDiffeomorph a (mk ℝ v hv) ∉ affineOpen 0 ↔ v 0 + a * v 1 = 0 := by
  rw [shearDiffeomorph_mk, mk_mem_affineOpen_iff]
  simp

/-- The coordinate points $`[e_1]` and $`[e_0]` of $`\mathbb{RP}^2` are distinct. -/
private theorem mk_single_one_ne_mk_single_zero :
    mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp) ≠ mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp) :=
  fun h ↦ absurd (mk_single_injective h) (by decide)

/-- A point of $`\mathbb{RP}^2` on the lines $`v(0) = 0` and $`v(2) = 0` is $`[e_1]`. -/
private theorem eq_mk_single_one_of_notMem_affineOpen {x : ℙ ℝ (Fin 3 → ℝ)}
    (h0 : x ∉ affineOpen 0) (h2 : x ∉ affineOpen 2) :
    x = mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp) := by
  induction x using ind with | h v hv =>
  rw [mk_mem_affineOpen_iff, not_not] at h0 h2
  rw [mk_eq_mk_iff']
  refine ⟨v 1, ?_⟩
  ext i
  fin_cases i <;> simp [h0, h2]

/-- A point of $`\mathbb{RP}^2` on the lines {lean}`v 0 + v 1 = 0` and {lean}`v 0 - v 1 = 0` is
$`[e_2]`. -/
private theorem eq_mk_single_two_of_add_eq_zero_of_sub_eq_zero {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (h₁ : v 0 + 1 * v 1 = 0) (h₂ : v 0 + -1 * v 1 = 0) :
    mk ℝ v hv = mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) := by
  rw [mk_eq_mk_iff']
  refine ⟨v 2, ?_⟩
  ext i
  fin_cases i <;> simp <;> linarith

/-- The shear $`\sigma_b` sends the saddle $`\sigma_a^{-1} [e_1] = [-a : 1 : 0]` of
$`f \circ \sigma_a` to $`[b - a : 1 : 0]`, which lies in the affine open at $`0` when $`a \ne b`. -/
private theorem shearDiffeomorph_symm_mk_single_one_mem_affineOpen_zero {a b : ℝ} (hab : a ≠ b) :
    shearDiffeomorph b ((shearDiffeomorph a).symm (mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))) ∈
      affineOpen 0 := by
  rw [shearDiffeomorph_symm_mk]
  by_contra h
  rw [shearDiffeomorph_mk_notMem_affineOpen_zero_iff] at h
  simp at h
  exact hab (by linarith)

/-- The shear moves $`[e_2]` to $`[0 : a : 1]`, on the line $`v(0) = 0`. -/
private theorem shearDiffeomorph_mk_single_two_notMem_affineOpen_zero (a : ℝ) :
    shearDiffeomorph a (mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)) ∉ affineOpen 0 := by
  rw [shearDiffeomorph_mk_notMem_affineOpen_zero_iff]
  simp

/-- For $`a \ne 0`, the shear does not fix $`[e_2]`. -/
private theorem shearDiffeomorph_mk_single_two_ne {a : ℝ} (ha : a ≠ 0) :
    shearDiffeomorph a (mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)) ≠
      mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) := by
  rw [shearDiffeomorph_mk, Ne, mk_eq_mk_iff']
  rintro ⟨c, hc⟩
  have h1 := congrFun hc 1
  simp at h1
  exact ha h1.symm

variable {w : Fin 3 → ℝ}

namespace IsAdaptedPseudoGradient

/-! ### The stable and unstable manifolds of the shears -/

section Shear

variable {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))

/-- For increasing weights, $`[e_0]` is the minimum. -/
private theorem lt_apply_zero_of_ne (hw : StrictMono w) {l : Fin 3} (hl : l ≠ 0) : w 0 < w l :=
  hw (Fin.pos_iff_ne_zero.2 hl)

/-- For increasing weights, $`[e_2]` is the maximum. -/
private theorem apply_lt_apply_two_of_ne (hw : StrictMono w) {l : Fin 3} (hl : l ≠ 2) :
    w l < w 2 :=
  hw (by revert l; decide)

include hXε in
/-- A point flowing under $`\sigma_a^* X` to a critical point not sent to $`[e_0]` lies on the line
$`v(0) + a\,v(1) = 0`. -/
private theorem notMem_affineOpen_zero_of_mem_stableSet_mpullback (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b ≠ Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) :
    shearDiffeomorph a y ∉ affineOpen 0 :=
  hX.notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real hXε hw.injective
    (fun _ hl ↦ lt_apply_zero_of_ne hw hl) hb (by rwa [stableSet_mpullback hX, mem_preimage] at hy)

/-- The stable manifold of the minimum of $`f \circ \sigma_a` is open: its tangent spaces are
everything. -/
private theorem span_mtangentConeAt_stableSet_mpullback_eq_top (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
      ((hX.mpullback (shearDiffeomorph a)).flow.stableSet b) y) = ⊤ := by
  have h := finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex
    (hX.mpullback (shearDiffeomorph a)) hy
  rw [manifoldMorseIndex_projectiveMomentFunction_comp_of_apply_eq_mk_single _ hb,
    manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw] at h
  exact Submodule.eq_top_of_finrank_eq (by simpa using h)

/-- The stable manifold of the saddle of $`f \circ \sigma_a` is one-dimensional. -/
private theorem finrank_span_mtangentConeAt_stableSet_mpullback (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) :
    finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
      ((hX.mpullback (shearDiffeomorph a)).flow.stableSet b) y)) = 1 := by
  have h := finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex
    (hX.mpullback (shearDiffeomorph a)) hy
  rw [manifoldMorseIndex_projectiveMomentFunction_comp_of_apply_eq_mk_single _ hb,
    manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw, finrank_fin_fun] at h
  simpa using h

/-- The stable manifold of the maximum of $`f \circ \sigma_a` is the maximum. -/
private theorem eq_of_mem_stableSet_mpullback (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) : y = b := by
  have hcrit :
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w ∘ (shearDiffeomorph a)) b = 0 :=
    (hX.mpullback (shearDiffeomorph a)).mfderiv_eq_zero_of_mem_stableSet hy
  rw [(hX.mpullback (shearDiffeomorph a)).stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
    hcrit (by
    rw [manifoldMorseIndex_projectiveMomentFunction_comp_of_apply_eq_mk_single _ hb,
      manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw]
    simp)] at hy
  exact hy

include hXε in
/-- *Transversality at the saddle of a leaf.* The saddle $`q = \sigma_a^{-1} [e_1]` of
$`f \circ \sigma_a` lies on the line $`v(2) = 0` swept out by the unstable manifold of the saddle
$`[e_1]` of {lean}`X`, which contains the unstable manifold of $`q` for $`\sigma_a^* X`. So at $`q`
the tangent spaces of $`W^u_X([e_1])` and of $`W^s_{\sigma_a^* X}(q)` are those of the unstable and
stable manifolds of $`q`, which span. -/
private theorem span_mtangentConeAt_unstableSet_sup_stableSet_mpullback (hw : StrictMono w)
    (a : ℝ) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        (hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))
        ((shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph a)).flow.stableSet
          ((shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))))
        ((shearDiffeomorph a).symm
          (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))) = ⊤ := by
  set q := (shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))
  have hσq : shearDiffeomorph a q = Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp) :=
    (shearDiffeomorph a).apply_symm_apply _
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw.injective
  have hfσ := (isMorse_comp_diffeomorph_iff (shearDiffeomorph a)).2 hf
  have hind (l : Fin 3) := manifoldMorseIndex_projectiveMomentFunction_of_strictMono (𝕜 := ℝ) hw l
  -- The unstable manifold of `q` for `σₐ^* X` lies in the unstable manifold of `[e₁]` for `X`.
  have hsub : (hX.mpullback (shearDiffeomorph a)).flow.unstableSet q ⊆
      hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
    intro z hz
    have hσz := hz
    rw [unstableSet_mpullback hX, mem_preimage, hσq] at hσz
    have hz2 : z ∉ affineOpen 2 := by
      rw [← shearDiffeomorph_mem_affineOpen_two_iff a]
      exact hX.notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real hXε
        hw.injective (fun _ hl ↦ apply_lt_apply_two_of_ne hw hl)
        (fun h ↦ by simpa using mk_single_injective h) hσz
    obtain ⟨c, hc, hzc⟩ := hX.exists_mem_unstableSet z
    obtain ⟨l, rfl⟩ :=
      exists_eq_mk_single_of_mfderiv_projectiveMomentFunction_eq_zero hw.injective hc
    obtain rfl | rfl | rfl : l = (0 : Fin 3) ∨ l = 1 ∨ l = 2 := by grind
    · -- From the minimum only the minimum comes, and `σₐ` fixes it.
      rw [hX.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf
        (mfderiv_projectiveMomentFunction_mk_single_eq_zero 0) (by simpa using hind 0)] at hzc
      rw [mem_singleton_iff.1 hzc, shearDiffeomorph_mk_single_zero] at hσz
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      exact absurd (mk_single_injective (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero
        (mfderiv_projectiveMomentFunction_mk_single_eq_zero 0) hσz)) h01
    · exact hzc
    · rw [hX.unstableSet_mk_single_projectiveMomentFunction_real hXε hw.injective
        (fun _ hl ↦ apply_lt_apply_two_of_ne hw hl)] at hzc
      exact absurd hzc hz2
  have hqq : q ∈ (hX.mpullback (shearDiffeomorph a)).flow.unstableSet q :=
    ((hX.mpullback (shearDiffeomorph a)).mem_unstableSet_inter_stableSet_self
      (mfderiv_projectiveMomentFunction_comp_symm_mk_single_eq_zero _ 1)).1
  -- Both unstable manifolds are one-dimensional at `q`, so they have the same tangent space.
  have h₁ := (hX.mpullback (shearDiffeomorph a)).finrank_span_mtangentConeAt_unstableSet hfσ hqq
  rw [manifoldMorseIndex_projectiveMomentFunction_comp_of_apply_eq_mk_single _ hσq,
    manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw] at h₁
  have h₂ := hX.finrank_span_mtangentConeAt_unstableSet hf (hsub hqq)
  rw [hind] at h₂
  have heq := Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (mtangentConeAt_mono hsub q))
    (h₁.trans (by simpa using h₂.symm))
  rw [← heq]
  exact span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_self
    (hX.mpullback (shearDiffeomorph a)) hfσ
    (mfderiv_projectiveMomentFunction_comp_symm_mk_single_eq_zero _ 1)

include hXε in
/-- At $`[e_2]`, read in the affine chart at $`2`, the stable manifold of a critical point of
$`f \circ \sigma_a` other than its minimum is tangent to the line $`z(0) + a\,z(1) = 0`. -/
private theorem span_mtangentConeAt_stableSet_mpullback_le_ker (hw : StrictMono w) (a : ℝ)
    {b : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b ≠ Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp)) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph a)).flow.stableSet b)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) ≤
      LinearMap.ker ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + a • LinearMap.proj 1) := by
  rw [Submodule.span_le, mtangentConeAt_eq_tangentConeAt_chartAt, chartAt_mk_single,
    coe_affineOpenPartialHomeomorph, affineChart_mk_single]
  refine (tangentConeAt_mono fun z hz ↦ ?_).trans
    ((LinearMap.ker _).tangentConeAt_eq (Submodule.isClosed_of_finiteDimensional _)
      (zero_mem _)).subset
  have h := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw a hb hz
  rw [coe_affineOpenPartialHomeomorph_symm, affineChart_symm_apply,
    shearDiffeomorph_mk_notMem_affineOpen_zero_iff] at h
  simpa [Fin.insertNth_apply_below] using h

include hXε in
/-- *Transversality at the maximum of the root.* The stable manifolds of the saddles of the two
leaves $`\sigma_1^* X` and $`\sigma_{-1}^* X` are transverse at $`[e_2]`: their tangent lines there
are $`z(0) + z(1) = 0` and $`z(0) - z(1) = 0`. -/
private theorem span_mtangentConeAt_stableSet_mpullback_sup_eq_top (hw : StrictMono w)
    {b c : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph 1 b = Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))
    (hc : shearDiffeomorph (-1) c = Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))
    (hb₂ : Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) ∈
      (hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
    (hc₂ : Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) ∈
      (hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) = ⊤ := by
  have hne := mk_single_one_ne_mk_single_zero
  have hle₁ := span_mtangentConeAt_stableSet_mpullback_le_ker hX hXε hw 1 (hb ▸ hne)
  have hle₂ := span_mtangentConeAt_stableSet_mpullback_le_ker hX hXε hw (-1) (hc ▸ hne)
  have hf₁ := finrank_span_mtangentConeAt_stableSet_mpullback hX hw 1 hb hb₂
  have hf₂ := finrank_span_mtangentConeAt_stableSet_mpullback hX hw (-1) hc hc₂
  -- The two tangent lines meet only at `0`.
  have hinf : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) = ⊥ := by
    refine eq_bot_iff.2 fun z hz ↦ ?_
    have h₁ := hle₁ hz.1
    have h₂ := hle₂ hz.2
    simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul] at h₁ h₂
    rw [Submodule.mem_bot]
    ext i
    fin_cases i <;> simp <;> linarith
  refine Submodule.eq_top_of_finrank_eq ?_
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))))
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))))
  rw [hinf, finrank_bot, hf₁, hf₂] at h
  rw [finrank_fin_fun]
  omega

include hXε in
/-- For $`a \ne 0`, the point $`\sigma_a [e_2] = [0 : a : 1]` flows under {lean}`X` to the saddle
$`[e_1]`. -/
private theorem shearDiffeomorph_mk_single_two_mem_stableSet (hw : StrictMono w) {a : ℝ}
    (ha : a ≠ 0) :
    shearDiffeomorph a (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)) ∈
      hX.flow.stableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
  obtain ⟨c, hc, hzc⟩ := hX.exists_mem_stableSet
    (shearDiffeomorph a (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)))
  obtain ⟨l, rfl⟩ :=
    exists_eq_mk_single_of_mfderiv_projectiveMomentFunction_eq_zero hw.injective hc
  obtain rfl | rfl | rfl : l = (0 : Fin 3) ∨ l = 1 ∨ l = 2 := by grind
  · rw [hX.stableSet_mk_single_projectiveMomentFunction_real hXε hw.injective
      (fun _ hl ↦ lt_apply_zero_of_ne hw hl)] at hzc
    exact absurd hzc (shearDiffeomorph_mk_single_two_notMem_affineOpen_zero a)
  · exact hzc
  · rw [hX.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
      (mfderiv_projectiveMomentFunction_mk_single_eq_zero 2)
      (by rw [manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw]; simp)] at hzc
    exact absurd hzc (shearDiffeomorph_mk_single_two_ne ha)

include hXε in
/-- A point on the line $`v(2) = 0` flowing under $`\sigma_a^* X` to a critical point other than the
minimum of $`f \circ \sigma_a` is the saddle $`\sigma_a^{-1} [e_1]`, which it then flows to. -/
private theorem eq_symm_of_mem_stableSet_mpullback (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)} {l : Fin 3} (hl : l ≠ 0)
    (hlb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp))
    (hyb : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) (hy2 : y ∉ affineOpen 2) :
    y = (shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) ∧
      b = (shearDiffeomorph a).symm
        (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
  have hy0 := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw a
    (hlb ▸ fun h ↦ hl (mk_single_injective h)) hyb
  have hσy := eq_mk_single_one_of_notMem_affineOpen hy0
    ((shearDiffeomorph_mem_affineOpen_two_iff a y).not.2 hy2)
  have hy : y = (shearDiffeomorph a).symm
      (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
    rw [← hσy, Diffeomorph.symm_apply_apply]
  refine ⟨hy, ((hX.mpullback (shearDiffeomorph a)).eq_of_mem_stableSet_of_mfderiv_eq_zero ?_
    hyb).symm.trans hy⟩
  rw [hy]
  exact mfderiv_projectiveMomentFunction_comp_symm_mk_single_eq_zero _ 1

/-- A leaf $`\sigma_a^* X`, $`a \ne 0`, whose stable manifold of a critical point {lean}`b` other
than its minimum contains $`[e_2]`, ends at its saddle: its maximum $`\sigma_a^{-1} [e_2]` is not
$`[e_2]`.
-/
private theorem eq_one_of_mk_single_two_mem_stableSet_mpullback (hw : StrictMono w) {a : ℝ}
    (ha : a ≠ 0) {b : ℙ ℝ (Fin 3 → ℝ)} {l : Fin 3} (hl : l ≠ 0)
    (hlb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp))
    (hb : (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)) ∈
      (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) : l = 1 := by
  obtain rfl | rfl | rfl : l = (0 : Fin 3) ∨ l = 1 ∨ l = 2 := by grind
  · exact absurd rfl hl
  · rfl
  obtain rfl := eq_of_mem_stableSet_mpullback hX hw a hlb hb
  exact absurd hlb (shearDiffeomorph_mk_single_two_ne ha)

include hXε in
/-- *Transversality on the unstable manifold of the saddle of the root.* A point of the line
$`v(2) = 0` on the stable manifolds of the two leaves lies on the line of at most one of them, and
then it is the saddle of that leaf. -/
private theorem transverse_of_mem_unstableSet_mk_single_one (hw : StrictMono w)
    {b c y : ℙ ℝ (Fin 3 → ℝ)} {lb lc : Fin 3}
    (hlb : shearDiffeomorph 1 b = Projectivization.mk ℝ (Pi.single lb 1 : Fin 3 → ℝ) (by simp))
    (hlc : shearDiffeomorph (-1) c = Projectivization.mk ℝ (Pi.single lc 1 : Fin 3 → ℝ) (by simp))
    (hyp : y ∈ hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))
    (hyb : y ∈ (hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
    (hyc : y ∈ (hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
          (hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
          ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b) y) = ⊤ ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
            (hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
            ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
          ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) y) = ⊤ := by
  have hy2 : y ∉ affineOpen 2 :=
    hX.notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real hXε hw.injective
      (fun _ hl ↦ apply_lt_apply_two_of_ne hw hl)
      (fun h' ↦ absurd (mk_single_injective h') (by decide)) hyp
  have hc0 (h0 : lc = 0) :=
    span_mtangentConeAt_stableSet_mpullback_eq_top hX hw (-1) (h0 ▸ hlc) hyc
  rcases eq_or_ne lb 0 with h0b | h0b
  · rw [span_mtangentConeAt_stableSet_mpullback_eq_top hX hw 1 (h0b ▸ hlb) hyb]
    rcases eq_or_ne lc 0 with h0c | h0c
    · rw [hc0 h0c]
      simp
    -- `y` is the saddle of the second leaf.
    obtain ⟨rfl, rfl⟩ := eq_symm_of_mem_stableSet_mpullback hX hXε hw (-1) h0c hlc hyc hy2
    rw [sup_top_eq, inf_top_eq]
    exact ⟨rfl, span_mtangentConeAt_unstableSet_sup_stableSet_mpullback hX hXε hw (-1)⟩
  -- `y` is the saddle of the first leaf, which the second leaf sends to its minimum.
  obtain ⟨rfl, rfl⟩ := eq_symm_of_mem_stableSet_mpullback hX hXε hw 1 h0b hlb hyb hy2
  have h0c : lc = 0 := by_contra fun h0 ↦ notMem_affineOpen_zero_of_mem_stableSet_mpullback hX
    hXε hw (-1) (hlc ▸ fun h' ↦ h0 (mk_single_injective h')) hyc
    (shearDiffeomorph_symm_mk_single_one_mem_affineOpen_zero (by norm_num))
  rw [hc0 h0c, sup_top_eq]
  exact ⟨span_mtangentConeAt_unstableSet_sup_stableSet_mpullback hX hXε hw 1, rfl⟩

include hXε in
/-- *Transversality on the unstable manifold of the maximum of the root.* The stable manifolds of
the two leaves are transverse at each of their common points: off the minima of the leaves this is
the point $`[e_2]` where their lines cross. -/
private theorem transverse_of_mem_unstableSet_mk_single_two (hw : StrictMono w)
    {b c y : ℙ ℝ (Fin 3 → ℝ)} {lb lc : Fin 3}
    (hlb : shearDiffeomorph 1 b = Projectivization.mk ℝ (Pi.single lb 1 : Fin 3 → ℝ) (by simp))
    (hlc : shearDiffeomorph (-1) c = Projectivization.mk ℝ (Pi.single lc 1 : Fin 3 → ℝ) (by simp))
    (hyb : y ∈ (hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
    (hyc : y ∈ (hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) y) = ⊤ := by
  rcases eq_or_ne lb 0 with h0b | h0b
  · rw [span_mtangentConeAt_stableSet_mpullback_eq_top hX hw 1 (h0b ▸ hlb) hyb, top_sup_eq]
  rcases eq_or_ne lc 0 with h0c | h0c
  · rw [span_mtangentConeAt_stableSet_mpullback_eq_top hX hw (-1) (h0c ▸ hlc) hyc, sup_top_eq]
  -- Both leaves end away from their minima, so `y` lies on both lines: `y = [e₂]`.
  have hb' := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw 1
    (hlb ▸ fun h' ↦ h0b (mk_single_injective h')) hyb
  have hc' := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw (-1)
    (hlc ▸ fun h' ↦ h0c (mk_single_injective h')) hyc
  have hye : y = Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) := by
    induction y using ind with | h v hv =>
    rw [shearDiffeomorph_mk_notMem_affineOpen_zero_iff] at hb' hc'
    exact eq_mk_single_two_of_add_eq_zero_of_sub_eq_zero hv hb' hc'
  subst hye
  -- Neither leaf ends at its maximum, so both end at their saddles.
  obtain rfl := eq_one_of_mk_single_two_mem_stableSet_mpullback hX hw one_ne_zero h0b hlb hyb
  obtain rfl := eq_one_of_mk_single_two_mem_stableSet_mpullback hX hw (by norm_num) h0c hlc hyc
  exact span_mtangentConeAt_stableSet_mpullback_sup_eq_top hX hXε hw hlb hlc hyb hyc

include hXε in
/-- *The root {lean}`X` and its two shears form a Morse–Smale triple.* For increasing weights and an
adapted pseudo-gradient {lean}`X` of the moment function on $`\mathbb{RP}^2` commuting with the sign
changes, the Y-slices of {lean}`X` with its pullbacks $`\sigma_1^* X` and $`\sigma_{-1}^* X` along
the projective shears are transverse. -/
theorem isMorseSmaleTriple_mpullback_shearDiffeomorph (hw : StrictMono w) :
    IsMorseSmaleTriple hX (hX.mpullback (shearDiffeomorph 1))
      (hX.mpullback (shearDiffeomorph (-1))) := by
  rw [isMorseSmaleTriple_iff]
  intro p b c y hy
  obtain ⟨hyp, hyb, hyc⟩ := (hX.mem_morseYSlice _ _).1 hy
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw.injective
  have hind (l : Fin 3) := manifoldMorseIndex_projectiveMomentFunction_of_strictMono (𝕜 := ℝ) hw l
  -- The critical points at the ends of the three edges are coordinate points, up to the shears.
  obtain ⟨lp, rfl⟩ := exists_eq_mk_single_of_mfderiv_projectiveMomentFunction_eq_zero hw.injective
    (hX.mfderiv_eq_zero_of_mem_unstableSet hyp)
  obtain ⟨lb, hlb⟩ := exists_apply_eq_mk_single_of_mfderiv_projectiveMomentFunction_comp_eq_zero _
    hw.injective ((hX.mpullback (shearDiffeomorph 1)).mfderiv_eq_zero_of_mem_stableSet hyb)
  obtain ⟨lc, hlc⟩ := exists_apply_eq_mk_single_of_mfderiv_projectiveMomentFunction_comp_eq_zero _
    hw.injective ((hX.mpullback (shearDiffeomorph (-1))).mfderiv_eq_zero_of_mem_stableSet hyc)
  obtain rfl | rfl | rfl : lp = (0 : Fin 3) ∨ lp = 1 ∨ lp = 2 := by grind
  · -- The root starts at the minimum `[e₀]`, fixed by the shears: both leaves end at minima,
    -- whose stable manifolds are open.
    rw [hX.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf
      (mfderiv_projectiveMomentFunction_mk_single_eq_zero 0) (by simpa using hind 0)] at hyp
    obtain rfl := mem_singleton_iff.1 hyp
    have hmem (a : ℝ) : shearDiffeomorph a
        (Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp)) ∈ affineOpen 0 := by
      rw [shearDiffeomorph_mk_single_zero]
      exact (mk_single_mem_affineOpen_iff 0 0).2 rfl
    have h0b : lb = 0 := by_contra fun h0 ↦ notMem_affineOpen_zero_of_mem_stableSet_mpullback hX
      hXε hw 1 (hlb ▸ fun h' ↦ h0 (mk_single_injective h')) hyb (hmem 1)
    have h0c : lc = 0 := by_contra fun h0 ↦ notMem_affineOpen_zero_of_mem_stableSet_mpullback hX
      hXε hw (-1) (hlc ▸ fun h' ↦ h0 (mk_single_injective h')) hyc (hmem (-1))
    rw [span_mtangentConeAt_stableSet_mpullback_eq_top hX hw 1 (h0b ▸ hlb) hyb,
      span_mtangentConeAt_stableSet_mpullback_eq_top hX hw (-1) (h0c ▸ hlc) hyc]
    simp
  · exact transverse_of_mem_unstableSet_mk_single_one hX hXε hw hlb hlc hyp hyb hyc
  · -- The root starts at the maximum, whose unstable manifold is open.
    have hU : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        (hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) y) =
          ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [hX.finrank_span_mtangentConeAt_unstableSet hf hyp, hind]
        simp)
    rw [hU, top_sup_eq, top_inf_eq]
    exact ⟨rfl, transverse_of_mem_unstableSet_mk_single_two hX hXε hw hlb hlc hyb hyc⟩

include hXε in
/-- *The Y-flow lines from the maximum to the two saddles.* For the root {lean}`X` and its shears
$`\sigma_1^* X` and $`\sigma_{-1}^* X`, the only Y-flow line from the maximum $`[e_2]` of $`f` to
the saddles $`\sigma_1^{-1} [e_1]` and $`\sigma_{-1}^{-1} [e_1]` is the constant one at $`[e_2]`:
the stable manifolds of the two saddles lie on the lines $`v(0) + v(1) = 0` and $`v(0) - v(1) = 0`,
which meet at $`[e_2]`. -/
theorem morseYSlice_mpullback_shearDiffeomorph_eq_singleton (hw : StrictMono w) :
    hX.morseYSlice (hX.mpullback (shearDiffeomorph 1)) (hX.mpullback (shearDiffeomorph (-1)))
      (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))
      ((shearDiffeomorph 1).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))
      ((shearDiffeomorph (-1)).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))) =
        {Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)} := by
  have hne := mk_single_one_ne_mk_single_zero
  ext y
  rw [mem_morseYSlice, mem_singleton_iff]
  constructor
  · rintro ⟨-, hyb, hyc⟩
    have h₁ := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw 1
      (by rwa [Diffeomorph.apply_symm_apply]) hyb
    have h₂ := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw (-1)
      (by rwa [Diffeomorph.apply_symm_apply]) hyc
    induction y using ind with | h v hv =>
    rw [shearDiffeomorph_mk_notMem_affineOpen_zero_iff] at h₁ h₂
    exact eq_mk_single_two_of_add_eq_zero_of_sub_eq_zero hv h₁ h₂
  · rintro rfl
    refine ⟨(hX.mem_unstableSet_inter_stableSet_self
      (mfderiv_projectiveMomentFunction_mk_single_eq_zero 2)).1, ?_, ?_⟩
    · rw [stableSet_mpullback hX, mem_preimage, Diffeomorph.apply_symm_apply]
      exact shearDiffeomorph_mk_single_two_mem_stableSet hX hXε hw one_ne_zero
    · rw [stableSet_mpullback hX, mem_preimage, Diffeomorph.apply_symm_apply]
      exact shearDiffeomorph_mk_single_two_mem_stableSet hX hXε hw (by norm_num)

/-- The saddle $`\sigma_a^{-1} [e_1]` is the only critical point of index $`1` of
$`f \circ \sigma_a`. -/
private theorem exists_forall_eq_manifoldMorseIndex_comp_shearDiffeomorph_eq_one
    (hw : StrictMono w) (a : ℝ) :
    ∃ q₀ : {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘
      shearDiffeomorph a) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w ∘ shearDiffeomorph a) q = 1},
      (q₀ : ℙ ℝ (Fin 3 → ℝ)) =
        (shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) ∧
        ∀ q, q = q₀ := by
  have heq (q : {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘
      shearDiffeomorph a) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w ∘ shearDiffeomorph a) q = 1}) :
      (q : ℙ ℝ (Fin 3 → ℝ)) =
        (shearDiffeomorph a).symm
          (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
    obtain ⟨l, hl⟩ := exists_apply_eq_mk_single_of_mfderiv_projectiveMomentFunction_comp_eq_zero _
      hw.injective (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.val.property)
    have h1 := q.property
    rw [manifoldMorseIndex_projectiveMomentFunction_comp_of_apply_eq_mk_single _ hl,
      manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw, finrank_self, one_mul] at h1
    obtain rfl : l = 1 := Fin.ext h1
    rw [← hl, Diffeomorph.symm_apply_apply]
  refine ⟨⟨⟨(shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)),
    mem_criticalPoints_iff_mfderiv_eq_zero.2
      (mfderiv_projectiveMomentFunction_comp_symm_mk_single_eq_zero _ 1)⟩, ?_⟩, rfl,
    fun q ↦ Subtype.ext (Subtype.ext (heq q))⟩
  rw [manifoldMorseIndex_projectiveMomentFunction_comp_of_apply_eq_mk_single _
    (Diffeomorph.apply_symm_apply _ _),
    manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw]
  simp

include hXε in
/-- The cup product $`a \cup b` of nonzero cocycles of degree one of the two leaves is not a
coboundary of the root: it takes the value $`1` at the maximum $`[e_2]`, which counts the single
Y-flow line there, while coboundaries vanish there since the Morse boundary of $`f` does. -/
private theorem morseCochainComplex_d_ne_morseCochainCupProduct (hw : StrictMono w)
    (h₀ : hX.IsMorseSmale) (h₁ : (hX.mpullback (shearDiffeomorph 1)).IsMorseSmale)
    (h₂ : (hX.mpullback (shearDiffeomorph (-1))).IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (hf₁ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph 1))
    (hf₂ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph (-1)))
    {a : (h₁.morseCochainComplex hf₁).X 1} {b : (h₂.morseCochainComplex hf₂).X 1} (ha : a ≠ 0)
    (hb : b ≠ 0) (z : (h₀.morseCochainComplex hf₀).X 1) :
    (h₀.morseCochainComplex hf₀).d 1 (1 + 1) z ≠
      IsMorseSmale.morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ 1 1 (1 + 1) rfl a b := by
  classical
  intro hcup
  -- The critical points of the Y-flow line, and the only saddles of the leaves.
  let p₂ : {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1 + 1} :=
    ⟨⟨Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp),
      mk_single_mem_criticalPoints_projectiveMomentFunction w 2⟩, by
      rw [manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw]
      simp⟩
  obtain ⟨q₁, hq₁, huniq₁⟩ := exists_forall_eq_manifoldMorseIndex_comp_shearDiffeomorph_eq_one hw 1
  obtain ⟨q₂, hq₂, huniq₂⟩ :=
    exists_forall_eq_manifoldMorseIndex_comp_shearDiffeomorph_eq_one hw (-1)
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  let : Fintype {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘
      shearDiffeomorph 1) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w ∘ shearDiffeomorph 1) q = 1} := Fintype.ofFinite _
  let : Fintype {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘
      shearDiffeomorph (-1)) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w ∘ shearDiffeomorph (-1)) q = 1} := Fintype.ofFinite _
  -- The cup product counts the single Y-flow line at `[e₂]`, while the coboundary vanishes there.
  have hval := IsMorseSmale.morseCochainCupProduct_hom_single h₀ h₁ h₂ hf₀ hf₁ hf₂ (i := 1)
    (j := 1) (n := 1 + 1) rfl a b p₂
  -- A nonzero cochain on the single saddle takes the value `1` there.
  have hone (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
    revert x
    decide
  have ha₁ : (a.hom (Finsupp.single q₁ 1)).down = 1 := hone _ fun h ↦
    Finsupp.apply_single_ne_zero_of_forall_eq huniq₁ (fun h' ↦ ha (ModuleCat.hom_ext h'))
      (ULift.ext h)
  have hb₁ : (b.hom (Finsupp.single q₂ 1)).down = 1 := hone _ fun h ↦
    Finsupp.apply_single_ne_zero_of_forall_eq huniq₂ (fun h' ↦ hb (ModuleCat.hom_ext h'))
      (ULift.ext h)
  rw [Fintype.sum_eq_single q₁ fun q hq ↦ absurd (huniq₁ q) hq,
    Fintype.sum_eq_single q₂ fun q hq ↦ absurd (huniq₂ q) hq, ha₁, hb₁, hq₁, hq₂,
    morseYSlice_mpullback_shearDiffeomorph_eq_singleton hX hXε hw, ncard_singleton, ← hcup] at hval
  rw [IsMorseSmale.morseCochainComplex_d_hom_hom_apply h₀ hf₀ 1 z,
    h₀.morseBoundaryAt_eq_zero_of_morseBoundary_eq_zero hf₀
      (h₀.morseBoundary_projectiveMomentFunction_real hf₀), LinearMap.zero_apply] at hval
  -- `hval` evaluates `z` at the zero of the finitely supported functions, which is the zero of the
  -- carrier of `ModuleCat.of` up to unfolding `ModuleCat.of`; `Eq.trans` identifies the two.
  have h0 : (z.hom 0).down = 0 := by rw [map_zero, ULift.zero_down]
  exact zero_ne_one (h0.symm.trans hval)

end Shear

namespace IsMorseSmaleTriple

variable {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}

/-- *The Morse-theoretic counterpart of $`x^2 \ne 0` on $`\mathbb{RP}^2`.* Let {lean}`X` be an
adapted pseudo-gradient of the moment function on $`\mathbb{RP}^2` with increasing weights,
commuting with the sign changes, and $`\sigma_1^* X`, $`\sigma_{-1}^* X` its pullbacks along the
projective shears, which form a Morse–Smale triple with {lean}`X`
({name}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_mpullback_shearDiffeomorph`). Then the
mod-two Morse cup product
$`H^1(f \circ \sigma_1, \sigma_1^* X) \times H^1(f \circ \sigma_{-1}, \sigma_{-1}^* X) \to H^2(f, X)`
of two nonzero classes is nonzero, by counting the single Y-flow line from the maximum $`[e_2]` of
$`f` to the saddles of the two leaves. This is the Morse-theoretic counterpart of the relation
$`x^2 \ne 0` of the cohomology ring $`\mathbb{F}_2[x] / (x^3)` of $`\mathbb{RP}^2`: the two factors
live in the Morse cohomologies of different functions, and identifying them with the singular
generator {lean}`x` needs the comparison between Morse and singular cohomology, which is not yet
available. -/
theorem morseCohomologyCupProduct_ne_zero_shearDiffeomorph {hX : IsAdaptedPseudoGradient
      (projectiveMomentFunction ℝ w) X} (hw : StrictMono w)
    (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))
    (h : IsMorseSmaleTriple hX (hX.mpullback (shearDiffeomorph 1))
      (hX.mpullback (shearDiffeomorph (-1))))
    (h₀ : hX.IsMorseSmale) (h₁ : (hX.mpullback (shearDiffeomorph 1)).IsMorseSmale)
    (h₂ : (hX.mpullback (shearDiffeomorph (-1))).IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (hf₁ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph 1))
    (hf₂ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph (-1)))
    {x : (h₁.morseCochainComplex hf₁).homology 1} {y : (h₂.morseCochainComplex hf₂).homology 1}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ 1 1 2 rfl x y ≠ 0 := by
  obtain ⟨a', rfl⟩ := (h₁.morseCochainComplex hf₁).moduleCat_homologyπ_surjective 1 x
  obtain ⟨b', rfl⟩ := (h₂.morseCochainComplex hf₂).moduleCat_homologyπ_surjective 1 y
  rw [morseCohomologyCupProduct_homologyπ]
  intro hzero
  -- A class of degree two vanishes only for a coboundary `δz = z ∘ ∂`.
  obtain ⟨z, hz⟩ := ((h₀.morseCochainComplex hf₀).moduleCat_homologyπ_eq_zero_iff (n := 2)
    (m := 1) (by simp) _).1 hzero
  have hcup := congrArg ((h₀.morseCochainComplex hf₀).iCycles 2) hz
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at hcup
  rw [CochainComplex.iCycles_moduleCatCyclesMap₂] at hcup
  -- The cocycles underlying the two nonzero classes are nonzero.
  refine morseCochainComplex_d_ne_morseCochainCupProduct hX hXε hw h₀ h₁ h₂ hf₀ hf₁ hf₂
    (fun ha ↦ hx ?_) (fun hb ↦ hy ?_) z hcup
  · rw [(h₁.morseCochainComplex hf₁).moduleCat_iCycles_injective 1 (ha.trans (map_zero _).symm),
      map_zero]
  · rw [(h₂.morseCochainComplex hf₂).moduleCat_iCycles_injective 1 (hb.trans (map_zero _).symm),
      map_zero]

/-- *The cup square on $`\mathbb{RP}^2` is the reduction of the integral torsion class.* With the
data of {name}`morseCohomologyCupProduct_ne_zero_shearDiffeomorph`, and orientations {lean}`𝔬` of
the unstable manifolds of the root {lean}`X`, the mod-two Morse cup product $`x \cup y` of two
nonzero classes of degree one of the leaves is the reduction modulo two of the nonzero class
{lean}`τ` of the integral Morse cohomology $`H^2(f, X; \mathbb{Z}) = \mathbb{Z}/2`, read in the
mod-two Morse cohomology of the root through
{name}`IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex`. The reduction is bijective in
degree two, so the mod-two Morse cohomology of the root in degree two has a single nonzero class,
which both sides are. -/
theorem morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseCohomologyCoeffMap
    {hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X} (hw : StrictMono w)
    (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))
    (h : IsMorseSmaleTriple hX (hX.mpullback (shearDiffeomorph 1))
      (hX.mpullback (shearDiffeomorph (-1))))
    (h₀ : hX.IsMorseSmale) (h₁ : (hX.mpullback (shearDiffeomorph 1)).IsMorseSmale)
    (h₂ : (hX.mpullback (shearDiffeomorph (-1))).IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (hf₁ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph 1))
    (hf₂ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph (-1)))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    {x : (h₁.morseCochainComplex hf₁).homology 1} {y : (h₂.morseCochainComplex hf₂).homology 1}
    (hx : x ≠ 0) (hy : y ≠ 0) {τ : (h₀.signedMorseCochainComplex 𝔬 hf₀ ℤ).homology 2}
    (hτ : τ ≠ 0) :
    h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ 1 1 2 rfl x y =
      HomologicalComplex.homologyMap
        (h₀.signedMorseCochainComplexIsoMorseCochainComplex 𝔬 hf₀).hom 2
        (h₀.signedMorseCohomologyCoeffMap 𝔬 hf₀ (Int.castRingHom (ZMod 2)) 2 τ) := by
  -- The composite of the reduction and of the identification with the mod-two cochains is a
  -- bijection from `H²(f, X; ℤ)`.
  let e := (HomologicalComplex.homologyMapIso
    (h₀.signedMorseCochainComplexIsoMorseCochainComplex 𝔬 hf₀) 2).toLinearEquiv
  have hρ :=
    bijective_signedMorseCohomologyCoeffMap_two_projectiveMomentFunction_real hX
      (fun b _ ↦ hXε (Pi.mulSingle b (-1))) hf₀ 𝔬
  have hbij : Function.Bijective fun τ ↦
      e (h₀.signedMorseCohomologyCoeffMap 𝔬 hf₀ (Int.castRingHom (ZMod 2)) 2 τ) :=
    e.bijective.comp hρ
  -- The cup product is the image of some integral class `τ'`, nonzero since the cup product is.
  obtain ⟨τ', hτ'⟩ := hbij.2 (h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ 1 1 2 rfl x y)
  have hτ'0 : τ' ≠ 0 := by
    rintro rfl
    refine morseCohomologyCupProduct_ne_zero_shearDiffeomorph hw hXε h h₀ h₁ h₂ hf₀ hf₁ hf₂ hx hy ?_
    rw [← hτ']
    exact (congrArg e (map_zero _)).trans (map_zero e)
  -- `H²(f, X; ℤ) = ℤ/2` has a single nonzero class.
  obtain ⟨g⟩ :=
    nonempty_linearEquiv_homology_two_signedMorseCochainComplex_projectiveMomentFunction_real hX
      (fun b _ ↦ hXε (Pi.mulSingle b (-1))) hf₀ 𝔬
  have hone (t : ZMod 2) (ht : t ≠ 0) : t = 1 := by
    revert t
    decide
  have : τ' = τ := g.injective ((hone _ ((map_ne_zero_iff g g.injective).2 hτ'0)).trans
    (hone _ ((map_ne_zero_iff g g.injective).2 hτ)).symm)
  rw [← hτ', this]
  -- `e` is the map induced on cohomology by the identification with the mod-two cochains.
  rfl

/-- *The cup square on $`\mathbb{RP}^2` is the reduction of a Bockstein.* With the data of
{name}`morseCohomologyCupProduct_ne_zero_shearDiffeomorph` and orientations {lean}`𝔬` of the
unstable manifolds of the root {lean}`X`, the mod-two Morse cup product $`x \cup y` of two nonzero
classes of degree one of the leaves is $`\rho(\beta(x_0))` for every nonzero class {lean}`x₀` of
$`H^1(f, X; \mathbb{Z}/2)`, where $`\beta` is the Bockstein map of
$`0 \to \mathbb{Z} --2-\to \mathbb{Z} \to \mathbb{Z}/2 \to 0` and $`\rho` the reduction modulo two,
read in the mod-two Morse cohomology of the root. This is the Morse-theoretic counterpart of
$`x^2 = \rho(\beta(x))` in $`H^2(\mathbb{RP}^2; \mathbb{F}_2)`; the three classes of degree one live
in the Morse cohomologies of three different functions. -/
theorem morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseBockstein
    {hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X} (hw : StrictMono w)
    (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))
    (h : IsMorseSmaleTriple hX (hX.mpullback (shearDiffeomorph 1))
      (hX.mpullback (shearDiffeomorph (-1))))
    (h₀ : hX.IsMorseSmale) (h₁ : (hX.mpullback (shearDiffeomorph 1)).IsMorseSmale)
    (h₂ : (hX.mpullback (shearDiffeomorph (-1))).IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (hf₁ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph 1))
    (hf₂ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph (-1)))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    {x : (h₁.morseCochainComplex hf₁).homology 1} {y : (h₂.morseCochainComplex hf₂).homology 1}
    (hx : x ≠ 0) (hy : y ≠ 0)
    {x₀ : (h₀.signedMorseCochainComplex 𝔬 hf₀ (ZMod 2)).homology 1} (hx₀ : x₀ ≠ 0) :
    h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ 1 1 2 rfl x y =
      HomologicalComplex.homologyMap
        (h₀.signedMorseCochainComplexIsoMorseCochainComplex 𝔬 hf₀).hom 2
        (h₀.signedMorseCohomologyCoeffMap 𝔬 hf₀ (Int.castRingHom (ZMod 2)) 2
          (h₀.signedMorseBockstein 𝔬 hf₀ 2 1 2 rfl x₀)) :=
  morseCohomologyCupProduct_shearDiffeomorph_eq_signedMorseCohomologyCoeffMap hw hXε h h₀ h₁ h₂ hf₀
    hf₁ hf₂ 𝔬 hx hy fun h0 ↦ hx₀
      ((bijective_signedMorseBockstein_one_projectiveMomentFunction_real hX
        (fun b _ ↦ hXε (Pi.mulSingle b (-1))) hf₀ 𝔬).1
        (h0.trans (map_zero _).symm))

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

end TauCeti
