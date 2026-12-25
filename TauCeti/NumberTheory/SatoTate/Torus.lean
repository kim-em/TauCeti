/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Diagonal.Basic
public import TauCeti.NumberTheory.SatoTate.Ambient

import TauCeti.Analysis.Matrix.Polar.Symplectic
import TauCeti.Analysis.Matrix.SymplecticGroup.UnitaryDiagonalization
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Weyl
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.NumberTheory.SatoTate.Coefficients
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal torus of $`\operatorname{USp}(2g)` and the conjugacy classes of
$`\operatorname{USp}(2g)`

The unitary symplectic group $`\operatorname{USp}(2g)` of Sato–Tate theory contains the diagonal
torus

$`\operatorname{uSpTorus}(g) = \{\operatorname{diag}(u_1, \ldots, u_g, u_1^{-1}, \ldots, u_g^{-1}) \mid u_1, \ldots, u_g \in U(1)\}`,

a product of $`g` circles, in the coordinates of Fité–Kedlaya–Rotger–Sutherland where the symplectic
form is $`\Omega = [[0, I], [-I, 0]]`. Every element of $`\operatorname{USp}(2g)` is conjugate *in
$`\operatorname{USp}(2g)`* into this torus, and two elements of $`\operatorname{USp}(2g)` are
conjugate in $`\operatorname{USp}(2g)` exactly when they have the same characteristic polynomial. So
a class function on $`\operatorname{USp}(2g)`, such as the integrand of a moment, is determined by
its values on the torus, and in fact by the characteristic polynomial; this is what the Weyl
integration formula for $`\operatorname{USp}(2g)` and the passage from a Sato–Tate group to the
statistics of its characteristic polynomials use. The torus element with parameters $`u` has
reversed characteristic polynomial $`\prod_i (1 - u_i T)(1 - u_i^{-1} T)`.

The degree is written $`g + g` rather than $`2 \cdot g`: the torus parameters are laid out along
{name}`Fin.append`, and membership in $`\operatorname{USp}(g + g)` is tested in Mathlib's
coordinates through {name}`finSumFinEquiv`, an equivalence between
$`\operatorname{Fin}(g) \oplus \operatorname{Fin}(g)` and $`\operatorname{Fin}(g + g)`
({name}`TauCeti.SatoTate.mem_USp_iff_reindex_mem_symplecticGroup`), as for Tau Ceti's
{name}`TauCeti.GLSymplecticFin`.

The conjugacy into the torus is the spectral theorem for the compact symplectic group,
{name}`Matrix.exists_mem_unitaryGroup_mem_symplecticGroup_star_mul_mul_eq_diagonal`, transported
along {name}`finSumFinEquiv`. For the conjugacy classes, two torus elements with the same
characteristic polynomial have the same multiset $`\{u_1, u_1^{-1}, \ldots, u_g, u_g^{-1}\}` of
eigenvalues. Choosing in each pair $`\{u_i, u_i^{-1}\}` the point with nonnegative imaginary part
shows that their parameters differ by a permutation and by inverting some of the $`u_i`, that is, by
an element of the Weyl group, the hyperoctahedral group. These moves are conjugations by Weyl
representatives in the complex symplectic group
({name}`TauCeti.GLSymplecticFin.isConj_diagonal_comp_perm`,
{name}`TauCeti.GLSymplecticFin.isConj_diagonal_of_forall_eq_or_eq_inv`), and the unitary polar
factor of the conjugating matrix is a conjugating element of $`\operatorname{USp}(g + g)`
({name}`Matrix.exists_mem_unitaryGroup_mem_symplecticGroup_mul_eq_mul`).

## Main definitions

* {forward}`TauCeti.SatoTate.uSpTorusFun`: the circle parameters
  $`(u_1, \ldots, u_g, u_1^{-1}, \ldots, u_g^{-1})`.
* {forward}`TauCeti.SatoTate.uSpTorusHom`: the homomorphism from
  $`\operatorname{Fin}(g) \to \operatorname{Circle}` to $`U(g + g)`,
  $`u \mapsto \operatorname{diag}(u_1, \ldots, u_g, u_1^{-1}, \ldots, u_g^{-1})`.
* {forward}`TauCeti.SatoTate.uSpTorus`: its range, the diagonal torus of
  $`\operatorname{USp}(g + g)`.

## Main results

* {forward}`TauCeti.SatoTate.uSpTorus_le_USp`: the torus lies in $`\operatorname{USp}(g + g)`.
* {forward}`TauCeti.SatoTate.toUnits_uSpTorusHom`,
  {forward}`TauCeti.SatoTate.reindex_coe_uSpTorusHom`: the torus element
  {forward_lean (ns := TauCeti.SatoTate)}`uSpTorusHom g u` is Tau Ceti's paired diagonal element
  {name}`TauCeti.GLSymplecticFin.diagonal` of the symplectic group, and in Mathlib's coordinates it
  is $`\operatorname{diag}(u, u^{-1})`.
* {forward}`TauCeti.SatoTate.charpolyRev_uSpTorusHom`: the reversed characteristic polynomial of a
  torus element is $`\prod_i (1 - u_i T)(1 - u_i^{-1} T)`.
* {forward}`TauCeti.SatoTate.exists_conj_mem_uSpTorus`: every element of
  $`\operatorname{USp}(g + g)` is conjugate into the torus by an element of
  $`\operatorname{USp}(g + g)`.
* {forward}`TauCeti.SatoTate.exists_mem_USp_conj_uSpTorusHom_eq`: torus elements with the same
  characteristic polynomial are conjugate in $`\operatorname{USp}(g + g)`.
* {forward}`TauCeti.SatoTate.isConj_USp_iff_charpolyRev_eq`: two elements of
  $`\operatorname{USp}(g + g)` are conjugate in $`\operatorname{USp}(g + g)` exactly when they have
  the same characteristic polynomial.

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), §3.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, §1 and §3.
-/

public section

open Matrix Polynomial

namespace TauCeti.SatoTate

variable {g : ℕ}

/-! ### The torus -/

variable (g) in
/-- The circle parameters $`(u_1, \ldots, u_g, u_1^{-1}, \ldots, u_g^{-1})` of the diagonal torus of
$`\operatorname{USp}(g + g)`. -/
noncomputable def uSpTorusFun (u : Fin g → Circle) : Fin (g + g) → Circle :=
  Fin.append u fun i ↦ (u i)⁻¹

/-- The first {lean}`g` parameters of the torus are $`u_1, \ldots, u_g`. -/
@[simp]
theorem uSpTorusFun_castAdd (u : Fin g → Circle) (i : Fin g) :
    uSpTorusFun g u (Fin.castAdd g i) = u i :=
  Fin.append_left _ _ i

/-- The last {lean}`g` parameters of the torus are $`u_1^{-1}, \ldots, u_g^{-1}`. It is stated with
{lean}`i.addNat g`, the simp normal form of {lean}`Fin.natAdd g i` ({name}`Fin.natAdd_eq_addNat`).
-/
@[simp]
theorem uSpTorusFun_addNat (u : Fin g → Circle) (i : Fin g) :
    uSpTorusFun g u (i.addNat g) = (u i)⁻¹ := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.append_right _ _ i

/-- Read along {name}`finSumFinEquiv`, the parameters of the torus are {lean}`Sum.elim u u⁻¹`. -/
theorem uSpTorusFun_finSumFinEquiv (u : Fin g → Circle) (x : Fin g ⊕ Fin g) :
    uSpTorusFun g u (finSumFinEquiv x) = Sum.elim u (fun i ↦ (u i)⁻¹) x := by
  rcases x with i | i <;> simp

/-- The multiset of parameters of the torus is
$`\{u_1, \ldots, u_g\} + \{u_1^{-1}, \ldots, u_g^{-1}\}`. -/
private theorem univ_val_map_uSpTorusFun (u : Fin g → Circle) :
    Finset.univ.val.map (uSpTorusFun g u) =
      Finset.univ.val.map u + Finset.univ.val.map fun i ↦ (u i)⁻¹ := by
  simp [uSpTorusFun, Fin.univ_val_map]

variable (g) in
/-- The diagonal torus of $`\operatorname{USp}(g + g)` as a homomorphism from
$`\operatorname{Fin}(g) \to \operatorname{Circle}` to $`U(g + g)`,
$`u \mapsto \operatorname{diag}(u_1, \ldots, u_g, u_1^{-1}, \ldots, u_g^{-1})`; it is Tau Ceti's
{name}`TauCeti.unitaryTorusHom` applied to the parameters {name}`TauCeti.SatoTate.uSpTorusFun`. -/
noncomputable def uSpTorusHom : (Fin g → Circle) →* U (g + g) where
  toFun u := unitaryTorusHom (Fin (g + g)) (uSpTorusFun g u)
  map_one' := by
    rw [← map_one (unitaryTorusHom (Fin (g + g)))]
    congr 1
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp
  map_mul' u v := by
    rw [← map_mul]
    congr 1
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simp
    · simp [mul_comm]

/-- {lean}`uSpTorusHom g u` is the diagonal unitary matrix with the parameters
{lean}`uSpTorusFun g u` on its diagonal. -/
theorem uSpTorusHom_apply (u : Fin g → Circle) :
    uSpTorusHom g u = unitaryTorusHom (Fin (g + g)) (uSpTorusFun g u) :=
  (rfl)

/-- As a matrix, {lean}`uSpTorusHom g u` is
$`\operatorname{diag}(u_1, \ldots, u_g, u_1^{-1}, \ldots, u_g^{-1})`. -/
@[simp]
theorem coe_uSpTorusHom (u : Fin g → Circle) :
    (uSpTorusHom g u : Matrix (Fin (g + g)) (Fin (g + g)) ℂ) =
      diagonal fun i ↦ (uSpTorusFun g u i : ℂ) := by
  rw [uSpTorusHom_apply, coe_unitaryTorusHom]

/-- Distinct parameters give distinct torus elements. -/
theorem uSpTorusHom_injective : Function.Injective (uSpTorusHom g) := fun u v h ↦ by
  funext i
  have := congrFun (unitaryTorusHom_injective h) (Fin.castAdd g i)
  simpa using this

/-- The parametrization of the torus is continuous. -/
@[fun_prop]
theorem continuous_uSpTorusHom : Continuous (uSpTorusHom g) :=
  continuous_unitaryTorusHom.comp <| continuous_pi fun i ↦ by
    have hi (i : Fin g) : Continuous fun u : Fin g → Circle ↦ u i := continuous_apply i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa using hi i
    · simpa using (hi i).inv

/-- Read in Mathlib's coordinates {lean}`Fin g ⊕ Fin g`, the torus element {lean}`uSpTorusHom g u`
is $`\operatorname{diag}(u, u^{-1})`. -/
theorem reindex_coe_uSpTorusHom (u : Fin g → Circle) :
    reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (uSpTorusHom g u : Matrix (Fin (g + g)) (Fin (g + g)) ℂ) =
      diagonal fun x ↦ ((Sum.elim u (fun i ↦ (u i)⁻¹) x : Circle) : ℂ) := by
  rw [coe_uSpTorusHom, reindex_apply, Equiv.symm_symm, submatrix_diagonal_equiv]
  congr 1
  funext x
  simp only [Function.comp_apply, uSpTorusFun_finSumFinEquiv]

/-- As an invertible matrix, {lean}`uSpTorusHom g u` is Tau Ceti's paired diagonal element
{name}`TauCeti.GLSymplecticFin.diagonal` of the symplectic group, with the parameters $`u_i` viewed
as units of $`\mathbb{C}`. -/
theorem toUnits_uSpTorusHom (u : Fin g → Circle) :
    Unitary.toUnits (uSpTorusHom g u) =
      (GLSymplecticFin.diagonal fun i ↦ Circle.toUnits (u i) : GLSymplecticFin g ℂ) := by
  rw [uSpTorusHom_apply, toUnits_unitaryTorusHom, GLSymplecticFin.coe_diagonal]
  congr 1
  funext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;> simp [-Circle.toUnits_apply]

/-- The torus elements are unitary symplectic. -/
theorem uSpTorusHom_mem_USp (u : Fin g → Circle) : uSpTorusHom g u ∈ USp (g + g) := by
  rw [mem_USp_iff_toUnits_mem_GLSymplecticFin, toUnits_uSpTorusHom]
  exact SetLike.coe_mem _

variable (g) in
/-- The *diagonal torus* {forward_lean}`uSpTorus g ≤ USp (g + g)`: the matrices
$`\operatorname{diag}(u_1, \ldots, u_g, u_1^{-1}, \ldots, u_g^{-1})` with every $`u_i` on the unit
circle. -/
noncomputable def uSpTorus : Subgroup (U (g + g)) :=
  (uSpTorusHom g).range

/-- An element of $`U(g + g)` lies in the torus exactly when it is {forward_lean}`uSpTorusHom g u`
for some parameters $`u`. -/
theorem mem_uSpTorus_iff_exists_uSpTorusHom {x : U (g + g)} :
    x ∈ uSpTorus g ↔ ∃ u, uSpTorusHom g u = x :=
  MonoidHom.mem_range

/-- The torus element with parameters {lean}`u` lies in the torus. -/
theorem uSpTorusHom_mem_uSpTorus (u : Fin g → Circle) : uSpTorusHom g u ∈ uSpTorus g :=
  ⟨u, rfl⟩

variable (g) in
/-- The diagonal torus lies in $`\operatorname{USp}(g + g)`. -/
theorem uSpTorus_le_USp : uSpTorus g ≤ USp (g + g) := by
  rintro _ ⟨u, rfl⟩
  exact uSpTorusHom_mem_USp u

variable (g) in
/-- The diagonal torus of $`\operatorname{USp}(g + g)` lies in the diagonal torus of $`U(g + g)`. -/
theorem uSpTorus_le_unitaryTorus : uSpTorus g ≤ unitaryTorus (Fin (g + g)) := by
  rintro _ ⟨u, rfl⟩
  exact unitaryTorusHom_mem_unitaryTorus _

/-- The reversed characteristic polynomial $`\det(1 - T x)` of the torus element
$`x = \operatorname{diag}(u_1, \ldots, u_g, u_1^{-1}, \ldots, u_g^{-1})` is
$`\prod_i (1 - u_i T)(1 - u_i^{-1} T)`. -/
theorem charpolyRev_uSpTorusHom (u : Fin g → Circle) :
    (uSpTorusHom g u : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev =
      ∏ i, (1 - C (u i : ℂ) * X) * (1 - C (u i : ℂ)⁻¹ * X) := by
  rw [coe_uSpTorusHom, charpolyRev_diagonal, Fin.prod_univ_add, ← Finset.prod_mul_distrib]
  simp

/-! ### Torus conjugacy -/

/-- The star-algebra isomorphism reindexing matrices along {name}`finSumFinEquiv`, from the
coordinates of $`\operatorname{USp}(g + g)` to Mathlib's coordinates {lean}`Fin g ⊕ Fin g`. -/
private abbrev toSum (g : ℕ) :
    Matrix (Fin (g + g)) (Fin (g + g)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
  reindexStarAlgEquiv ℂ ℂ finSumFinEquiv.symm

private theorem toSum_apply (M : Matrix (Fin (g + g)) (Fin (g + g)) ℂ) :
    toSum g M = reindex finSumFinEquiv.symm finSumFinEquiv.symm M :=
  congrFun (coe_reindexStarAlgEquiv ℂ ℂ _) M

/-- A unitary symplectic matrix in Mathlib's coordinates is an element of
$`\operatorname{USp}(g + g)` read in those coordinates. -/
private theorem exists_mem_USp_toSum_eq {W : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ}
    (hWu : W ∈ unitaryGroup (Fin g ⊕ Fin g) ℂ) (hWs : W ∈ symplecticGroup (Fin g) ℂ) :
    ∃ w ∈ USp (g + g), toSum g w = W := by
  refine ⟨⟨(toSum g).symm W, Unitary.map_mem (toSum g).symm hWu⟩, ?_, by simp⟩
  rw [mem_USp_iff_reindex_mem_symplecticGroup, ← toSum_apply]
  simpa using hWs

/-- *Every element of $`\operatorname{USp}(g + g)` is conjugate in $`\operatorname{USp}(g + g)` into
the diagonal torus.* This is the spectral theorem for the compact symplectic group,
{name}`Matrix.exists_mem_unitaryGroup_mem_symplecticGroup_star_mul_mul_eq_diagonal`, read in the
coordinates of Fité–Kedlaya–Rotger–Sutherland. -/
theorem exists_conj_mem_uSpTorus {x : U (g + g)} (hx : x ∈ USp (g + g)) :
    ∃ h ∈ USp (g + g), h * x * h⁻¹ ∈ uSpTorus g := by
  obtain ⟨W, hWu, hWs, u, hW⟩ :=
    exists_mem_unitaryGroup_mem_symplecticGroup_star_mul_mul_eq_diagonal
      (Unitary.map_mem (toSum g) x.prop)
      (toSum_apply (g := g) x ▸ (mem_USp_iff_reindex_mem_symplecticGroup x).1 hx)
  obtain ⟨w, hw, rfl⟩ := exists_mem_USp_toSum_eq hWu hWs
  refine ⟨w⁻¹, inv_mem hw, u, Subtype.ext <| EquivLike.injective (toSum g) ?_⟩
  -- Both sides are `W⋆ x W`, read in Mathlib's coordinates.
  rw [toSum_apply, reindex_coe_uSpTorusHom, ← hW, inv_inv, ← Unitary.star_eq_inv]
  simp only [Submonoid.coe_mul, Unitary.coe_star, map_mul, map_star]

/-! ### Conjugacy classes -/

/-- The representative of the pair $`\{z, z^{-1}\}` of points of the circle with nonnegative
imaginary part. -/
private noncomputable def pairRep (z : Circle) : Circle :=
  if 0 ≤ (z : ℂ).im then z else z⁻¹

private theorem pairRep_eq_or_eq_inv (z : Circle) : pairRep z = z ∨ pairRep z = z⁻¹ := by
  unfold pairRep
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

private theorem pairRep_inv (z : Circle) : pairRep z⁻¹ = pairRep z := by
  have him : ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_im]
  unfold pairRep
  rw [him]
  split_ifs with h1 h2 h2
  · -- A point of the circle on the real axis is its own inverse.
    exact Circle.ext (by rw [Circle.coe_inv_eq_conj, Complex.conj_eq_iff_im.2 (by linarith)])
  · rfl
  · exact inv_inv z
  · exact absurd (by linarith [not_le.1 h1]) h2

/-- The paired diagonal element with parameters {lean}`w` is conjugate in the complex symplectic
group to the one with the pair representatives of {lean}`w` as parameters. -/
private theorem isConj_diagonal_pairRep (w : Fin g → Circle) :
    IsConj (GLSymplecticFin.diagonal fun i ↦ Circle.toUnits (w i) : GLSymplecticFin g ℂ)
      (GLSymplecticFin.diagonal fun i ↦ Circle.toUnits (pairRep (w i))) :=
  GLSymplecticFin.isConj_diagonal_of_forall_eq_or_eq_inv fun i ↦ by
    rcases pairRep_eq_or_eq_inv (w i) with hi | hi <;> simp [hi, -Circle.toUnits_apply]

/-- Torus elements with the same characteristic polynomial have the same multiset of pair
representatives of their parameters: the multisets $`\{u_1, u_1^{-1}, \ldots\}` and
$`\{v_1, v_1^{-1}, \ldots\}` of eigenvalues agree, and each $`u_i` contributes its pair
representative twice. -/
private theorem map_pairRep_eq_of_charpolyRev_eq {u v : Fin g → Circle}
    (h : (uSpTorusHom g u : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev =
      (uSpTorusHom g v : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev) :
    Finset.univ.val.map (pairRep ∘ u) = Finset.univ.val.map (pairRep ∘ v) := by
  classical
  have hroots := congrArg roots ((charpolyRev_eq_charpolyRev_iff rfl).1 h)
  rw [coe_uSpTorusHom, coe_uSpTorusHom, roots_charpoly_diagonal, roots_charpoly_diagonal] at hroots
  have hC : Finset.univ.val.map (uSpTorusFun g u) = Finset.univ.val.map (uSpTorusFun g v) :=
    Multiset.map_injective (f := fun z : Circle ↦ (z : ℂ)) Circle.coe_injective <| by
      simpa only [Multiset.map_map, Function.comp_def] using hroots
  have hdouble (w : Fin g → Circle) :
      (Finset.univ.val.map (uSpTorusFun g w)).map pairRep =
        Finset.univ.val.map (pairRep ∘ w) + Finset.univ.val.map (pairRep ∘ w) := by
    rw [univ_val_map_uSpTorusFun, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, pairRep_inv]
  have hM := congrArg (Multiset.map pairRep) hC
  rw [hdouble, hdouble] at hM
  ext z
  have := congrArg (Multiset.count z) hM
  simp only [Multiset.count_add] at this
  omega

/-- Torus elements with the same characteristic polynomial have parameters that differ by a
permutation and inversions, so their paired diagonal matrices are conjugate in the complex
symplectic group. -/
private theorem isConj_diagonal_of_charpolyRev_eq {u v : Fin g → Circle}
    (h : (uSpTorusHom g u : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev =
      (uSpTorusHom g v : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev) :
    IsConj (GLSymplecticFin.diagonal fun i ↦ Circle.toUnits (u i) : GLSymplecticFin g ℂ)
      (GLSymplecticFin.diagonal fun i ↦ Circle.toUnits (v i)) := by
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq (map_pairRep_eq_of_charpolyRev_eq h)
  -- `u` and `v` are conjugate to their representatives, which differ by the permutation `σ`.
  have hp := GLSymplecticFin.isConj_diagonal_comp_perm (fun i ↦ Circle.toUnits (pairRep (v i))) σ
  have hσ' : ((fun i ↦ Circle.toUnits (pairRep (v i))) ∘ σ) =
      fun i ↦ Circle.toUnits (pairRep (u i)) :=
    funext fun i ↦ congrArg Circle.toUnits (congrFun hσ i)
  rw [hσ'] at hp
  exact (isConj_diagonal_pairRep u).trans (hp.symm.trans (isConj_diagonal_pairRep v).symm)

/-- *Torus elements with the same characteristic polynomial are conjugate in
$`\operatorname{USp}(g + g)`.* -/
theorem exists_mem_USp_conj_uSpTorusHom_eq {u v : Fin g → Circle}
    (h : (uSpTorusHom g u : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev =
      (uSpTorusHom g v : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev) :
    ∃ k ∈ USp (g + g), k * uSpTorusHom g u * k⁻¹ = uSpTorusHom g v := by
  -- A complex symplectic matrix `n` conjugates the first torus element to the second.
  obtain ⟨n, hn⟩ := isConj_iff.1 (isConj_diagonal_of_charpolyRev_eq h)
  have hn' := congrArg (fun z : GLSymplecticFin g ℂ ↦ ((z : GL (Fin (g + g)) ℂ) :
    Matrix (Fin (g + g)) (Fin (g + g)) ℂ)) (mul_inv_eq_iff_eq_mul.1 hn)
  simp only [Subgroup.coe_mul, Units.val_mul, ← toUnits_uSpTorusHom, Unitary.val_toUnits_apply]
    at hn'
  have hns : toSum g (n : GL (Fin (g + g)) ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    simpa [toSum_apply] using
      GLSymplectic.mem_iff_mem_symplecticGroup.1 (GLSymplecticFin.mulEquivGLSymplectic g ℂ n).prop
  -- Its unitary polar factor, read back in `U(g + g)`, lies in `USp(g + g)`.
  obtain ⟨W, hWu, hWs, hW⟩ := exists_mem_unitaryGroup_mem_symplecticGroup_mul_eq_mul
    (Unitary.map_mem (toSum g) (uSpTorusHom g v).prop)
    (Unitary.map_mem (toSum g) (uSpTorusHom g u).prop) hns
    (by rw [← map_mul, ← map_mul, hn'])
  obtain ⟨w, hw, rfl⟩ := exists_mem_USp_toSum_eq hWu hWs
  rw [← map_mul, ← map_mul] at hW
  refine ⟨w, hw, mul_inv_eq_iff_eq_mul.2 <| Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  exact (EquivLike.injective (toSum g) hW).symm

/-- *Conjugacy in $`\operatorname{USp}(g + g)` is detected by the characteristic polynomial.* Two
elements of $`\operatorname{USp}(g + g)` are conjugate by an element of $`\operatorname{USp}(g + g)`
exactly when they have the same reversed characteristic polynomial $`\det(1 - T x)`. -/
theorem isConj_USp_iff_charpolyRev_eq {x y : U (g + g)} (hx : x ∈ USp (g + g))
    (hy : y ∈ USp (g + g)) :
    (∃ h ∈ USp (g + g), h * x * h⁻¹ = y) ↔
      (x : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev =
        (y : Matrix (Fin (g + g)) (Fin (g + g)) ℂ).charpolyRev := by
  refine ⟨fun ⟨h, _, hxy⟩ ↦ hxy ▸ (charpolyRev_conj h x).symm, fun hxy ↦ ?_⟩
  -- Conjugate `x` and `y` into the torus, and conjugate the two torus elements to each other.
  obtain ⟨a, ha, u, hu⟩ := exists_conj_mem_uSpTorus hx
  obtain ⟨b, hb, v, hv⟩ := exists_conj_mem_uSpTorus hy
  obtain ⟨k, hk, hkuv⟩ := exists_mem_USp_conj_uSpTorusHom_eq (u := u) (v := v) <| by
    rw [hu, hv, charpolyRev_conj, charpolyRev_conj, hxy]
  refine ⟨b⁻¹ * k * a, mul_mem (mul_mem (inv_mem hb) hk) ha, ?_⟩
  rw [hu, hv] at hkuv
  calc b⁻¹ * k * a * x * (b⁻¹ * k * a)⁻¹ = b⁻¹ * (k * (a * x * a⁻¹) * k⁻¹) * b := by group
    _ = y := by rw [hkuv]; group

end TauCeti.SatoTate
