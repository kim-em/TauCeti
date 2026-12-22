/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cohomologous
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
-- Non-public: Skolem–Noether (`TauCeti.exists_unit_conj_of_algEquiv`) at the central simple algebra
-- `Mₙ(L)`, whose centrality and simplicity come from the two Mathlib matrix instances, and the
-- uniqueness of conjugators up to scalars, are used only in proofs.
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleRing.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois $`2`-cocycle of a split algebra

Let $`A` be a $`K`-algebra and $`L` a field equipped with a $`K`-algebra structure, and suppose we
are given descent data in the form of an $`L`-algebra isomorphism
$`\varphi : L \otimes_{K} A \simeq_{L\text{-alg}} M_n(L)`. This file attaches to $`\varphi` a
$`2`-cocycle of $`\operatorname{Aut}_K(L)` with values in $`L^x`, in the normalization of
{name}`TauCeti.TwoCocycle`.

Each $`\sigma : L \simeq_{K\text{-alg}} L` acts on $`L \otimes_{K} A` by $`\sigma \otimes 1` and on
$`M_n(L)` entrywise, and both actions are $`\sigma`-semilinear. Transporting $`\sigma \otimes 1`
along $`\varphi` and undoing the entrywise action gives the automorphism
$`\operatorname{splittingAut}(\varphi, \sigma) = \varphi \circ (\sigma \otimes 1) \circ \varphi^{-1} \circ \sigma^{-1}`
of $`M_n(L)`, which is $`L`-linear. By Skolem–Noether ({name}`TauCeti.exists_unit_conj_of_algEquiv`)
it is conjugation by some $`g_{\sigma} \in \operatorname{GL}_n(L)`, determined up to $`L^x`. The
automorphisms satisfy
$`\operatorname{splittingAut}(\varphi, \sigma\tau) = \operatorname{splittingAut}(\varphi, \sigma) \circ \sigma \circ \operatorname{splittingAut}(\varphi, \tau) \circ \sigma^{-1}`,
so $`g_{\sigma}\tau` and $`g_{\sigma} \cdot \sigma(g_{\tau})` induce the same conjugation and differ
by a unit scalar; this scalar is the cocycle:
$`c(\sigma, \tau) \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`.

The construction is carried out for an arbitrary family of conjugators in
{forward}`TauCeti.TwoCocycle.ofConjugators`, since the cocycle depends on the conjugators and not
only on $`\varphi`; {forward}`TauCeti.cocycleOfSplitting` is the cocycle of the conjugators chosen
by {forward}`TauCeti.splittingConjugator`. Only the choice of conjugators, via Skolem–Noether, needs
$`L` to be a field: {forward (full := TauCeti.splittingAut)}`splittingAut` and its lemmas are stated
for a commutative semiring $`L`, and {forward}`TauCeti.TwoCocycle.ofConjugators` for a commutative
ring $`L`.

Up to coboundaries the cocycle depends on neither choice. Two families of conjugators for the same
$`\varphi` differ by unit scalars, and their cocycles by the coboundary of those scalars; and two
splittings into the same $`M_n(L)` differ, by Skolem–Noether, by an inner automorphism of $`M_n(L)`,
which transforms the conjugators of one into conjugators of the other without changing the
cocycle. Splittings into matrix algebras of different index types reduce to this case by
reindexing, which does not change the cocycle either.

## Main definitions

* $`\operatorname{splittingAut}(\varphi, \sigma)`: the $`L`-algebra automorphism
  $`\varphi \circ (\sigma \otimes 1) \circ \varphi^{-1} \circ \sigma^{-1}` of $`M_n(L)`.
* $`\operatorname{splittingConjugator}(\varphi, \sigma)`: a chosen
  $`g_{\sigma} \in \operatorname{GL}_n(L)` with $`\operatorname{splittingAut}(\varphi, \sigma)`
  equal to conjugation by $`g_{\sigma}`.
* {forward}`TauCeti.TwoCocycle.ofConjugators` φ g hg: the $`2`-cocycle of a family $`g` of
  conjugators, the unit scalars $`c(\sigma, \tau)` with
  $`c(\sigma, \tau) \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`.
* $`\operatorname{cocycleOfSplitting}(\varphi)`: the cocycle of the chosen conjugators.

## Main results

* {forward}`TauCeti.splittingAut_mul`: the twisted multiplicativity of
  $`\sigma \mapsto \operatorname{splittingAut}(\varphi, \sigma)`.
* {forward}`TauCeti.TwoCocycle.ofConjugators_toFun_eq_iff`: the value $`c(\sigma, \tau)` is the
  unique unit $`u` with $`u \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`.
* {forward}`TauCeti.cocycleOfSplitting_toFun_eq_iff`: the same characterization of
  $`\operatorname{cocycleOfSplitting}(\varphi)` with respect to the chosen conjugators
  $`\operatorname{splittingConjugator}(\varphi, \sigma)`.
* {forward}`TauCeti.TwoCocycle.cohomologous_ofConjugators`: two families of conjugators for the same
  splitting give cohomologous cocycles.
* {forward}`TauCeti.cohomologous_cocycleOfSplitting`: two splittings
  $`\varphi : L \otimes_{K} A \simeq_{L\text{-alg}} M_n(L)` and
  $`\varphi' : L \otimes_{K} A \simeq_{L\text{-alg}} M_m(L)` give cohomologous cocycles.

## Implementation notes

The sign of the cocycle is chosen with the crossed product in mind: for the crossed product
$`A = (L, \operatorname{Aut}_K(L), c)`, split by
$`a \otimes x \mapsto (v \mapsto a \cdot v \cdot x)` into the $`L`-linear endomorphisms of $`A` as a
right $`L`-vector space with basis $`u_{\sigma}`, the conjugators satisfy
$`c(\sigma, \tau) \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau` for the defining cocycle
$`c`. The connecting map of
$`1 \to L^x \to \operatorname{GL}_n(L) \to \operatorname{PGL}_n(L) \to 1`, which reads
$`g_{\sigma} \cdot \sigma(g_{\tau}) = \delta(\sigma, \tau) \cdot g_{\sigma}\tau`, is the inverse
cocycle and presents the opposite algebra.

## References

* P. Gille and T. Szamuely, _Central Simple Algebras and Galois Cohomology_ (2006), Ch. 2 and §4.4.
* J.-P. Serre, _Local Fields_, GTM 67 (1979), Chapter X.
-/

public section

open scoped TensorProduct

open Matrix Matrix.GeneralLinearGroup

universe u v w

namespace TauCeti

variable {K : Type u} [CommSemiring K] {A : Type w} [Semiring A] [Algebra K A]
  {n : Type*} [Fintype n] [DecidableEq n]

section CommSemiring

variable {L : Type v} [CommSemiring L] [Algebra K L]

/-- The automorphism $`\varphi \circ (\sigma \otimes 1) \circ \varphi^{-1} \circ \sigma^{-1}` of
$`M_n(L)` attached to a splitting $`\varphi : L \otimes_{K} A \simeq_{L\text{-alg}} M_n(L)` and
{lean}`σ : L ≃ₐ[K] L`, where $`\sigma^{-1}` acts on matrices entrywise. The two semilinear twists
cancel, so it is an automorphism of {lean}`L`-algebras. -/
noncomputable def splittingAut (φ : L ⊗[K] A ≃ₐ[L] Matrix n n L) (σ : L ≃ₐ[K] L) :
    Matrix n n L ≃ₐ[L] Matrix n n L :=
  AlgEquiv.ofCommutes (e := (σ.symm.mapMatrix.trans ((φ.restrictScalars K).symm.trans
      ((Algebra.TensorProduct.congr σ .refl).trans (φ.restrictScalars K)))).toRingEquiv)
    fun x ↦ by
      -- the entrywise action of `σ⁻¹` sends the scalar matrix of `x` to that of `σ⁻¹ x`
      have hx : σ.symm.mapMatrix (algebraMap L (Matrix n n L) x) =
          algebraMap L (Matrix n n L) (σ.symm x) := by
        ext i j
        simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
        split_ifs <;> simp
      simp only [AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, hx,
        AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, map_one, Algebra.algebraMap_self, RingHom.id_apply,
        AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      simpa [Algebra.TensorProduct.algebraMap_apply] using φ.commutes x

variable (φ : L ⊗[K] A ≃ₐ[L] Matrix n n L)

/-- The defining formula of {name}`splittingAut`. -/
theorem splittingAut_apply (σ : L ≃ₐ[K] L) (m : Matrix n n L) :
    splittingAut φ σ m = φ (Algebra.TensorProduct.congr σ .refl (φ.symm (m.map σ.symm))) :=
  (rfl)

/-- On an entrywise image $`\sigma(m)`, {lean}`splittingAut φ σ` is $`\sigma \otimes 1` transported
along {lean}`φ`. -/
@[simp]
theorem splittingAut_map (σ : L ≃ₐ[K] L) (m : Matrix n n L) :
    splittingAut φ σ (m.map σ) = φ (Algebra.TensorProduct.congr σ .refl (φ.symm m)) := by
  simp only [splittingAut_apply, Matrix.map_map, Function.comp_def, AlgEquiv.symm_apply_apply,
    Matrix.map_id']

/-- *Twisted multiplicativity*:
$`\operatorname{splittingAut}(\varphi, \sigma\tau) = \operatorname{splittingAut}(\varphi, \sigma) \circ \sigma \circ \operatorname{splittingAut}(\varphi, \tau) \circ \sigma^{-1}`,
the cocycle condition for $`\sigma \mapsto \operatorname{splittingAut}(\varphi, \sigma)` with values
in the automorphisms of $`M_n(L)`. -/
theorem splittingAut_mul (σ τ : L ≃ₐ[K] L) (m : Matrix n n L) :
    splittingAut φ (σ * τ) (m.map σ) = splittingAut φ σ ((splittingAut φ τ m).map σ) := by
  obtain ⟨m, rfl⟩ := τ.mapMatrix.surjective m
  have hm : (τ.mapMatrix m).map σ = m.map ⇑(σ * τ) := by
    ext; simp [AlgEquiv.mul_apply]
  have ht (x : L ⊗[K] A) : Algebra.TensorProduct.congr (σ * τ) .refl x =
      Algebra.TensorProduct.congr σ .refl (Algebra.TensorProduct.congr τ .refl x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x a => simp [AlgEquiv.mul_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hm, splittingAut_map, AlgEquiv.mapMatrix_apply, splittingAut_map, splittingAut_map,
    AlgEquiv.symm_apply_apply, ht]

/-- Reindexing a splitting along $`e : m \simeq n` reindexes its automorphisms. -/
private theorem splittingAut_trans_reindex {m : Type*} [Fintype m] [DecidableEq m]
    (ψ : L ⊗[K] A ≃ₐ[L] Matrix m m L) (e : m ≃ n) (σ : L ≃ₐ[K] L) (x : Matrix n n L) :
    splittingAut (ψ.trans (reindexAlgEquiv L L e)) σ x =
      reindexAlgEquiv L L e (splittingAut ψ σ ((reindexAlgEquiv L L e).symm x)) := by
  have hx : (reindexAlgEquiv L L e).symm (x.map σ.symm) =
      ((reindexAlgEquiv L L e).symm x).map σ.symm := by
    ext
    simp
  rw [splittingAut_apply, splittingAut_apply, AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply, hx]

end CommSemiring

section CommRing

variable {L : Type v} [CommRing L] [Algebra K L] (φ : L ⊗[K] A ≃ₐ[L] Matrix n n L)

/-- For a family {lean}`g` of conjugators for {lean}`φ`, $`g_{\sigma}\tau` is a unit scalar times
$`g_{\sigma} \cdot \sigma(g_{\tau})`, because both conjugate like
$`\operatorname{splittingAut}(\varphi, \sigma\tau)`. -/
private theorem exists_scalar_mul_eq (g : (L ≃ₐ[K] L) → GL n L)
    (hg : ∀ σ m, (g σ : Matrix n n L) * m * ((g σ)⁻¹ : GL n L) = splittingAut φ σ m)
    (σ τ : L ≃ₐ[K] L) :
    ∃ u : Lˣ, scalar n u * (g σ * map (σ : L →+* L) (g τ)) = g (σ * τ) := by
  have hcoe (x : GL n L) : ((map (σ : L →+* L) x : GL n L) : Matrix n n L) =
      (x : Matrix n n L).map σ := by
    ext; simp
  refine forall_conj_eq_iff_exists_scalar_mul_eq.1 fun x ↦ Units.ext ?_
  obtain ⟨m, hm⟩ := σ.mapMatrix.surjective (x : Matrix n n L)
  simp only [Units.val_mul, ← hm]
  rw [hg, AlgEquiv.mapMatrix_apply, splittingAut_mul, ← hg, ← hg]
  simp only [Matrix.map_mul, _root_.mul_inv_rev, Units.val_mul, ← map_inv, hcoe, mul_assoc]

/-- Changing the splitting by an inner automorphism: if $`\varphi' = h \cdot \varphi \cdot h^{-1}`,
then for conjugators $`g_{\sigma}` of {lean}`φ` the matrices
$`h \cdot g_{\sigma} \cdot \sigma(h)^{-1}` are conjugators of {lean}`φ'`. -/
private theorem conj_mul_mul_inv_eq_splittingAut {φ φ' : L ⊗[K] A ≃ₐ[L] Matrix n n L} (h : GL n L)
    (hh : ∀ x, φ' x = h * φ x * ((h⁻¹ : GL n L) : Matrix n n L)) (g : (L ≃ₐ[K] L) → GL n L)
    (hg : ∀ σ m, (g σ : Matrix n n L) * m * ((g σ)⁻¹ : GL n L) = splittingAut φ σ m)
    (σ : L ≃ₐ[K] L) (m : Matrix n n L) :
    ((h * g σ * map (σ : L →+* L) h⁻¹ : GL n L) : Matrix n n L) * m *
        ((h * g σ * map (σ : L →+* L) h⁻¹)⁻¹ : GL n L) = splittingAut φ' σ m := by
  have hsymm (y : Matrix n n L) : φ'.symm y = φ.symm (((h⁻¹ : GL n L) : Matrix n n L) * y * h) :=
    φ'.injective <| by
      rw [AlgEquiv.apply_symm_apply, hh, AlgEquiv.apply_symm_apply]
      simp [mul_assoc]
  have hcoe (x : GL n L) : ((map (σ : L →+* L) x : GL n L) : Matrix n n L) =
      σ.mapMatrix (x : Matrix n n L) := by
    ext; simp
  have hX : ((h⁻¹ : GL n L) : Matrix n n L) * m.map σ.symm * h =
      (((map (σ : L →+* L) h⁻¹ : GL n L) : Matrix n n L) * m *
        (map (σ : L →+* L) h : GL n L)).map σ.symm := by
    conv_rhs => rw [← AlgEquiv.mapMatrix_apply, map_mul, map_mul, hcoe, hcoe]
    simp [AlgEquiv.mapMatrix_apply, Matrix.map_map, Function.comp_def]
  rw [splittingAut_apply, hh, hsymm, hX, ← splittingAut_apply, ← hg]
  simp only [Units.val_mul, _root_.mul_inv_rev, map_inv, inv_inv, mul_assoc]

variable [Nonempty n]

/-- The *$`2`-cocycle of a family of conjugators* for a splitting
$`\varphi : L \otimes_{K} A \simeq_{L\text{-alg}} M_n(L)`: given
$`g_{\sigma} \in \operatorname{GL}_n(L)` with $`\operatorname{splittingAut}(\varphi, \sigma)` equal
to conjugation by $`g_{\sigma}` for every $`\sigma`, the value $`c(\sigma, \tau)` is the unit scalar
with $`c(\sigma, \tau) \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`, characterized by
{forward}`TauCeti.TwoCocycle.ofConjugators_toFun_eq_iff`. -/
noncomputable def TwoCocycle.ofConjugators (g : (L ≃ₐ[K] L) → GL n L)
    (hg : ∀ σ m, (g σ : Matrix n n L) * m * ((g σ)⁻¹ : GL n L) = splittingAut φ σ m) :
    TwoCocycle K L where
  toFun σ τ := (exists_scalar_mul_eq φ g hg σ τ).choose
  isMulCocycle₂ σ τ ρ := by
    set c : (L ≃ₐ[K] L) → (L ≃ₐ[K] L) → Lˣ := fun σ τ ↦ (exists_scalar_mul_eq φ g hg σ τ).choose
    have hc σ τ : scalar n (c σ τ) * (g σ * map (σ : L →+* L) (g τ)) = g (σ * τ) :=
      (exists_scalar_mul_eq φ g hg σ τ).choose_spec
    have hmap (x : GL n L) : map (σ : L →+* L) (map (τ : L →+* L) x) =
        map ((σ * τ : L ≃ₐ[K] L) : L →+* L) x := by
      ext; simp [AlgEquiv.mul_apply]
    have hσ : σ • c τ ρ = Units.map (σ : L →+* L) (c τ ρ) :=
      Units.ext (by simp [AlgEquiv.smul_units_def])
    -- both sides times `g_σ · σ(g_τ) · στ(g_ρ)` are `g_στρ`, and scalars are injective
    apply scalar_injective (n := n)
    apply mul_right_cancel (b := g σ * map (σ : L →+* L) (g τ) *
      map ((σ * τ : L ≃ₐ[K] L) : L →+* L) (g ρ))
    calc scalar n (c (σ * τ) ρ * c σ τ) * (g σ * map (σ : L →+* L) (g τ) *
          map ((σ * τ : L ≃ₐ[K] L) : L →+* L) (g ρ))
        = scalar n (c (σ * τ) ρ) * ((scalar n (c σ τ) * (g σ * map (σ : L →+* L) (g τ))) *
          map ((σ * τ : L ≃ₐ[K] L) : L →+* L) (g ρ)) := by simp only [map_mul, mul_assoc]
      _ = g (σ * (τ * ρ)) := by rw [hc, hc, mul_assoc]
      _ = scalar n (c σ (τ * ρ)) * (g σ * map (σ : L →+* L)
          (scalar n (c τ ρ) * (g τ * map (τ : L →+* L) (g ρ)))) := by rw [hc, hc]
      _ = scalar n (σ • c τ ρ * c σ (τ * ρ)) * (g σ * map (σ : L →+* L) (g τ) *
          map ((σ * τ : L ≃ₐ[K] L) : L →+* L) (g ρ)) := by
        rw [map_mul, map_mul, hmap, map_scalar, ← hσ, mul_comm (σ • c τ ρ), map_mul,
          ← mul_assoc (g σ), ← GeneralLinearGroup.scalar_commute]
        simp only [mul_assoc]

/-- The defining property of {name}`TwoCocycle.ofConjugators`:
$`c(\sigma, \tau) \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`. -/
@[simp]
theorem TwoCocycle.scalar_ofConjugators_mul (g : (L ≃ₐ[K] L) → GL n L)
    (hg : ∀ σ m, (g σ : Matrix n n L) * m * ((g σ)⁻¹ : GL n L) = splittingAut φ σ m)
    (σ τ : L ≃ₐ[K] L) :
    scalar n ((ofConjugators φ g hg).toFun σ τ) * (g σ * map (σ : L →+* L) (g τ)) =
      g (σ * τ) :=
  (exists_scalar_mul_eq φ g hg σ τ).choose_spec

/-- *Characterization of the cocycle of a conjugator family*: $`c(\sigma, \tau)` is the unique unit
{lean}`u` with $`u \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`. -/
theorem TwoCocycle.ofConjugators_toFun_eq_iff (g : (L ≃ₐ[K] L) → GL n L)
    (hg : ∀ σ m, (g σ : Matrix n n L) * m * ((g σ)⁻¹ : GL n L) = splittingAut φ σ m)
    (σ τ : L ≃ₐ[K] L) (u : Lˣ) :
    (ofConjugators φ g hg).toFun σ τ = u ↔
      scalar n u * (g σ * map (σ : L →+* L) (g τ)) = g (σ * τ) := by
  refine ⟨fun h ↦ h ▸ scalar_ofConjugators_mul φ g hg σ τ, fun h ↦ scalar_injective (n := n) ?_⟩
  exact mul_right_cancel ((scalar_ofConjugators_mul φ g hg σ τ).trans h.symm)

/-- *The cocycle does not depend on the choice of conjugators*, up to coboundaries: two families
{lean}`g` and {lean}`g'` of conjugators for the same splitting {lean}`φ` differ by unit scalars
$`b(\sigma)`, with $`g'_{\sigma} = b(\sigma) \cdot g_{\sigma}`, and their cocycles differ by the
coboundary of $`b^{-1}`. -/
theorem TwoCocycle.cohomologous_ofConjugators (g g' : (L ≃ₐ[K] L) → GL n L)
    (hg : ∀ σ m, (g σ : Matrix n n L) * m * ((g σ)⁻¹ : GL n L) = splittingAut φ σ m)
    (hg' : ∀ σ m, (g' σ : Matrix n n L) * m * ((g' σ)⁻¹ : GL n L) = splittingAut φ σ m) :
    (ofConjugators φ g hg).Cohomologous (ofConjugators φ g' hg') := by
  choose b hb using fun σ ↦ (forall_conj_eq_iff_exists_scalar_mul_eq (g := g' σ) (h := g σ)).1
    fun x ↦ Units.ext (by simp only [Units.val_mul]; rw [hg', hg])
  refine cohomologous_iff.2 ⟨fun σ ↦ (b σ)⁻¹, fun σ τ ↦ ?_⟩
  have hw : (ofConjugators φ g' hg').toFun σ τ =
      (ofConjugators φ g hg).toFun σ τ * (Units.map ((σ : L →+* L) : L →* L) (b τ))⁻¹ *
        b (σ * τ) * (b σ)⁻¹ := by
    rw [ofConjugators_toFun_eq_iff, ← hb, ← hb, ← hb, ← scalar_ofConjugators_mul φ g hg σ τ,
      map_mul (GeneralLinearGroup.map _), map_scalar, mul_assoc (scalar n (b σ)),
      ← mul_assoc (g σ), ← GeneralLinearGroup.scalar_commute]
    simp only [← mul_assoc, ← map_mul]
    congr 3
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [mul_comm, mul_assoc, mul_comm (b (σ * τ)), ← mul_assoc, inv_mul_cancel_left]
  rw [hw]
  simp [Units.val_mul]

end CommRing

section Field

variable {L : Type v} [Field L] [Algebra K L] (φ : L ⊗[K] A ≃ₐ[L] Matrix n n L) [Nonempty n]

/-- By Skolem–Noether, each {lean}`splittingAut φ σ` is conjugation by an invertible matrix. -/
private theorem exists_mul_mul_inv_eq_splittingAut (σ : L ≃ₐ[K] L) :
    ∃ g : GL n L, ∀ m, (g : Matrix n n L) * m * ((g⁻¹ : GL n L) : Matrix n n L) =
      splittingAut φ σ m :=
  (exists_unit_conj_of_algEquiv L (splittingAut φ σ)).imp fun _ hg m ↦ (hg m).symm

/-- A chosen conjugator $`g_{\sigma} \in \operatorname{GL}_n(L)` for {lean}`splittingAut φ σ`, so
that {lean}`splittingAut φ σ` is $`m \mapsto g_{\sigma} \cdot m \cdot g_{\sigma}^{-1}`. It is
determined by {lean}`φ` and {lean}`σ` only up to a unit scalar. -/
noncomputable def splittingConjugator (σ : L ≃ₐ[K] L) : GL n L :=
  (exists_mul_mul_inv_eq_splittingAut φ σ).choose

/-- {lean}`splittingAut φ σ` is conjugation by {lean}`splittingConjugator φ σ`. It is stated with
the matrix inverse $`(\uparrow g_{\sigma})^{-1}`, the simp normal form of
$`\uparrow(g_{\sigma}^{-1})` under {name}`Matrix.coe_units_inv`. -/
@[simp]
theorem splittingConjugator_mul_mul_inv (σ : L ≃ₐ[K] L) (m : Matrix n n L) :
    (splittingConjugator φ σ : Matrix n n L) * m * (splittingConjugator φ σ : Matrix n n L)⁻¹ =
      splittingAut φ σ m := by
  rw [← Matrix.coe_units_inv]
  exact (exists_mul_mul_inv_eq_splittingAut φ σ).choose_spec m

/-- The *cocycle of a split algebra with chosen descent data*: for a splitting
$`\varphi : L \otimes_{K} A \simeq_{L\text{-alg}} M_n(L)` with {lean}`n` nonempty, the $`2`-cocycle
of the conjugators $`\operatorname{splittingConjugator}(\varphi, \sigma)`, that is, the unit scalars
$`c(\sigma, \tau)` with $`c(\sigma, \tau) \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`.
-/
noncomputable def cocycleOfSplitting : TwoCocycle K L :=
  TwoCocycle.ofConjugators φ (splittingConjugator φ) fun σ m ↦ by
    rw [Matrix.coe_units_inv, splittingConjugator_mul_mul_inv]

/-- The defining property of {name}`cocycleOfSplitting`: with
$`g_{\sigma} = \operatorname{splittingConjugator}(\varphi, \sigma)`,
$`c(\sigma, \tau) \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`. -/
@[simp]
theorem scalar_cocycleOfSplitting_mul (σ τ : L ≃ₐ[K] L) :
    scalar n ((cocycleOfSplitting φ).toFun σ τ) *
        (splittingConjugator φ σ * map (σ : L →+* L) (splittingConjugator φ τ)) =
      splittingConjugator φ (σ * τ) :=
  TwoCocycle.scalar_ofConjugators_mul φ _ _ σ τ

/-- *Characterization of the cocycle of a split algebra*: with
$`g_{\sigma} = \operatorname{splittingConjugator}(\varphi, \sigma)`, $`c(\sigma, \tau)` is the
unique unit {lean}`u` with $`u \cdot g_{\sigma} \cdot \sigma(g_{\tau}) = g_{\sigma}\tau`. -/
theorem cocycleOfSplitting_toFun_eq_iff (σ τ : L ≃ₐ[K] L) (u : Lˣ) :
    (cocycleOfSplitting φ).toFun σ τ = u ↔
      scalar n u * (splittingConjugator φ σ * map (σ : L →+* L) (splittingConjugator φ τ)) =
        splittingConjugator φ (σ * τ) :=
  TwoCocycle.ofConjugators_toFun_eq_iff φ _ _ σ τ u

/-- Two splittings into the same matrix algebra $`M_n(L)` give cohomologous cocycles. -/
private theorem cohomologous_cocycleOfSplitting_of_matrix_eq
    (φ' : L ⊗[K] A ≃ₐ[L] Matrix n n L) :
    (cocycleOfSplitting φ).Cohomologous (cocycleOfSplitting φ') := by
  obtain ⟨h, hh⟩ := exists_unit_conj_of_algEquiv L (φ.symm.trans φ')
  have hh' (x : L ⊗[K] A) : φ' x = h * φ x * ((h⁻¹ : GL n L) : Matrix n n L) := by
    simpa using hh (φ x)
  set g : (L ≃ₐ[K] L) → GL n L := fun σ ↦ h * splittingConjugator φ σ * map (σ : L →+* L) h⁻¹
  have hg : ∀ σ m, (g σ : Matrix n n L) * m * ((g σ)⁻¹ : GL n L) = splittingAut φ' σ m :=
    conj_mul_mul_inv_eq_splittingAut h hh' _ fun σ m ↦ by
      rw [Matrix.coe_units_inv, splittingConjugator_mul_mul_inv]
  have heq : TwoCocycle.ofConjugators φ' g hg = cocycleOfSplitting φ := by
    refine TwoCocycle.ext (funext₂ fun σ τ ↦
      (TwoCocycle.ofConjugators_toFun_eq_iff φ' g hg σ τ _).2 ?_)
    have hmap (x : GL n L) : map (σ : L →+* L) (map (τ : L →+* L) x) =
        map ((σ * τ : L ≃ₐ[K] L) : L →+* L) x := by
      ext; simp [AlgEquiv.mul_apply]
    simp only [g]
    rw [← scalar_cocycleOfSplitting_mul φ σ τ]
    simp only [map_mul, hmap, map_inv]
    conv_rhs => rw [← mul_assoc h, ← GeneralLinearGroup.scalar_commute]
    group
  rw [← heq]
  exact TwoCocycle.cohomologous_ofConjugators φ' g _ hg _

/-- Reindexing a splitting along $`e : m \simeq n` does not change its cocycle up to coboundaries:
the reindexed conjugators have the same cocycle. -/
private theorem cohomologous_cocycleOfSplitting_trans_reindex {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] (ψ : L ⊗[K] A ≃ₐ[L] Matrix m m L) (e : m ≃ n) :
    (cocycleOfSplitting (ψ.trans (reindexAlgEquiv L L e))).Cohomologous
      (cocycleOfSplitting ψ) := by
  set g : (L ≃ₐ[K] L) → GL n L := fun σ ↦ e.reindexGL L (splittingConjugator ψ σ)
  have hg : ∀ σ x, (g σ : Matrix n n L) * x * ((g σ)⁻¹ : GL n L) =
      splittingAut (ψ.trans (reindexAlgEquiv L L e)) σ x := by
    intro σ x
    rw [splittingAut_trans_reindex, ← splittingConjugator_mul_mul_inv, ← Matrix.coe_units_inv,
      map_mul, map_mul, AlgEquiv.apply_symm_apply, Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.reindex_apply, ← Equiv.coe_reindexGL,
      ← Equiv.coe_reindexGL, map_inv]
  have heq : TwoCocycle.ofConjugators _ g hg = cocycleOfSplitting ψ := by
    refine TwoCocycle.ext (funext₂ fun σ τ ↦
      (TwoCocycle.ofConjugators_toFun_eq_iff _ g hg σ τ _).2 ?_)
    have hscalar (u : Lˣ) : e.reindexGL L (scalar m u) = scalar n u := by
      ext i j
      simp [Equiv.coe_reindexGL, coe_scalar, Matrix.diagonal_apply]
    have hmap (x : GL m L) :
        map (σ : L →+* L) (e.reindexGL L x) = e.reindexGL L (map (σ : L →+* L) x) := by
      ext i j
      simp [Equiv.coe_reindexGL]
    simp only [g, hmap, ← hscalar, ← map_mul, scalar_cocycleOfSplitting_mul]
  rw [← heq]
  exact TwoCocycle.cohomologous_ofConjugators _ _ g _ hg

/-- *The cocycle of a split algebra does not depend on the splitting*, up to coboundaries: two
{lean}`L`-algebra isomorphisms $`\varphi : L \otimes_{K} A \simeq_{L\text{-alg}} M_n(L)` and
$`\varphi' : L \otimes_{K} A \simeq_{L\text{-alg}} M_m(L)` give cohomologous cocycles. The index
types {lean}`n` and {lean}`m` have the same cardinality, since $`M_n(L)` and $`M_m(L)` are
isomorphic, so {lean}`φ'` is reduced to a splitting into $`M_n(L)` by reindexing. -/
theorem cohomologous_cocycleOfSplitting {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (φ' : L ⊗[K] A ≃ₐ[L] Matrix m m L) :
    (cocycleOfSplitting φ).Cohomologous (cocycleOfSplitting φ') := by
  have hcard : Fintype.card m = Fintype.card n := by
    have h := (φ'.symm.trans φ).toLinearEquiv.finrank_eq
    simp only [Module.finrank_matrix, Module.finrank_self, mul_one] at h
    exact Nat.mul_self_inj.1 h
  exact (cohomologous_cocycleOfSplitting_of_matrix_eq φ _).trans
    (cohomologous_cocycleOfSplitting_trans_reindex φ' (Fintype.equivOfCardEq hcard))

end Field

end TauCeti
