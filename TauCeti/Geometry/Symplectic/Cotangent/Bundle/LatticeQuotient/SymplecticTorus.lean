/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Monodromy
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic
import TauCeti.Algebra.AddCircle
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Descent
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.PeriodLattice
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Compact
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard symplectic torus as a cotangent lattice quotient

Let $`p > 0`, let $`T^n = \iota \to \operatorname{AddCircle}(p)` be the torus with coordinates
$`\varphi_j`, and let $`T^{2n} = \iota \oplus \iota \to \operatorname{AddCircle}(p)` be the torus
with coordinates $`\theta_j = x(\operatorname{inl}(j))` and $`\varphi_j = x(\operatorname{inr}(j))`,
carrying its standard symplectic form $`\sigma = \sum_j d\theta_j \wedge d\varphi_j`
({name}`TauCeti.torusSymplecticForm`). The projection $`(\theta, \varphi) \mapsto \varphi` is the
simplest regular Lagrangian torus fibration over a compact base. This file identifies it with the
model torus bundle $`T\cdot T^n / \Lambda` of action–angle theory, for the lattice
$`\Lambda = \bigoplus_j p \mathbb{Z} \, d\varphi_j` spanned by the *period forms*
$`p \cdot d\varphi_j` ({name}`TauCeti.torusPeriodForm`), which form a global frame of closed
one-forms ({name}`TauCeti.isLocalFrameOn_torusPeriodForm`,
{name}`TauCeti.isClosed_torusPeriodForm`).

* *The model.* The map $`T\cdot T^n / \Lambda \to T^{2n}` sending the class of a covector $`\xi`
  over $`[\varphi]` with actions $`I_j = \xi(e_j)` ({name}`TauCeti.CotangentBundle.torusActions`) to
  $`\theta = [-I]`, $`\varphi = [\varphi]` is well defined, since the lattice translations shift the
  actions by $`p \mathbb{Z}^{\iota}`, and it is a diffeomorphism
  ({forward}`TauCeti.CotangentBundle.LatticeQuotient.torusDiffeomorph`). Its inverse sends
  $`(\theta, \varphi)` to the class of the covector $`-\sum_j \theta_j \, d\varphi_j` at
  $`[\varphi]`, that is $`p_{\varphi} = -\theta`
  ({forward}`TauCeti.CotangentBundle.LatticeQuotient.torusDiffeomorph_symm_apply`). It covers the
  identity of $`T^n` ({forward}`TauCeti.CotangentBundle.LatticeQuotient.torusDiffeomorph_apply_inr`)
  and pulls $`\sigma` back to the symplectic form of $`T\cdot T^n / \Lambda` descended from
  $`\omega = -d\lambda`
  ({forward}`TauCeti.CotangentBundle.LatticeQuotient.mpullback_torusDiffeomorph_torusSymplecticForm`).
  On the cover $`\kappa(\varphi, I) = \sum_j I_j \, d\varphi_j`
  ({name}`TauCeti.CotangentBundle.actionAngleCover`) both sides are
  $`\sum_j d\varphi_j \wedge dI_j`, which is $`\sum_j d\theta_j \wedge d\varphi_j` for
  $`\theta = -I`.
* *Consequences for the fibration.* Transporting the properties of $`T\cdot T^n / \Lambda \to T^n`
  along this symplectomorphism, $`(\theta, \varphi) \mapsto \varphi` is a regular Lagrangian torus
  fibration of $`(T^{2n}, \sigma)`
  ({forward}`TauCeti.isLagrangianTorusFibration_torusSymplecticForm`). Its period lattice at every
  point is spanned by the global closed coframe $`p \cdot d\varphi_j`
  ({forward}`TauCeti.periodLattice_torusSymplecticForm`), so its linear monodromy is trivial
  ({forward}`TauCeti.latticeMonodromyHom_torusSymplecticForm`), and the section $`\theta = 0` is
  Lagrangian ({forward}`TauCeti.isLagrangianMap_torusSymplecticForm_sumElim_zero`), so its
  Lagrangian class vanishes ({forward}`TauCeti.lagrangianClass_torusSymplecticForm`). Nevertheless,
  for $`n \ge 1` no real functions on $`T^n` have differentials spanning its period lattice
  ({forward}`TauCeti.not_forall_periodLattice_le_closure_torusSymplecticForm`): the action
  $`\varphi` is circle-valued, and its period forms $`p \cdot d\varphi_j` are closed but not exact.
  Hence there are no action–angle coordinates at all
  ({forward}`TauCeti.not_exists_actionAngle_torusSymplecticForm`): in Duistermaat's criterion,
  trivial monodromy and a vanishing Lagrangian class do not suffice without exact period forms. For
  $`p = 2\pi` and a single index this is the fibration $`T^2 \to S^1`,
  $`(\theta, \varphi) \mapsto \varphi`, with $`\sigma = d\theta \wedge d\varphi`, identified with
  $`T^* S^1 / 2\pi\mathbb{Z} \, d\varphi`.

## Main definitions

* {forward}`TauCeti.CotangentBundle.LatticeQuotient.torusDiffeomorph` $`p`: the diffeomorphism
  $`T\cdot T^n / \Lambda \simeq T^{2n}`, $`[\xi] \mapsto ([-I(\xi)], \pi \xi)`.

## Main results

* {forward}`TauCeti.CotangentBundle.LatticeQuotient.mpullback_torusDiffeomorph_torusSymplecticForm`:
  the diffeomorphism is symplectic.
* {forward}`TauCeti.isLagrangianTorusFibration_torusSymplecticForm`:
  $`(\theta, \varphi) \mapsto \varphi` is a regular Lagrangian torus fibration of
  $`(T^{2n}, \sigma)`.
* {forward}`TauCeti.periodLattice_torusSymplecticForm`: its period lattice is
  $`\bigoplus_j p \mathbb{Z} \, d\varphi_j`.
* {forward}`TauCeti.latticeMonodromyHom_torusSymplecticForm`: its linear monodromy is trivial.
* {forward}`TauCeti.isLagrangianMap_torusSymplecticForm_sumElim_zero`: the section $`\theta = 0` is
  Lagrangian.
* {forward}`TauCeti.lagrangianClass_torusSymplecticForm`: the Lagrangian class vanishes.
* {forward}`TauCeti.not_forall_periodLattice_le_closure_torusSymplecticForm`: there are no global
  real action coordinates.
* {forward}`TauCeti.not_exists_actionAngle_torusSymplecticForm`: there are no action–angle
  coordinates.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980), 687–706
  (the torus bundle $`T\cdot B/\Lambda` and the obstructions to global action–angle coordinates).
-/

public section

noncomputable section

open Bundle Set Function
open scoped Manifold ContDiff

namespace TauCeti

variable (p : ℝ) [Fact (0 < p)] {ι : Type*} [Fintype ι]

namespace CotangentBundle

namespace LatticeQuotient

open LatticeCover

/-! ### The cover -/

/-- The linear isomorphism $`(\varphi, I) \mapsto (-I, \varphi)` from
$`\mathbb{R}^{\iota} \times \mathbb{R}^{\iota}` onto $`\mathbb{R}^{\iota \oplus \iota}`: the left
copy of {lean}`ι` receives the negated actions and the right copy the angles of the base. -/
private def anglesActionsEquiv : ((ι → ℝ) × (ι → ℝ)) ≃L[ℝ] (ι ⊕ ι → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ Sum.elim (-x.2) x.1
      invFun := fun t ↦ (fun j ↦ t (.inr j), fun j ↦ -t (.inl j))
      map_add' := fun x y ↦ by ext (i | i) <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext (i | i) <;> simp
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun t ↦ by ext (i | i) <;> simp }

private theorem anglesActionsEquiv_apply (x : (ι → ℝ) × (ι → ℝ)) :
    anglesActionsEquiv (ι := ι) x = Sum.elim (-x.2) x.1 :=
  (rfl)

/-- The comparison map after the cover, $`(\varphi, I) \mapsto ([-I], [\varphi])`. -/
private def torusCoverMap : (ι → ℝ) × (ι → ℝ) → ι ⊕ ι → AddCircle p :=
  (fun t i ↦ (t i : AddCircle p)) ∘ anglesActionsEquiv

private theorem hasMFDerivAt_torusCoverMap (x : (ι → ℝ) × (ι → ℝ)) :
    HasMFDerivAt 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (torusCoverMap (ι := ι) p) x
      ((ContinuousLinearMap.id ℝ (ι ⊕ ι → ℝ)).comp
        (anglesActionsEquiv (ι := ι) : (ι → ℝ) × (ι → ℝ) →L[ℝ] ι ⊕ ι → ℝ)) :=
  (AddCircle.hasMFDerivAt_coe_pi (fun _ : ι ⊕ ι ↦ p) _).comp x
    (anglesActionsEquiv (ι := ι) : (ι → ℝ) × (ι → ℝ) →L[ℝ] ι ⊕ ι → ℝ).hasMFDerivAt

private theorem mfderiv_torusCoverMap_apply (x : (ι → ℝ) × (ι → ℝ))
    (v : TangentSpace 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) x) :
    mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (torusCoverMap (ι := ι) p) x v = Sum.elim (-v.2) v.1 := by
  rw [(hasMFDerivAt_torusCoverMap p x).mfderiv]
  exact anglesActionsEquiv_apply v

private theorem isLocalDiffeomorph_torusCoverMap :
    IsLocalDiffeomorph 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) ∞
      (torusCoverMap (ι := ι) p) := fun x ↦
  ((anglesActionsEquiv (ι := ι)).toDiffeomorph.isLocalDiffeomorph x).comp
    (hg := AddCircle.isLocalDiffeomorph_coe_pi (fun _ : ι ⊕ ι ↦ p) ∞ _)

private theorem isLocalDiffeomorph_mk_comp_actionAngleCover :
    IsLocalDiffeomorph 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (mk (isLocalFrameOn_torusPeriodForm p) ∘ actionAngleCover (ι := ι) p) := fun x ↦
  (isLocalDiffeomorph_actionAngleCover p x).comp (hg := isLocalDiffeomorph_mk _ _)

private theorem surjective_mk_comp_actionAngleCover :
    Surjective (mk (isLocalFrameOn_torusPeriodForm p) ∘ actionAngleCover (ι := ι) p) :=
  (mk_surjective _).comp (surjective_actionAngleCover p)

/-- On the cover $`\kappa`, the standard form of the torus pulled back along the comparison map is
the canonical form $`\sum_j d\varphi_j \wedge dI_j` of $`T\cdot T^n`. -/
private theorem mpullback_torusCoverMap_torusSymplecticForm :
    SmoothForm.mpullback (torusCoverMap (ι := ι) p) (isLocalDiffeomorph_torusCoverMap p).contMDiff
        (torusSymplecticForm fun _ ↦ p) =
      SmoothForm.mpullback (actionAngleCover p) (contMDiff_actionAngleCover p)
        (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p)) := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
    eval₂_symplecticForm_mfderiv_actionAngleCover, mfderiv_torusCoverMap_apply,
    mfderiv_torusCoverMap_apply]
  refine (eval₂_torusSymplecticForm _ _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  ring

/-! ### The comparison map -/

/-- The comparison map on a covector $`\xi` of $`T^n`: the angles $`\theta = [-I(\xi)]`, for the
actions $`I_j(\xi) = \xi(e_j)`, and the base point. -/
private def toTorusCover
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    ι ⊕ ι → AddCircle p :=
  Sum.elim (fun j ↦ ((-z.snd (Pi.basisFun ℝ ι j) : ℝ) : AddCircle p)) z.proj

private theorem toTorusCover_eq [DecidableEq ι]
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    toTorusCover p z = Sum.elim (fun j ↦ ((-torusActions p z j : ℝ) : AddCircle p)) z.proj := by
  simp only [toTorusCover, torusActions_apply, Pi.basisFun_apply]

/-- Translating a covector by $`\sum_i k_i p \, d\varphi_i` shifts its actions by $`p k`. -/
private theorem torusActions_add_sum [DecidableEq ι]
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) (k : ι → ℤ) :
    torusActions p
        ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (torusPeriodForm p i) z.proj⟩ =
      torusActions p z + fun j ↦ k j * p := by
  funext j
  -- Evaluate the translated covector on the `j`-th coordinate vector, a tangent vector at `z.proj`.
  let v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) z.proj := Pi.single j 1
  have hv : (z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (torusPeriodForm p i) z.proj) v =
      z.snd v + k j * p := by
    rw [add_apply, sum_apply]
    simp only [smul_apply, degreeOneEquiv_torusPeriodForm_apply, smul_eq_mul]
    simp [v, Pi.single_apply, mul_comm]
  rw [Pi.add_apply, torusActions_apply, torusActions_apply]
  exact hv

/-- Translating a covector by a lattice vector does not change its comparison map. -/
private theorem toTorusCover_add_sum
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) (k : ι → ℤ) :
    toTorusCover p
        ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (torusPeriodForm p i) z.proj⟩ =
      toTorusCover p z := by
  classical
  simp only [toTorusCover_eq, torusActions_add_sum]
  congr 1
  funext j
  rw [Pi.add_apply, neg_add, ← neg_mul, ← Int.cast_neg, AddCircle.coe_add_int_mul_period]

/-- Raising the actions by $`p m`, $`m \in \mathbb{Z}^{\iota}`, does not change the class of a
covector. -/
private theorem mk_actionAngleCover_add (θ I : ι → ℝ) (m : ι → ℤ) :
    mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (θ, I + fun j ↦ m j * p)) =
      mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (θ, I)) := by
  classical
  refine (mk_eq_mk_iff _).2 ⟨m, ext_torusActions p (by simp) ?_⟩
  rw [torusActions_add_sum, torusActions_actionAngleCover, torusActions_actionAngleCover]

/-- The comparison map $`T\cdot T^n / \Lambda \to T^{2n}`, $`[\xi] \mapsto ([-I(\xi)], \pi \xi)`. -/
private def toTorus
    (z : LatticeQuotient (torusPeriodForm p) (isLocalFrameOn_torusPeriodForm (ι := ι) p)) :
    ι ⊕ ι → AddCircle p :=
  lift _ (toTorusCover p) (toTorusCover_add_sum p) z

private theorem toTorus_mk
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    toTorus p (mk (isLocalFrameOn_torusPeriodForm p) z) = toTorusCover p z :=
  lift_mk _ _ _ z

private theorem toTorus_mk_actionAngleCover (θ I : ι → ℝ) :
    toTorus p (mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (θ, I))) =
      Sum.elim (fun j ↦ ((-I j : ℝ) : AddCircle p)) fun j ↦ (θ j : AddCircle p) := by
  classical
  rw [toTorus_mk, toTorusCover_eq, torusActions_actionAngleCover, proj_actionAngleCover]

private theorem toTorus_comp_mk_comp_actionAngleCover :
    toTorus p ∘ (mk (isLocalFrameOn_torusPeriodForm p) ∘ actionAngleCover (ι := ι) p) =
      torusCoverMap p := funext fun x ↦ by
  rw [comp_apply, comp_apply, toTorus_mk_actionAngleCover]
  funext i
  cases i <;> simp [torusCoverMap, anglesActionsEquiv_apply]

private theorem isLocalDiffeomorph_toTorus :
    IsLocalDiffeomorph ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
      (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) ∞ (toTorus (ι := ι) p) := fun z ↦ by
  obtain ⟨x, rfl⟩ := surjective_mk_comp_actionAngleCover p z
  have h := isLocalDiffeomorph_torusCoverMap p x
  rw [← toTorus_comp_mk_comp_actionAngleCover p] at h
  exact h.of_comp_right (isLocalDiffeomorph_mk_comp_actionAngleCover p x)

private theorem bijective_toTorus : Bijective (toTorus (ι := ι) p) := by
  refine ⟨fun z z' hzz' ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨⟨θ, I⟩, rfl⟩ := surjective_mk_comp_actionAngleCover p z
    obtain ⟨⟨θ', I'⟩, rfl⟩ := surjective_mk_comp_actionAngleCover p z'
    simp only [comp_apply, toTorus_mk_actionAngleCover] at hzz' ⊢
    have hθ : (fun j ↦ (θ j : AddCircle p)) = fun j ↦ (θ' j : AddCircle p) :=
      funext fun j ↦ congrFun hzz' (.inr j)
    have hI : (fun j ↦ ((-I j : ℝ) : AddCircle p)) = fun j ↦ ((-I' j : ℝ) : AddCircle p) :=
      funext fun j ↦ congrFun hzz' (.inl j)
    -- Actions with the same classes in the torus differ by `p ℤ^ι`.
    obtain ⟨-, m, hm⟩ :=
      (actionAngleCover_eq_actionAngleCover_iff p).1 (actionAngleCover_congr_coe p hI 0)
    have hII' : I = I' + fun j ↦ m j * p := by
      funext j
      have hj := congrFun hm j
      simp only [Pi.add_apply] at hj ⊢
      linarith
    rw [actionAngleCover_congr_coe p hθ, hII', mk_actionAngleCover_add]
  · choose t ht using fun i ↦ QuotientAddGroup.mk_surjective (y i)
    refine ⟨mk _ (actionAngleCover p (anglesActionsEquiv.symm t)), ?_⟩
    have h := congrFun (toTorus_comp_mk_comp_actionAngleCover (ι := ι) p)
      (anglesActionsEquiv.symm t)
    simp only [comp_apply, torusCoverMap, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.trans (funext ht)

/-! ### The diffeomorphism -/

/-- *The standard symplectic torus as a lattice quotient.* For the lattice $`\Lambda` spanned by the
period forms $`p \cdot d\varphi_j` of the torus $`T^n` = {lean}`ι → AddCircle p`, the diffeomorphism
$`T^* T^n / \Lambda \simeq (\iota \oplus \iota \to \operatorname{AddCircle}(p))` sends the class of
a covector $`\xi` with actions $`I(\xi)` to the angles $`\theta = [-I(\xi)]` and the base point
$`\varphi = \pi \xi`. It is symplectic for the standard form $`\sum_j d\theta_j \wedge d\varphi_j`
of the torus
({forward}`TauCeti.CotangentBundle.LatticeQuotient.mpullback_torusDiffeomorph_torusSymplecticForm`).
-/
def torusDiffeomorph :
    LatticeQuotient (torusPeriodForm p) (isLocalFrameOn_torusPeriodForm (ι := ι) p) ≃ₘ⟮
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ),
      ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)⟯ (ι ⊕ ι → AddCircle p) :=
  (isLocalDiffeomorph_toTorus p).diffeomorphOfBijective (bijective_toTorus p)

/-- The diffeomorphism is the comparison map {name}`toTorus`. -/
private theorem coe_torusDiffeomorph : ⇑(torusDiffeomorph (ι := ι) p) = toTorus p :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism sends the class of a covector $`\xi` to $`([-I(\xi)], \pi \xi)`. -/
@[simp]
theorem torusDiffeomorph_mk [DecidableEq ι]
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    torusDiffeomorph p (mk (isLocalFrameOn_torusPeriodForm p) z) =
      Sum.elim (fun j ↦ ((-torusActions p z j : ℝ) : AddCircle p)) z.proj := by
  rw [coe_torusDiffeomorph, toTorus_mk, toTorusCover_eq]

/-- The diffeomorphism sends the class of $`\kappa(\varphi, I) = \sum_j I_j \, d\varphi_j` to
$`([-I], [\varphi])`. -/
theorem torusDiffeomorph_mk_actionAngleCover (φ I : ι → ℝ) :
    torusDiffeomorph p (mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (φ, I))) =
      Sum.elim (fun j ↦ ((-I j : ℝ) : AddCircle p)) fun j ↦ (φ j : AddCircle p) := by
  rw [coe_torusDiffeomorph, toTorus_mk_actionAngleCover]

/-- The inverse diffeomorphism sends $`(\theta, \varphi)` to the class of the covector
$`-\sum_j \theta_j \, d\varphi_j` at $`[\varphi]`, with momenta $`p_{\varphi} = -\theta`. -/
theorem torusDiffeomorph_symm_apply (θ φ : ι → ℝ) :
    (torusDiffeomorph p).symm
        (Sum.elim (fun j ↦ (θ j : AddCircle p)) fun j ↦ (φ j : AddCircle p)) =
      mk (isLocalFrameOn_torusPeriodForm p) (actionAngleCover p (φ, -θ)) := by
  have h := torusDiffeomorph_mk_actionAngleCover p φ (-θ)
  simp only [Pi.neg_apply, neg_neg] at h
  rw [← h, Diffeomorph.symm_apply_apply]

/-- *The diffeomorphism covers the identity of the base*: the $`\varphi`-coordinates of the image of
a class are its base point. -/
@[simp]
theorem torusDiffeomorph_apply_inr
    (z : LatticeQuotient (torusPeriodForm p) (isLocalFrameOn_torusPeriodForm (ι := ι) p)) (j : ι) :
    torusDiffeomorph p z (.inr j) = proj (isLocalFrameOn_torusPeriodForm p) z j := by
  classical
  obtain ⟨z, rfl⟩ := mk_surjective _ z
  simp

/-- *The comparison diffeomorphism is symplectic*: it pulls the standard symplectic form
$`\sum_j d\theta_j \wedge d\varphi_j` of {lean}`ι ⊕ ι → AddCircle p` back to the symplectic form of
$`T\cdot T^n / \Lambda` descended from the canonical form $`\omega = -d\lambda`. -/
theorem mpullback_torusDiffeomorph_torusSymplecticForm :
    SmoothForm.mpullback (torusDiffeomorph (ι := ι) p) (torusDiffeomorph p).contMDiff
        (torusSymplecticForm fun _ ↦ p) =
      symplecticForm (isLocalFrameOn_torusPeriodForm p) (isClosed_torusPeriodForm p) := by
  have hΨ := isLocalDiffeomorph_mk_comp_actionAngleCover (ι := ι) p
  -- Both forms pull back along the cover `(φ, I) ↦ [κ(φ, I)]` to `∑ j, dφ_j ∧ dI_j`.
  have key : SmoothForm.mpullback _ hΨ.contMDiff
      (SmoothForm.mpullback (torusDiffeomorph (ι := ι) p) (torusDiffeomorph (ι := ι) p).contMDiff
        (torusSymplecticForm fun _ ↦ p)) =
      SmoothForm.mpullback _ hΨ.contMDiff
        (symplecticForm (isLocalFrameOn_torusPeriodForm p) (isClosed_torusPeriodForm p)) := by
    rw [SmoothForm.mpullback_mpullback_of_comp_eq hΨ.contMDiff (torusDiffeomorph p).contMDiff
      contMDiff_id (isLocalDiffeomorph_torusCoverMap p).contMDiff
      (by rw [coe_torusDiffeomorph]; exact toTorus_comp_mk_comp_actionAngleCover p),
      SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_torusCoverMap_torusSymplecticForm,
      ← mpullback_mk_symplecticForm (isLocalFrameOn_torusPeriodForm p)
        (isClosed_torusPeriodForm p), SmoothForm.mpullback_mpullback]
  refine Subtype.ext (hΨ.mpullback_injective (by simp) (surjective_mk_comp_actionAngleCover p) ?_)
  rw [← SmoothForm.coe_mpullback _ hΨ.contMDiff, ← SmoothForm.coe_mpullback _ hΨ.contMDiff, key]

end LatticeQuotient

end CotangentBundle

/-! ### The fibration of the standard symplectic torus -/

open CotangentBundle LatticeQuotient

/-- *The standard symplectic torus fibres over its $`\varphi`-coordinates.* The projection
$`(\theta, \varphi) \mapsto \varphi` of {lean}`ι ⊕ ι → AddCircle p` onto {lean}`ι → AddCircle p` is
a regular Lagrangian torus fibration for the standard symplectic form
$`\sum_j d\theta_j \wedge d\varphi_j`. -/
theorem isLagrangianTorusFibration_torusSymplecticForm :
    (isSymplectic_torusSymplecticForm fun _ : ι ⊕ ι ↦ p).isNondegenerate.IsLagrangianTorusFibration
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) fun x j ↦ x (.inr j) := by
  have h := (isLagrangianTorusFibration_proj (isLocalFrameOn_torusPeriodForm p)
    (isClosed_torusPeriodForm p)).comp_diffeomorph
      (hσ := (isSymplectic_torusSymplecticForm _).isNondegenerate)
      (torusDiffeomorph (ι := ι) p).symm
      (SmoothForm.mpullback_symm_eq_of_mpullback_eq
        (mpullback_torusDiffeomorph_torusSymplecticForm p))
  have hπ : proj (isLocalFrameOn_torusPeriodForm p) ∘ (torusDiffeomorph (ι := ι) p).symm =
      fun x j ↦ x (.inr j) := funext fun x ↦ funext fun j ↦ by
    rw [comp_apply, ← torusDiffeomorph_apply_inr, Diffeomorph.apply_symm_apply]
  rwa [hπ] at h

/-- *Trivial linear monodromy.* The period lattice of the fibration
$`(\theta, \varphi) \mapsto \varphi` of the standard symplectic torus {lean}`ι ⊕ ι → AddCircle p` at
every point {lean}`b` is $`\bigoplus_j p \mathbb{Z} \, d\varphi_j`, spanned over $`\mathbb{Z}` by
the global closed coframe of the period forms $`p \cdot d\varphi_j`. -/
theorem periodLattice_torusSymplecticForm (b : ι → AddCircle p) :
    (isLagrangianTorusFibration_torusSymplecticForm (ι := ι) p).periodLattice
        (isSymplectic_torusSymplecticForm _).isClosed b =
      AddSubgroup.closure
        (range fun j ↦ (SmoothForm.degreeOneEquiv (torusPeriodForm p j) b : (ι → ℝ) →L[ℝ] ℝ)) := by
  have hπ : (fun x j ↦ x (.inr j)) ∘ torusDiffeomorph (ι := ι) p =
      proj (isLocalFrameOn_torusPeriodForm p) :=
    funext fun z ↦ funext fun j ↦ torusDiffeomorph_apply_inr p z j
  refine ((isLagrangianTorusFibration_proj (isLocalFrameOn_torusPeriodForm p)
    (isClosed_torusPeriodForm p)).periodLattice_eq_of_comp_eq
      (isSymplectic_symplecticForm (isLocalFrameOn_torusPeriodForm p)
        (isClosed_torusPeriodForm p)).isClosed
      (isSymplectic_torusSymplecticForm _).isClosed
      (torusDiffeomorph (ι := ι) p).contMDiff (mpullback_torusDiffeomorph_torusSymplecticForm p)
      (fun z ↦ ((torusDiffeomorph (ι := ι) p).isLocalDiffeomorph.isInvertible_mfderiv (by simp)
        z).surjective) hπ (isLagrangianTorusFibration_torusSymplecticForm p)
      (torusDiffeomorph (ι := ι) p).injective.injOn).trans ?_
  exact periodLattice_eq_closure (isLocalFrameOn_torusPeriodForm p) (isClosed_torusPeriodForm p) b

/-- *A Lagrangian section.* The section $`\varphi \mapsto (0, \varphi)` of the fibration
$`(\theta, \varphi) \mapsto \varphi` of the standard symplectic torus is a Lagrangian map. -/
theorem isLagrangianMap_torusSymplecticForm_sumElim_zero :
    (isSymplectic_torusSymplecticForm fun _ : ι ⊕ ι ↦ p).isNondegenerate.IsLagrangianMap
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) fun φ : ι → AddCircle p ↦ Sum.elim 0 φ := by
  classical
  -- The section is the image of the zero section of `T*Tⁿ / Λ`, which is Lagrangian.
  have hsec : (fun φ : ι → AddCircle p ↦ Sum.elim (0 : ι → AddCircle p) φ) =
      torusDiffeomorph (ι := ι) p ∘
      fun φ ↦ mk (isLocalFrameOn_torusPeriodForm p) (TotalSpace.mk' ((ι → ℝ) →L[ℝ] ℝ) φ
        (SmoothForm.degreeOneEquiv 0 φ)) := by
    funext φ
    rw [comp_apply, torusDiffeomorph_mk]
    congr 1
    funext j
    have h0 : torusActions p (TotalSpace.mk' ((ι → ℝ) →L[ℝ] ℝ) φ
        (SmoothForm.degreeOneEquiv (0 : SmoothForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p) ℝ 1) φ)) j = 0 := by
      rw [torusActions_apply, map_zero]
      -- The zero section takes the zero covector at `φ`.
      exact zero_apply _
    rw [h0, neg_zero, AddCircle.coe_zero, Pi.zero_apply]
  rw [hsec, (isSymplectic_symplecticForm (isLocalFrameOn_torusPeriodForm p)
      (isClosed_torusPeriodForm p)).isNondegenerate.isLagrangianMap_diffeomorph_comp_iff
      (hσ₂ := (isSymplectic_torusSymplecticForm _).isNondegenerate)
      (torusDiffeomorph p) (mpullback_torusDiffeomorph_torusSymplecticForm p)]
  exact (isLagrangianMap_mk_comp_section_iff (isLocalFrameOn_torusPeriodForm p)
    (isClosed_torusPeriodForm p) 0).2 SmoothForm.isClosed_zero

/-- *Trivial Lagrangian class.* The Lagrangian class in $`H^1(T^n; Z^1/\Lambda)` of the fibration
$`(\theta, \varphi) \mapsto \varphi` of the standard symplectic torus vanishes: $`\theta = 0` is a
smooth Lagrangian section. -/
theorem lagrangianClass_torusSymplecticForm :
    (isLagrangianTorusFibration_torusSymplecticForm (ι := ι) p).lagrangianClass
      (isSymplectic_torusSymplecticForm _).isClosed = 0 :=
  ((isLagrangianTorusFibration_torusSymplecticForm p)
    |>.exists_isLagrangianMap_iff_lagrangianClass_eq_zero _).1
      ⟨fun φ ↦ Sum.elim 0 φ, contMDiff_const.sumElim_pi contMDiff_id, fun _ ↦ rfl,
        isLagrangianMap_torusSymplecticForm_sumElim_zero p⟩

/-- *No global action coordinates.* For $`n \ge 1`, no functions $`a_i` on $`T^n` =
{lean}`ι → AddCircle p` have differentials whose integer span contains the period lattice of the
fibration $`(\theta, \varphi) \mapsto \varphi` of the standard symplectic torus at every point. Its
action is the circle-valued $`\varphi`, whose period forms $`p \cdot d\varphi_j` are closed but not
exact. -/
theorem not_forall_periodLattice_le_closure_torusSymplecticForm [Nonempty ι]
    (a : (ι → AddCircle p) → ι → ℝ) :
    ¬ ∀ b, (isLagrangianTorusFibration_torusSymplecticForm (ι := ι) p).periodLattice
        (isSymplectic_torusSymplecticForm _).isClosed b ≤
      AddSubgroup.closure
        (range fun i ↦ mvfderiv (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun y ↦ a y i) b) :=
  (isLagrangianTorusFibration_torusSymplecticForm p)
    |>.not_forall_periodLattice_le_closure_of_compactSpace _ (by simp)

/-- *Trivial linear monodromy.* The linear monodromy of the period lattice of the fibration
$`(\theta, \varphi) \mapsto \varphi` of the standard symplectic torus is trivial at every point: the
period lattice is spanned over $`\mathbb{Z}` by the global continuous coframe of the period forms
$`p \cdot d\varphi_j`. -/
theorem latticeMonodromyHom_torusSymplecticForm (x : ι → AddCircle p) :
    latticeMonodromyHom ((isLagrangianTorusFibration_torusSymplecticForm (ι := ι) p)
      |>.isCoveringMap_latticeProj_periodLattice (isSymplectic_torusSymplecticForm _).isClosed) x =
      1 :=
  latticeMonodromyHom_eq_one _
    (fun j ↦ (SmoothForm.degreeOneEquiv (torusPeriodForm p j)).contMDiff.continuous)
    (periodLattice_torusSymplecticForm p) x

/-- *Period exactness cannot be omitted from Duistermaat's criterion.* For $`n \ge 1`, the fibration
$`(\theta, \varphi) \mapsto \varphi` of the standard symplectic torus has trivial linear monodromy
({name}`TauCeti.latticeMonodromyHom_torusSymplecticForm`) and a vanishing Lagrangian class
({name}`TauCeti.lagrangianClass_torusSymplecticForm`), but for no period $`q > 0` of the angles is
there a local diffeomorphism $`\Phi : T^{2n} \to T^*(\iota \to \mathbb{R}/q\mathbb{Z})` with actions
$`a \circ \pi` pulled back from the base. So there are neither global action–angle coordinates nor
action–angle coordinates on $`T^n \times T^n`: the period forms $`p \cdot d\varphi_j` are closed but
not exact, and the base $`T^n` is compact. -/
theorem not_exists_actionAngle_torusSymplecticForm [DecidableEq ι] [Nonempty ι] (q : ℝ)
    [Fact (0 < q)] :
    ¬ ∃ (a : (ι → AddCircle p) → ι → ℝ)
      (Φ : (ι ⊕ ι → AddCircle p) →
        CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle q))
      (_ : IsLocalDiffeomorph (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      ∀ x, torusActions q (Φ x) = a fun j ↦ x (.inr j) := by
  have h := isLagrangianTorusFibration_torusSymplecticForm (ι := ι) p
  have hπ := h.isSubmersion.isOpenMap.isQuotientMap h.contMDiff.continuous h.surjective
  rintro ⟨a, Φ, hΦ, hΦa⟩
  exact hπ.not_exists_actionAngle_of_compactSpace q
    ⟨a, Φ, hΦ.contMDiff.continuous, hΦ.isOpenMap, hΦa⟩

end TauCeti
