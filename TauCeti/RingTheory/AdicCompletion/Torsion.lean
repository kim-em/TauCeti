/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.RingTheory.AdicCompletion.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The completion action on ideal-power-torsion modules

An $`R`-module in which every element is killed by a power of $`I` has a canonical action of
$`\operatorname{AdicCompletion}(I, R)`. On an element killed by $`I^n`, a completed scalar acts
through its residue modulo $`I^n`. The hypothesis is membership of every element in
{name}`Ideal.primaryComponent` of $`M` with respect to $`I`. No finite generation or Noetherian
hypothesis is needed.

{forward}`TauCeti.AdicCompletion.torsionModule` constructs this module structure. The residue
formula {forward}`AdicCompletion.torsion_smul_eq` characterizes its action. Every $`R`-linear map
between such modules is linear for these completion actions, and restriction of scalars recovers the
original action of $`R`.

When $`I` is finitely generated, the same residue formula
({forward}`AdicCompletion.smul_eq_of_mem_torsionBySet`) holds for any
$`\operatorname{AdicCompletion}(I, R)`-module structure extending the $`R`-action on an
$`I`-power-torsion module. Consequently, the $`R`-submodules and
$`\operatorname{AdicCompletion}(I, R)`-submodules coincide
({forward}`TauCeti.AdicCompletion.submoduleOrderIsoOfPrimaryComponent`), preserving Artinianness and
Noetherianness, and every $`R`-linear map out of such a module is automatically completion-linear
({forward}`TauCeti.AdicCompletion.restrictScalarsEquivOfPrimaryComponent`).

For a finite $`R`-module $`N`, {forward}`TauCeti.AdicCompletion.torsionLiftEquiv` identifies
$`R`-linear maps $`N \to M` with completion-linear maps
$`\operatorname{AdicCompletion}(I, N) \to M`; its inverse is restriction along
{name}`AdicCompletion.of`. This is the completion adjunction
$`\operatorname{Hom}_{\hat{R}}(\hat{N}, E) \simeq \operatorname{Hom}_R(N, E)` used in Matlis
duality, for $`E` an injective hull of the residue field of a Noetherian local ring. No Noetherian
hypothesis is needed: the extension of a linear map evaluates a completed element through its
residue modulo a power of $`I` that kills the values of the map.

The construction uses the compatible residues of Mathlib's {name}`AdicCompletion`, formalized by
Judith Ludwig and Christian Merten, and the quotient actions on {name}`Submodule.torsionBySet`.
For its role in Matlis duality, see the Stacks Project,
Section 47.7, Tag 08Z1, and Remark 47.7.9.
-/

public section

noncomputable section

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private def torsionActionAt (a : AdicCompletion I R) {n : ℕ} {x : M}
    (hx : x ∈ Submodule.torsionBySet R M ↑(I ^ n)) : M :=
  ↑(evalₐ I n a • (⟨x, hx⟩ : Submodule.torsionBySet R M ↑(I ^ n)))

private theorem torsionActionAt_eq {a : AdicCompletion I R} {x : M} {n : ℕ} {r : R}
    (hx : x ∈ Submodule.torsionBySet R M ↑(I ^ n))
    (ha : evalₐ I n a = Ideal.Quotient.mk (I ^ n) r) :
    torsionActionAt a hx = r • x := by
  simp only [torsionActionAt, ha, Submodule.torsionBySet.mk_smul, Submodule.coe_smul_of_tower]

private theorem torsionActionAt_mono (a : AdicCompletion I R) {x : M} {n m : ℕ}
    (h : n ≤ m) (hx : x ∈ Submodule.torsionBySet R M ↑(I ^ n))
    (hy : x ∈ Submodule.torsionBySet R M ↑(I ^ m)) :
    torsionActionAt a hx = torsionActionAt a hy := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I m a)
  have hn : evalₐ I n a = Ideal.Quotient.mk (I ^ n) r := by
    rw [← factor_evalₐ h a, ← hr, Ideal.Quotient.factor_mk]
  rw [torsionActionAt_eq hx hn, torsionActionAt_eq hy hr.symm]

variable (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I)

private def torsionAction (a : AdicCompletion I R) (x : M) : M :=
  torsionActionAt a ((Ideal.primaryComponent_mem M I x).mp (hM x)).choose_spec

private theorem torsionAction_eq (a : AdicCompletion I R) {x : M} {n : ℕ}
    (hx : x ∈ Submodule.torsionBySet R M ↑(I ^ n)) :
    torsionAction hM a x = torsionActionAt a hx := by
  let h := (Ideal.primaryComponent_mem M I x).mp (hM x)
  let k := max n h.choose
  have hk : x ∈ Submodule.torsionBySet R M ↑(I ^ k) :=
    Submodule.torsionBySet_le_torsionBySet_pow _ _ (Nat.le_max_left _ _) I hx
  have hchosen : x ∈ Submodule.torsionBySet R M ↑(I ^ h.choose) := h.choose_spec
  exact (torsionActionAt_mono a (Nat.le_max_right _ _) hchosen hk).trans
    (torsionActionAt_mono a (Nat.le_max_left _ _) hx hk).symm

end AdicCompletion

namespace TauCeti.AdicCompletion

open _root_.AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I)

/-- The canonical module structure over the completion on a module whose elements are each
annihilated by a power of {lean}`I`. Use it with
{tactic}`letI := TauCeti.AdicCompletion.torsionModule hM`. -/
@[instance_reducible]
def torsionModule : Module (AdicCompletion I R) M where
  smul := torsionAction hM
  one_smul x := by
    -- The structure field uses the scalar operation being constructed.
    change torsionAction hM 1 x = x
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I x).mp (hM x)
    rw [torsionAction_eq hM 1 hn]
    simp [torsionActionAt]
  mul_smul a b x := by
    -- Expand the scalar operation of this structure before applying its residue formula.
    change torsionAction hM (a * b) x = torsionAction hM a (torsionAction hM b x)
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I x).mp (hM x)
    have hb : torsionAction hM b x ∈ Submodule.torsionBySet R M ↑(I ^ n) := by
      rw [torsionAction_eq hM b hn]
      exact (evalₐ I n b • (⟨x, hn⟩ : Submodule.torsionBySet R M ↑(I ^ n))).property
    rw [torsionAction_eq hM (a * b) hn, torsionAction_eq hM a hb]
    have hinner : (⟨torsionAction hM b x, hb⟩ : Submodule.torsionBySet R M ↑(I ^ n)) =
        evalₐ I n b • (⟨x, hn⟩ : Submodule.torsionBySet R M ↑(I ^ n)) :=
      Subtype.ext (torsionAction_eq hM b hn)
    simp only [torsionActionAt, map_mul, mul_smul, hinner]
  smul_zero a := by
    -- The scalar operation is the action defined above.
    change torsionAction hM a 0 = 0
    rw [torsionAction_eq hM a (Submodule.zero_mem (Submodule.torsionBySet R M ↑(I ^ 0)))]
    simp only [torsionActionAt, (Submodule.mk_eq_zero _ _).mpr rfl, smul_zero,
      Submodule.coe_zero]
  smul_add a x y := by
    -- Expand the scalar operation of this structure before applying its residue formula.
    change torsionAction hM a (x + y) = torsionAction hM a x + torsionAction hM a y
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I x).mp (hM x)
    obtain ⟨m, hm⟩ := (Ideal.primaryComponent_mem M I y).mp (hM y)
    have hx : x ∈ Submodule.torsionBySet R M ↑(I ^ (max n m)) :=
      Submodule.torsionBySet_le_torsionBySet_pow _ _ (Nat.le_max_left _ _) I hn
    have hy : y ∈ Submodule.torsionBySet R M ↑(I ^ (max n m)) :=
      Submodule.torsionBySet_le_torsionBySet_pow _ _ (Nat.le_max_right _ _) I hm
    rw [torsionAction_eq hM a (Submodule.add_mem _ hx hy), torsionAction_eq hM a hx,
      torsionAction_eq hM a hy]
    have hxy : (⟨x + y, Submodule.add_mem _ hx hy⟩ :
        Submodule.torsionBySet R M ↑(I ^ (max n m))) = ⟨x, hx⟩ + ⟨y, hy⟩ :=
      Subtype.ext (by simp only [Submodule.coe_add])
    simp only [torsionActionAt, hxy, smul_add, Submodule.coe_add]
  add_smul a b x := by
    -- Expand the scalar operation of this structure before applying its residue formula.
    change torsionAction hM (a + b) x = torsionAction hM a x + torsionAction hM b x
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I x).mp (hM x)
    rw [torsionAction_eq hM (a + b) hn, torsionAction_eq hM a hn, torsionAction_eq hM b hn]
    simp [torsionActionAt, add_smul]
  zero_smul x := by
    -- The structure field uses the scalar operation being constructed.
    change torsionAction hM 0 x = 0
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I x).mp (hM x)
    rw [torsionAction_eq hM 0 hn]
    simp [torsionActionAt]

end TauCeti.AdicCompletion

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A completed scalar acts on an element killed by $`I^n` through its residue modulo
$`I^n`. This formula permits any representative of the residue. -/
theorem torsion_smul_eq (a : AdicCompletion I R)
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I) (x : M) {n : ℕ} (r : R)
    (hx : x ∈ Submodule.torsionBySet R M ↑(I ^ n))
    (ha : evalₐ I n a = Ideal.Quotient.mk (I ^ n) r) :
    letI := TauCeti.AdicCompletion.torsionModule hM
    a • x = r • x := by
  exact (torsionAction_eq hM a hx).trans (torsionActionAt_eq hx ha)

end AdicCompletion

namespace TauCeti.AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I)

/-- The canonical completion action extends the scalar tower from {lean}`R`. -/
instance torsionModule_isScalarTower :
    letI := torsionModule hM
    IsScalarTower R (AdicCompletion I R) M := by
  let := torsionModule hM
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I x).mp (hM x)
  exact _root_.AdicCompletion.torsion_smul_eq _ hM x r hn
    (_root_.AdicCompletion.evalₐ_of I n r)

end TauCeti.AdicCompletion

namespace LinearMap

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem map_adicCompletion_smul_of_eq [Module (AdicCompletion I R) M]
    [Module (AdicCompletion I R) N]
    (hM_smul : ∀ (a : AdicCompletion I R) (x : M) {n : ℕ} (r : R),
      x ∈ Submodule.torsionBySet R M ↑(I ^ n) →
      AdicCompletion.evalₐ I n a = Ideal.Quotient.mk (I ^ n) r → a • x = r • x)
    (hN_smul : ∀ (a : AdicCompletion I R) (y : N) {n : ℕ} (r : R),
      y ∈ Submodule.torsionBySet R N ↑(I ^ n) →
      AdicCompletion.evalₐ I n a = Ideal.Quotient.mk (I ^ n) r → a • y = r • y)
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I) (f : M →ₗ[R] N)
    (a : AdicCompletion I R) (x : M) : f (a • x) = a • f x := by
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I x).mp (hM x)
  have hfx : f x ∈ Submodule.torsionBySet R N ↑(I ^ n) := by
    rw [Submodule.mem_torsionBySet_iff] at hn ⊢
    intro r
    rw [← f.map_smul, hn r, f.map_zero]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n a)
  rw [hM_smul a x r hn hr.symm, hN_smul a (f x) r hfx hr.symm, f.map_smul]

variable (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I)
variable (hN : ∀ y : N, y ∈ Ideal.primaryComponent N I)

/-- An {lean}`R`-linear map between ideal-power-torsion modules commutes with the canonical
completion actions. -/
@[simp]
theorem map_adicCompletion_smul (f : M →ₗ[R] N) (a : AdicCompletion I R) (x : M) :
    letI := TauCeti.AdicCompletion.torsionModule hM
    letI := TauCeti.AdicCompletion.torsionModule hN
    f (a • x) = a • f x :=
  letI := TauCeti.AdicCompletion.torsionModule hM
  letI := TauCeti.AdicCompletion.torsionModule hN
  map_adicCompletion_smul_of_eq
    (fun a x {_} r hx ha ↦ a.torsion_smul_eq hM x r hx ha)
    (fun a y {_} r hy ha ↦ a.torsion_smul_eq hN y r hy ha)
    hM f a x

end LinearMap

namespace TauCeti.AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I)
variable (hN : ∀ y : N, y ∈ Ideal.primaryComponent N I)

/-- Restriction of scalars identifies linear maps for the canonical completion actions with
{lean}`R`-linear maps between ideal-power-torsion modules. -/
def torsionRestrictScalarsEquiv :
    letI := TauCeti.AdicCompletion.torsionModule hM
    letI := TauCeti.AdicCompletion.torsionModule hN
    (M →ₗ[AdicCompletion I R] N) ≃ₗ[R] (M →ₗ[R] N) :=
  letI := TauCeti.AdicCompletion.torsionModule hM
  letI := TauCeti.AdicCompletion.torsionModule hN
  LinearMap.restrictScalarsEquivOfMapSmul R fun f ↦ f.map_adicCompletion_smul hM hN

/-- The comparison of Hom modules is restriction of scalars. -/
@[simp]
theorem torsionRestrictScalarsEquiv_apply
    (f : letI := TauCeti.AdicCompletion.torsionModule hM
         letI := TauCeti.AdicCompletion.torsionModule hN
         M →ₗ[AdicCompletion I R] N) (x : M) :
    torsionRestrictScalarsEquiv hM hN f x = f x := by
  let := TauCeti.AdicCompletion.torsionModule hM
  let := TauCeti.AdicCompletion.torsionModule hN
  exact congrArg (fun g : M →ₗ[R] N ↦ g x)
    (LinearMap.restrictScalarsEquivOfMapSmul_apply R
      (fun f ↦ f.map_adicCompletion_smul hM hN) f)

/-- Extending a linear map to the canonical completion actions preserves its values. -/
@[simp]
theorem torsionRestrictScalarsEquiv_symm_apply (f : M →ₗ[R] N) (x : M) :
    (torsionRestrictScalarsEquiv hM hN).symm f x = f x := by
  let := TauCeti.AdicCompletion.torsionModule hM
  let := TauCeti.AdicCompletion.torsionModule hN
  exact LinearMap.restrictScalarsEquivOfMapSmul_symm_apply R
    (fun f ↦ f.map_adicCompletion_smul hM hN) f x

open _root_.AdicCompletion

/-- The extension of {lean}`f` through the residues modulo $`I^n`, for {lean}`f` with values killed
by $`I^n`. -/
private def _root_.AdicCompletion.liftAt (f : N →ₗ[R] M) (n : ℕ)
    (hf : ∀ y, f y ∈ Submodule.torsionBySet R M ↑(I ^ n)) : AdicCompletion I N →ₗ[R] M :=
  (I ^ n • ⊤ : Submodule R N).liftQ f
    (Submodule.smul_le.mpr fun r hr y _ ↦ by
      simpa using (Submodule.mem_torsionBySet_iff _ _).mp (hf y) ⟨r, hr⟩) ∘ₗ
    eval I N n

private theorem _root_.AdicCompletion.liftAt_apply {f : N →ₗ[R] M} {n : ℕ}
    (hf : ∀ y, f y ∈ Submodule.torsionBySet R M ↑(I ^ n)) {x : AdicCompletion I N} {y : N}
    (hx : eval I N n x = Submodule.Quotient.mk y) : liftAt f n hf x = f y := by
  simp only [liftAt, LinearMap.comp_apply, hx, Submodule.liftQ_apply]

private theorem _root_.AdicCompletion.liftAt_smul {f : N →ₗ[R] M} {n : ℕ}
    (hf : ∀ y, f y ∈ Submodule.torsionBySet R M ↑(I ^ n)) (a : AdicCompletion I R)
    (x : AdicCompletion I N) :
    letI := torsionModule hM
    liftAt f n hf (a • x) = a • liftAt f n hf x := by
  let := torsionModule hM
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (eval I N n x)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I n a)
  have hax : eval I N n (a • x) = Submodule.Quotient.mk (r • y) := by
    rw [eval_apply, smul_eval, val_smul_eq_evalₐ_smul, ← eval_apply, ← hy, ← hr,
      Module.Quotient.mk_smul_mk]
  rw [liftAt_apply hf hax, liftAt_apply hf hy.symm, map_smul,
    a.torsion_smul_eq hM (f y) r (hf y) hr.symm]

/-- {name}`liftAt` as a linear map over the completion. -/
private def liftAtLinear {f : N →ₗ[R] M} {n : ℕ}
    (hf : ∀ y, f y ∈ Submodule.torsionBySet R M ↑(I ^ n)) :
    letI := torsionModule hM
    AdicCompletion I N →ₗ[AdicCompletion I R] M :=
  letI := torsionModule hM
  { liftAt f n hf with map_smul' := liftAt_smul hM hf }

private theorem liftAtLinear_apply {f : N →ₗ[R] M} {n : ℕ}
    (hf : ∀ y, f y ∈ Submodule.torsionBySet R M ↑(I ^ n)) {x : AdicCompletion I N} {y : N}
    (hx : eval I N n x = Submodule.Quotient.mk y) :
    letI := torsionModule hM
    liftAtLinear hM hf x = f y :=
  liftAt_apply hf hx

variable [Module.Finite R N]

/-- Two extensions through residues modulo different powers of {lean}`I` agree. -/
private theorem liftAtLinear_eq {f : N →ₗ[R] M} {m n : ℕ}
    (hm : ∀ y, f y ∈ Submodule.torsionBySet R M ↑(I ^ m))
    (hn : ∀ y, f y ∈ Submodule.torsionBySet R M ↑(I ^ n)) :
    letI := torsionModule hM
    liftAtLinear hM hm = liftAtLinear hM hn := by
  let := torsionModule hM
  refine linearMap_ext_of_finite I fun x ↦ ?_
  rw [liftAtLinear_apply hM hm (eval_of I N m x), liftAtLinear_apply hM hn (eval_of I N n x)]

/-- For a finite module {lean}`N` and a module {lean}`M` whose elements are each killed by a power
of {lean}`I`, every {lean}`R`-linear map $`N \to M` extends uniquely to a linear map
{lean}`AdicCompletion I N → M` over the completion, for the canonical completion action on
{lean}`M`. The extension of $`f` evaluates a completed element through its residue modulo $`I^n`,
for any $`n` such that $`I^n` kills the values of $`f` ({forward}`torsionLiftEquiv_apply`). Neither
a Noetherian hypothesis nor completeness of {lean}`R` is needed. -/
def torsionLiftEquiv :
    letI := torsionModule hM
    (N →ₗ[R] M) ≃ₗ[AdicCompletion I R] (AdicCompletion I N →ₗ[AdicCompletion I R] M) := by
  let := torsionModule hM
  refine LinearEquiv.symm
    { toFun g := g.restrictScalars R ∘ₗ of I N
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      invFun f := liftAtLinear hM
        (I.exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent f fun _ ↦ hM _).choose_spec
      left_inv g := linearMap_ext_of_finite I fun x ↦ ?_
      right_inv f := LinearMap.ext fun x ↦ ?_ }
  · simpa using liftAtLinear_apply hM
      (I.exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent
        (g.restrictScalars R ∘ₗ of I N) fun _ ↦ hM _).choose_spec
      (eval_of I N _ x)
  · simpa using liftAtLinear_apply hM
      (I.exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent f fun _ ↦ hM _).choose_spec
      (eval_of I N _ x)

/-- The extension of {lean}`f` evaluates a completed element through any of its residues modulo a
power $`I^n` killing the values of {lean}`f`. -/
theorem torsionLiftEquiv_apply {f : N →ₗ[R] M} {n : ℕ}
    (hf : ∀ y, f y ∈ Submodule.torsionBySet R M ↑(I ^ n)) {x : AdicCompletion I N} {y : N}
    (hx : eval I N n x = Submodule.Quotient.mk y) : torsionLiftEquiv hM f x = f y := by
  -- `torsionLiftEquiv` is the inverse of a structure whose `invFun` is `liftAtLinear`.
  have h : torsionLiftEquiv hM f =
      liftAtLinear hM
        (I.exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent f fun _ ↦ hM _).choose_spec :=
      (rfl)
  rw [h, liftAtLinear_eq hM _ hf, liftAtLinear_apply hM hf hx]

/-- The extension of {lean}`f` agrees with {lean}`f` on the image of {lean}`N`. -/
@[simp]
theorem torsionLiftEquiv_apply_of (f : N →ₗ[R] M) (x : N) :
    torsionLiftEquiv hM f (of I N x) = f x :=
  torsionLiftEquiv_apply hM
    (I.exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent f fun _ ↦ hM _).choose_spec
    (eval_of I N _ x)

/-- The inverse of {name}`torsionLiftEquiv` restricts a linear map along {name}`AdicCompletion.of`.
-/
@[simp]
theorem torsionLiftEquiv_symm_apply
    (g : letI := torsionModule hM
         AdicCompletion I N →ₗ[AdicCompletion I R] M) (x : N) :
    (torsionLiftEquiv hM).symm g x = g (of I N x) := (rfl)

end TauCeti.AdicCompletion

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable [Module (AdicCompletion I R) M] [IsScalarTower R (AdicCompletion I R) M]

/-- Any {lean}`AdicCompletion I R`-module structure extending the {lean}`R`-action acts on an
element killed by $`I^n` via {lean}`r` whenever {lean}`a - algebraMap R (AdicCompletion I R) r` lies
in the image of $`I^n` under {name}`Ideal.map`. -/
theorem smul_eq_of_sub_mem_map_pow (a : AdicCompletion I R) {x : M} {n : ℕ} (r : R)
    (hx : x ∈ Submodule.torsionBySet R M ↑(I ^ n))
    (ha : a - algebraMap R (AdicCompletion I R) r ∈
      (I ^ n).map (algebraMap R (AdicCompletion I R))) :
    a • x = r • x := by
  have hzero : (a - algebraMap R (AdicCompletion I R) r) • x = 0 :=
    (Submodule.mem_torsionBySet_iff _ _).mp
      ((Submodule.mem_torsionBySet_map_iff (S := AdicCompletion I R) (I ^ n)).mpr hx) ⟨_, ha⟩
  rw [sub_smul, algebraMap_smul, sub_eq_zero] at hzero
  exact hzero

/-- For a finitely generated ideal {lean}`I`, any {lean}`AdicCompletion I R`-module structure
extending the {lean}`R`-action acts on an element killed by $`I^n` through its residue modulo
$`I^n`. -/
theorem smul_eq_of_mem_torsionBySet (a : AdicCompletion I R) (hI : I.FG) {x : M} {n : ℕ} (r : R)
    (hx : x ∈ Submodule.torsionBySet R M ↑(I ^ n))
    (ha : evalₐ I n a = Ideal.Quotient.mk (I ^ n) r) :
    a • x = r • x := by
  refine a.smul_eq_of_sub_mem_map_pow r hx ?_
  rw [← ker_evalₐ_eq_map_pow hI n, RingHom.mem_ker]
  simp [ha, algebraMap_apply, evalₐ_of]

end AdicCompletion

namespace LinearMap

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [Module (AdicCompletion I R) M] [IsScalarTower R (AdicCompletion I R) M]
variable [Module (AdicCompletion I R) N] [IsScalarTower R (AdicCompletion I R) N]

/-- For a finitely generated ideal {lean}`I`, every {lean}`R`-linear map out of an
{lean}`I`-power-torsion module automatically commutes with any compatible
{lean}`AdicCompletion I R`-actions on domain and codomain. -/
theorem map_adicCompletion_smul_of_fg (f : M →ₗ[R] N) (hI : I.FG)
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I) (a : AdicCompletion I R) (x : M) :
    f (a • x) = a • f x :=
  map_adicCompletion_smul_of_eq
    (fun a _ {_} r hx ha ↦ a.smul_eq_of_mem_torsionBySet hI r hx ha)
    (fun a _ {_} r hy ha ↦ a.smul_eq_of_mem_torsionBySet hI r hy ha)
    hM f a x

end LinearMap

namespace TauCeti.AdicCompletion

open _root_.AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [Module (_root_.AdicCompletion I R) M] [IsScalarTower R (_root_.AdicCompletion I R) M]

/-- For a finitely generated ideal {lean}`I` and an {lean}`I`-power-torsion module {lean}`M`
equipped with a compatible {lean}`AdicCompletion I R`-action, restriction of scalars identifies
completion-linear maps out of {lean}`M` with {lean}`R`-linear maps, as an
{lean}`AdicCompletion I R`-linear equivalence. -/
def restrictScalarsEquivOfPrimaryComponent (hI : I.FG)
    [Module (_root_.AdicCompletion I R) N] [IsScalarTower R (_root_.AdicCompletion I R) N]
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I) :
    (M →ₗ[_root_.AdicCompletion I R] N) ≃ₗ[_root_.AdicCompletion I R] (M →ₗ[R] N) :=
  LinearMap.restrictScalarsEquivOfMapSmul (_root_.AdicCompletion I R)
    fun f ↦ f.map_adicCompletion_smul_of_fg hI hM

/-- {name}`restrictScalarsEquivOfPrimaryComponent` is restriction of scalars. -/
@[simp]
theorem restrictScalarsEquivOfPrimaryComponent_apply (hI : I.FG)
    [Module (_root_.AdicCompletion I R) N] [IsScalarTower R (_root_.AdicCompletion I R) N]
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I)
    (f : M →ₗ[_root_.AdicCompletion I R] N) :
    restrictScalarsEquivOfPrimaryComponent hI hM f = f.restrictScalars R :=
  LinearMap.restrictScalarsEquivOfMapSmul_apply (_root_.AdicCompletion I R)
    (fun f ↦ f.map_adicCompletion_smul_of_fg hI hM) f

/-- The inverse of {name}`restrictScalarsEquivOfPrimaryComponent` preserves values. -/
@[simp]
theorem restrictScalarsEquivOfPrimaryComponent_symm_apply_apply (hI : I.FG)
    [Module (_root_.AdicCompletion I R) N] [IsScalarTower R (_root_.AdicCompletion I R) N]
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I)
    (f : M →ₗ[R] N) (x : M) :
    (restrictScalarsEquivOfPrimaryComponent hI hM).symm f x = f x :=
  LinearMap.restrictScalarsEquivOfMapSmul_symm_apply (_root_.AdicCompletion I R)
    (fun f ↦ f.map_adicCompletion_smul_of_fg hI hM) f x

/-- For a finitely generated ideal {lean}`I` and an {lean}`I`-power-torsion module {lean}`M`
equipped with a compatible {lean}`AdicCompletion I R`-action, the
{lean}`AdicCompletion I R`-submodules and {lean}`R`-submodules of {lean}`M` coincide. -/
def submoduleOrderIsoOfPrimaryComponent (hI : I.FG)
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I) :
    Submodule (_root_.AdicCompletion I R) M ≃o Submodule R M where
  toFun P := P.restrictScalars R
  invFun P :=
    { P with
      smul_mem' a x hx := by
        obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I x).mp (hM x)
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I n a)
        rw [a.smul_eq_of_mem_torsionBySet hI r hn hr.symm]
        exact P.smul_mem r hx }
  left_inv _ := Submodule.ext fun _ ↦ Iff.rfl
  right_inv _ := Submodule.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- {name}`submoduleOrderIsoOfPrimaryComponent` restricts scalars to {lean}`R`. -/
@[simp]
theorem submoduleOrderIsoOfPrimaryComponent_apply (hI : I.FG)
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I)
    (P : Submodule (_root_.AdicCompletion I R) M) :
    submoduleOrderIsoOfPrimaryComponent hI hM P = P.restrictScalars R := (rfl)

/-- An element belongs to the completion-submodule corresponding to {lean}`P` iff it belongs to
{lean}`P`. -/
@[simp]
theorem mem_submoduleOrderIsoOfPrimaryComponent_symm (hI : I.FG)
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I) (P : Submodule R M) (x : M) :
    x ∈ (submoduleOrderIsoOfPrimaryComponent hI hM).symm P ↔ x ∈ P := Iff.rfl

/-- For a finitely generated ideal {lean}`I` and an {lean}`I`-power-torsion module {lean}`M` with a
compatible completion action, {lean}`M` is Artinian over {lean}`AdicCompletion I R` iff it is
Artinian over {lean}`R`. -/
theorem isArtinian_iff_of_primaryComponent (hI : I.FG)
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I) :
    IsArtinian (_root_.AdicCompletion I R) M ↔ IsArtinian R M :=
  let e := submoduleOrderIsoOfPrimaryComponent hI hM
  ⟨fun _ ↦ e.symm.strictMono.wellFoundedLT, fun _ ↦ e.strictMono.wellFoundedLT⟩

/-- For a finitely generated ideal {lean}`I` and an {lean}`I`-power-torsion module {lean}`M` with a
compatible completion action, {lean}`M` is Noetherian over {lean}`AdicCompletion I R` iff it is
Noetherian over {lean}`R`. -/
theorem isNoetherian_iff_of_primaryComponent (hI : I.FG)
    (hM : ∀ x : M, x ∈ Ideal.primaryComponent M I) :
    IsNoetherian (_root_.AdicCompletion I R) M ↔ IsNoetherian R M := by
  let e := submoduleOrderIsoOfPrimaryComponent hI hM
  rw [isNoetherian_iff, isNoetherian_iff]
  exact ⟨fun _ ↦ e.symm.strictMono.wellFoundedGT, fun _ ↦ e.strictMono.wellFoundedGT⟩

end TauCeti.AdicCompletion
