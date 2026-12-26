/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.Algebra.Module.Submodule.ISupRange
import scripts.DocRoles

set_option doc.verso true

/-!
# Type-1 weight modules and integrable modules

Let $`M` be a module over $`U = \operatorname{QuantizedEnvelopingAlgebra}(D, q)` (and over $`K`,
compatibly). For a weight $`\lambda \in X`, the type-1 weight space $`M_\lambda` consists of the
vectors on which every $`K_y` acts by $`q^{\langle \lambda, y\rangle}`. A _type-1 weight module_ is
spanned by its weight spaces; it is _integrable_ when, in addition, every $`E_i` and every $`F_i`
acts locally nilpotently; and it lies in Kashiwara's category $`O_{\mathrm{int}}` when, in addition,
every vector is killed by all words of some fixed length in the $`E_i`.

The raising operator $`E_i` maps $`M_\lambda` to $`M_{\lambda+\alpha_i}` and $`F_i` maps
$`M_\lambda` to $`M_{\lambda-\alpha_i}`. For a generic parameter $`q` (nonzero and not a root of
unity) the sum of the weight spaces is direct, because the pairing is perfect, so distinct weights
give distinct characters $`y \mapsto q^{\langle \lambda, y\rangle}` of $`Y`. For every $`q`, the
type-1 weight spaces are joint eigenspaces of the $`K_y`, so a $`U`-submodule meets the sum of the
weight spaces in the sum of its intersections with them; in particular every $`U`-submodule of a
type-1 weight module is again one. Images and sums of images of type-1 weight modules, integrable
modules and modules in $`O_{\mathrm{int}}` under $`U`-linear maps are again of the same kind; in
particular the three classes are closed under quotients and direct sums, and under submodules.

## Main definitions

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.weightSpace`: the type-1 weight space $`M_\lambda`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule`: $`M` is the sum of its
  $`M_\lambda`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable`: a type-1 weight module on which every
  $`E_i` and $`F_i` acts locally nilpotently.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.InOint`: an integrable module in which every vector
  is killed by all words of some length in the $`E_i`.

## Main results

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.isTypeOneWeightModule_iff`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.isIntegrable_iff`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.inOint_iff`: the defining properties, with the
  constructors
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.mk)}`IsIntegrable.mk`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.InOint.mk)}`InOint.mk` and projections such
  as
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.exists_pow_e_smul_eq_zero)}`IsIntegrable.exists_pow_e_smul_eq_zero`
  and
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_list_prod_e_smul_eq_zero)}`InOint.exists_list_prod_e_smul_eq_zero`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.e_smul_mem_weightSpace`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.f_smul_mem_weightSpace`:
  $`E_i M_\lambda \subseteq M_{\lambda+\alpha_i}` and
  $`F_i M_\lambda \subseteq M_{\lambda-\alpha_i}`, with the powers
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.e_pow_smul_mem_weightSpace)}`e_pow_smul_mem_weightSpace`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.f_pow_smul_mem_weightSpace)}`f_pow_smul_mem_weightSpace`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.e_smul_f_smul_of_mem_weightSpace`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.e_smul_f_pow_succ_smul`: $`E_iF_i` and
  $`E_iF_i^{n+1}` on $`M_\lambda`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.iSupIndep_weightSpace`: for generic $`q` the weight
  spaces are independent.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.inf_iSup_weightSpace`: a $`U`-submodule meets
  $`\bigsqcup_\lambda M_\lambda` in $`\bigsqcup_\lambda (S \sqcap M_\lambda)`, for every $`q`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.of_iSup_range`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.of_iSup_range`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.InOint.of_iSup_range`: closure under sums of images
  of $`U`-linear maps, with the special cases
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.of_surjective)}`IsTypeOneWeightModule.of_surjective`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.of_surjective)}`IsIntegrable.of_surjective`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.InOint.of_surjective)}`InOint.of_surjective`
  (quotients) and
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.directSum)}`IsTypeOneWeightModule.directSum`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.directSum)}`IsIntegrable.directSum`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.InOint.directSum)}`InOint.directSum`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.submodule`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.submodule`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.InOint.submodule`: closure under submodules.

## References

* M. Kashiwara, _On crystal bases_, CMS Conf. Proc. 16 (1995), 155–197.
* M. Kashiwara, _Global crystal bases of quantum groups_, Duke Math. J. 69 (1993), 455–485.
-/

public section

open Module DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

section Defs

variable (M : Type*) [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]


/-- The *type-1 weight space* $`M_\lambda`: the vectors on which every $`K_y` acts by
$`q^{\langle \lambda, y\rangle}`. -/
def weightSpace (lam : X) : Submodule K M where
  carrier := {m | ∀ y, k D q y • m = q ^ D.pairing lam y • m}
  add_mem' {a b} ha hb y := by rw [smul_add, smul_add, ha y, hb y]
  zero_mem' y := by rw [smul_zero, smul_zero]
  smul_mem' c m hm y := by rw [smul_comm, hm y, smul_comm]

/-- A *type-1 weight module*: the type-1 weight spaces span {lean}`M`. -/
def IsTypeOneWeightModule : Prop := ⨆ lam : X, weightSpace D q M lam = ⊤

/-- An *integrable module* (Kashiwara 1993): a type-1 weight module on which every $`E_i`
and every $`F_i` acts locally nilpotently. -/
def IsIntegrable : Prop :=
  IsTypeOneWeightModule D q M ∧
    ∀ i (m : M), (∃ n : ℕ, e D q i ^ n • m = 0) ∧ ∃ n : ℕ, f D q i ^ n • m = 0

/-- Kashiwara's category *$`O_{\mathrm{int}}`* (Kashiwara 1995; Kashiwara 1993):
integrable modules in which every vector is killed by all words of some length in the $`E_i`.
Weight spaces may be infinite-dimensional. -/
def InOint : Prop :=
  IsIntegrable D q M ∧
    ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0

end Defs

variable {D q} {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- The defining property of $`M_\lambda`. -/
@[simp]
theorem mem_weightSpace {lam : X} {m : M} :
    m ∈ weightSpace D q M lam ↔ ∀ y, k D q y • m = q ^ D.pairing lam y • m :=
  Iff.rfl

/-- The defining property of a type-1 weight module. -/
theorem isTypeOneWeightModule_iff :
    IsTypeOneWeightModule D q M ↔ ⨆ lam : X, weightSpace D q M lam = ⊤ :=
  Iff.rfl

/-- The defining property of an integrable module. -/
theorem isIntegrable_iff : IsIntegrable D q M ↔ IsTypeOneWeightModule D q M ∧
    ∀ i (m : M), (∃ n : ℕ, e D q i ^ n • m = 0) ∧ ∃ n : ℕ, f D q i ^ n • m = 0 :=
  Iff.rfl

/-- The defining property of $`O_{\mathrm{int}}`. -/
theorem inOint_iff : InOint D q M ↔ IsIntegrable D q M ∧
    ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0 :=
  Iff.rfl

/-- A weight module on which every $`E_i` and $`F_i` acts locally nilpotently is integrable. -/
theorem IsIntegrable.mk (h : IsTypeOneWeightModule D q M)
    (he : ∀ i (m : M), ∃ n : ℕ, e D q i ^ n • m = 0)
    (hf : ∀ i (m : M), ∃ n : ℕ, f D q i ^ n • m = 0) : IsIntegrable D q M :=
  ⟨h, fun i m => ⟨he i m, hf i m⟩⟩

/-- An integrable module is a type-1 weight module. -/
theorem IsIntegrable.isTypeOneWeightModule (h : IsIntegrable D q M) :
    IsTypeOneWeightModule D q M :=
  h.1

/-- In an integrable module, $`E_i` acts locally nilpotently. -/
theorem IsIntegrable.exists_pow_e_smul_eq_zero (h : IsIntegrable D q M) (i : ι) (m : M) :
    ∃ n : ℕ, e D q i ^ n • m = 0 :=
  (h.2 i m).1

/-- In an integrable module, $`F_i` acts locally nilpotently. -/
theorem IsIntegrable.exists_pow_f_smul_eq_zero (h : IsIntegrable D q M) (i : ι) (m : M) :
    ∃ n : ℕ, f D q i ^ n • m = 0 :=
  (h.2 i m).2

/-- An integrable module in which every vector is killed by all words of some length in the
$`E_i` lies in $`O_{\mathrm{int}}`. -/
theorem InOint.mk (h : IsIntegrable D q M)
    (he : ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0) :
    InOint D q M :=
  ⟨h, he⟩

/-- A module in $`O_{\mathrm{int}}` is integrable. -/
theorem InOint.isIntegrable (h : InOint D q M) : IsIntegrable D q M :=
  h.1

/-- In a module in $`O_{\mathrm{int}}`, every vector is killed by all words of some length in the
$`E_i`. -/
theorem InOint.exists_list_prod_e_smul_eq_zero (h : InOint D q M) (m : M) :
    ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0 :=
  h.2 m

/-- $`E_i` raises weights by $`\alpha_i`: $`E_i M_\lambda \subseteq M_{\lambda+\alpha_i}`. -/
theorem e_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι) :
    e D q i • m ∈ weightSpace D q M (lam + D.root i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  intro y
  rw [← mul_smul, k_mul_e, smul_assoc, mul_smul, hm y, smul_comm (e D q i), smul_smul]
  simp [zpow_add₀ hq, mul_comm]

/-- $`F_i` lowers weights by $`\alpha_i`: $`F_i M_\lambda \subseteq M_{\lambda-\alpha_i}`. -/
theorem f_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι) :
    f D q i • m ∈ weightSpace D q M (lam - D.root i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  intro y
  rw [← mul_smul, k_mul_f, smul_assoc, mul_smul, hm y, smul_comm (f D q i), smul_smul]
  simp [zpow_sub₀ hq, div_eq_mul_inv, mul_comm]

/-- $`E_i^n` raises weights by $`n\alpha_i`. -/
theorem e_pow_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι)
    (n : ℕ) : e D q i ^ n • m ∈ weightSpace D q M (lam + n • D.root i) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ', mul_smul, succ_nsmul, ← add_assoc]
    exact e_smul_mem_weightSpace ih i

/-- $`F_i^n` lowers weights by $`n\alpha_i`. -/
theorem f_pow_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι)
    (n : ℕ) : f D q i ^ n • m ∈ weightSpace D q M (lam - n • D.root i) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ', mul_smul, succ_nsmul, ← sub_sub]
    exact f_smul_mem_weightSpace ih i

/-- $`K_i` acts on $`M_\lambda` by $`q_i^{\langle \lambda, h_i\rangle}`. -/
theorem simpleK_smul_of_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (i : ι) : simpleK D q i • m = (q ^ D.symmetrizer i) ^ D.pairing lam (D.coroot i) • m := by
  rw [simpleK_def, mem_weightSpace.mp hm, D.simpleTorus_def, map_nsmul, nsmul_eq_mul,
    ← zpow_natCast, ← zpow_mul]

/-- $`K_i^{-1}` acts on $`M_\lambda` by $`q_i^{-\langle \lambda, h_i\rangle}`. -/
theorem simpleKInv_smul_of_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (i : ι) :
    simpleKInv D q i • m = (q ^ D.symmetrizer i) ^ (-D.pairing lam (D.coroot i)) • m := by
  rw [simpleKInv_def, mem_weightSpace.mp hm, D.simpleTorus_def, map_neg, map_nsmul, nsmul_eq_mul,
    ← zpow_natCast, ← zpow_mul, mul_neg]

/-- On $`M_\lambda`, $`E_iF_i - F_iE_i` acts by the quantum integer
$`[\langle \lambda, h_i\rangle]_{q_i}`. -/
theorem e_smul_f_smul_of_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (i : ι) :
    e D q i • f D q i • m =
      f D q i • e D q i • m +
        quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i)) • m := by
  have h := congrArg (· • m) (e_mul_f_sub_f_mul_e_self D q i)
  simp only [sub_smul, mul_smul, smul_assoc, simpleK_smul_of_mem_weightSpace hm,
    simpleKInv_smul_of_mem_weightSpace hm] at h
  rw [← sub_eq_iff_eq_add', h, ← sub_smul, smul_smul, quantumInteger_def, div_eq_inv_mul]

/-- *The commutation of $`E_i` with $`F_i^{n+1}`* on $`M_\lambda`,
$`p = \langle \lambda, h_i\rangle`: $`E_i F_i^{n+1} m = F_i^{n+1} E_i m + [n + 1][p - n] F_i^n m`.
-/
theorem e_smul_f_pow_succ_smul {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι)
    (n : ℕ) :
    e D q i • f D q i ^ (n + 1) • m =
      f D q i ^ (n + 1) • e D q i • m +
        (quantumInteger (q ^ D.symmetrizer i) (n + 1) *
          quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - n)) •
          f D q i ^ n • m := by
  have h := congrArg (· • m) (e_mul_f_pow_succ_sub (D := D) (q := q) i n)
  simp only [sub_smul, mul_smul, smul_assoc, smul_sub, simpleK_smul_of_mem_weightSpace hm,
    simpleKInv_smul_of_mem_weightSpace hm] at h
  rw [← sub_eq_iff_eq_add', h]
  simp only [smul_comm (f D q i ^ n) (_ : K), smul_smul, ← sub_smul]
  congr 1
  rcases eq_or_ne (q ^ D.symmetrizer i) 0 with ht | ht
  · simp [ht, quantumInteger_def]
  rw [quantumInteger_def _ (_ - _), ← zpow_add₀ ht, ← zpow_add₀ ht, div_eq_mul_inv]
  ring_nf

omit [DecidableEq ι] in
/-- For a generic parameter {lean}`q`, distinct weights give distinct characters
$`y \mapsto q^{\langle \lambda, y\rangle}` of {lean}`Y`, since the pairing is perfect. -/
theorem injective_zpow_pairing (hq : IsGenericQuantumParameter q) :
    Function.Injective fun (lam : X) (y : Y) => q ^ D.pairing lam y := by
  intro a b hab
  refine (LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext fun y => ?_)
  exact hq.zpow_injective (congrFun hab y)

/-- The type-1 weight space $`M_\lambda` is the joint eigenspace of the operators $`K_y` with
eigenvalues $`q^{\langle \lambda, y\rangle}`. -/
theorem weightSpace_eq_iInf_eigenspace (lam : X) :
    weightSpace D q M lam =
      ⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (q ^ D.pairing lam y) := by
  ext m
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, DistribSMul.toLinearMap_apply,
    mem_weightSpace]

/-- For a generic parameter {lean}`q`, the type-1 weight spaces are independent: the sum
$`\bigsqcup_\lambda M_\lambda` is direct. -/
theorem iSupIndep_weightSpace (hq : IsGenericQuantumParameter q) :
    iSupIndep (weightSpace D q M) := by
  let g : Y → End K M := fun y => DistribSMul.toLinearMap K M (k D q y)
  have hcomm (y z : Y) : Commute (g y) (g z) := LinearMap.ext fun m => by
    simp [g, ← mul_smul, add_comm]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo g
    fun y z φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm z y) φ
  refine (hind.comp (injective_zpow_pairing (D := D) hq)).mono fun lam => ?_
  rw [weightSpace_eq_iInf_eigenspace, Function.comp_apply]
  exact iInf_mono fun y => Module.End.eigenspace_le_maxGenEigenspace

/-- A $`U`-submodule {lean}`S` meets the sum of the type-1 weight spaces in the sum of its
intersections with them, for every {lean}`q`. -/
theorem inf_iSup_weightSpace (S : Submodule (QuantizedEnvelopingAlgebra D q) M) :
    S.restrictScalars K ⊓ ⨆ lam, weightSpace D q M lam =
      ⨆ lam, S.restrictScalars K ⊓ weightSpace D q M lam := by
  simp_rw [weightSpace_eq_iInf_eigenspace]
  exact (S.restrictScalars K).inf_iSup_iInf_eigenspace (fun y _ hx => S.smul_mem (k D q y) hx)
    fun lam y => q ^ D.pairing lam y

/-! ### Closure properties -/

section Closure

variable {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-- A $`U`-linear map sends $`M_\lambda` into $`N_\lambda`. -/
theorem map_mem_weightSpace (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) : g m ∈ weightSpace D q N lam := fun y => by
  rw [← map_smul, hm y, g.map_smul_of_tower]

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- If every word of length {lean}`l` in the $`E_i` kills {lean}`m`, so does every longer word. -/
theorem list_prod_map_e_smul_eq_zero_of_le {m : M} {l : ℕ}
    (h : ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0) {w : List ι}
    (hw : l ≤ w.length) : (w.map (e D q)).prod • m = 0 := by
  rw [← List.take_append_drop (w.length - l) w, List.map_append, List.prod_append, mul_smul,
    h _ (by simp; omega), smul_zero]

variable {α : Type*} {P : α → Type*} [∀ a, AddCommGroup (P a)] [∀ a, Module K (P a)]
  [∀ a, Module (QuantizedEnvelopingAlgebra D q) (P a)]
  [∀ a, IsScalarTower K (QuantizedEnvelopingAlgebra D q) (P a)]
  (g : ∀ a, P a →ₗ[QuantizedEnvelopingAlgebra D q] M)

/-- A module spanned by the images of $`U`-linear maps out of type-1 weight modules is a type-1
weight module. -/
theorem IsTypeOneWeightModule.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, IsTypeOneWeightModule D q (P a)) : IsTypeOneWeightModule D q M := by
  refine Submodule.eq_top_iff'.mpr fun m => ?_
  induction m using iSup_range_induction g hg with
  | image a x =>
    induction x using iSup_range_induction (fun lam => (weightSpace D q (P a) lam).subtype)
      (by simpa only [Submodule.range_subtype] using isTypeOneWeightModule_iff.mp (hP a)) with
    | image lam x => exact Submodule.mem_iSup_of_mem lam (map_mem_weightSpace (g a) x.property)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy

/-- A module spanned by the images of $`U`-linear maps out of integrable modules is integrable. -/
theorem IsIntegrable.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, IsIntegrable D q (P a)) : IsIntegrable D q M :=
  .mk (.of_iSup_range g hg fun a => (hP a).isTypeOneWeightModule)
    (fun i => exists_pow_smul_eq_zero_of_iSup_range g hg fun a =>
      (hP a).exists_pow_e_smul_eq_zero i)
    (fun i => exists_pow_smul_eq_zero_of_iSup_range g hg fun a =>
      (hP a).exists_pow_f_smul_eq_zero i)

/-- A module spanned by the images of $`U`-linear maps out of modules in $`O_{\mathrm{int}}` lies in
$`O_{\mathrm{int}}`. -/
theorem InOint.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, InOint D q (P a)) : InOint D q M := by
  refine .mk (.of_iSup_range g hg fun a => (hP a).isIntegrable) fun m => ?_
  suffices ∃ l : ℕ, ∀ w : List ι, l ≤ w.length → (w.map (e D q)).prod • m = 0 from
    this.imp fun l h w hw => h w hw.ge
  induction m using iSup_range_induction g hg with
  | image a x =>
    obtain ⟨l, hl⟩ := (hP a).exists_list_prod_e_smul_eq_zero x
    exact ⟨l, fun w hw => by rw [← map_smul, list_prod_map_e_smul_eq_zero_of_le hl hw, map_zero]⟩
  | zero => exact ⟨0, fun w _ => smul_zero _⟩
  | add x y hx hy =>
    obtain ⟨l, hl⟩ := hx
    obtain ⟨l', hl'⟩ := hy
    exact ⟨l + l', fun w hw => by rw [smul_add, hl w (by omega), hl' w (by omega), add_zero]⟩

/-! #### Quotients, direct sums and submodules -/

/-- The target of a surjective $`U`-linear map out of a type-1 weight module (a quotient) is a
type-1 weight module. -/
theorem IsTypeOneWeightModule.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : IsTypeOneWeightModule D q N) :
    IsTypeOneWeightModule D q M :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- The target of a surjective $`U`-linear map out of an integrable module is integrable. -/
theorem IsIntegrable.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : IsIntegrable D q N) : IsIntegrable D q M :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- The target of a surjective $`U`-linear map out of a module in $`O_{\mathrm{int}}` lies in
$`O_{\mathrm{int}}`. -/
theorem InOint.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : InOint D q N) : InOint D q M :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- A direct sum of type-1 weight modules is a type-1 weight module. -/
theorem IsTypeOneWeightModule.directSum
    (h : ∀ a, IsTypeOneWeightModule D q (P a)) : IsTypeOneWeightModule D q (⨁ a, P a) :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- A direct sum of integrable modules is integrable. -/
theorem IsIntegrable.directSum (h : ∀ a, IsIntegrable D q (P a)) :
    IsIntegrable D q (⨁ a, P a) :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- A direct sum of modules in $`O_{\mathrm{int}}` lies in $`O_{\mathrm{int}}`. -/
theorem InOint.directSum (h : ∀ a, InOint D q (P a)) :
    InOint D q (⨁ a, P a) :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- A $`U`-submodule of a type-1 weight module is a type-1 weight module. -/
theorem IsTypeOneWeightModule.submodule (h : IsTypeOneWeightModule D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : IsTypeOneWeightModule D q S := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  have hx : (x : M) ∈ ⨆ lam, S.restrictScalars K ⊓ weightSpace D q M lam := by
    rw [← inf_iSup_weightSpace, isTypeOneWeightModule_iff.mp h, inf_top_eq]
    exact x.property
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  have hx' : x = c.sum fun lam _ => (⟨c lam, (hc lam).1⟩ : S) := by
    classical
    refine Subtype.ext ?_
    rw [← hsum, Finsupp.sum, Finsupp.sum, Submodule.coe_sum]
  rw [hx']
  exact Submodule.sum_mem _ fun lam _ =>
    Submodule.mem_iSup_of_mem lam fun y => Subtype.ext ((hc lam).2 y)

/-- A $`U`-submodule of an integrable module is integrable. -/
theorem IsIntegrable.submodule (h : IsIntegrable D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : IsIntegrable D q S := by
  refine .mk (h.isTypeOneWeightModule.submodule S) (fun i x => ?_) fun i x => ?_
  · obtain ⟨n, hn⟩ := h.exists_pow_e_smul_eq_zero i x
    exact ⟨n, Subtype.ext hn⟩
  · obtain ⟨n, hn⟩ := h.exists_pow_f_smul_eq_zero i x
    exact ⟨n, Subtype.ext hn⟩

/-- A $`U`-submodule of a module in $`O_{\mathrm{int}}` lies in $`O_{\mathrm{int}}`. -/
theorem InOint.submodule (h : InOint D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : InOint D q S := by
  refine .mk (h.isIntegrable.submodule S) fun x => ?_
  obtain ⟨l, hl⟩ := h.exists_list_prod_e_smul_eq_zero x
  exact ⟨l, fun w hw => Subtype.ext (hl w hw)⟩

end Closure

end TauCeti.QuantizedEnvelopingAlgebra
