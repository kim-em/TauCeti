/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Diffeomorphisms of finite products of manifolds

This file constructs canonical $`C^n` diffeomorphisms of finite products $`\prod_{i} M(i)` of
charted spaces, modelled on {name}`ModelWithCorners.pi` applied to $`I`:

* {forward}`Diffeomorph.piUnique` identifies a finite product indexed by a {name}`Unique` type with
  its single factor $`M(\operatorname{default})`, the smooth counterpart of {name}`Equiv.piUnique`
  and {name}`Homeomorph.piUnique`;
* {forward}`Diffeomorph.piSnoc` appends a last factor via {name}`Fin.snoc`, identifying
  $`\left(\prod_{i : \operatorname{Fin}(m)} M(\operatorname{Fin.castSucc}(i))\right)
  \times M(\operatorname{Fin.last}(m))` with $`\prod_{i : \operatorname{Fin}(m + 1)} M(i)`, the
  smooth counterpart of {name}`Fin.snocEquiv` (composed with {name}`Equiv.prodComm`);
* {forward}`Diffeomorph.mfderiv_piSnoc_apply` computes the differential of
  {forward}`Diffeomorph.piSnoc` on tangent vectors as {name}`Fin.snoc`, using
  {name}`TauCeti.mfderiv_pi`;
* {forward}`Diffeomorph.piCons` prepends a first factor via {name}`Fin.cons`, identifying
  $`M(0) \times \prod_{i : \operatorname{Fin}(m)} M(\operatorname{Fin.succ}(i))` with
  $`\prod_{i : \operatorname{Fin}(m + 1)} M(i)`, the smooth counterpart of {name}`Fin.consEquiv`;
  its inverse $`g \mapsto (g(0), \operatorname{Fin.tail}(g))` splits off the first factor, and its
  differential acts on tangent vectors by {name}`Fin.cons`
  ({forward}`Diffeomorph.mfderiv_piCons_apply`);
* {forward}`Diffeomorph.piAddCases` concatenates two blocks of factors via {name}`Fin.addCases`,
  identifying $`\left(\prod_{i : \operatorname{Fin}(m)} M(\operatorname{Fin.castAdd}(k, i))\right)
  \times \left(\prod_{j : \operatorname{Fin}(k)} M(\operatorname{Fin.natAdd}(m, j))\right)` with
  $`\prod_{i : \operatorname{Fin}(m + k)} M(i)`, the dependent smooth counterpart of
  {name}`Fin.appendEquiv`; its differential acts on tangent vectors by {name}`Fin.addCases`
  ({forward}`Diffeomorph.mfderiv_piAddCases_apply`);
* {forward}`Diffeomorph.piCongrLeft` reindexes the factors along an equivalence
  $`e : \iota \simeq \iota'`, identifying $`\prod_{i} M(e(i))` with $`\prod_{j} M(j)`, the smooth
  counterpart of {name}`Equiv.piCongrLeft`;
* {forward}`Diffeomorph.piCongrRight` applies a family of diffeomorphisms $`M i \simeq M' i`
  coordinatewise, identifying $`\prod_{i} M(i)` with $`\prod_{i} M'(i)`, the smooth counterpart of
  {name}`Equiv.piCongrRight`.

## Main definitions

* {forward}`Diffeomorph.piUnique`: canonical diffeomorphism
  $`\left(\prod_{i} M(i)\right) \simeq_{\mathrm{m}}^{n} M(\operatorname{default})` for
  {forward_lean}`[Unique ι]`.
* {forward}`Diffeomorph.piSnoc`: canonical diffeomorphism
  $`\left(\left(\prod_{i : \operatorname{Fin}(m)} M(\operatorname{Fin.castSucc}(i))\right)
  \times M(\operatorname{Fin.last}(m))\right)
  \simeq_{\mathrm{m}}^{n} \prod_{i : \operatorname{Fin}(m + 1)} M(i)`.
* {forward}`Diffeomorph.piCons`: canonical diffeomorphism
  $`\left(M(0) \times \prod_{i : \operatorname{Fin}(m)} M(\operatorname{Fin.succ}(i))\right)
  \simeq_{\mathrm{m}}^{n} \prod_{i : \operatorname{Fin}(m + 1)} M(i)`.
* {forward}`Diffeomorph.piAddCases`: canonical diffeomorphism
  $`\left(\left(\prod_{i : \operatorname{Fin}(m)} M(\operatorname{Fin.castAdd}(k, i))\right)
  \times \left(\prod_{j : \operatorname{Fin}(k)} M(\operatorname{Fin.natAdd}(m, j))\right)\right)
  \simeq_{\mathrm{m}}^{n} \prod_{i : \operatorname{Fin}(m + k)} M(i)`.
* {forward}`Diffeomorph.piCongrLeft`: canonical diffeomorphism
  $`\left(\prod_{i} M(e(i))\right) \simeq_{\mathrm{m}}^{n} \left(\prod_{j} M(j)\right)` for
  $`e : \iota \simeq \iota'`.
* {forward}`Diffeomorph.piCongrRight`: the diffeomorphism
  $`\left(\prod_{i} M(i)\right) \simeq_{\mathrm{m}}^{n} \left(\prod_{i} M'(i)\right)` induced by
  diffeomorphisms $`M(i) \simeq_{\mathrm{m}}^{n} M'(i)`.

## Main results

* {forward}`Diffeomorph.mfderiv_piSnoc_apply`: the differential of {forward}`Diffeomorph.piSnoc`
  acts by {name}`Fin.snoc` on tangent vectors.
* {forward}`Diffeomorph.mfderiv_piCons_apply`: the differential of {forward}`Diffeomorph.piCons`
  acts by {name}`Fin.cons` on tangent vectors.
* {forward}`Diffeomorph.mfderiv_piAddCases_apply`: the differential of
  {forward}`Diffeomorph.piAddCases` acts by {name}`Fin.addCases` on tangent vectors.
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section PiUnique

variable {ι : Type*} [Fintype ι] [Unique ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)] (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (M : ι → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  (n : ℕ∞ω)

/-- A finite product of charted spaces indexed by a {name}`Unique` type is $`C^n` diffeomorphic to
its single factor {lean}`M default`. This is the smooth counterpart of {name}`Equiv.piUnique` and
{name}`Homeomorph.piUnique`. -/
def piUnique : (∀ i, M i) ≃ₘ^n⟮ModelWithCorners.pi I, I default⟯ M default where
  toEquiv := Equiv.piUnique M
  contMDiff_toFun := contMDiff_apply (i := default)
  contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦ by
    obtain rfl := Unique.eq_default i
    simp only [Equiv.piUnique_symm_apply, uniqueElim_default]
    exact contMDiff_id

/-- {name}`Diffeomorph.piUnique` evaluates a tuple at {name}`default`. -/
@[simp]
theorem piUnique_apply (f : ∀ i, M i) : piUnique I M n f = f default := (rfl)

/-- The inverse of {name}`Diffeomorph.piUnique` builds the singleton tuple via {name}`uniqueElim`.
-/
@[simp]
theorem piUnique_symm_apply (x : M default) : (piUnique I M n).symm x = uniqueElim x := (rfl)

/-- The underlying equivalence of {name}`Diffeomorph.piUnique` is {name}`Equiv.piUnique`. -/
@[simp]
theorem piUnique_toEquiv : (piUnique I M n).toEquiv = Equiv.piUnique M := (rfl)

end PiUnique

section PiSnoc

variable {m : ℕ}
  {E : Fin (m + 1) → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (M : Fin (m + 1) → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  (n : ℕ∞ω)

/-- Appending a last factor via {name}`Fin.snoc` defines a $`C^n` diffeomorphism between
{lean}`(∀ i : Fin m, M i.castSucc) × M (Fin.last m)` and {lean}`∀ i : Fin (m + 1), M i`, with
inverse {lean}`fun g : (∀ i : Fin (m + 1), M i) ↦ (Fin.init g, g (Fin.last m))`. -/
def piSnoc :
    ((∀ i : Fin m, M i.castSucc) × M (Fin.last m)) ≃ₘ^n⟮
      (ModelWithCorners.pi fun i : Fin m ↦ I i.castSucc).prod (I (Fin.last m)),
      ModelWithCorners.pi I⟯ (∀ i : Fin (m + 1), M i) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.snocEquiv M)
  contMDiff_toFun := contMDiff_pi_iff.2 fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply, Fin.snoc_last]
      exact contMDiff_snd
    | cast k =>
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply, Fin.snoc_castSucc]
      exact (contMDiff_apply (i := k)).comp contMDiff_fst
  contMDiff_invFun :=
    (contMDiff_pi_iff.2 fun k ↦ contMDiff_apply (i := k.castSucc)).prodMk
      (contMDiff_apply (i := Fin.last m))

/-- {name}`Diffeomorph.piSnoc` appends the second component to the first via {name}`Fin.snoc`. -/
@[simp]
theorem piSnoc_apply (p : (∀ i : Fin m, M i.castSucc) × M (Fin.last m)) :
    piSnoc I M n p = Fin.snoc p.1 p.2 := (rfl)

/-- The inverse of {name}`Diffeomorph.piSnoc` splits a tuple into its initial segment and last
entry. -/
@[simp]
theorem piSnoc_symm_apply (g : ∀ i : Fin (m + 1), M i) :
    (piSnoc I M n).symm g = (Fin.init g, g (Fin.last m)) := (rfl)

/-- The underlying equivalence of {name}`Diffeomorph.piSnoc` is {name}`Fin.snocEquiv` composed with
{name}`Equiv.prodComm`. -/
@[simp]
theorem piSnoc_toEquiv :
    (piSnoc I M n).toEquiv = (Equiv.prodComm _ _).trans (Fin.snocEquiv M) := (rfl)

/-- The differential of {name}`Diffeomorph.piSnoc` acts by {name}`Fin.snoc` on tangent vectors. -/
theorem mfderiv_piSnoc_apply (p : (∀ i : Fin m, M i.castSucc) × M (Fin.last m))
    (u : ∀ i : Fin m, E i.castSucc) (w : E (Fin.last m)) :
    mfderiv ((ModelWithCorners.pi fun i : Fin m ↦ I i.castSucc).prod (I (Fin.last m)))
      (ModelWithCorners.pi I) (piSnoc I M n) p (u, w) =
      Fin.snoc (α := E) u w := by
  let J := (ModelWithCorners.pi fun i : Fin m ↦ I i.castSucc).prod (I (Fin.last m))
  have hcomp : ∀ i : Fin (m + 1),
      MDifferentiableAt J (I i) (fun q ↦ piSnoc I M n q i) p ∧
        mfderiv J (I i) (fun q ↦ piSnoc I M n q i) p (u, w) = Fin.snoc (α := E) u w i := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      have h := hasMFDerivAt_snd (I := ModelWithCorners.pi fun i : Fin m ↦ I i.castSucc)
        (I' := I (Fin.last m)) p
      rw [show (fun q ↦ piSnoc I M n q (Fin.last m)) = Prod.snd from
        funext fun q ↦ by simp, Fin.snoc_last]
      exact ⟨h.mdifferentiableAt, DFunLike.congr_fun h.mfderiv (u, w)⟩
    | cast k =>
      have h := (TauCeti.hasMFDerivAt_apply (I := fun i : Fin m ↦ I i.castSucc) k p.1).comp p
        (hasMFDerivAt_fst (I' := I (Fin.last m)) p)
      rw [show (fun q ↦ piSnoc I M n q k.castSucc) = (fun f ↦ f k) ∘ Prod.fst from
        funext fun q ↦ by simp, Fin.snoc_castSucc]
      exact ⟨h.mdifferentiableAt, DFunLike.congr_fun h.mfderiv (u, w)⟩
  rw [TauCeti.mfderiv_pi fun i ↦ (hcomp i).1]
  funext i
  exact (hcomp i).2

end PiSnoc

section PiCons

variable {m : ℕ}
  {E : Fin (m + 1) → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (M : Fin (m + 1) → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  (n : ℕ∞ω)

/-- Prepending a first factor via {name}`Fin.cons` defines a $`C^n` diffeomorphism between
{lean}`M 0 × (∀ i : Fin m, M i.succ)` and {lean}`∀ i : Fin (m + 1), M i`, with inverse
{lean}`fun g : (∀ i : Fin (m + 1), M i) ↦ (g 0, Fin.tail g)`, the association map splitting off
the first factor. This is the smooth counterpart of {name}`Fin.consEquiv`. -/
def piCons :
    (M 0 × ∀ i : Fin m, M i.succ) ≃ₘ^n⟮
      (I 0).prod (ModelWithCorners.pi fun i : Fin m ↦ I i.succ),
      ModelWithCorners.pi I⟯ (∀ i : Fin (m + 1), M i) where
  toEquiv := Fin.consEquiv M
  contMDiff_toFun := contMDiff_pi_iff.2 fun i ↦ by
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.consEquiv_apply, Fin.cons_zero]
      exact contMDiff_fst
    | succ k =>
      simp only [Fin.consEquiv_apply, Fin.cons_succ]
      exact (contMDiff_apply (i := k)).comp contMDiff_snd
  contMDiff_invFun :=
    (contMDiff_apply (i := 0)).prodMk (contMDiff_pi_iff.2 fun k ↦ contMDiff_apply (i := k.succ))

/-- {name}`Diffeomorph.piCons` prepends the first component to the second via {name}`Fin.cons`. -/
@[simp]
theorem piCons_apply (p : M 0 × ∀ i : Fin m, M i.succ) :
    piCons I M n p = Fin.cons p.1 p.2 := (rfl)

/-- The inverse of {name}`Diffeomorph.piCons` splits a tuple into its first entry and its tail. -/
@[simp]
theorem piCons_symm_apply (g : ∀ i : Fin (m + 1), M i) :
    (piCons I M n).symm g = (g 0, Fin.tail g) := (rfl)

/-- The underlying equivalence of {name}`Diffeomorph.piCons` is {name}`Fin.consEquiv`. -/
@[simp]
theorem piCons_toEquiv : (piCons I M n).toEquiv = Fin.consEquiv M := (rfl)

/-- The differential of {name}`Diffeomorph.piCons` acts by {name}`Fin.cons` on tangent vectors. -/
theorem mfderiv_piCons_apply (p : M 0 × ∀ i : Fin m, M i.succ) (u : E 0)
    (w : ∀ i : Fin m, E i.succ) :
    mfderiv ((I 0).prod (ModelWithCorners.pi fun i : Fin m ↦ I i.succ))
      (ModelWithCorners.pi I) (piCons I M n) p (u, w) =
      Fin.cons (α := E) u w := by
  let J := (I 0).prod (ModelWithCorners.pi fun i : Fin m ↦ I i.succ)
  have hcomp : ∀ i : Fin (m + 1),
      MDifferentiableAt J (I i) (fun q ↦ piCons I M n q i) p ∧
        mfderiv J (I i) (fun q ↦ piCons I M n q i) p (u, w) = Fin.cons (α := E) u w i := by
    intro i
    induction i using Fin.cases with
    | zero =>
      have h := hasMFDerivAt_fst (I := I 0)
        (I' := ModelWithCorners.pi fun i : Fin m ↦ I i.succ) p
      rw [show (fun q ↦ piCons I M n q 0) = Prod.fst from funext fun q ↦ by simp, Fin.cons_zero]
      exact ⟨h.mdifferentiableAt, DFunLike.congr_fun h.mfderiv (u, w)⟩
    | succ k =>
      have h := (TauCeti.hasMFDerivAt_apply (I := fun i : Fin m ↦ I i.succ) k p.2).comp p
        (hasMFDerivAt_snd (I := I 0) p)
      rw [show (fun q ↦ piCons I M n q k.succ) = (fun f ↦ f k) ∘ Prod.snd from
        funext fun q ↦ by simp, Fin.cons_succ]
      exact ⟨h.mdifferentiableAt, DFunLike.congr_fun h.mfderiv (u, w)⟩
  rw [TauCeti.mfderiv_pi fun i ↦ (hcomp i).1]
  funext i
  exact (hcomp i).2

end PiCons

section PiAddCases

variable {m k : ℕ}
  {E : Fin (m + k) → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : Fin (m + k) → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (M : Fin (m + k) → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  (n : ℕ∞ω)

/-- Concatenating two blocks of factors via {name}`Fin.addCases` defines a $`C^n` diffeomorphism
between {lean}`(∀ i : Fin m, M (Fin.castAdd k i)) × (∀ j : Fin k, M (Fin.natAdd m j))` and
{lean}`∀ i : Fin (m + k), M i`, with inverse
$`g \mapsto (g \circ \operatorname{Fin.castAdd}(k), g \circ \operatorname{Fin.natAdd}(m))`. This
is the dependent smooth counterpart of {name}`Fin.appendEquiv`. -/
def piAddCases :
    ((∀ i : Fin m, M (Fin.castAdd k i)) × (∀ j : Fin k, M (Fin.natAdd m j))) ≃ₘ^n⟮
      (ModelWithCorners.pi fun i : Fin m ↦ I (Fin.castAdd k i)).prod
        (ModelWithCorners.pi fun j : Fin k ↦ I (Fin.natAdd m j)),
      ModelWithCorners.pi I⟯ (∀ i : Fin (m + k), M i) where
  toFun p := Fin.addCases (motive := M) p.1 p.2
  invFun g := (fun i ↦ g (Fin.castAdd k i), fun j ↦ g (Fin.natAdd m j))
  left_inv p := by simp
  right_inv g := funext fun i ↦ by
    induction i using Fin.addCases <;> simp
  contMDiff_toFun := contMDiff_pi_iff.2 fun i ↦ by
    induction i using Fin.addCases with
    | left i =>
      simp only [Equiv.coe_fn_mk, Fin.addCases_left]
      exact (contMDiff_apply (i := i)).comp contMDiff_fst
    | right j =>
      simp only [Equiv.coe_fn_mk, Fin.addCases_right]
      exact (contMDiff_apply (i := j)).comp contMDiff_snd
  contMDiff_invFun :=
    (contMDiff_pi_iff.2 fun i ↦ contMDiff_apply (i := Fin.castAdd k i)).prodMk
      (contMDiff_pi_iff.2 fun j ↦ contMDiff_apply (i := Fin.natAdd m j))

/-- {name}`Diffeomorph.piAddCases` concatenates its two components via {name}`Fin.addCases`. -/
@[simp]
theorem piAddCases_apply
    (p : (∀ i : Fin m, M (Fin.castAdd k i)) × (∀ j : Fin k, M (Fin.natAdd m j))) :
    piAddCases I M n p = Fin.addCases (motive := M) p.1 p.2 := (rfl)

/-- The inverse of {name}`Diffeomorph.piAddCases` splits a tuple into its first {lean}`m` and its
last {lean}`k` entries. -/
@[simp]
theorem piAddCases_symm_apply (g : ∀ i : Fin (m + k), M i) :
    (piAddCases I M n).symm g = (fun i ↦ g (Fin.castAdd k i), fun j ↦ g (Fin.natAdd m j)) := (rfl)

/-- The differential of {name}`Diffeomorph.piAddCases` acts by {name}`Fin.addCases` on tangent
vectors. -/
theorem mfderiv_piAddCases_apply
    (p : (∀ i : Fin m, M (Fin.castAdd k i)) × (∀ j : Fin k, M (Fin.natAdd m j)))
    (u : ∀ i : Fin m, E (Fin.castAdd k i)) (w : ∀ j : Fin k, E (Fin.natAdd m j)) :
    mfderiv ((ModelWithCorners.pi fun i : Fin m ↦ I (Fin.castAdd k i)).prod
        (ModelWithCorners.pi fun j : Fin k ↦ I (Fin.natAdd m j)))
      (ModelWithCorners.pi I) (piAddCases I M n) p (u, w) =
      Fin.addCases (motive := E) u w := by
  let J := (ModelWithCorners.pi fun i : Fin m ↦ I (Fin.castAdd k i)).prod
    (ModelWithCorners.pi fun j : Fin k ↦ I (Fin.natAdd m j))
  have hcomp : ∀ i : Fin (m + k),
      MDifferentiableAt J (I i) (fun q ↦ piAddCases I M n q i) p ∧
        mfderiv J (I i) (fun q ↦ piAddCases I M n q i) p (u, w) =
          Fin.addCases (motive := E) u w i := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      have h := (TauCeti.hasMFDerivAt_apply (I := fun i : Fin m ↦ I (Fin.castAdd k i)) i p.1).comp
        p (hasMFDerivAt_fst (I' := ModelWithCorners.pi fun j : Fin k ↦ I (Fin.natAdd m j)) p)
      rw [show (fun q ↦ piAddCases I M n q (Fin.castAdd k i)) = (fun f ↦ f i) ∘ Prod.fst from
        funext fun q ↦ by simp, Fin.addCases_left]
      exact ⟨h.mdifferentiableAt, DFunLike.congr_fun h.mfderiv (u, w)⟩
    | right j =>
      have h := (TauCeti.hasMFDerivAt_apply (I := fun j : Fin k ↦ I (Fin.natAdd m j)) j p.2).comp
        p (hasMFDerivAt_snd (I := ModelWithCorners.pi fun i : Fin m ↦ I (Fin.castAdd k i)) p)
      rw [show (fun q ↦ piAddCases I M n q (Fin.natAdd m j)) = (fun f ↦ f j) ∘ Prod.snd from
        funext fun q ↦ by simp, Fin.addCases_right]
      exact ⟨h.mdifferentiableAt, DFunLike.congr_fun h.mfderiv (u, w)⟩
  rw [TauCeti.mfderiv_pi fun i ↦ (hcomp i).1]
  funext i
  exact (hcomp i).2

end PiAddCases

section PiCongrLeft

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {E : ι' → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)]
  {H : ι' → Type*} [∀ j, TopologicalSpace (H j)] (I : ∀ j, ModelWithCorners 𝕜 (E j) (H j))
  (M : ι' → Type*) [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace (H j) (M j)]
  (n : ℕ∞ω) (e : ι ≃ ι')

/-- Reindexing the factors of a finite product along an equivalence $`e : \iota \simeq \iota'`
defines a $`C^n` diffeomorphism between {lean}`∀ i, M (e i)` and {lean}`∀ j, M j`, whose inverse is
$`g \mapsto (i \mapsto g(e(i)))`. This is the smooth counterpart of {name}`Equiv.piCongrLeft` and
{name}`Homeomorph.piCongrLeft`. -/
def piCongrLeft :
    (∀ i, M (e i)) ≃ₘ^n⟮ModelWithCorners.pi fun i ↦ I (e i), ModelWithCorners.pi I⟯ (∀ j, M j) where
  toEquiv := Equiv.piCongrLeft M e
  contMDiff_toFun := contMDiff_pi_iff.2 <| e.forall_congr_right.mp fun i ↦ by
    simpa only [Equiv.toFun_as_coe, Equiv.piCongrLeft_apply_apply] using contMDiff_apply (i := i)
  contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦ by
    simpa only [Equiv.invFun_as_coe, Equiv.piCongrLeft_symm_apply] using
      contMDiff_apply (i := e i)

/-- {name}`Diffeomorph.piCongrLeft` is {name}`Equiv.piCongrLeft` on points. -/
@[simp]
theorem piCongrLeft_apply (f : ∀ i, M (e i)) : piCongrLeft I M n e f = Equiv.piCongrLeft M e f :=
  (rfl)

/-- The inverse of {name}`Diffeomorph.piCongrLeft` precomposes with {lean}`e`. -/
@[simp]
theorem piCongrLeft_symm_apply (g : ∀ j, M j) : (piCongrLeft I M n e).symm g = fun i ↦ g (e i) :=
  (rfl)

/-- The underlying equivalence of {name}`Diffeomorph.piCongrLeft` is {name}`Equiv.piCongrLeft`. -/
@[simp]
theorem piCongrLeft_toEquiv : (piCongrLeft I M n e).toEquiv = Equiv.piCongrLeft M e := (rfl)

end PiCongrLeft

section PiCongrRight

variable {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners 𝕜 (E i) (H i)}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace 𝕜 (E' i)]
  {H' : ι → Type*} [∀ i, TopologicalSpace (H' i)] {I' : ∀ i, ModelWithCorners 𝕜 (E' i) (H' i)}
  {M' : ι → Type*} [∀ i, TopologicalSpace (M' i)] [∀ i, ChartedSpace (H' i) (M' i)]
  {n : ℕ∞ω}

/-- A family of $`C^n` diffeomorphisms $`f i : M i \simeq M' i` induces the $`C^n` diffeomorphism
$`x \mapsto (i \mapsto f(i)(x(i)))` of the finite products, whose inverse applies the inverses
$`(f i)^{-1}` coordinatewise. This is the smooth counterpart of {name}`Equiv.piCongrRight` and
{name}`Homeomorph.piCongrRight`. -/
def piCongrRight (f : ∀ i, M i ≃ₘ^n⟮I i, I' i⟯ M' i) :
    (∀ i, M i) ≃ₘ^n⟮ModelWithCorners.pi I, ModelWithCorners.pi I'⟯ (∀ i, M' i) where
  toEquiv := Equiv.piCongrRight fun i ↦ (f i).toEquiv
  contMDiff_toFun := ContMDiff.piMap fun i ↦ (f i).contMDiff
  contMDiff_invFun := ContMDiff.piMap fun i ↦ (f i).symm.contMDiff

/-- {name}`Diffeomorph.piCongrRight` applies the diffeomorphisms coordinatewise. -/
@[simp]
theorem piCongrRight_apply (f : ∀ i, M i ≃ₘ^n⟮I i, I' i⟯ M' i) (x : ∀ i, M i) (i : ι) :
    piCongrRight f x i = f i (x i) :=
  (rfl)

/-- As a map, {lean}`Diffeomorph.piCongrRight f` is {name}`Pi.map` of the maps $`f(i)`. -/
theorem coe_piCongrRight (f : ∀ i, M i ≃ₘ^n⟮I i, I' i⟯ M' i) :
    ⇑(piCongrRight f) = Pi.map fun i ↦ ⇑(f i) :=
  (rfl)

/-- The inverse of {lean}`Diffeomorph.piCongrRight f` is {name}`Diffeomorph.piCongrRight` of the
inverses. -/
@[simp]
theorem piCongrRight_symm (f : ∀ i, M i ≃ₘ^n⟮I i, I' i⟯ M' i) :
    (piCongrRight f).symm = piCongrRight fun i ↦ (f i).symm :=
  (rfl)

/-- The underlying equivalence of {name}`Diffeomorph.piCongrRight` is {name}`Equiv.piCongrRight`. -/
@[simp]
theorem piCongrRight_toEquiv (f : ∀ i, M i ≃ₘ^n⟮I i, I' i⟯ M' i) :
    (piCongrRight f).toEquiv = Equiv.piCongrRight fun i ↦ (f i).toEquiv :=
  (rfl)

/-- {name}`Diffeomorph.piCongrRight` of the identity diffeomorphisms is the identity. -/
@[simp]
theorem piCongrRight_refl :
    (piCongrRight fun i ↦ Diffeomorph.refl (I i) (M i) n) =
      Diffeomorph.refl (ModelWithCorners.pi I) (∀ i, M i) n :=
  (rfl)

/-- {name}`Diffeomorph.piCongrRight` of the factorwise composites is the composite of the
{name}`Diffeomorph.piCongrRight`s. -/
@[simp]
theorem piCongrRight_trans {E'' : ι → Type*} [∀ i, NormedAddCommGroup (E'' i)]
    [∀ i, NormedSpace 𝕜 (E'' i)] {H'' : ι → Type*} [∀ i, TopologicalSpace (H'' i)]
    {I'' : ∀ i, ModelWithCorners 𝕜 (E'' i) (H'' i)} {M'' : ι → Type*}
    [∀ i, TopologicalSpace (M'' i)] [∀ i, ChartedSpace (H'' i) (M'' i)]
    (f : ∀ i, M i ≃ₘ^n⟮I i, I' i⟯ M' i) (g : ∀ i, M' i ≃ₘ^n⟮I' i, I'' i⟯ M'' i) :
    (piCongrRight f).trans (piCongrRight g) = piCongrRight fun i ↦ (f i).trans (g i) :=
  (rfl)

end PiCongrRight

end Diffeomorph
