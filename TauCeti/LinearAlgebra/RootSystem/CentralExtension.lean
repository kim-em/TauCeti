/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.PerfectPairing.Prod
import TauCeti.Data.Fin.VecNotation
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending a root datum by a central rank-one torus

Let $`P` be a root datum on character and cocharacter lattices $`M` and $`N`. This file builds root
data on $`M \times \mathbb{Z}` and $`N \times \mathbb{Z}`, paired by
$`\langle(x, a), (y, b)\rangle = \langle x, y\rangle + a b`, with the same roots and an extra
coordinate on the coroots:

```
roots  (αᵢ, 0),    coroots  (αᵢ∨, dᵢ).
```

Writing $`\varepsilon_0` and $`\varepsilon_0\lor` for the new basis vectors $`(0, 1)`, the
cocharacter $`\varepsilon_0\lor` pairs to zero with every root, so it is central. The coordinates
$`d_i` are prescribed by a linear form $`\delta` on $`N` through $`2 d_i = \delta(\alpha_i\lor)`.
This makes $`i \mapsto (\alpha_i\lor, d_i)` compatible with the reflections, so the reflections of
the extension permute the indices exactly as those of $`P` do, and it transfers every base of $`P`
to the extension. When $`\delta = -\langle\upsilon, \cdot\rangle` for a character $`\upsilon` of
$`P`, the character $`\upsilon + 2\varepsilon_0` pairs to zero with every coroot of the extension.

When $`P` is semisimple, the extension is the root datum of a reductive group
$`(\mathbb{G}_m \times G)/\mu`, with $`\mathbb{G}_m` the image of $`\varepsilon_0\lor`, $`G` the
derived group of the extension and $`\mu` a finite central subgroup. In general $`G` is not the
semisimple group of $`P` but a cover of it, since only the cocharacters $`y` of $`P` with
$`\delta(y)` even lift to the cocharacters $`(y, \delta(y)/2)` of $`G`. For the general spin groups,
$`P` is the root datum of $`\operatorname{SO}_{2n+1}` or $`\operatorname{SO}_{2n}`, while $`G` is
$`\operatorname{Spin}_{2n+1}` or $`\operatorname{Spin}_{2n}`.

The dual construction {forward}`RootPairing.extendRoot` puts the extra coordinate on the roots
instead: roots $`(\alpha_i, d_i)` and coroots $`(\alpha_i\lor, 0)`. It is the flip of
{forward}`RootPairing.extendCoroot` applied to the flip of $`P`, so the two constructions are dual
to one another by definition.

## Main declarations

* {forward}`RootPairing.extendPairing`: the pairing of $`M \times \mathbb{Z}` with
  $`N \times \mathbb{Z}`, a perfect pairing when the pairing of $`M` with $`N` is; its flip is the
  extended pairing of the flip ({forward}`RootPairing.flip_extendPairing`).
* {forward}`RootPairing.extendCoroot` and {forward}`RootPairing.extendRoot`: the two extensions,
  dual to one another ({forward}`RootPairing.flip_extendCoroot`,
  {forward}`RootPairing.flip_extendRoot`).
* {forward}`RootPairing.extendCoroot_reflectionPerm`: the extension has the reflection permutations
  of $`P`.
* {forward}`RootPairing.instIsReducedExtendRoot`: the extension on the roots of a reduced root datum
  is reduced.
* {forward}`RootPairing.extendCoroot_toLinearMap_root_inr`: $`\varepsilon_0\lor` pairs to zero with
  every root.
* {forward}`RootPairing.extendCoroot_toLinearMap_coroot_of_eq_neg`: $`\upsilon + 2\varepsilon_0`
  pairs to zero with every coroot.
* {forward}`RootPairing.Base.extendCoroot` and {forward}`RootPairing.Base.extendRoot`: a base of
  $`P` is a base of each extension, on the same support.

## References

* M. Asgari, _Local L-functions for split spinor groups_, Canad. J. Math. 54 (2002), §2, for the
  root datum of the general spin groups as such an extension.
* M. Demazure, A. Grothendieck, _SGA 3_, Exp. XXI, for root data.
-/

public section

open Set Function Module

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-! ### The extended pairing -/

section Pairing

variable (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)

/-- The pairing of $`M \times \mathbb{Z}` with $`N \times \mathbb{Z}` extending {lean}`p`
orthogonally by the product pairing of $`\mathbb{Z}`: $`\langle(x, a), (y, b)\rangle = p x y + a b`.
-/
def extendPairing : (M × ℤ) →ₗ[ℤ] (N × ℤ) →ₗ[ℤ] ℤ :=
  p.compl₁₂ (LinearMap.fst ℤ M ℤ) (LinearMap.fst ℤ N ℤ) +
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ M ℤ) (LinearMap.snd ℤ N ℤ)

@[simp]
theorem extendPairing_apply (x : M × ℤ) (y : N × ℤ) :
    extendPairing p x y = p x.1 y.1 + x.2 * y.2 :=
  (rfl)

/-- The flip of the extended pairing is the extended pairing of the flip. -/
@[simp]
theorem flip_extendPairing : (extendPairing p).flip = extendPairing p.flip := by
  ext <;> simp [mul_comm]

/-- The extended pairing is perfect when {lean}`p` is. -/
instance [p.IsPerfPair] : (extendPairing p).IsPerfPair :=
  inferInstanceAs (p.compl₁₂ (LinearMap.fst ℤ M ℤ) (LinearMap.fst ℤ N ℤ) +
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ M ℤ) (LinearMap.snd ℤ N ℤ)).IsPerfPair

end Pairing

/-! ### The extension on the coroots -/

variable (P : RootDatum ι M N) (δ : N →ₗ[ℤ] ℤ) (δ' : M →ₗ[ℤ] ℤ) (d : ι → ℤ)
  (hd : ∀ i, 2 * d i = δ (P.coroot i))

include hd in
/-- The extra coordinates are compatible with the reflections:
$`d(s_i(j)) = d(j) - \langle \alpha_i, \alpha_j\lor \rangle d_i`. -/
private theorem extendCoroot_aux (i j : ι) :
    d (P.reflectionPerm i j) = d j - P.pairing i j * d i := by
  have h := hd (P.reflectionPerm i j)
  rw [← P.reflectionPerm_coroot, map_sub, map_smul, smul_eq_mul, ← hd, ← hd,
    RootPairing.root_coroot_eq_pairing] at h
  linarith

/-- The roots $`(\alpha_i, 0)` of the extension on the coroots. -/
private def extendCorootRoot : ι ↪ M × ℤ :=
  ⟨fun i => (P.root i, 0), fun _ _ h => P.root.injective (Prod.ext_iff.mp h).1⟩

private theorem extendCorootRoot_apply (i : ι) : extendCorootRoot P i = (P.root i, 0) :=
  (rfl)

/-- The coroots $`(\alpha_i\lor, d_i)` of the extension on the coroots. -/
private def extendCorootCoroot : ι ↪ N × ℤ :=
  ⟨fun i => (P.coroot i, d i), fun _ _ h => P.coroot.injective (Prod.ext_iff.mp h).1⟩

private theorem extendCorootCoroot_apply (i : ι) :
    extendCorootCoroot P d i = (P.coroot i, d i) :=
  (rfl)

/-- *The extension of a root datum by a central rank-one torus*, with the extra coordinate on the
coroots: roots $`(\alpha_i, 0)` and coroots $`(\alpha_i\lor, d_i)` in $`M \times \mathbb{Z}` and
$`N \times \mathbb{Z}`, where $`2 d_i = \delta(\alpha_i\lor)`. -/
def extendCoroot : RootDatum ι (M × ℤ) (N × ℤ) where
  toLinearMap := extendPairing P.toLinearMap
  root := extendCorootRoot P
  coroot := extendCorootCoroot P d
  root_coroot_two i := by
    simp only [extendCorootRoot_apply, extendCorootCoroot_apply, extendPairing_apply, zero_mul,
      add_zero]
    exact P.root_coroot_two i
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := by
    simp only [extendCorootRoot_apply, extendCorootCoroot_apply, extendPairing_apply, zero_mul,
      add_zero]
    ext
    · exact P.reflectionPerm_root i j
    · simp
  reflectionPerm_coroot i j := by
    simp only [extendCorootRoot_apply, extendCorootCoroot_apply, extendPairing_apply, zero_mul,
      add_zero]
    ext
    · exact P.reflectionPerm_coroot i j
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      rw [extendCoroot_aux P δ d hd, RootPairing.root_coroot_eq_pairing]

@[simp]
theorem extendCoroot_toLinearMap :
    (P.extendCoroot δ d hd).toLinearMap = extendPairing P.toLinearMap :=
  (rfl)

@[simp]
theorem extendCoroot_root (i : ι) : (P.extendCoroot δ d hd).root i = (P.root i, 0) :=
  (rfl)

@[simp]
theorem extendCoroot_coroot (i : ι) : (P.extendCoroot δ d hd).coroot i = (P.coroot i, d i) :=
  (rfl)

@[simp]
theorem extendCoroot_reflectionPerm (i : ι) :
    (P.extendCoroot δ d hd).reflectionPerm i = P.reflectionPerm i :=
  (rfl)

/-- The extension has the Cartan integers of {lean}`P`. -/
@[simp]
theorem extendCoroot_pairing (i j : ι) :
    (P.extendCoroot δ d hd).pairing i j = P.pairing i j := by
  rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing,
    extendCoroot_toLinearMap, extendCoroot_root, extendCoroot_coroot, extendPairing_apply,
    zero_mul, add_zero]

/-- *The new cocharacter $`\varepsilon_0\lor = (0, 1)` is central*: it pairs to zero with every
root. -/
theorem extendCoroot_toLinearMap_root_inr (i : ι) :
    (P.extendCoroot δ d hd).toLinearMap ((P.extendCoroot δ d hd).root i) (0, 1) = 0 := by
  simp

/-- *A character orthogonal to every coroot.* If $`\delta = -\langle\upsilon, \cdot\rangle`, then
$`\upsilon + 2\varepsilon_0` pairs to zero with every coroot $`(\alpha_i\lor, d_i)` of the
extension. -/
theorem extendCoroot_toLinearMap_coroot_of_eq_neg {υ : M} (hυ : ∀ y, P.toLinearMap υ y = -δ y)
    (i : ι) :
    (P.extendCoroot δ d hd).toLinearMap (υ, 2) ((P.extendCoroot δ d hd).coroot i) = 0 := by
  rw [extendCoroot_toLinearMap, extendCoroot_coroot, extendPairing_apply, hυ, ← hd]
  ring

/-- A character $`(x, a)` pairs with the central cocharacter $`\varepsilon_0\lor` to its
$`\varepsilon_0`-coordinate $`a`. -/
theorem extendCoroot_toLinearMap_inr (x : M × ℤ) :
    (P.extendCoroot δ d hd).toLinearMap x (0, 1) = x.2 := by
  simp

/-- On the first factor, the coreflections of the extension are the coreflections of {lean}`P`. -/
@[simp]
theorem extendCoroot_coreflection_fst (i : ι) (y : N × ℤ) :
    ((P.extendCoroot δ d hd).coreflection i y).1 = P.coreflection i y.1 := by
  simp [RootPairing.coreflection_apply, RootPairing.root']

/-! ### Bases -/

/-- Every element $`(y, e)` of the additive monoid generated by some coroots of the extension
satisfies $`2 e = \delta(y)`. -/
private theorem two_mul_snd_eq_of_mem_closure (s : Set ι) {z : N × ℤ}
    (hz : z ∈ AddSubmonoid.closure ((P.extendCoroot δ d hd).coroot '' s)) :
    2 * z.2 = δ z.1 := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i, -, rfl⟩ := hz
    exact hd i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Prod.snd_add, Prod.fst_add, map_add, mul_add, hx, hy]

/-- The first projection maps the additive monoid generated by some coroots of the extension onto
the one generated by the same coroots of {lean}`P`. -/
private theorem map_fst_closure_extendCoroot_coroot (s : Set ι) :
    (AddSubmonoid.closure ((P.extendCoroot δ d hd).coroot '' s)).map (AddMonoidHom.fst N ℤ) =
      AddSubmonoid.closure (P.coroot '' s) := by
  rw [AddMonoidHom.map_mclosure, ← image_comp]
  exact congrArg AddSubmonoid.closure (image_congr fun i _ => by simp)

/-- The inclusion $`x \mapsto (x, 0)` maps the additive monoid generated by some roots of {lean}`P`
onto the one generated by the same roots of the extension. -/
private theorem map_inl_closure_root (s : Set ι) :
    (AddSubmonoid.closure (P.root '' s)).map (AddMonoidHom.inl M ℤ) =
      AddSubmonoid.closure ((P.extendCoroot δ d hd).root '' s) := by
  rw [AddMonoidHom.map_mclosure, ← image_comp]
  exact congrArg AddSubmonoid.closure (image_congr fun i _ => by simp)

/-- A sum of coroots of {lean}`P` lifts to the same sum of coroots of the extension. -/
private theorem mem_closure_extendCoroot_coroot (s : Set ι) {y : N} {e : ℤ}
    (hy : y ∈ AddSubmonoid.closure (P.coroot '' s)) (he : 2 * e = δ y) :
    (y, e) ∈ AddSubmonoid.closure ((P.extendCoroot δ d hd).coroot '' s) := by
  rw [← map_fst_closure_extendCoroot_coroot P δ d hd] at hy
  obtain ⟨z, hz, hzy⟩ := AddSubmonoid.mem_map.mp hy
  rw [AddMonoidHom.coe_fst] at hzy
  have hz2 := two_mul_snd_eq_of_mem_closure P δ d hd s hz
  rw [hzy, ← he] at hz2
  have hze : z.2 = e := by omega
  rwa [← hzy, ← hze]

variable {P} in
/-- *A base of {lean}`P` is a base of the extension*, on the same support. -/
def Base.extendCoroot (b : P.Base) : (P.extendCoroot δ d hd).Base where
  support := b.support
  linearIndepOn_root :=
    LinearIndependent.map' b.linearIndepOn_root (LinearMap.inl ℤ M ℤ)
      (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
  linearIndepOn_coroot := LinearIndepOn.of_comp (LinearMap.fst ℤ N ℤ) b.linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    rw [← map_inl_closure_root P δ d hd]
    refine (b.root_mem_or_neg_mem i).imp (fun h => ?_) (fun h => ?_)
    · exact AddSubmonoid.mem_map_of_mem _ h
    · have := AddSubmonoid.mem_map_of_mem (AddMonoidHom.inl M ℤ) h
      simpa using this
  coroot_mem_or_neg_mem i := by
    refine (b.coroot_mem_or_neg_mem i).imp (fun h => ?_) (fun h => ?_)
    · exact mem_closure_extendCoroot_coroot P δ d hd _ h (hd i)
    · have := mem_closure_extendCoroot_coroot P δ d hd _ h (e := -d i) (by rw [map_neg, ← hd]; ring)
      simpa using this

variable {P} in
@[simp]
theorem Base.extendCoroot_support (b : P.Base) : (b.extendCoroot δ d hd).support = b.support :=
  (rfl)

/-! ### The extension on the roots -/

variable (hd' : ∀ i, 2 * d i = δ' (P.root i))

/-- *The extension of a root datum by a central rank-one torus*, with the extra coordinate on the
roots: roots $`(\alpha_i, d_i)` and coroots $`(\alpha_i\lor, 0)` in $`M \times \mathbb{Z}` and
$`N \times \mathbb{Z}`, where $`2 d_i = \delta'(\alpha_i)`. It is the flip of {name}`extendCoroot`
applied to the flip of {lean}`P`. -/
def extendRoot : RootDatum ι (M × ℤ) (N × ℤ) :=
  (P.flip.extendCoroot δ' d hd').flip

/-- The extension on the roots is the flip of the extension on the coroots of the flip. -/
theorem extendRoot_def : P.extendRoot δ' d hd' = (P.flip.extendCoroot δ' d hd').flip :=
  (rfl)

/-- The extension on the coroots is dual to the extension on the roots of the dual root datum. -/
theorem flip_extendCoroot : (P.extendCoroot δ d hd).flip = P.flip.extendRoot δ d hd :=
  (rfl)

/-- The extension on the roots is dual to the extension on the coroots of the dual root datum. -/
theorem flip_extendRoot : (P.extendRoot δ' d hd').flip = P.flip.extendCoroot δ' d hd' :=
  P.flip.extendCoroot δ' d hd' |>.flip_flip

@[simp]
theorem extendRoot_root (i : ι) : (P.extendRoot δ' d hd').root i = (P.root i, d i) :=
  (rfl)

@[simp]
theorem extendRoot_coroot (i : ι) : (P.extendRoot δ' d hd').coroot i = (P.coroot i, 0) :=
  (rfl)

@[simp]
theorem extendRoot_reflectionPerm (i : ι) :
    (P.extendRoot δ' d hd').reflectionPerm i = P.reflectionPerm i :=
  (rfl)

@[simp]
theorem extendRoot_toLinearMap_apply (x : M × ℤ) (y : N × ℤ) :
    (P.extendRoot δ' d hd').toLinearMap x y = P.toLinearMap x.1 y.1 + x.2 * y.2 := by
  rw [extendRoot_def, flip_toLinearMap, LinearMap.flip_apply]
  exact (LinearMap.congr_fun₂ (extendCoroot_toLinearMap P.flip δ' d hd') y x).trans <| by
    rw [extendPairing_apply, flip_toLinearMap, LinearMap.flip_apply, mul_comm]

/-- The extension on the roots has the Cartan integers of {lean}`P`. -/
@[simp]
theorem extendRoot_pairing (i j : ι) : (P.extendRoot δ' d hd').pairing i j = P.pairing i j := by
  rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing,
    extendRoot_toLinearMap_apply, extendRoot_root, extendRoot_coroot, mul_zero, add_zero]

/-- *The extension on the roots of a reduced root datum is reduced*: proportional roots of the
extension project to proportional roots $`\alpha_i`, $`\alpha_j` of {lean}`P`, so
$`\alpha_i = \pm \alpha_j`, and the reflections of the extension permute its roots as those of
{lean}`P` do. -/
instance instIsReducedExtendRoot [P.IsReduced] : (P.extendRoot δ' d hd').IsReduced := by
  refine ⟨fun i j h ↦ ?_⟩
  have hP : ¬LinearIndependent ℤ ![P.root i, P.root j] := fun hli ↦ h <|
    LinearIndependent.of_comp (LinearMap.fst ℤ _ ℤ) (by
      simpa only [Matrix.comp_vec2, extendRoot_root, LinearMap.fst_apply] using hli)
  rcases IsReduced.eq_or_eq_neg i j hP with h' | h'
  · exact Or.inl (by rw [P.root.injective h'])
  · exact Or.inr (by simpa only [root_eq_neg_iff, extendRoot_reflectionPerm] using h')

variable {P} in
/-- A base of {lean}`P` is a base of the extension on the roots, on the same support. -/
def Base.extendRoot (b : P.Base) : (P.extendRoot δ' d hd').Base :=
  (b.flip.extendCoroot δ' d hd').flip

variable {P} in
@[simp]
theorem Base.extendRoot_support (b : P.Base) : (b.extendRoot δ' d hd').support = b.support :=
  (rfl)

end RootPairing
