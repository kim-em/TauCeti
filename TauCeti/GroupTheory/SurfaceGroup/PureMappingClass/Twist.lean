/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass
import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.End
import TauCeti.Data.List.ProdOfFn
import scripts.DocRoles

set_option doc.verso true

/-!
# Twists in the algebraic pure mapping class group

This file constructs explicit elements of the algebraic pure mapping class group
{forward_lean}`TauCeti.SurfaceGroup.Orientable.pureMappingClassAut g m` of the orientable surface
group $`S^+(g, m)`, with the commutator convention $`[x, y] = x^{-1} y^{-1} x y` of
{name}`TauCeti.SurfaceGroup.orientableWord`. Each comes in a one-parameter family
$`k \mapsto \varphi_k` with $`\varphi_k \varphi_l = \varphi_{k+l}`, so its powers are explicit.

* {forward_lean (ns := TauCeti.SurfaceGroup.Orientable)}`twistA i k` sends $`b_i` to $`a_i^k b_i`.
  It preserves $`[a_i, b_i]`, and on the abelianization it adds $`k [a_i]` to $`[b_i]`, which is the
  effect of a power of a Dehn twist about $`a_i`.
* {forward_lean (ns := TauCeti.SurfaceGroup.Orientable)}`twistB i k` sends $`a_i` to $`b_i^k a_i`,
  and on the abelianization it adds $`k [b_i]` to $`[a_i]`.
* In $`S^+(g + 1, m)`, for the last handle $`(a, b)` and $`j : \mathbb{N}`, put
  $`t = b^{-1} a b p_1 \cdots p_j`
  ({forward_lean (ns := TauCeti.SurfaceGroup.Orientable)}`handlePeripheralLoop j`). The automorphism
  {forward_lean (ns := TauCeti.SurfaceGroup.Orientable)}`handlePeripheralTwist j k` sends $`b` to
  $`b t^k`, conjugates $`p_1, \ldots, p_j` by $`t^k` and fixes every other generator. It fixes $`t`,
  and on the abelianization it adds $`k ([a] + [p_1] + \cdots + [p_j])` to $`[b]`. For $`j \ge m`
  all peripheral elements are taken. Twists inside a handle act on the abelianization without
  involving the peripheral classes; this twist relates the handle to the boundary components.

The twists inside a handle fix every peripheral element, and
{forward (full := TauCeti.SurfaceGroup.Orientable.handlePeripheralTwist)}`handlePeripheralTwist`
sends each peripheral element to a conjugate, so all of them lie in the algebraic pure mapping class
group.

## Main definitions

* {forward}`TauCeti.SurfaceGroup.Orientable.twistA`,
  {forward}`TauCeti.SurfaceGroup.Orientable.twistB`: the twists inside a handle.
* {forward}`TauCeti.SurfaceGroup.Orientable.handlePeripheralLoop`: the element
  $`b^{-1} a b p_1 \cdots p_j`.
* {forward}`TauCeti.SurfaceGroup.Orientable.handlePeripheralTwist`: the twist coupling the last
  handle to the first $`j` boundary components.

## Main results

* {forward}`TauCeti.SurfaceGroup.Orientable.twistA_mem_pureMappingClassAut`,
  {forward}`TauCeti.SurfaceGroup.Orientable.twistB_mem_pureMappingClassAut`,
  {forward}`TauCeti.SurfaceGroup.Orientable.handlePeripheralTwist_mem_pureMappingClassAut`: the
  twists are pure.
* {forward}`TauCeti.SurfaceGroup.Orientable.twistA_inv`,
  {forward}`TauCeti.SurfaceGroup.Orientable.twistA_pow` and their analogues: inverses and powers of
  a twist are twists.

## References

* B. Farb and D. Margalit, _A Primer on Mapping Class Groups_, Princeton University Press (2012),
  Proposition 6.3, for the action of a Dehn twist on homology.
* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), proof of Lemma 2.3.2, where twists about a nonseparating curve and about a curve in
  the class $`a_1 + c_j` are used.
-/

public section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

variable {g m : ℕ}

/-! ### Twists inside a handle -/

/-- The endomorphism of $`S^+(g, m)` sending $`b_i` to $`a_i^k \cdot b_i` and fixing the other
generators. -/
private def twistAHom (i : Fin g) (k : ℤ) : Orientable g m →* Orientable g m :=
  lift (a g m) (Function.update (b g m) i (a g m i ^ k * b g m i)) (peripheral g m) <| by
    rw [orientableWord_update_right, orientableWord_a_b_peripheral]

private theorem twistAHom_comp (i : Fin g) (k l : ℤ) :
    (twistAHom (m := m) i k).comp (twistAHom i l) = twistAHom i (k + l) := by
  ext j
  · simp [twistAHom]
  · rcases eq_or_ne j i with rfl | hj
    · simp only [twistAHom, MonoidHom.comp_apply, lift_b, Function.update_self, map_mul,
        map_zpow, lift_a]
      group
    · simp [twistAHom, Function.update_of_ne hj]
  · simp [twistAHom]

private theorem twistAHom_zero (i : Fin g) : twistAHom (m := m) i 0 = MonoidHom.id _ := by
  ext <;> simp [twistAHom]

/-- *The twist about $`a_i`*: the automorphism of $`S^+(g, m)` sending $`b_i` to $`a_i^k \cdot b_i`
and fixing every other generator. On the abelianization it adds $`k [a_i]` to $`[b_i]`. -/
def twistA (i : Fin g) (k : ℤ) : MulAut (Orientable g m) :=
  MulAut.ofHomFamily (twistAHom i) (twistAHom_comp i) (twistAHom_zero i) k

@[simp]
theorem twistA_a (i j : Fin g) (k : ℤ) : twistA i k (a g m j) = a g m j := by
  simp [twistA, MulAut.ofHomFamily_apply, twistAHom]

@[simp]
theorem twistA_b_self (i : Fin g) (k : ℤ) : twistA i k (b g m i) = a g m i ^ k * b g m i := by
  simp [twistA, MulAut.ofHomFamily_apply, twistAHom]

@[simp]
theorem twistA_b_of_ne {i j : Fin g} (h : j ≠ i) (k : ℤ) : twistA i k (b g m j) = b g m j := by
  simp [twistA, MulAut.ofHomFamily_apply, twistAHom, Function.update_of_ne h]

@[simp]
theorem twistA_peripheral (i : Fin g) (k : ℤ) (j : Fin m) :
    twistA i k (peripheral g m j) = peripheral g m j := by
  simp [twistA, MulAut.ofHomFamily_apply, twistAHom]

@[simp]
theorem twistA_mul (i : Fin g) (k l : ℤ) : twistA (m := m) i k * twistA i l = twistA i (k + l) :=
  MulAut.ofHomFamily_mul _ _ _ k l

@[simp]
theorem twistA_zero (i : Fin g) : twistA (m := m) i 0 = 1 :=
  MulAut.ofHomFamily_zero _ _ _

@[simp]
theorem twistA_inv (i : Fin g) (k : ℤ) : (twistA (m := m) i k)⁻¹ = twistA i (-k) :=
  MulAut.ofHomFamily_inv _ _ _ k

@[simp]
theorem twistA_symm (i : Fin g) (k : ℤ) : (twistA (m := m) i k).symm = twistA i (-k) :=
  MulAut.ofHomFamily_symm _ _ _ k

@[simp]
theorem twistA_pow (i : Fin g) (k : ℤ) (n : ℕ) : twistA (m := m) i k ^ n = twistA i (n * k) :=
  MulAut.ofHomFamily_pow _ _ _ k n

/-- The twist about $`a_i` fixes every peripheral element, so it is pure. -/
theorem twistA_mem_pureMappingClassAut (i : Fin g) (k : ℤ) :
    twistA i k ∈ pureMappingClassAut g m :=
  mem_pureMappingClassAut.2 fun j ↦ by rw [twistA_peripheral]

/-- The endomorphism of $`S^+(g, m)` sending $`a_i` to $`b_i^k \cdot a_i` and fixing the other
generators. -/
private def twistBHom (i : Fin g) (k : ℤ) : Orientable g m →* Orientable g m :=
  lift (Function.update (a g m) i (b g m i ^ k * a g m i)) (b g m) (peripheral g m) <| by
    rw [orientableWord_update_left, orientableWord_a_b_peripheral]

private theorem twistBHom_comp (i : Fin g) (k l : ℤ) :
    (twistBHom (m := m) i k).comp (twistBHom i l) = twistBHom i (k + l) := by
  ext j
  · rcases eq_or_ne j i with rfl | hj
    · simp only [twistBHom, MonoidHom.comp_apply, lift_a, Function.update_self, map_mul,
        map_zpow, lift_b]
      group
    · simp [twistBHom, Function.update_of_ne hj]
  · simp [twistBHom]
  · simp [twistBHom]

private theorem twistBHom_zero (i : Fin g) : twistBHom (m := m) i 0 = MonoidHom.id _ := by
  ext <;> simp [twistBHom]

/-- *The twist about $`b_i`*: the automorphism of $`S^+(g, m)` sending $`a_i` to $`b_i^k \cdot a_i`
and fixing every other generator. On the abelianization it adds $`k [b_i]` to $`[a_i]`. -/
def twistB (i : Fin g) (k : ℤ) : MulAut (Orientable g m) :=
  MulAut.ofHomFamily (twistBHom i) (twistBHom_comp i) (twistBHom_zero i) k

@[simp]
theorem twistB_a_self (i : Fin g) (k : ℤ) : twistB i k (a g m i) = b g m i ^ k * a g m i := by
  simp [twistB, MulAut.ofHomFamily_apply, twistBHom]

@[simp]
theorem twistB_a_of_ne {i j : Fin g} (h : j ≠ i) (k : ℤ) : twistB i k (a g m j) = a g m j := by
  simp [twistB, MulAut.ofHomFamily_apply, twistBHom, Function.update_of_ne h]

@[simp]
theorem twistB_b (i j : Fin g) (k : ℤ) : twistB i k (b g m j) = b g m j := by
  simp [twistB, MulAut.ofHomFamily_apply, twistBHom]

@[simp]
theorem twistB_peripheral (i : Fin g) (k : ℤ) (j : Fin m) :
    twistB i k (peripheral g m j) = peripheral g m j := by
  simp [twistB, MulAut.ofHomFamily_apply, twistBHom]

@[simp]
theorem twistB_mul (i : Fin g) (k l : ℤ) : twistB (m := m) i k * twistB i l = twistB i (k + l) :=
  MulAut.ofHomFamily_mul _ _ _ k l

@[simp]
theorem twistB_zero (i : Fin g) : twistB (m := m) i 0 = 1 :=
  MulAut.ofHomFamily_zero _ _ _

@[simp]
theorem twistB_inv (i : Fin g) (k : ℤ) : (twistB (m := m) i k)⁻¹ = twistB i (-k) :=
  MulAut.ofHomFamily_inv _ _ _ k

@[simp]
theorem twistB_symm (i : Fin g) (k : ℤ) : (twistB (m := m) i k).symm = twistB i (-k) :=
  MulAut.ofHomFamily_symm _ _ _ k

@[simp]
theorem twistB_pow (i : Fin g) (k : ℤ) (n : ℕ) : twistB (m := m) i k ^ n = twistB i (n * k) :=
  MulAut.ofHomFamily_pow _ _ _ k n

/-- The twist about $`b_i` fixes every peripheral element, so it is pure. -/
theorem twistB_mem_pureMappingClassAut (i : Fin g) (k : ℤ) :
    twistB i k ∈ pureMappingClassAut g m :=
  mem_pureMappingClassAut.2 fun j ↦ by rw [twistB_peripheral]

/-! ### Coupling the last handle to the boundary components -/

/-- The element $`b^{-1} a b p_1 \cdots p_j` of $`S^+(g + 1, m)`, for the last handle $`(a, b)` and
the first {lean}`j` peripheral elements. On the abelianization it is
$`[a] + [p_1] + \cdots + [p_j]`. -/
def handlePeripheralLoop (j : ℕ) : Orientable (g + 1) m :=
  (b (g + 1) m (Fin.last g))⁻¹ * a (g + 1) m (Fin.last g) * b (g + 1) m (Fin.last g) *
    ((List.ofFn (peripheral (g + 1) m)).take j).prod

theorem handlePeripheralLoop_def (j : ℕ) :
    handlePeripheralLoop (g := g) (m := m) j =
      (b (g + 1) m (Fin.last g))⁻¹ * a (g + 1) m (Fin.last g) * b (g + 1) m (Fin.last g) *
        ((List.ofFn (peripheral (g + 1) m)).take j).prod := (rfl)

private theorem orientableWord_handlePeripheral (j : ℕ) (k : ℤ) :
    orientableWord (a (g + 1) m)
      (Function.update (b (g + 1) m) (Fin.last g)
        (b (g + 1) m (Fin.last g) * handlePeripheralLoop j ^ k))
      (fun l ↦ if (l : ℕ) < j then
        (handlePeripheralLoop j ^ k)⁻¹ * peripheral (g + 1) m l * handlePeripheralLoop j ^ k
        else peripheral (g + 1) m l) = 1 := by
  have h := orientableWord_a_b_peripheral (g + 1) m
  rw [orientableWord_def, List.ofFn_succ', List.prod_concat,
    ← List.prod_take_mul_prod_drop (List.ofFn (peripheral (g + 1) m)) j] at h
  rw [orientableWord_def, List.ofFn_succ', List.prod_concat, List.prod_ofFn_conj]
  simp only [Function.update_self, ne_eq, Fin.castSucc_ne_last, not_false_eq_true,
    Function.update_of_ne]
  -- Write `t = b⁻¹ a b P` for the loop and `x = tᵏ`; the new word is the old one with `t`
  -- replaced by its conjugate `x⁻¹ t x = t`.
  have hxt := (Commute.self_zpow (handlePeripheralLoop (g := g) (m := m) j) k).symm.inv_mul_cancel
  generalize handlePeripheralLoop j ^ k = x at hxt ⊢
  rw [handlePeripheralLoop_def] at hxt
  set C := (List.ofFn fun i : Fin g ↦ (a (g + 1) m i.castSucc)⁻¹ * (b (g + 1) m i.castSucc)⁻¹ *
    a (g + 1) m i.castSucc * b (g + 1) m i.castSucc).prod
  set A := a (g + 1) m (Fin.last g)
  set B := b (g + 1) m (Fin.last g)
  set P := ((List.ofFn (peripheral (g + 1) m)).take j).prod
  set S := ((List.ofFn (peripheral (g + 1) m)).drop j).prod
  calc C * (A⁻¹ * (B * x)⁻¹ * A * (B * x)) * (x⁻¹ * P * x * S)
      = C * A⁻¹ * (x⁻¹ * (B⁻¹ * A * B * P) * x) * S := by group
    _ = C * (A⁻¹ * B⁻¹ * A * B) * (P * S) := by rw [hxt]; group
    _ = 1 := h

/-- The endomorphism of $`S^+(g + 1, m)` sending {name}`b` to $`b t^k`, for the last handle
$`(a, b)` and $`t = b^{-1} a b p_1 \cdots p_j`, conjugating $`p_1, \ldots, p_j` by $`t^k` and fixing
the other generators. -/
private def handlePeripheralTwistHom (j : ℕ) (k : ℤ) :
    Orientable (g + 1) m →* Orientable (g + 1) m :=
  lift (a (g + 1) m)
    (Function.update (b (g + 1) m) (Fin.last g)
      (b (g + 1) m (Fin.last g) * handlePeripheralLoop j ^ k))
    (fun l ↦ if (l : ℕ) < j then
      (handlePeripheralLoop j ^ k)⁻¹ * peripheral (g + 1) m l * handlePeripheralLoop j ^ k
      else peripheral (g + 1) m l)
    (orientableWord_handlePeripheral j k)

private theorem handlePeripheralTwistHom_b_last (j : ℕ) (k : ℤ) :
    handlePeripheralTwistHom j k (b (g + 1) m (Fin.last g)) =
      b (g + 1) m (Fin.last g) * handlePeripheralLoop j ^ k := by
  simp [handlePeripheralTwistHom]

private theorem handlePeripheralTwistHom_peripheral_of_lt {j : ℕ} (k : ℤ) {l : Fin m}
    (hl : (l : ℕ) < j) :
    handlePeripheralTwistHom (g := g) j k (peripheral (g + 1) m l) =
      (handlePeripheralLoop j ^ k)⁻¹ * peripheral (g + 1) m l * handlePeripheralLoop j ^ k := by
  simp [handlePeripheralTwistHom, hl]

private theorem handlePeripheralTwistHom_loop (j : ℕ) (k : ℤ) :
    handlePeripheralTwistHom j k (handlePeripheralLoop (g := g) (m := m) j) =
      handlePeripheralLoop j := by
  conv_lhs => rw [handlePeripheralLoop_def]
  simp only [handlePeripheralTwistHom, map_mul, map_inv, lift_a, lift_b, Function.update_self,
    map_list_prod, List.map_take, List.map_ofFn, Function.comp_def, lift_peripheral]
  rw [List.prod_take_ofFn_conj]
  have hxt := (Commute.self_zpow (handlePeripheralLoop (g := g) (m := m) j) k).symm.inv_mul_cancel
  generalize handlePeripheralLoop j ^ k = x at hxt ⊢
  conv_rhs => rw [← hxt, handlePeripheralLoop_def]
  group

private theorem handlePeripheralTwistHom_comp (j : ℕ) (k l : ℤ) :
    (handlePeripheralTwistHom (g := g) (m := m) j k).comp (handlePeripheralTwistHom j l) =
      handlePeripheralTwistHom j (k + l) := by
  ext i
  · simp [handlePeripheralTwistHom]
  · rcases eq_or_ne i (Fin.last g) with rfl | hi
    · simp only [MonoidHom.comp_apply, map_mul, map_zpow, handlePeripheralTwistHom_b_last,
        handlePeripheralTwistHom_loop]
      group
    · simp [handlePeripheralTwistHom, Function.update_of_ne hi]
  · by_cases hi : (i : ℕ) < j
    · simp only [MonoidHom.comp_apply, map_mul, map_inv, map_zpow,
        handlePeripheralTwistHom_peripheral_of_lt _ hi, handlePeripheralTwistHom_loop]
      group
    · simp [handlePeripheralTwistHom, hi]

private theorem handlePeripheralTwistHom_zero (j : ℕ) :
    handlePeripheralTwistHom (g := g) (m := m) j 0 = MonoidHom.id _ := by
  ext <;> simp [handlePeripheralTwistHom]

/-- *The twist coupling the last handle to the first {lean}`j` boundary components*: for the last
handle $`(a, b)` of $`S^+(g + 1, m)` and $`t = b^{-1} a b p_1 \cdots p_j`
({lean}`handlePeripheralLoop j`), the automorphism sending {name}`b` to $`b t^k`, conjugating each
of $`p_1, \ldots, p_j` by $`t^k` and fixing the other generators. It fixes $`t`, and on the
abelianization it adds $`k ([a] + [p_1] + \cdots + [p_j])` to $`[b]`. -/
def handlePeripheralTwist (j : ℕ) (k : ℤ) : MulAut (Orientable (g + 1) m) :=
  MulAut.ofHomFamily (handlePeripheralTwistHom j) (handlePeripheralTwistHom_comp j)
    (handlePeripheralTwistHom_zero j) k

@[simp]
theorem handlePeripheralTwist_a (j : ℕ) (k : ℤ) (i : Fin (g + 1)) :
    handlePeripheralTwist j k (a (g + 1) m i) = a (g + 1) m i := by
  simp [handlePeripheralTwist, MulAut.ofHomFamily_apply, handlePeripheralTwistHom]

@[simp]
theorem handlePeripheralTwist_b_last (j : ℕ) (k : ℤ) :
    handlePeripheralTwist j k (b (g + 1) m (Fin.last g)) =
      b (g + 1) m (Fin.last g) * handlePeripheralLoop j ^ k := by
  simp [handlePeripheralTwist, MulAut.ofHomFamily_apply, handlePeripheralTwistHom]

@[simp]
theorem handlePeripheralTwist_b_castSucc (j : ℕ) (k : ℤ) (i : Fin g) :
    handlePeripheralTwist j k (b (g + 1) m i.castSucc) = b (g + 1) m i.castSucc := by
  simp [handlePeripheralTwist, MulAut.ofHomFamily_apply, handlePeripheralTwistHom,
    Fin.castSucc_ne_last]

@[simp]
theorem handlePeripheralTwist_peripheral_of_lt {j : ℕ} (k : ℤ) {l : Fin m} (hl : (l : ℕ) < j) :
    handlePeripheralTwist j k (peripheral (g + 1) m l) =
      (handlePeripheralLoop j ^ k)⁻¹ * peripheral (g + 1) m l * handlePeripheralLoop j ^ k := by
  simp [handlePeripheralTwist, MulAut.ofHomFamily_apply, handlePeripheralTwistHom, hl]

@[simp]
theorem handlePeripheralTwist_peripheral_of_le {j : ℕ} (k : ℤ) {l : Fin m} (hl : j ≤ l) :
    handlePeripheralTwist j k (peripheral (g + 1) m l) = peripheral (g + 1) m l := by
  simp [handlePeripheralTwist, MulAut.ofHomFamily_apply, handlePeripheralTwistHom, hl.not_gt]

/-- The twist fixes the loop $`b^{-1} a b p_1 \cdots p_j` it is built from. -/
@[simp]
theorem handlePeripheralTwist_handlePeripheralLoop (j : ℕ) (k : ℤ) :
    handlePeripheralTwist j k (handlePeripheralLoop (g := g) (m := m) j) =
      handlePeripheralLoop j := by
  rw [handlePeripheralTwist, MulAut.ofHomFamily_apply, handlePeripheralTwistHom_loop]

@[simp]
theorem handlePeripheralTwist_mul (j : ℕ) (k l : ℤ) :
    handlePeripheralTwist (g := g) (m := m) j k * handlePeripheralTwist j l =
      handlePeripheralTwist j (k + l) :=
  MulAut.ofHomFamily_mul _ _ _ k l

@[simp]
theorem handlePeripheralTwist_zero (j : ℕ) : handlePeripheralTwist (g := g) (m := m) j 0 = 1 :=
  MulAut.ofHomFamily_zero _ _ _

@[simp]
theorem handlePeripheralTwist_inv (j : ℕ) (k : ℤ) :
    (handlePeripheralTwist (g := g) (m := m) j k)⁻¹ = handlePeripheralTwist j (-k) :=
  MulAut.ofHomFamily_inv _ _ _ k

@[simp]
theorem handlePeripheralTwist_symm (j : ℕ) (k : ℤ) :
    (handlePeripheralTwist (g := g) (m := m) j k).symm = handlePeripheralTwist j (-k) :=
  MulAut.ofHomFamily_symm _ _ _ k

@[simp]
theorem handlePeripheralTwist_pow (j : ℕ) (k : ℤ) (n : ℕ) :
    handlePeripheralTwist (g := g) (m := m) j k ^ n = handlePeripheralTwist j (n * k) :=
  MulAut.ofHomFamily_pow _ _ _ k n

/-- The twist coupling the last handle to the boundary components sends each peripheral element
to a conjugate, so it is pure. -/
theorem handlePeripheralTwist_mem_pureMappingClassAut (j : ℕ) (k : ℤ) :
    handlePeripheralTwist j k ∈ pureMappingClassAut (g + 1) m := by
  refine mem_pureMappingClassAut.2 fun l ↦ ?_
  rcases lt_or_ge (l : ℕ) j with hl | hl
  · rw [handlePeripheralTwist_peripheral_of_lt k hl, isConj_comm, isConj_iff]
    exact ⟨(handlePeripheralLoop j ^ k)⁻¹, by group⟩
  · rw [handlePeripheralTwist_peripheral_of_le k hl]

end Orientable

end SurfaceGroup

end TauCeti
