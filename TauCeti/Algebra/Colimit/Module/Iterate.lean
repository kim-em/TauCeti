/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The colimit of a module along an endomorphism

For an endomorphism $`T` of a module $`M`, the _iterate colimit_
{forward}`Module.End.IterateColimit` of $`T`, written $`M[T^{-1}]`, is the direct limit of
$`M \to M \to M \to \cdots` whose transition maps are all $`T`. Writing
$`\operatorname{mk}(T, n, x)` for the class of $`x` in the $`n`-th copy of $`M`, the canonical map
$`\operatorname{of}(T) = \operatorname{mk}(T, 0)` intertwines $`T` with a linear automorphism
$`\operatorname{linearEquiv}(T)` of the colimit, whose inverse sends $`\operatorname{mk}(T, n, x)`
to $`\operatorname{mk}(T, n + 1, x)`. So $`\operatorname{mk}(T, n, x)` is $`T^{-n} x`: $`T` becomes
invertible on the colimit ({forward}`Module.End.IterateColimit.linearEquiv`), and linear maps out of
it are given by compatible families of maps on the stages
({forward}`Module.End.IterateColimit.lift`, {forward}`Module.End.IterateColimit.hom_ext`). A linear
map intertwining $`T` with an endomorphism $`S` of another module induces a linear map
$`M[T^{-1}] \to N[S^{-1}]` ({forward}`Module.End.IterateColimit.map`), functorially and compatibly
with the automorphisms induced by $`T` and $`S`.

Two elements of one stage agree in the colimit exactly when they agree after applying a power of
$`T` ({forward}`Module.End.IterateColimit.mk_eq_mk_iff`), so the kernel of the canonical map is the
stable kernel $`\bigsqcup_k \ker(T^k)` ({forward}`Module.End.IterateColimit.ker_of`).

This is the module counterpart of the ring version
{name (scope := "TauCeti.Algebra.Colimit.Ring.Iterate")}`RingHom.IterateColimit`, which it follows.

## Main definitions

* {forward}`Module.End.IterateColimit` of $`T`: the direct limit $`M[T^{-1}]` of $`M` along $`T`.
* {forward}`Module.End.IterateColimit.mk` of $`T` and $`n`, {forward}`Module.End.IterateColimit.of`
  of $`T`: the maps from the stages.
* {forward}`Module.End.IterateColimit.lift`: the universal property of the colimit.
* {forward}`Module.End.IterateColimit.linearEquiv` of $`T`: the automorphism of the colimit induced
  by $`T`.
* {forward}`Module.End.IterateColimit.map`: the map of iterate colimits induced by an intertwining
  linear map.

## Main results

* {forward}`Module.End.IterateColimit.mk_eq_mk_iff`:
  $`\operatorname{mk}(T, n, x) = \operatorname{mk}(T, n, y)` iff $`T^k x = T^k y` for some $`k`.
* {forward}`Module.End.IterateColimit.ker_of`: the kernel of the canonical map is the stable kernel.
* {forward}`Module.End.IterateColimit.map_id`, {forward}`Module.End.IterateColimit.map_comp`,
  {forward}`Module.End.IterateColimit.map_linearEquiv`: functoriality of the induced maps, and their
  compatibility with the induced automorphisms.
-/

public section

open LinearMap

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (T : Module.End R M)

namespace IterateColimit

/-- The transition maps $`T^{n - m}` of the directed system defining the iterate colimit. -/
def transition (m n : ℕ) (_ : m ≤ n) : Module.End R M :=
  T ^ (n - m)

theorem transition_apply {m n : ℕ} (h : m ≤ n) (x : M) :
    transition T m n h x = (T ^ (n - m)) x := by
  rw [transition]

instance directedSystem : DirectedSystem (fun _ : ℕ ↦ M) (transition T · · ·) where
  map_self i x := by rw [transition_apply, Nat.sub_self, pow_zero, one_apply_eq_self]
  map_map {k j i} hij hjk x := by
    rw [transition_apply, transition_apply, transition_apply, ← mul_apply_eq_comp, ← pow_add]
    congr 2
    omega

end IterateColimit

/-- The _iterate colimit_ $`M[T^{-1}]` of an endomorphism {lean}`T` of {lean}`M`: the direct limit
of $`M \to M \to M \to \cdots` along {lean}`T`, in which {lean}`T` becomes invertible
({forward}`Module.End.IterateColimit.linearEquiv`). -/
abbrev IterateColimit : Type _ :=
  Module.DirectLimit (fun _ : ℕ ↦ M) (IterateColimit.transition T)

namespace IterateColimit

/-- The map from the {lean}`n`-th copy of {lean}`M` to the iterate colimit;
$`\operatorname{mk}(T, n, x)` is $`T^{-n} x` for the automorphism
{lean}`Module.End.IterateColimit.linearEquiv T` induced by {lean}`T`. -/
noncomputable def mk (n : ℕ) : M →ₗ[R] T.IterateColimit :=
  Module.DirectLimit.of R ℕ (fun _ : ℕ ↦ M) (transition T) n

/-- {lean}`mk T n` is the canonical map of the {lean}`n`-th stage into the direct limit. -/
theorem mk_def (n : ℕ) : mk T n = Module.DirectLimit.of R ℕ (fun _ : ℕ ↦ M) (transition T) n :=
  (rfl)

/-- The canonical map from {lean}`M` to its iterate colimit along {lean}`T`. -/
noncomputable def of : M →ₗ[R] T.IterateColimit :=
  mk T 0

@[simp]
theorem mk_zero : mk T 0 = of T :=
  (rfl)

variable {T}

/-- The class of $`T^k x` in the $`(n + k)`-th copy of {lean}`M` is the class of {lean}`x` in the
{lean}`n`-th. -/
@[simp]
theorem mk_add_pow_apply (n k : ℕ) (x : M) : mk T (n + k) ((T ^ k) x) = mk T n x := by
  have h := Module.DirectLimit.of_f (R := R) (G := fun _ : ℕ ↦ M) (f := transition T)
    (hij := Nat.le_add_right n k) (x := x)
  rwa [transition_apply, Nat.add_sub_cancel_left, ← mk_def, ← mk_def] at h

@[simp]
theorem mk_succ_apply (n : ℕ) (x : M) : mk T (n + 1) (T x) = mk T n x := by
  rw [← mk_add_pow_apply n 1 x, pow_one]

theorem of_eq_mk (n : ℕ) (x : M) : of T x = mk T n ((T ^ n) x) := by
  rw [← mk_zero, ← mk_add_pow_apply 0 n x, zero_add]

/-- Every element of the iterate colimit is $`\operatorname{mk}(T, n, x)` for some stage $`n` and
$`x : M`. -/
theorem exists_eq_mk (z : T.IterateColimit) : ∃ (n : ℕ) (x : M), z = mk T n x := by
  obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of z
  exact ⟨n, x, by rw [mk_def]⟩

/-- *Equality in the iterate colimit.* Two elements of the same stage agree in the colimit
exactly when they agree after applying some power of {lean}`T`. -/
theorem mk_eq_mk_iff {n : ℕ} {x y : M} :
    mk T n x = mk T n y ↔ ∃ k : ℕ, (T ^ k) x = (T ^ k) y := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [mk_def] at h
    obtain ⟨j, _, hxy⟩ := Module.DirectLimit.exists_eq_of_of_eq h
    rw [transition_apply, transition_apply] at hxy
    exact ⟨j - n, hxy⟩
  · rw [← mk_add_pow_apply n k x, ← mk_add_pow_apply n k y, hk]

/-- An element of a stage vanishes in the iterate colimit exactly when some power of {lean}`T` kills
it. -/
theorem mk_eq_zero_iff {n : ℕ} {x : M} : mk T n x = 0 ↔ ∃ k : ℕ, (T ^ k) x = 0 := by
  rw [← map_zero (mk T n), mk_eq_mk_iff]
  simp only [map_zero]

theorem of_eq_of_iff {x y : M} : of T x = of T y ↔ ∃ k : ℕ, (T ^ k) x = (T ^ k) y :=
  mk_eq_mk_iff

theorem of_eq_zero_iff {x : M} : of T x = 0 ↔ ∃ k : ℕ, (T ^ k) x = 0 :=
  mk_eq_zero_iff

/-- The kernel of the canonical map to the iterate colimit is the stable kernel of {lean}`T`. -/
theorem ker_of : ker (of T) = ⨆ k, ker (T ^ k) := by
  ext x
  rw [mem_ker, of_eq_zero_iff,
    Submodule.mem_iSup_of_directed (fun k ↦ ker (T ^ k)) T.iterateKer.monotone.directed_le]
  simp only [mem_ker]

/-! ### The universal property -/

section Lift

variable {P : Type*} [AddCommMonoid P] [Module R P]

variable (T) in
/-- *The universal property of the iterate colimit.* A sequence of linear maps
{lean}`fun n => (g n : M →ₗ[R] P)` with $`g (n + 1) \circ T = g n` induces a linear map from the
iterate colimit, sending $`\operatorname{mk}(T, n, x)` to $`g(n)(x)`. -/
noncomputable def lift (g : ℕ → M →ₗ[R] P) (hg : ∀ n x, g (n + 1) (T x) = g n x) :
    T.IterateColimit →ₗ[R] P :=
  Module.DirectLimit.lift R ℕ (fun _ : ℕ ↦ M) (transition T) g fun m n hmn x ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [transition_apply, Nat.add_sub_cancel_left]
    clear hmn
    induction k with
    | zero => rw [pow_zero, one_apply_eq_self, add_zero]
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ← add_assoc, hg, ih]

@[simp]
theorem lift_mk (g : ℕ → M →ₗ[R] P) (hg : ∀ n x, g (n + 1) (T x) = g n x) (n : ℕ) (x : M) :
    lift T g hg (mk T n x) = g n x := by
  rw [lift, mk_def, Module.DirectLimit.lift_of]

@[simp]
theorem lift_of (g : ℕ → M →ₗ[R] P) (hg : ∀ n x, g (n + 1) (T x) = g n x) (x : M) :
    lift T g hg (of T x) = g 0 x :=
  lift_mk g hg 0 x

/-- Linear maps out of the iterate colimit agree once they agree on every stage. -/
@[ext]
theorem hom_ext {g₁ g₂ : T.IterateColimit →ₗ[R] P} (h : ∀ n, g₁ ∘ₗ mk T n = g₂ ∘ₗ mk T n) :
    g₁ = g₂ :=
  Module.DirectLimit.hom_ext fun n ↦ by rw [← mk_def]; exact h n

end Lift

/-! ### The automorphism induced by $`T` -/

variable (T) in
/-- The linear automorphism of the iterate colimit induced by {lean}`T`: it sends
$`\operatorname{mk}(T, n, x)` to $`\operatorname{mk}(T, n, T(x))`, and its inverse sends
$`\operatorname{mk}(T, n, x)` to $`\operatorname{mk}(T, n + 1, x)`. -/
noncomputable def linearEquiv : T.IterateColimit ≃ₗ[R] T.IterateColimit :=
  LinearEquiv.ofLinearMap
    (lift T (fun n ↦ mk T n ∘ₗ T) fun n x ↦ by rw [comp_apply, comp_apply, mk_succ_apply])
    (lift T (fun n ↦ mk T (n + 1)) fun n x ↦ mk_succ_apply (n + 1) x)
    (by ext n x; simp)
    (by ext n x; simp)

@[simp]
theorem linearEquiv_mk (n : ℕ) (x : M) : linearEquiv T (mk T n x) = mk T n (T x) := by
  rw [linearEquiv, LinearEquiv.coe_ofLinearMap, lift_mk, comp_apply]

@[simp]
theorem linearEquiv_symm_mk (n : ℕ) (x : M) :
    (linearEquiv T).symm (mk T n x) = mk T (n + 1) x := by
  rw [linearEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap, lift_mk]

/-- The canonical map from {lean}`M` to its iterate colimit intertwines {lean}`T` with the induced
automorphism. -/
@[simp]
theorem linearEquiv_of (x : M) : linearEquiv T (of T x) = of T (T x) :=
  linearEquiv_mk 0 x

@[simp]
theorem linearEquiv_symm_of (x : M) : (linearEquiv T).symm (of T x) = mk T 1 x :=
  linearEquiv_symm_mk 0 x

/-! ### Functoriality -/

section Map

variable {N P : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {S : Module.End R N} {U : Module.End R P}

variable (T S) in
/-- The map of iterate colimits induced by a linear map {lean}`f : M →ₗ[R] N` intertwining {lean}`T`
with {lean}`S`; it sends $`\operatorname{mk}(T, n, x)` to $`\operatorname{mk}(S, n, f(x))`. -/
noncomputable def map (f : M →ₗ[R] N) (hf : S ∘ₗ f = f ∘ₗ T) :
    T.IterateColimit →ₗ[R] S.IterateColimit :=
  lift T (fun n ↦ mk S n ∘ₗ f) fun n x ↦ by
    rw [comp_apply, comp_apply, ← mk_succ_apply n (f x)]
    exact congr_arg _ (LinearMap.congr_fun hf x).symm

@[simp]
theorem map_mk (f : M →ₗ[R] N) (hf : S ∘ₗ f = f ∘ₗ T) (n : ℕ) (x : M) :
    map T S f hf (mk T n x) = mk S n (f x) := by
  rw [map, lift_mk, comp_apply]

@[simp]
theorem map_of (f : M →ₗ[R] N) (hf : S ∘ₗ f = f ∘ₗ T) (x : M) :
    map T S f hf (of T x) = of S (f x) :=
  map_mk f hf 0 x

@[simp]
theorem map_id : map T T LinearMap.id ((comp_id T).trans (id_comp T).symm) = LinearMap.id := by
  ext n x
  simp

theorem map_comp (f : M →ₗ[R] N) (hf : S ∘ₗ f = f ∘ₗ T) (g : N →ₗ[R] P) (hg : U ∘ₗ g = g ∘ₗ S) :
    map T U (g ∘ₗ f) (by rw [← comp_assoc, hg, comp_assoc, hf, comp_assoc]) =
      map S U g hg ∘ₗ map T S f hf := by
  ext n x
  simp

/-- The induced map of iterate colimits commutes with the automorphisms induced by {lean}`T` and
{lean}`S`. -/
theorem map_linearEquiv (f : M →ₗ[R] N) (hf : S ∘ₗ f = f ∘ₗ T) (z : T.IterateColimit) :
    map T S f hf (linearEquiv T z) = linearEquiv S (map T S f hf z) := by
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  rw [linearEquiv_mk, map_mk, map_mk, linearEquiv_mk]
  exact congr_arg _ (LinearMap.congr_fun hf x).symm

end Map

end IterateColimit

end Module.End
