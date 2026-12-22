/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
import scripts.DocRoles

set_option doc.verso true

/-!
# The colimit of a semiring along an endomorphism

For a ring endomorphism $`\varphi` of a semiring $`R`, the _iterate colimit_
{forward}`RingHom.IterateColimit` φ is the sequential colimit $`R \to R \to R \to \cdots` whose
transition maps are all $`\varphi`. Writing $`mk \varphi n x` for the class of $`x` in the $`n`-th
copy of $`R`, it is the element $`\varphi^{-n} x`: the canonical map $`of \varphi = mk \varphi 0`
intertwines $`\varphi` with a ring automorphism {forward}`RingHom.IterateColimit.ringEquiv` φ of the
colimit, whose inverse sends $`mk \varphi n x` to $`mk \varphi (n + 1) x`. This is the universal way
of making $`\varphi` invertible.

Two elements of one stage agree in the colimit exactly when they agree after applying a power of
$`\varphi` ({forward}`RingHom.IterateColimit.mk_eq_mk_iff`). A map $`g`, a ring homomorphism from
$`R` to $`S`, intertwining $`\varphi` with an endomorphism $`\psi` of $`S` induces a ring map of
colimits ({forward}`RingHom.IterateColimit.map`). It is injective exactly when every pair of
elements of $`R` identified by $`g` after some power of $`\psi` is identified by some power of
$`\varphi`, and surjective exactly when every element of $`S` is carried into the image of $`g` by
some power of $`\psi`, which may depend on the element.

For the $`p`-th power map of a ring in which $`p` vanishes this colimit is the perfection
({name (scope := "TauCeti.RingTheory.Perfect.Colimit")}`TauCeti.ColimitPerfection`, compare
{name (scope := "Mathlib.FieldTheory.PerfectClosure")}`PerfectClosure`); for the Witt vector
Frobenius $`F` of $`W(A)` it is the ring $`W(A)[1/F]` of Frobenius-inverted Witt vectors.

## Main definitions

* {forward}`RingHom.IterateColimit` φ: the colimit of $`R \to R \to \cdots` along $`\varphi`.
* {forward}`RingHom.IterateColimit.mk` φ n, {forward}`RingHom.IterateColimit.of` φ: the maps from
  the stages.
* {forward}`RingHom.IterateColimit.lift`: the universal property of the colimit.
* {forward}`RingHom.IterateColimit.ringEquiv` φ: the automorphism of the colimit induced by
  $`\varphi`.
* {forward}`RingHom.IterateColimit.map`: the map of colimits induced by a map intertwining
  endomorphisms.

## Main results

* {forward}`RingHom.IterateColimit.mk_eq_mk_iff`: $`mk \varphi n x = mk \varphi n y` iff
  $`\varphi^k x = \varphi^k y` for some $`k`.
* {forward}`RingHom.IterateColimit.of_injective_iff`,
  {forward}`RingHom.IterateColimit.of_bijective_iff`: the map from $`R` to the colimit is injective,
  resp. bijective, exactly when $`\varphi` is.
* {forward}`RingHom.IterateColimit.map_injective_iff`,
  {forward}`RingHom.IterateColimit.map_surjective_iff`: criteria for the induced map of colimits to
  be injective or surjective.
* {forward}`RingHom.IterateColimit.map_surjective`: a surjective map induces a surjection on
  colimits.
-/

public noncomputable section

namespace RingHom

variable {R : Type*} [Semiring R] (φ : R →+* R)

namespace IterateColimit

/-- The transition maps $`\varphi^{n - m}` of the direct system defining the iterate colimit. -/
def transition (m n : ℕ) (_ : m ≤ n) : R →+* R :=
  φ ^ (n - m)

theorem transition_apply {m n : ℕ} (h : m ≤ n) (x : R) : transition φ m n h x = φ^[n - m] x := by
  rw [transition, coe_pow]

instance directedSystem : DirectedSystem (fun _ : ℕ ↦ R) (transition φ · · ·) where
  map_self x := by simp [transition_apply]
  map_map {k j i} hij hjk x := by
    simp only [transition_apply, ← Function.iterate_add_apply]
    congr 1
    omega

end IterateColimit

/-- The _iterate colimit_ of a ring endomorphism {lean}`φ` of {lean}`R`: the sequential colimit of
$`R \to R \to R \to \cdots` along {lean}`φ`, in which {lean}`φ` becomes invertible. It is an
abbreviation so that it inherits the (commutative) semiring or ring structure of the direct limit.
-/
abbrev IterateColimit : Type _ :=
  DirectLimit (fun _ : ℕ ↦ R) (IterateColimit.transition φ)

namespace IterateColimit

/-- The map from the {lean}`n`-th copy of {lean}`R` to the iterate colimit; $`mk \varphi n x` is
$`\varphi^{-n} x`. -/
def mk (n : ℕ) : R →+* φ.IterateColimit :=
  DirectLimit.Ring.of (fun _ : ℕ ↦ R) (transition φ) n

/-- The canonical map from {lean}`R` to its iterate colimit along {lean}`φ`. -/
def of : R →+* φ.IterateColimit :=
  mk φ 0

@[simp]
theorem mk_zero : mk φ 0 = of φ :=
  (rfl)

variable {φ}

/-- {lean}`mk φ n x` is the class of the pair $`\langle n, x\rangle` in the quotient defining the
direct limit; this is Mathlib's {name}`DirectLimit.Ring.of_apply`. It connects {name}`mk` with
Mathlib's lemmas about these classes, such as {name}`DirectLimit.exists_eq_mk` and
{name}`Quotient.eq`. -/
theorem mk_def (n : ℕ) (x : R) : mk φ n x = ⟦⟨n, x⟩⟧ := by
  rw [mk, DirectLimit.Ring.of_apply]

/-- Every element of the iterate colimit is $`mk \varphi n x` for some stage $`n` and $`x : R`. -/
theorem exists_eq_mk (z : φ.IterateColimit) : ∃ (n : ℕ) (x : R), z = mk φ n x := by
  obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
  exact ⟨n, x, (mk_def n x).symm⟩

/-- Two elements of the iterate colimit come from a common stage. -/
theorem exists_eq_mk₂ (z w : φ.IterateColimit) :
    ∃ (n : ℕ) (x y : R), z = mk φ n x ∧ w = mk φ n y := by
  obtain ⟨n, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ z w
  exact ⟨n, x, y, (mk_def n x).symm, (mk_def n y).symm⟩

/-- The class of $`\varphi^k x` in the $`(n + k)`-th copy of {lean}`R` is the class of {lean}`x` in
the {lean}`n`-th. -/
@[simp]
theorem mk_add_iterate (n k : ℕ) (x : R) : mk φ (n + k) (φ^[k] x) = mk φ n x := by
  have h := DirectLimit.Ring.of_f (G := fun _ : ℕ ↦ R) (f := transition φ)
    (Nat.le_add_right n k) x
  rwa [transition_apply, Nat.add_sub_cancel_left] at h

@[simp]
theorem mk_succ_apply (n : ℕ) (x : R) : mk φ (n + 1) (φ x) = mk φ n x :=
  mk_add_iterate n 1 x

theorem of_eq_mk (n : ℕ) (x : R) : of φ x = mk φ n (φ^[n] x) := by
  rw [← mk_zero, ← mk_add_iterate 0 n x, zero_add]

/-- *Equality in the iterate colimit.* Two elements of the same stage agree in the colimit
exactly when they agree after applying some power of {lean}`φ`. -/
theorem mk_eq_mk_iff {n : ℕ} {x y : R} :
    mk φ n x = mk φ n y ↔ ∃ k : ℕ, φ^[k] x = φ^[k] y := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [mk_def, mk_def] at h
    obtain ⟨i, hx, hy, hxy⟩ := Quotient.eq.1 h
    exact ⟨i - n, by simpa only [transition_apply] using hxy⟩
  · rw [← mk_add_iterate n k x, ← mk_add_iterate n k y, hk]

theorem mk_eq_zero_iff {n : ℕ} {x : R} : mk φ n x = 0 ↔ ∃ k : ℕ, φ^[k] x = 0 := by
  rw [← map_zero (mk φ n), mk_eq_mk_iff]
  simp only [iterate_map_zero]

theorem of_eq_of_iff {x y : R} : of φ x = of φ y ↔ ∃ k : ℕ, φ^[k] x = φ^[k] y :=
  mk_eq_mk_iff

theorem of_eq_zero_iff {x : R} : of φ x = 0 ↔ ∃ k : ℕ, φ^[k] x = 0 :=
  mk_eq_zero_iff

/-! ### The universal property -/

section Lift

variable {S : Type*} [Semiring S]

variable (φ) in
/-- *The universal property of the iterate colimit.* A sequence of ring maps $`g(n) \colon R \to S`
with $`g (n + 1) \circ \varphi = g n` induces a ring map from the iterate colimit, sending
$`mk \varphi n x` to {lean}`fun n x => g n x`. -/
def lift (g : ℕ → R →+* S) (hg : ∀ n x, g (n + 1) (φ x) = g n x) : φ.IterateColimit →+* S :=
  DirectLimit.Ring.lift (fun _ : ℕ ↦ R) (transition φ) S g fun m n hmn x ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [transition_apply, Nat.add_sub_cancel_left]
    clear hmn
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← add_assoc, hg, ih]

@[simp]
theorem lift_mk (g : ℕ → R →+* S) (hg : ∀ n x, g (n + 1) (φ x) = g n x) (n : ℕ) (x : R) :
    lift φ g hg (mk φ n x) = g n x :=
  (rfl)

@[simp]
theorem lift_of (g : ℕ → R →+* S) (hg : ∀ n x, g (n + 1) (φ x) = g n x) (x : R) :
    lift φ g hg (of φ x) = g 0 x :=
  (rfl)

/-- Ring maps out of the iterate colimit agree once they agree on every stage. -/
@[ext]
theorem hom_ext {g₁ g₂ : φ.IterateColimit →+* S} (h : ∀ n, g₁.comp (mk φ n) = g₂.comp (mk φ n)) :
    g₁ = g₂ :=
  DirectLimit.Ring.hom_ext _ h

end Lift

/-! ### The automorphism induced by $`\varphi` -/

variable (φ) in
/-- The ring automorphism of the iterate colimit induced by {lean}`φ`: it sends $`mk \varphi n x` to
$`mk \varphi n (\varphi x)`, and its inverse sends $`mk \varphi n x` to $`mk \varphi (n + 1) x`. -/
def ringEquiv : φ.IterateColimit ≃+* φ.IterateColimit :=
  RingEquiv.ofRingHom
    (lift φ (fun n ↦ (mk φ n).comp φ) fun n x ↦ by simp)
    (lift φ (fun n ↦ mk φ (n + 1)) fun n x ↦ by simp)
    (by ext n x; simp)
    (by ext n x; simp)

@[simp]
theorem ringEquiv_mk (n : ℕ) (x : R) : ringEquiv φ (mk φ n x) = mk φ n (φ x) :=
  (rfl)

@[simp]
theorem ringEquiv_symm_mk (n : ℕ) (x : R) : (ringEquiv φ).symm (mk φ n x) = mk φ (n + 1) x :=
  (rfl)

/-- The map from {lean}`R` to its iterate colimit intertwines {lean}`φ` with the induced
automorphism. -/
@[simp]
theorem ringEquiv_of (x : R) : ringEquiv φ (of φ x) = of φ (φ x) :=
  ringEquiv_mk 0 x

@[simp]
theorem ringEquiv_symm_of (x : R) : (ringEquiv φ).symm (of φ x) = mk φ 1 x :=
  ringEquiv_symm_mk 0 x

/-- {lean}`of φ` is injective exactly when {lean}`φ` is. -/
theorem of_injective_iff : Function.Injective (of φ) ↔ Function.Injective φ := by
  refine ⟨fun h x y hxy ↦ h (of_eq_of_iff.2 ⟨1, hxy⟩), fun h x y hxy ↦ ?_⟩
  obtain ⟨k, hk⟩ := of_eq_of_iff.1 hxy
  exact (h.iterate k) hk

/-- *An invertible endomorphism needs no colimit*: {lean}`of φ` is bijective exactly when {lean}`φ`
is. -/
theorem of_bijective_iff : Function.Bijective (of φ) ↔ Function.Bijective φ := by
  refine ⟨fun h ↦ ⟨of_injective_iff.1 h.1, fun x ↦ ?_⟩, fun h ↦ ⟨of_injective_iff.2 h.1, ?_⟩⟩
  · -- `mk φ 1 x` comes from some `y`, and then `x = φ y` because `φ` is injective.
    obtain ⟨y, hy⟩ := h.2 (mk φ 1 x)
    rw [of_eq_mk 1, Function.iterate_one, mk_eq_mk_iff] at hy
    obtain ⟨k, hk⟩ := hy
    exact ⟨y, (of_injective_iff.1 h.1).iterate k hk⟩
  · intro z
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    obtain ⟨y, rfl⟩ := (h.2.iterate n) x
    exact ⟨y, of_eq_mk n y⟩

/-! ### Functoriality -/

section Map

variable {S T : Type*} [Semiring S] [Semiring T] {ψ : S →+* S} {χ : T →+* T}

variable (φ ψ) in
/-- The map of iterate colimits induced by a ring map {lean}`g : R →+* S` intertwining {lean}`φ`
with {lean}`ψ`; it sends $`mk \varphi n x` to $`mk \psi n (g x)`. -/
def map (g : R →+* S) (hg : Function.Semiconj g φ ψ) : φ.IterateColimit →+* ψ.IterateColimit :=
  lift φ (fun n ↦ (mk ψ n).comp g) fun n x ↦ by simp [hg x]

@[simp]
theorem map_mk (g : R →+* S) (hg : Function.Semiconj g φ ψ) (n : ℕ) (x : R) :
    map φ ψ g hg (mk φ n x) = mk ψ n (g x) :=
  (rfl)

@[simp]
theorem map_of (g : R →+* S) (hg : Function.Semiconj g φ ψ) (x : R) :
    map φ ψ g hg (of φ x) = of ψ (g x) :=
  (rfl)

@[simp]
theorem map_id : map φ φ (RingHom.id R) (Function.Semiconj.id_left) = RingHom.id _ := by
  ext n x
  simp

theorem map_comp (g : R →+* S) (hg : Function.Semiconj g φ ψ) (h : S →+* T)
    (hh : Function.Semiconj h ψ χ) :
    map φ χ (h.comp g) (hh.comp_left hg) = (map ψ χ h hh).comp (map φ ψ g hg) := by
  ext n x
  simp

/-- The induced map of colimits commutes with the automorphisms induced by {lean}`φ` and {lean}`ψ`.
-/
theorem map_ringEquiv (g : R →+* S) (hg : Function.Semiconj g φ ψ) (z : φ.IterateColimit) :
    map φ ψ g hg (ringEquiv φ z) = ringEquiv ψ (map φ ψ g hg z) := by
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  simp [hg x]

/-- *Injectivity of the induced map of colimits.* The map induced by {lean}`g` is injective exactly
when any two elements of {lean}`R` that {lean}`g` identifies after some power of {lean}`ψ` are
already identified by some power of {lean}`φ`. -/
theorem map_injective_iff (g : R →+* S) (hg : Function.Semiconj g φ ψ) :
    Function.Injective (map φ ψ g hg) ↔
      ∀ x y, (∃ k, ψ^[k] (g x) = ψ^[k] (g y)) → ∃ k, φ^[k] x = φ^[k] y := by
  refine ⟨fun h x y hxy ↦ of_eq_of_iff.1 (h ?_), fun h z w hzw ↦ ?_⟩
  · simpa only [map_of] using of_eq_of_iff.2 hxy
  · obtain ⟨n, x, y, rfl, rfl⟩ := exists_eq_mk₂ z w
    simp only [map_mk, mk_eq_mk_iff] at hzw
    exact mk_eq_mk_iff.2 (h x y hzw)

/-- *Surjectivity of the induced map of colimits.* The map induced by {lean}`g` is surjective
exactly when each element of {lean}`S` is carried into the image of {lean}`g` by some power of
{lean}`ψ` depending on it. -/
theorem map_surjective_iff (g : R →+* S) (hg : Function.Semiconj g φ ψ) :
    Function.Surjective (map φ ψ g hg) ↔ ∀ y, ∃ k x, ψ^[k] y = g x := by
  refine ⟨fun h y ↦ ?_, fun h z ↦ ?_⟩
  · -- If `of ψ y = mk ψ n (g x)`, then `ψⁿ⁺ᵏ y = g (φᵏ x)` for some `k`.
    obtain ⟨z, hz⟩ := h (of ψ y)
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [map_mk, of_eq_mk n, mk_eq_mk_iff] at hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨k + n, φ^[k] x, ?_⟩
    rw [Function.iterate_add_apply, ← hk, (hg.iterate_right k) x]
  · -- `mk ψ n y = mk ψ (n + k) (ψᵏ y) = mk ψ (n + k) (g x)`.
    obtain ⟨n, y, rfl⟩ := exists_eq_mk z
    obtain ⟨k, x, hx⟩ := h y
    exact ⟨mk φ (n + k) x, by rw [map_mk, ← hx, mk_add_iterate]⟩

/-- A surjective ring homomorphism intertwining two endomorphisms induces a surjective map of
their iterate colimits. -/
theorem map_surjective {g : R →+* S} (hg : Function.Semiconj g φ ψ)
    (hsurj : Function.Surjective g) : Function.Surjective (map φ ψ g hg) := by
  refine (map_surjective_iff g hg).2 fun y ↦ ?_
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨0, x, hx.symm⟩

end Map

end IterateColimit

end RingHom
