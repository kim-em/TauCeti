/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The descending filtration cut out by the powers of a linear character

Let $`\rho` be a representation of a group $`G` on a module $`U` over a commutative ring $`R`, and
let $`\psi`, a monoid homomorphism from $`G` to the group of units $`R^\times` be a linear
character. For a submodule $`N \le U`, the *character step* {forward}`Representation.charStep`
applied to ρ, ψ and N is the submodule of those $`u` with $`\rho g u - \psi g \cdot u \in N` for
every $`g`. When $`N` is $`G`-stable it contains $`N`, is again $`G`-stable, and is the preimage of
the $`\psi`-eigenspace of the quotient representation on $`U / N`; for $`N = \bot` and the trivial
character it is the invariant submodule of $`\rho`.

Iterating the step with the powers of a character $`\chi` from a top index $`n` downwards gives the
*character filtration*: {forward}`Representation.charFiltration` applied to ρ, χ, n and i is $`\bot`
for $`n \le i`, and for $`i < n` it is the $`\chi^i`-step of the next term. It is a descending chain
of subrepresentations $`0 = U_n \le U_{n-1} \le \dots \le U_0 \le U`, and $`G` acts on each graded
piece $`U_i / U_{i+1}` through $`\chi^i`. The order matters: the term $`U_i` is the largest
submodule containing $`U_{i+1}` on whose quotient by $`U_{i+1}` the group acts by $`\chi^i`, so the
higher powers of $`\chi` are split off first. Applied to the cyclotomic character of a Galois
representation this is the filtration used by Fontaine to show that a seven-adic crystalline
representation of the absolute Galois group of $`\mathbb{Q}` with Hodge–Tate weights in $`[0, 3]`,
unramified away from seven, is an iterated extension of powers of the cyclotomic character; that
exhaustiveness statement ($`U_0 = U`) is arithmetic and is not proved here. This file supplies the
purely representation-theoretic construction, valid for every coefficient ring, in particular for
finite $`\mathbb{Z} / p^k`-modules and for vector spaces.

## Main definitions

* {forward}`Representation.charStep`: the preimage of the $`\psi`-eigenspace modulo a submodule.
* {forward}`Representation.charFiltration`: the descending filtration by the steps of $`\chi^i`.

## Main results

* {forward}`Representation.mem_charStep`: membership is the family of congruences
  $`\rho g u - \psi g \cdot u \in N`.
* {forward}`Representation.le_charStep`, {forward}`Representation.charStep_le_comap`: for stable
  $`N`, the step contains $`N` and is stable.
* {forward}`Representation.charStep_eq_comap_mkQ`: the step is the preimage of the
  $`\psi`-eigenspace of $`U / N`.
* {forward}`Representation.charStep_one_bot`: the step of the trivial character over $`\bot` is the
  invariant submodule.
* {forward}`Representation.comap_charStep`: steps pull back along intertwining maps.
* {forward}`Representation.charFiltration_of_lt`, {forward}`Representation.charFiltration_of_le`:
  the recursive description of the filtration.
* {forward}`Representation.charFiltration_antitone`,
  {forward}`Representation.charFiltration_le_comap`: the filtration is descending and consists of
  subrepresentations.
* {forward}`Representation.sub_mem_charFiltration_succ`: $`G` acts on $`U_i / U_{i+1}` through
  $`\chi^i`.
* {forward}`Representation.map_charFiltration_le_restrictScalars`,
  {forward}`Representation.map_charFiltration_le`: intertwining maps, possibly into a representation
  over an $`R`-algebra, respect the filtration.
* {forward}`Representation.charFiltration_eq_iInf_comap`,
  {forward}`Representation.comap_charFiltration_of_injective`,
  {forward}`Representation.Equiv.map_charFiltration`: the filtration is the intersection of its
  preimages under a family of intertwining maps with no common kernel; in particular it restricts to
  subrepresentations and is invariant under isomorphism.
* {forward}`Representation.charFiltration_eq_top_iff`: on a representation where $`G` acts through
  the scalar character $`\chi^j`, the term $`U_i` is everything exactly when $`i \le j`, provided
  the differences $`\chi^k - \chi^j` take a unit value for $`j < k < n`.
* {forward}`Representation.subsingleton_of_forall_charFiltration_succ_eq`,
  {forward}`Representation.apply_eq_pow_smul_of_forall_charFiltration_succ_eq`: if the filtration is
  exhaustive, $`U_0 = U`, and every graded piece vanishes, then $`U = 0`; if every graded piece
  except that of index $`j` vanishes, then $`G` acts on $`U` through $`\chi^j`.

## References

* J.-M. Fontaine, _Schémas propres et lisses sur Z_, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; §§2.1–2.2.
-/

public section

namespace Representation

variable {R G U W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup W] [Module R W]

section Monoid

variable [Monoid G] (ρ : Representation R G U) (σ : Representation R G W)

/-- *The character step.* For a linear character {lean}`ψ` and a submodule {lean}`N`, the submodule
of those $`u` with $`\rho g u - \psi g \cdot u \in N` for every $`g : G`, the intersection over $`g`
of the preimages of {lean}`N` under $`\rho g - \psi g \cdot id`. When {lean}`N` is {lean}`G`-stable
it is the preimage of the {lean}`ψ`-eigenspace of the quotient representation on $`U / N`
({forward}`charStep_eq_comap_mkQ`). -/
def charStep (ψ : G →* Rˣ) (N : Submodule R U) : Submodule R U :=
  ⨅ g : G, N.comap (ρ g - (ψ g : R) • LinearMap.id)

variable {ρ} {ψ : G →* Rˣ} {N N' : Submodule R U} {u : U}

@[simp]
theorem mem_charStep : u ∈ ρ.charStep ψ N ↔ ∀ g : G, ρ g u - (ψ g : R) • u ∈ N := by
  simp [charStep, Submodule.mem_iInf]

variable (ρ ψ) in
theorem charStep_mono : Monotone (ρ.charStep ψ) :=
  fun _ _ h _ hu ↦ mem_charStep.2 fun g ↦ h (mem_charStep.1 hu g)

@[gcongr]
theorem charStep_le_charStep (h : N ≤ N') : ρ.charStep ψ N ≤ ρ.charStep ψ N' :=
  charStep_mono ρ ψ h

variable (ρ ψ) in
@[simp]
theorem charStep_top : ρ.charStep ψ ⊤ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_charStep.2 fun _ ↦ Submodule.mem_top

/-- The step over $`\bot` is the {lean}`ψ`-eigenspace: the vectors on which each $`g` acts by
$`\psi g`.
-/
theorem mem_charStep_bot : u ∈ ρ.charStep ψ ⊥ ↔ ∀ g : G, ρ g u = (ψ g : R) • u := by
  simp [sub_eq_zero]

/-- A {lean}`G`-stable submodule is contained in each of its character steps. -/
theorem le_charStep (hN : ∀ g, N ≤ N.comap (ρ g)) : N ≤ ρ.charStep ψ N :=
  fun _ hu ↦ mem_charStep.2 fun g ↦ N.sub_mem (hN g hu) (N.smul_mem _ hu)

/-- For a {lean}`G`-stable submodule {lean}`N`, the character step is the preimage in {lean}`U` of
the {lean}`ψ`-eigenspace of the quotient representation on $`U / N`. -/
theorem charStep_eq_comap_mkQ (hN : ∀ g, N ≤ N.comap (ρ g)) :
    ρ.charStep ψ N = ((ρ.quotient N hN).charStep ψ ⊥).comap N.mkQ := by
  ext u
  simp [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]

/-- Character steps pull back along intertwining maps. -/
theorem comap_charStep (f : IntertwiningMap ρ σ) (N : Submodule R W) :
    (σ.charStep ψ N).comap f.toLinearMap = ρ.charStep ψ (N.comap f.toLinearMap) := by
  ext u
  simp [f.isIntertwining]

/-- An intertwining map carries a character step into the step of the image. -/
theorem map_charStep_le (f : IntertwiningMap ρ σ) (N : Submodule R U) :
    (ρ.charStep ψ N).map f.toLinearMap ≤ σ.charStep ψ (N.map f.toLinearMap) := by
  rw [Submodule.map_le_iff_le_comap, comap_charStep]
  exact charStep_mono ρ ψ (Submodule.le_comap_map _ _)

end Monoid

section Group

variable [Group G] {ρ : Representation R G U} {ψ : G →* Rˣ} {N : Submodule R U}

variable (ρ) in
/-- For the trivial character, the step over $`\bot` is the invariant submodule. -/
@[simp]
theorem charStep_one_bot : ρ.charStep 1 ⊥ = ρ.invariants := by
  ext u
  simp [mem_invariants, sub_eq_zero]

/-- The character step of a {lean}`G`-stable submodule is {lean}`G`-stable. -/
theorem charStep_le_comap (hN : ∀ g, N ≤ N.comap (ρ g)) (h : G) :
    ρ.charStep ψ N ≤ (ρ.charStep ψ N).comap (ρ h) := by
  intro u hu
  refine mem_charStep.2 fun g ↦ ?_
  have hψ : ψ (h⁻¹ * g * h) = ψ g := by
    rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  have hρ : ρ h * ρ (h⁻¹ * g * h) = ρ g * ρ h := by
    rw [← map_mul, ← map_mul]
    group
  have key : ρ g (ρ h u) - (ψ g : R) • ρ h u =
      ρ h (ρ (h⁻¹ * g * h) u - (ψ (h⁻¹ * g * h) : R) • u) := by
    rw [map_sub, map_smul, hψ, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hρ]
  rw [key]
  exact hN h (mem_charStep.1 hu _)

end Group

/-! ### The character filtration -/

section Filtration

variable [Monoid G] (ρ : Representation R G U) (σ : Representation R G W) (χ : G →* Rˣ)

/-- *The character filtration.* For a linear character {lean}`χ` and a top index {lean}`n`, the term
of index {lean}`i` is $`\bot` for $`n \le i`, and for $`i < n` it is the $`\chi^i`-character step of
the term of index $`i + 1`. Thus it is built downwards from $`U_n = \bot`, splitting off
$`\chi^{n - 1}` first and $`\chi^0` last. -/
def charFiltration (n i : ℕ) : Submodule R U :=
  if i < n then ρ.charStep (χ ^ i) (charFiltration n (i + 1)) else ⊥
termination_by n - i

variable {n i : ℕ}

/-- Below the top index, $`U_i` is the $`\chi^i`-character step of $`U_{i+1}`. -/
theorem charFiltration_of_lt (h : i < n) :
    ρ.charFiltration χ n i = ρ.charStep (χ ^ i) (ρ.charFiltration χ n (i + 1)) := by
  rw [charFiltration]
  simp [h]

/-- From the top index on, every term of the character filtration is $`\bot`. -/
theorem charFiltration_of_le (h : n ≤ i) : ρ.charFiltration χ n i = ⊥ := by
  rw [charFiltration]
  simp [not_lt.2 h]

@[simp]
theorem charFiltration_self : ρ.charFiltration χ n n = ⊥ :=
  ρ.charFiltration_of_le χ le_rfl

variable {ρ χ} in
/-- Membership in a term of the character filtration below the top index: $`u \in U_i` exactly when
$`\rho g u - \chi g^i \cdot u \in U_{i+1}` for every $`g`. -/
theorem mem_charFiltration_of_lt (h : i < n) {u : U} :
    u ∈ ρ.charFiltration χ n i ↔
      ∀ g : G, ρ g u - (χ g : R) ^ i • u ∈ ρ.charFiltration χ n (i + 1) := by
  rw [charFiltration_of_lt ρ χ h, mem_charStep]
  simp

variable {ρ σ χ}

/-- *Change of scalars.* Let {lean}`S` be an {lean}`R`-algebra, {lean}`σ` a representation of
{lean}`G` over {lean}`S` and {lean}`f` an intertwining map from {lean}`ρ` to {lean}`σ` read over
{lean}`R` ({name}`Representation.restrictScalars`). Then {lean}`f` carries each term of the
character filtration of {lean}`χ` into the corresponding term of the filtration of {lean}`σ` for the
image of {lean}`χ` in $`S^x`. For instance, a {lean}`G`-stable $`\mathbb{Z}_p`-lattice in a
$`\mathbb{Q}_p`-representation has its filtration inside the rational one. -/
theorem map_charFiltration_le_restrictScalars {S V : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {σ : Representation S G V} (f : IntertwiningMap ρ (σ.restrictScalars R)) (n i : ℕ) :
    (ρ.charFiltration χ n i).map f.toLinearMap ≤
      (σ.charFiltration ((Units.map (algebraMap R S : R →* S)).comp χ) n i).restrictScalars R := by
  induction h : n - i generalizing i with
  | zero => simp [charFiltration_of_le _ _ (Nat.sub_eq_zero_iff_le.1 h)]
  | succ k ih =>
    have hi : i < n := by omega
    rintro _ ⟨u, hu, rfl⟩
    rw [Submodule.restrictScalars_mem]
    refine (mem_charFiltration_of_lt hi).2 fun g ↦ ?_
    have key := ih (i + 1) (by omega)
      (Submodule.mem_map_of_mem (f := f.toLinearMap) ((mem_charFiltration_of_lt hi).1 hu g))
    rw [IntertwiningMap.coe_toLinearMap, map_sub, map_smul, f.isIntertwining,
      restrictScalars_apply] at key
    simpa [Units.coe_map, ← map_pow, algebraMap_smul] using key

/-- An intertwining map carries each term of the character filtration into the corresponding
term. -/
theorem map_charFiltration_le (f : IntertwiningMap ρ σ) (n i : ℕ) :
    (ρ.charFiltration χ n i).map f.toLinearMap ≤ σ.charFiltration χ n i := by
  have hχ : (Units.map (algebraMap R R : R →* R)).comp χ = χ := by
    ext; simp
  have := map_charFiltration_le_restrictScalars (σ := σ) (χ := χ)
    (f.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ (σ.restrictScalars R) fun g u ↦ by
      simpa using f.isIntertwining _ _ g u) n i
  rwa [hχ, Submodule.restrictScalars_self] at this

/-- For a family of intertwining maps $`f k : U \to W k` whose kernels meet in $`0`, each term of
the character filtration of {lean}`U` is the intersection of the preimages of the corresponding
terms for the $`W(k)`. Applied to the reductions $`T \to T / p^m T` of a $`p`-adically separated
lattice, it recovers the filtration of $`T` from its finite levels. -/
theorem charFiltration_eq_iInf_comap {ι : Type*} {W : ι → Type*} [∀ k, AddCommGroup (W k)]
    [∀ k, Module R (W k)] {σ : ∀ k, Representation R G (W k)} (f : ∀ k, IntertwiningMap ρ (σ k))
    (hf : ∀ u, (∀ k, f k u = 0) → u = 0) (n i : ℕ) :
    ρ.charFiltration χ n i = ⨅ k, ((σ k).charFiltration χ n i).comap (f k).toLinearMap := by
  refine le_antisymm (le_iInf fun k ↦ Submodule.map_le_iff_le_comap.1
    (map_charFiltration_le (f k) n i)) ?_
  induction h : n - i generalizing i with
  | zero =>
    have hi : n ≤ i := Nat.sub_eq_zero_iff_le.1 h
    intro u hu
    simp only [Submodule.mem_iInf, Submodule.mem_comap, charFiltration_of_le _ _ hi,
      Submodule.mem_bot, IntertwiningMap.coe_toLinearMap] at hu ⊢
    exact hf u hu
  | succ m ih =>
    have hi : i < n := by omega
    intro u hu
    refine (mem_charFiltration_of_lt hi).2 fun g ↦ ih (i + 1) (by omega) ?_
    refine Submodule.mem_iInf _ |>.2 fun k ↦ ?_
    have hk := (mem_charFiltration_of_lt hi).1 (Submodule.mem_iInf _ |>.1 hu k) g
    simpa [(f k).isIntertwining] using hk

/-- For an injective intertwining map, each term of the character filtration of the source is
the preimage of the corresponding term of the target. In particular the filtration of a
subrepresentation is the restriction of the filtration of the ambient representation. -/
theorem comap_charFiltration_of_injective (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) (n i : ℕ) :
    (σ.charFiltration χ n i).comap f.toLinearMap = ρ.charFiltration χ n i := by
  rw [charFiltration_eq_iInf_comap (σ := fun _ : Unit ↦ σ) (fun _ ↦ f)
    (fun u hu ↦ hf (by rw [hu (), map_zero])), iInf_const]

/-- An isomorphism of representations identifies the character filtrations term by term. -/
theorem Equiv.map_charFiltration (e : ρ.Equiv σ) (n i : ℕ) :
    (ρ.charFiltration χ n i).map e.toLinearEquiv.toLinearMap = σ.charFiltration χ n i := by
  rw [Submodule.map_equiv_eq_comap_symm, ← e.toLinearMap_symm]
  exact comap_charFiltration_of_injective e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective
    n i

/-! ### Representations acting through a single power of the character -/

variable {j : ℕ}

/-- If {lean}`G` acts on {lean}`U` through the scalar character $`\chi^j`, and $`\chi^k - \chi^j`
takes a unit value for each $`i \le k < n`, then the term of index {lean}`i` of the character
filtration vanishes. -/
theorem charFiltration_eq_bot_of_isUnit_sub (hρ : ∀ g u, ρ g u = (χ g : R) ^ j • u)
    (hχ : ∀ k, i ≤ k → k < n → ∃ g, IsUnit ((χ g : R) ^ k - (χ g : R) ^ j)) :
    ρ.charFiltration χ n i = ⊥ := by
  induction h : n - i generalizing i with
  | zero => exact charFiltration_of_le _ _ (Nat.sub_eq_zero_iff_le.1 h)
  | succ k ih =>
    have hi : i < n := by omega
    rw [charFiltration_of_lt _ _ hi, ih (fun k hk hkn ↦ hχ k (by omega) hkn) (by omega),
      eq_bot_iff]
    intro u hu
    obtain ⟨g, hg⟩ := hχ i le_rfl hi
    have hu' := mem_charStep_bot.1 hu g
    rw [hρ, MonoidHom.pow_apply, Units.val_pow_eq_pow_val] at hu'
    rw [Submodule.mem_bot, ← hg.smul_left_cancel, smul_zero, sub_smul, ← hu', sub_self]

/-- If {lean}`G` acts on {lean}`U` through the scalar character $`\chi^j` with $`j < n`, and
$`\chi^k - \chi^j` takes a unit value for each $`j < k < n`, then every term of the character
filtration of index at most {lean}`j` is all of {lean}`U`. -/
theorem charFiltration_eq_top_of_le (hρ : ∀ g u, ρ g u = (χ g : R) ^ j • u)
    (hχ : ∀ k, j < k → k < n → ∃ g, IsUnit ((χ g : R) ^ k - (χ g : R) ^ j)) (hjn : j < n)
    (hij : i ≤ j) : ρ.charFiltration χ n i = ⊤ := by
  induction h : j - i generalizing i with
  | zero =>
    obtain rfl : i = j := by omega
    rw [charFiltration_of_lt _ _ hjn, charFiltration_eq_bot_of_isUnit_sub hρ hχ, eq_top_iff]
    exact fun u _ ↦ mem_charStep_bot.2 fun g ↦ by simp [hρ]
  | succ k ih =>
    rw [charFiltration_of_lt _ _ (by omega), ih (by omega) (by omega), charStep_top]

/-- On a nonzero representation where {lean}`G` acts through the scalar character $`\chi^j` with
$`j < n`, and $`\chi^k - \chi^j` takes a unit value for each $`j < k < n`, the term $`U_i` of the
character filtration is all of {lean}`U` exactly when $`i \le j`. Over a field the unit condition
says that $`\chi^k \ne \chi^j` for $`j < k < n`. Over {lean}`ZMod 25` distinctness does not suffice:
for the character with value $`6`, the powers $`1, 6, 11, 16` are distinct but $`6^3 - 6 = 210` is
not a unit. -/
theorem charFiltration_eq_top_iff [Nontrivial U] (hρ : ∀ g u, ρ g u = (χ g : R) ^ j • u)
    (hχ : ∀ k, j < k → k < n → ∃ g, IsUnit ((χ g : R) ^ k - (χ g : R) ^ j)) (hjn : j < n) :
    ρ.charFiltration χ n i = ⊤ ↔ i ≤ j := by
  refine ⟨fun h ↦ not_lt.1 fun hji ↦ ?_, charFiltration_eq_top_of_le hρ hχ hjn⟩
  rw [charFiltration_eq_bot_of_isUnit_sub hρ fun k hk hkn ↦ hχ k (hji.trans_le hk) hkn] at h
  exact bot_ne_top h

/-! ### Vanishing graded pieces -/

/-- If the graded pieces $`U_i / U_{i+1}` vanish for $`a \le i < b`, that is $`U_{i+1} = U_i`, then
$`U_b = U_a`. -/
theorem charFiltration_eq_of_forall_succ_eq {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → ρ.charFiltration χ n (i + 1) = ρ.charFiltration χ n i) :
    ρ.charFiltration χ n b = ρ.charFiltration χ n a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [h b hab b.lt_succ_self, ih fun i hai hib ↦ h i hai (hib.trans b.lt_succ_self)]

/-- If the character filtration is exhaustive, $`U_0 = U`, and all its graded pieces
$`U_i / U_{i+1}` with $`i < n` vanish, then $`U = 0`. -/
theorem subsingleton_of_forall_charFiltration_succ_eq (hU : ρ.charFiltration χ n 0 = ⊤)
    (h : ∀ i < n, ρ.charFiltration χ n (i + 1) = ρ.charFiltration χ n i) : Subsingleton U := by
  rw [← Submodule.subsingleton_iff R, ← subsingleton_iff_bot_eq_top, ← hU,
    ← charFiltration_eq_of_forall_succ_eq n.zero_le fun i _ hi ↦ h i hi, charFiltration_self]

end Filtration

section GroupFiltration

variable [Group G] (ρ : Representation R G U) (χ : G →* Rˣ) {n i : ℕ}

/-- Each term of the character filtration is {lean}`G`-stable. -/
theorem charFiltration_le_comap (n i : ℕ) (g : G) :
    ρ.charFiltration χ n i ≤ (ρ.charFiltration χ n i).comap (ρ g) := by
  induction h : n - i generalizing i g with
  | zero => simp [charFiltration_of_le _ _ (Nat.sub_eq_zero_iff_le.1 h)]
  | succ k ih =>
    have hi : i < n := by omega
    rw [charFiltration_of_lt _ _ hi]
    exact charStep_le_comap (fun g ↦ ih (i + 1) g (by omega)) g

/-- Each term of the character filtration contains the next one. -/
theorem charFiltration_succ_le (n i : ℕ) :
    ρ.charFiltration χ n (i + 1) ≤ ρ.charFiltration χ n i := by
  rcases lt_or_ge i n with hi | hi
  · rw [charFiltration_of_lt _ _ hi]
    exact le_charStep (charFiltration_le_comap ρ χ n (i + 1))
  · simp [charFiltration_of_le _ _ (hi.trans (Nat.le_succ i))]

/-- The character filtration is descending. -/
theorem charFiltration_antitone (n : ℕ) : Antitone (ρ.charFiltration χ n) :=
  antitone_nat_of_succ_le (charFiltration_succ_le ρ χ n)

variable {ρ χ} in
/-- {lean}`G` acts on the graded piece $`U_i / U_{i+1}` through $`\chi^i`. -/
theorem sub_mem_charFiltration_succ {u : U} (hu : u ∈ ρ.charFiltration χ n i) (g : G) :
    ρ g u - (χ g : R) ^ i • u ∈ ρ.charFiltration χ n (i + 1) := by
  rcases lt_or_ge i n with hi | hi
  · exact (mem_charFiltration_of_lt hi).1 hu g
  · rw [charFiltration_of_le _ _ hi] at hu
    rw [(Submodule.mem_bot R).1 hu]
    simp

/-- Below the top index, $`U_i` is the preimage in {lean}`U` of the $`\chi^i`-eigenspace of the
quotient representation on $`U / U_{i+1}`. -/
theorem charFiltration_eq_comap_mkQ (h : i < n) :
    ρ.charFiltration χ n i =
      ((ρ.quotient _ (charFiltration_le_comap ρ χ n (i + 1))).charStep (χ ^ i) ⊥).comap
        (ρ.charFiltration χ n (i + 1)).mkQ := by
  rw [charFiltration_of_lt _ _ h, charStep_eq_comap_mkQ]

variable {ρ χ} in
/-- If the character filtration is exhaustive, $`U_0 = U`, and its graded pieces $`U_i / U_{i+1}`
vanish for every $`i < n` other than {lean}`j`, then {lean}`G` acts on {lean}`U` through $`\chi^j`:
the filtration collapses to $`U_j = U` and $`U_{j+1} = 0`. When $`n \le j` every graded piece
vanishes and $`U = 0`. -/
theorem apply_eq_pow_smul_of_forall_charFiltration_succ_eq {j : ℕ}
    (hU : ρ.charFiltration χ n 0 = ⊤)
    (h : ∀ i < n, i ≠ j → ρ.charFiltration χ n (i + 1) = ρ.charFiltration χ n i) (g : G)
    (u : U) : ρ g u = (χ g : R) ^ j • u := by
  rcases lt_or_ge j n with hj | hj
  · have htop : ρ.charFiltration χ n j = ⊤ := by
      rw [charFiltration_eq_of_forall_succ_eq j.zero_le fun i _ hij ↦ h i (hij.trans hj) hij.ne,
        hU]
    have hbot : ρ.charFiltration χ n (j + 1) = ⊥ := by
      rw [← charFiltration_eq_of_forall_succ_eq hj fun i hji hin ↦ h i hin (by omega),
        charFiltration_self]
    have hu := sub_mem_charFiltration_succ (htop ▸ Submodule.mem_top : u ∈ _) g
    rwa [hbot, Submodule.mem_bot, sub_eq_zero] at hu
  · have := subsingleton_of_forall_charFiltration_succ_eq hU fun i hi ↦ h i hi (by omega)
    exact Subsingleton.elim _ _

end GroupFiltration

end Representation
