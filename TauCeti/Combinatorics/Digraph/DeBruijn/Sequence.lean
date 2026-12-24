/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.DeBruijn.Enumeration
public import TauCeti.Combinatorics.Digraph.DeBruijn.Walk
public import TauCeti.Combinatorics.Words.DeBruijn
import scripts.DocRoles

set_option doc.verso true

/-!
# De Bruijn sequences as Eulerian circuits

A walk in the de Bruijn graph on words of length $`n` is determined by its source and the letters it
appends ({module}`TauCeti.Combinatorics.Digraph.DeBruijn.Walk`). The arrow traversed at step $`i` is
the word of length $`n + 1` at positions $`i, \ldots, i + n` of the source followed by the letters
of the walk.

For a closed walk this reads cyclically: if the letters of a closed walk spell the word $`w` of
length $`N`, its arrows are the cyclic factors of length $`n + 1` of $`w`, in order up to a
rotation. So the closed walk is an Eulerian circuit exactly when
{forward_lean (ns := TauCeti.DeBruijn)}`fun i => cyclicFactor w (n + 1) i` is a bijection onto the
words of length $`n + 1`, that is, when every word of length $`n + 1` occurs exactly once as a
cyclic factor of $`w`. These are the de Bruijn sequences of order $`n + 1`. Over a nonempty
alphabet, reading letters therefore matches the Eulerian circuits of the de Bruijn graph, with their
base vertex, with these words
({forward (full := TauCeti.DeBruijn.eulerianCircuitEquiv)}`eulerianCircuitEquiv`), and the circuit
count of {module}`TauCeti.Combinatorics.Digraph.DeBruijn.Enumeration` gives $`(k!)^{k^n}` of them on
$`k` letters
({forward (full := TauCeti.DeBruijn.card_bijective_cyclicFactor)}`card_bijective_cyclicFactor`). The
count also holds for the empty alphabet, where it is checked directly: the only such word is the
empty word, and $`0!^{0^n} = 1`. Positions are counted from the start of $`w`, so a word and its
rotations are counted separately. On the alphabet {forward_lean}`Fin k` these words are the de
Bruijn sequences {name}`TauCeti.IsDeBruijn`, so for every order $`n \ge 1` there are
$`(k!)^{k^{n - 1}}` de Bruijn sequences of order $`n` on $`k` letters
({forward}`TauCeti.card_isDeBruijn`), including the empty word when $`k = 0`.

## References

* R. P. Stanley, _Topics in Algebraic Combinatorics_, draft of 1 February 2013, Example 10.8,
  pp. 195–197, and Corollary 10.11, p. 198, for two letters.
* T. van Aardenne-Ehrenfest and N. G. de Bruijn, _Circuits and trees in oriented linear graphs_,
  Simon Stevin 28 (1951), 203–217, for any number of letters.
-/

public section

open Function

namespace TauCeti.DeBruijn

variable {α : Type*} {n : ℕ}

/-! The shift $`N \cdot n - n` below is the position $`-n` modulo $`N`: a register reached on a
closed walk whose letters spell $`w`, of length $`N`, holds the $`n` letters of $`w` cyclically
preceding the current position. -/

/-- Adding $`N \cdot n - n` is subtracting {lean}`n`, modulo {lean}`N`. -/
private theorem add_mul_sub_mod {N : ℕ} (hN : 0 < N) {m : ℕ} (hm : n ≤ m) :
    (m + (N * n - n)) % N = (m - n) % N := by
  have : m + (N * n - n) = (m - n) + n * N := by
    have := Nat.le_mul_of_pos_left n hN
    rw [Nat.mul_comm n N]
    omega
  rw [this, Nat.add_mul_mod_self_right]

/-- If reading {lean}`w` brings the register back to {lean}`s`, then the register {lean}`s` followed
by {lean}`w` is the periodic continuation of {lean}`w` read from position $`-n`. For the positions
inside {lean}`s`, closedness moves the position {lean}`N` steps on. -/
private theorem getElem_ofFn_append_ofFn {N : ℕ} (hN : 0 < N) {s : Fin n → α}
    {w : Fin N → α} (h : (List.ofFn w).foldl step s = s) (m : ℕ) (hm : m < n + N) :
    (List.ofFn s ++ List.ofFn w)[m]'(by simpa) =
      w ⟨(m + (N * n - n)) % N, Nat.mod_lt _ hN⟩ := by
  by_cases hmn : n ≤ m
  · rw [List.getElem_append_right (by simpa using hmn)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    congr 2
    rw [add_mul_sub_mod hN hmn, Nat.mod_eq_of_lt (by omega)]
  · have hs := congrFun h ⟨m, by omega⟩
    rw [foldl_step_apply] at hs
    rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn, ← hs]
    simp only [List.length_ofFn]
    rw [getElem_ofFn_append_ofFn hN h (N + m) (by omega)]
    congr 2
    rw [Nat.add_assoc, Nat.add_mod_left]
termination_by n + N - m

/-- Reading {lean}`w` from its last {lean}`n` letters, read cyclically, returns to them. -/
private theorem foldl_step_ofFn_eq_self {N : ℕ} (hN : 0 < N) (w : Fin N → α) :
    (List.ofFn w).foldl step (fun j : Fin n ↦ w ⟨(j + (N * n - n)) % N, Nat.mod_lt _ hN⟩) =
      fun j : Fin n ↦ w ⟨(j + (N * n - n)) % N, Nat.mod_lt _ hN⟩ := by
  funext j
  rw [foldl_step_apply]
  simp only [List.length_ofFn]
  by_cases h : n ≤ N + j
  · rw [List.getElem_append_right (by simpa using h)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    congr 2
    rw [← Nat.add_mod_left N, ← Nat.add_assoc, add_mul_sub_mod hN h,
      Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    congr 2
    rw [Nat.add_assoc, Nat.add_mod_left]

/-- A closed walk in the de Bruijn graph whose letters spell the word {lean}`w` is an Eulerian
circuit exactly when the cyclic factors of length $`n + 1` of {lean}`w` are all the words of length
$`n + 1`, each once. -/
theorem isEulerianCircuit_iff_bijective_cyclicFactor {s : Fin n → α} (c : ArrowWalk Hom s s)
    {N : ℕ} {w : Fin N → α} (hc : letters c = List.ofFn w) :
    c.IsEulerianCircuit ↔ Bijective (cyclicFactor w (n + 1)) := by
  have hlen : c.arrows.length = N := by simpa [letters_def] using congrArg List.length hc
  rw [ArrowWalk.isEulerianCircuit_iff_bijective_get,
    ← (finCongr hlen.symm).bijective_comp c.arrows.get,
    ← arrowEquivWord.comp_bijective (c.arrows.get ∘ finCongr hlen.symm)]
  obtain ⟨e, he⟩ : ∃ e : Fin N ≃ Fin N,
      arrowEquivWord ∘ c.arrows.get ∘ finCongr hlen.symm = cyclicFactor w (n + 1) ∘ e := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨Equiv.refl _, funext fun i ↦ i.elim0⟩
    · have : NeZero N := ⟨hN.ne'⟩
      refine ⟨Equiv.addRight ⟨(N * n - n) % N, Nat.mod_lt _ hN⟩,
        funext fun i ↦ funext fun j ↦ ?_⟩
      have hcl : (List.ofFn w).foldl step s = s := hc ▸ foldl_step_letters c
      simp only [comp_apply, finCongr_apply, List.get_eq_getElem, Fin.val_cast,
        arrowEquivWord_getElem_arrows, cyclicFactor_apply, Equiv.coe_addRight, Fin.val_add]
      simp only [hc]
      rw [getElem_ofFn_append_ofFn hN hcl _ (by omega)]
      congr 2
      rw [Nat.mod_add_mod, Nat.add_right_comm (i : ℕ) ((N * n - n) % N), Nat.add_mod_mod,
        Nat.add_right_comm]
  rw [he, e.bijective_comp]

/-- Reading {lean}`w` returns to the register {lean}`s` exactly when {lean}`s` holds the last
{lean}`n` letters of {lean}`w`, read cyclically. -/
private theorem foldl_step_ofFn_eq_self_iff {N : ℕ} (hN : 0 < N) {s : Fin n → α}
    {w : Fin N → α} :
    (List.ofFn w).foldl step s = s ↔
      s = fun j : Fin n ↦ w ⟨(j + (N * n - n)) % N, Nat.mod_lt _ hN⟩ := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ foldl_step_ofFn_eq_self hN w⟩
  rw [← getElem_ofFn_append_ofFn hN h j (by omega), List.getElem_append_left (by simp),
    List.getElem_ofFn]

section Count

variable [Fintype α]

/-- An Eulerian circuit reads one letter for each of the $`k^{n + 1}` arrows. -/
private theorem length_letters_of_isEulerianCircuit {s : Fin n → α} {c : ArrowWalk Hom s s}
    (hc : c.IsEulerianCircuit) : (letters c).length = Fintype.card α ^ (n + 1) := by
  classical
  rw [length_letters, hc.length_eq_card, Fintype.card_congr arrowEquivWord]
  simp

/-- The letters of an Eulerian circuit, as a word of length $`N = k^{n + 1}`. -/
private def circuitWord {N : ℕ} (hN : Fintype.card α ^ (n + 1) = N) {s : Fin n → α}
    {c : ArrowWalk Hom s s} (hc : c.IsEulerianCircuit) (i : Fin N) : α :=
  (letters c)[i.val]'(by rw [length_letters_of_isEulerianCircuit hc, hN]; exact i.isLt)

private theorem ofFn_circuitWord {N : ℕ} (hN : Fintype.card α ^ (n + 1) = N) {s : Fin n → α}
    {c : ArrowWalk Hom s s} (hc : c.IsEulerianCircuit) :
    List.ofFn (circuitWord hN hc) = letters c :=
  List.ext_getElem (by rw [length_letters_of_isEulerianCircuit hc, hN, List.length_ofFn])
    fun _ _ _ ↦ by simp [circuitWord]

/-- Over a nonempty alphabet of $`k` letters, reading the letters of an Eulerian circuit of the de
Bruijn graph on words of length {lean}`n` is a bijection from these circuits, with their base
vertex, onto the words $`w` of length $`N = k^{n + 1}` whose cyclic factors of length $`n + 1` are
the words of length $`n + 1`, each once. The base vertex is the last {lean}`n` letters of $`w`, read
cyclically. -/
noncomputable def eulerianCircuitEquiv [Nonempty α] {N : ℕ}
    (hN : Fintype.card α ^ (n + 1) = N) :
    (Σ s : Fin n → α, {c : ArrowWalk Hom s s // c.IsEulerianCircuit}) ≃
      {w : Fin N → α // Bijective (cyclicFactor w (n + 1))} :=
  Equiv.ofBijective (fun x ↦ ⟨circuitWord hN x.2.property,
    (isEulerianCircuit_iff_bijective_cyclicFactor x.2.val
      (ofFn_circuitWord hN x.2.property).symm).mp x.2.property⟩) <| by
    have hN0 : 0 < N := hN ▸ pow_pos Fintype.card_pos _
    constructor
    · rintro ⟨s, c, hc⟩ ⟨s', c', hc'⟩ h
      have hw : circuitWord hN hc = circuitWord hN hc' := congrArg Subtype.val h
      have hcc : letters c = letters c' := by
        rw [← ofFn_circuitWord hN hc, ← ofFn_circuitWord hN hc', hw]
      have h1 := foldl_step_letters c
      have h2 := foldl_step_letters c'
      rw [← ofFn_circuitWord hN hc, foldl_step_ofFn_eq_self_iff hN0] at h1
      rw [← ofFn_circuitWord hN hc', foldl_step_ofFn_eq_self_iff hN0] at h2
      obtain rfl : s = s' := h1.trans (by rw [hw]; exact h2.symm)
      obtain rfl := letters_injective hcc
      rfl
    · rintro ⟨w, hw⟩
      have hcl := foldl_step_ofFn_eq_self hN0 (n := n) w
      set c := (arrowWalkEquiv _ _).symm ⟨List.ofFn w, hcl⟩
      have hc : letters c = List.ofFn w := letters_arrowWalkEquiv_symm_apply _
      refine ⟨⟨_, c, (isEulerianCircuit_iff_bijective_cyclicFactor c hc).mpr hw⟩,
        Subtype.ext (funext fun i ↦ ?_)⟩
      simp only [circuitWord, hc, List.getElem_ofFn]

/-- The word assigned to an Eulerian circuit spells its letters. -/
@[simp]
theorem ofFn_eulerianCircuitEquiv_apply [Nonempty α] {N : ℕ} (hN : Fintype.card α ^ (n + 1) = N)
    (x : Σ s : Fin n → α, {c : ArrowWalk Hom s s // c.IsEulerianCircuit}) :
    List.ofFn (eulerianCircuitEquiv hN x : Fin N → α) = letters x.2.val :=
  ofFn_circuitWord hN x.2.property

/-- The Eulerian circuit assigned to a word spells the word. -/
@[simp]
theorem letters_eulerianCircuitEquiv_symm_apply [Nonempty α] {N : ℕ}
    (hN : Fintype.card α ^ (n + 1) = N)
    (w : {w : Fin N → α // Bijective (cyclicFactor w (n + 1))}) :
    letters ((eulerianCircuitEquiv hN).symm w).2.val = List.ofFn w.val := by
  rw [← ofFn_eulerianCircuitEquiv_apply hN, Equiv.apply_symm_apply]

/-- The base vertex of the Eulerian circuit assigned to a word {lean}`w` of length {lean}`N` is the
cyclic factor of length {lean}`n` of {lean}`w` at position $`-n`: the last {lean}`n` letters of
{lean}`w`, read cyclically. -/
@[simp]
theorem fst_eulerianCircuitEquiv_symm_apply [Nonempty α] {N : ℕ}
    (hN : Fintype.card α ^ (n + 1) = N)
    (w : {w : Fin N → α // Bijective (cyclicFactor w (n + 1))}) :
    ((eulerianCircuitEquiv hN).symm w).1 = cyclicFactor w.val n
      ⟨(N * n - n) % N, Nat.mod_lt _ (hN ▸ pow_pos Fintype.card_pos _)⟩ := by
  have h := foldl_step_letters ((eulerianCircuitEquiv hN).symm w).2.val
  rw [letters_eulerianCircuitEquiv_symm_apply,
    foldl_step_ofFn_eq_self_iff (hN ▸ pow_pos Fintype.card_pos _)] at h
  rw [h]
  funext j
  simp only [cyclicFactor_apply, Nat.add_comm ((N * n - n) % N), Nat.add_mod_mod]

/-- The words of length $`N = k^{n + 1}` on $`k` letters whose cyclic factors of length $`n + 1`
are the words of length $`n + 1`, each once, number $`(k!)^{k^n}`. -/
theorem card_bijective_cyclicFactor {N : ℕ} (hN : Fintype.card α ^ (n + 1) = N) :
    Nat.card {w : Fin N → α // Bijective (cyclicFactor w (n + 1))} =
      (Fintype.card α).factorial ^ (Fintype.card α ^ n) := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    rw [Fintype.card_eq_zero, zero_pow n.succ_ne_zero] at hN
    subst hN
    simp [Fintype.card_eq_zero]
  | inr h =>
    rw [← Nat.card_congr (eulerianCircuitEquiv hN), card_sigma_isEulerianCircuit]

end Count

end TauCeti.DeBruijn

namespace TauCeti

/-- *The number of de Bruijn sequences* (van Aardenne-Ehrenfest and de Bruijn). For $`n \ge 1` there
are $`(k!)^{k^{n - 1}}` de Bruijn sequences of order {lean}`n` on {lean}`k` letters, counted as
words, so that the rotations of a sequence are counted separately. -/
theorem card_isDeBruijn (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {s : Fin (k ^ n) → Fin k // IsDeBruijn k n s} = k.factorial ^ (k ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isDeBruijn_iff_bijective_cyclicFactor),
    DeBruijn.card_bijective_cyclicFactor (by rw [Fintype.card_fin]), Fintype.card_fin,
    Nat.add_sub_cancel]

end TauCeti
