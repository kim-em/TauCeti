/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MoveStep
public import TauCeti.Combinatorics.VectorPartition.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Markov bases of an integer matrix

Let $`A` be an integer matrix with rows indexed by a type $`\kappa` and columns indexed by a finite
type $`\iota`. The fibre of $`A` over $`b : \kappa \to \mathbb{Z}` is the set
$`\operatorname{vectorPartitions}(A, b)` of nonnegative integer solutions
$`c : \iota \to \mathbb{N}` of $`A c = b`; it may be empty or infinite. A set $`M` of integer
vectors acts on $`\mathbb{N}^{\iota}` by the steps {forward_lean}`Set.IsMoveStep M`
($`x \mapsto x \pm m`, in {module}`TauCeti.Combinatorics.MoveStep`), and $`M` is a _Markov basis_ of
$`A` if these steps join any two points of each fibre inside that fibre. For moves in the kernel of
$`A`, a step never leaves a fibre, so a Markov basis is the same as a set of moves whose steps join
any two points of $`\mathbb{N}^{\iota}` with the same image under $`A`.

The fundamental theorem of Markov bases, which characterizes Markov bases by the toric ideal of
$`A`, is in {module -checked}`TauCeti.RingTheory.MvPolynomial.ToricIdeal.MarkovBasis`.

## Main definitions

* {forward}`Matrix.IsMarkovBasis` of $`A` and $`M`: any two points of a fibre
  {name}`Matrix.vectorPartitions` of $`A` over $`b` are joined by steps of
  {forward_lean}`Set.IsMoveStep M` inside the fibre.

## Main statements

* {forward}`Set.IsMoveStep.mulVec_eq`: if every vector of $`M` lies in the kernel of $`A`, then a
  step of $`M` does not change $`A x`.
* {forward}`Matrix.IsMarkovBasis.reflTransGen`: steps of a Markov basis of $`A` join any two
  $`x y : \iota \to \mathbb{N}` with $`A x = A y` in $`\mathbb{N}^{\iota}`.
* {forward}`Matrix.isMarkovBasis_iff_reflTransGen`: for moves in the kernel of $`A`, $`M` is a
  Markov basis exactly when any two $`x y : \iota \to \mathbb{N}` with $`A x = A y` are joined by
  steps of $`M` in $`\mathbb{N}^{\iota}`.

## References

* Diaconis and Sturmfels (1998), for the fundamental theorem of Markov bases.
-/

public section

open Matrix

variable {κ ι : Type*}

namespace Set

variable {M : Set (ι → ℤ)} {x y : ι → ℕ}

/-- If every vector of {lean}`M` lies in the kernel of {lean}`A`, then a step of {lean}`M` does not
change the value $`A x`. -/
theorem IsMoveStep.mulVec_eq [Fintype ι] {A : Matrix κ ι ℤ} (hM : ∀ m ∈ M, A *ᵥ m = 0)
    (h : M.IsMoveStep x y) :
    A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ)) := by
  obtain ⟨m, hm, hxy⟩ := isMoveStep_iff.1 h
  have key (x y : ι → ℕ) (h : ∀ j, (y j : ℤ) = x j + m j) :
      A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ)) := by
    have hy : (fun j => (y j : ℤ)) = (fun j => (x j : ℤ)) + m :=
      funext fun j => by rw [Pi.add_apply, h j]
    rw [hy, Matrix.mulVec_add, hM m hm, add_zero]
  rcases hxy with h | h
  exacts [key x y h, (key y x h).symm]

end Set

namespace Matrix

variable [Fintype ι] {A : Matrix κ ι ℤ} {b : κ → ℤ}

/-- A _Markov basis_ of {lean}`A`: for every $`b`, any two points of the fibre
{name}`Matrix.vectorPartitions` of $`A` over $`b` are joined by a finite sequence of points of the
fibre, each obtained from the previous one by adding or subtracting a vector of {lean}`M`. -/
def IsMarkovBasis (A : Matrix κ ι ℤ) (M : Set (ι → ℤ)) : Prop :=
  ∀ (b : κ → ℤ) (x y : A.vectorPartitions b),
    Relation.ReflTransGen (fun u v : A.vectorPartitions b => M.IsMoveStep u.val v.val) x y

variable {M : Set (ι → ℤ)}

/-- {lean}`M` is a Markov basis of {lean}`A` exactly when, for every $`b`, any two points of the
fibre {name}`Matrix.vectorPartitions` of $`A` over $`b` are joined by steps of {lean}`M` inside the
fibre. -/
theorem isMarkovBasis_iff : A.IsMarkovBasis M ↔ ∀ (b : κ → ℤ) (x y : A.vectorPartitions b),
    Relation.ReflTransGen (fun u v : A.vectorPartitions b => M.IsMoveStep u.val v.val) x y :=
  Iff.rfl

/-- Steps of a Markov basis {lean}`M` of {lean}`A` join any two vectors
$`x y : \iota \to \mathbb{N}` with $`A x = A y` in $`\mathbb{N}^{\iota}`. -/
theorem IsMarkovBasis.reflTransGen (h : A.IsMarkovBasis M) {x y : ι → ℕ}
    (hxy : A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ))) :
    Relation.ReflTransGen M.IsMoveStep x y :=
  -- `x` and `y` are points of the fibre over `A x`.
  (isMarkovBasis_iff.1 h _ ⟨x, mem_vectorPartitions.mpr rfl⟩
    ⟨y, mem_vectorPartitions.mpr hxy.symm⟩).lift Subtype.val fun _ _ h => h

/-- For moves in the kernel of {lean}`A`, a sequence of steps of {lean}`M` in $`\mathbb{N}^{\iota}`
that starts at a point of a fibre stays in that fibre. -/
private theorem reflTransGen_vectorPartitions (hM : ∀ m ∈ M, A *ᵥ m = 0)
    {x y : A.vectorPartitions b} (h : Relation.ReflTransGen M.IsMoveStep x.val y.val) :
    Relation.ReflTransGen (fun u v : A.vectorPartitions b => M.IsMoveStep u.val v.val) x y := by
  suffices ∀ z, Relation.ReflTransGen M.IsMoveStep x.val z → ∃ hz : z ∈ A.vectorPartitions b,
      Relation.ReflTransGen (fun u v : A.vectorPartitions b => M.IsMoveStep u.val v.val) x
        ⟨z, hz⟩ by
    obtain ⟨_, hxy⟩ := this y.val h
    rwa [Subtype.coe_eta] at hxy
  intro z hz
  induction hz with
  | refl => exact ⟨x.property, by rw [Subtype.coe_eta]⟩
  | tail _ hzw ih =>
    obtain ⟨hz, ih⟩ := ih
    exact ⟨mem_vectorPartitions.mpr
      ((Set.IsMoveStep.mulVec_eq hM hzw).symm.trans (mem_vectorPartitions.mp hz)), ih.tail hzw⟩

/-- For moves in the kernel of {lean}`A`, {lean}`M` is a Markov basis of {lean}`A` exactly when any
two vectors $`x y : \iota \to \mathbb{N}` with $`A x = A y` are joined by steps of {lean}`M` in
$`\mathbb{N}^{\iota}`. -/
theorem isMarkovBasis_iff_reflTransGen (hM : ∀ m ∈ M, A *ᵥ m = 0) :
    A.IsMarkovBasis M ↔ ∀ x y : ι → ℕ,
      A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ)) →
        Relation.ReflTransGen M.IsMoveStep x y :=
  ⟨fun h _ _ hxy => h.reflTransGen hxy, fun h _ x y =>
    reflTransGen_vectorPartitions hM (h _ _ (by
      rw [mem_vectorPartitions.mp x.property, mem_vectorPartitions.mp y.property]))⟩

end Matrix
