/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# ReLU networks

A ReLU network is a real multilayer perceptron with a rectifier at each hidden unit. Its depth
counts affine layers. At positive depth the final layer is affine, and at depth zero the network
realizes the identity on its input space.
{forward_lean (ns := TauCeti.ReLUNetRealizes)}`ReLUNetComputes d f` fixes all widths, including
input and output, and allows arbitrary weights and biases.
{forward_lean (ns := TauCeti.ReLUNetRealizes)}`ReLUNetRealizes d g` is the same notion for a
vector-valued $`g : \mathbb{R}^n \to \mathbb{R}^m`, needed to compose networks;
{forward (full := TauCeti.reluNetComputes_iff_reluNetRealizes)}`reluNetComputes_iff_reluNetRealizes`
identifies the two for $`m = 1`. The hidden layers of a network of depth $`L` are the layers
$`1, \ldots, L - 1`, collected in {forward_lean (ns := TauCeti.ReLUNetRealizes)}`hiddenLayers L`.

This is the architecture of Arora, Basu, Mianjy and Mukherjee, *Understanding Deep Neural
Networks with Rectified Linear Units*, Definition 1, with a bias in the output layer.
-/

public noncomputable section

namespace TauCeti

open Neuromanifold

variable {L n m : ℕ}

/-- The real MLP of widths {lean}`d` with each hidden activation given by the positive part.
The widths reduce to {lean}`d` in the dependent types of parameters and inputs. -/
@[expose] def reluSpec (d : Fin (L + 1) → ℕ) : MLPSpec ℝ L where
  width := d
  activation _ t := max 0 t

/-- The widths of a ReLU specification are the prescribed ones. -/
@[simp] theorem reluSpec_width (d : Fin (L + 1) → ℕ) : (reluSpec d).width = d := (rfl)

/-- Each hidden unit applies the scalar rectifier. -/
@[simp] theorem reluSpec_activation (d : Fin (L + 1) → ℕ) (i : Fin (L - 1)) :
    (reluSpec d).activation i = fun t => max 0 t := (rfl)

/-- Some parameters of a network of widths {lean}`d`, input width {lean}`n` and output width one,
realize the scalar function {lean}`f` on the entire input space. -/
structure ReLUNetComputes (d : Fin (L + 1) → ℕ) (f : (Fin n → ℝ) → ℝ) : Prop where
  /-- The input space has {lean}`n` coordinates. -/
  input_width : d 0 = n
  /-- The output space has a single coordinate. -/
  output_width : d (Fin.last L) = 1
  /-- The scalar output agrees with {lean}`f` at every input for one choice of parameters. -/
  exists_parameters : ∃ θ : (reluSpec d).Parameters, ∀ x,
    (reluSpec d).realize θ (x ∘ Fin.cast input_width) (Fin.cast output_width.symm 0) = f x

/-- A ReLU network computes {lean}`f` exactly when its endpoint widths match and some parameters
realize {lean}`f` pointwise. -/
theorem reluNetComputes_iff {d : Fin (L + 1) → ℕ} {f : (Fin n → ℝ) → ℝ} :
    ReLUNetComputes d f ↔ ∃ (hin : d 0 = n) (hout : d (Fin.last L) = 1)
      (θ : (reluSpec d).Parameters),
      ∀ x, (reluSpec d).realize θ (x ∘ Fin.cast hin) (Fin.cast hout.symm 0) = f x :=
  ⟨fun h => ⟨h.input_width, h.output_width, h.exists_parameters⟩,
    fun ⟨hin, hout, hθ⟩ => ⟨hin, hout, hθ⟩⟩

/-- Some parameters of a network of widths {lean}`d`, input width {lean}`n` and output width
{lean}`m`, realize the map $`g : \mathbb{R}^n \to \mathbb{R}^m` on the entire input space. This is
the vector-valued form of {name}`ReLUNetComputes`. -/
structure ReLUNetRealizes (d : Fin (L + 1) → ℕ) (g : (Fin n → ℝ) → Fin m → ℝ) : Prop where
  /-- The input space has {lean}`n` coordinates. -/
  input_width : d 0 = n
  /-- The output space has {lean}`m` coordinates. -/
  output_width : d (Fin.last L) = m
  /-- The output agrees with {lean}`g` at every input for one choice of parameters. -/
  exists_parameters : ∃ θ : (reluSpec d).Parameters, ∀ x,
    (reluSpec d).realize θ (x ∘ Fin.cast input_width) = g x ∘ Fin.cast output_width

/-- A ReLU network realizes {lean}`g` exactly when its endpoint widths match and some parameters
realize {lean}`g` pointwise. -/
theorem reluNetRealizes_iff {d : Fin (L + 1) → ℕ} {g : (Fin n → ℝ) → Fin m → ℝ} :
    ReLUNetRealizes d g ↔ ∃ (hin : d 0 = n) (hout : d (Fin.last L) = m)
      (θ : (reluSpec d).Parameters),
      ∀ x, (reluSpec d).realize θ (x ∘ Fin.cast hin) = g x ∘ Fin.cast hout :=
  ⟨fun h => ⟨h.input_width, h.output_width, h.exists_parameters⟩,
    fun ⟨hin, hout, hθ⟩ => ⟨hin, hout, hθ⟩⟩

/-- A network computes a scalar function {lean}`f` exactly when it realizes the map with the single
coordinate {lean}`f`. -/
theorem reluNetComputes_iff_reluNetRealizes {d : Fin (L + 1) → ℕ} {f : (Fin n → ℝ) → ℝ} :
    ReLUNetComputes d f ↔ ReLUNetRealizes d fun x (_ : Fin 1) => f x := by
  constructor
  · rintro ⟨hin, hout, θ, hθ⟩
    refine ⟨hin, hout, θ, fun x => funext fun j => ?_⟩
    have hj : (j : ℕ) < d (Fin.last L) := j.isLt
    rw [hout] at hj
    obtain rfl : j = Fin.cast hout.symm 0 := Fin.ext (by rw [Fin.val_cast, Fin.val_zero]; omega)
    exact hθ x
  · rintro ⟨hin, hout, θ, hθ⟩
    exact ⟨hin, hout, θ, fun x => congrFun (hθ x) _⟩

/-- Realizability depends on the depth and the widths only through their values: a network of depth
{lean}`L'` and widths {lean}`d'` realizes {lean}`g` when one of depth $`L = L'` and widths $`d = d'`
does. -/
theorem ReLUNetRealizes.congr_widths {L' : ℕ} {d : Fin (L + 1) → ℕ} {d' : Fin (L' + 1) → ℕ}
    {g : (Fin n → ℝ) → Fin m → ℝ} (h : ReLUNetRealizes d g) (hL : L = L')
    (hd : ∀ i : Fin (L + 1), d' (Fin.cast (by rw [hL]) i) = d i) : ReLUNetRealizes d' g := by
  subst hL
  obtain rfl : d' = d := funext fun i => by simpa using hd i
  exact h

/-- The hidden layers $`1, \ldots, L - 1` of a network of depth {lean}`L`: every layer except the
input layer $`0` and the output layer {lean}`L`. -/
def hiddenLayers (L : ℕ) : Finset (Fin (L + 1)) :=
  Finset.Ioo 0 (Fin.last L)

/-- A layer is hidden exactly when it is neither the input nor the output layer. -/
@[simp] theorem mem_hiddenLayers {i : Fin (L + 1)} :
    i ∈ hiddenLayers L ↔ i ≠ 0 ∧ i ≠ Fin.last L := by
  simp [hiddenLayers, Fin.pos_iff_ne_zero, Fin.lt_last_iff_ne_last]

/-- A network of depth {lean}`L` has $`L - 1` hidden layers. -/
@[simp] theorem card_hiddenLayers (L : ℕ) : (hiddenLayers L).card = L - 1 := by
  simp [hiddenLayers]

end TauCeti
