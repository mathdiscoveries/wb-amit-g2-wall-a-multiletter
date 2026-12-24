/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitWallAMultiletter.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
import AmitWallAMultiletter.N0
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Dependence of the Unit-Pair Count on the Normalization

The two examples in the free group on three letters that follow Definition N0.3 in the written
proof. In each, one word has two normalizations, one without unit residual pairs and one with
exactly one, for every prime `p`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

namespace AmitWallAMultiletter

private abbrev F3 := FreeGroup (Fin 3)

private abbrev g (i : Fin 3) : F3 := FreeGroup.of i

/-- The substitution `x ↦ x[y₁, y₂]` of the second example, with its inverse. -/
private def shiftAut : F3 ≃* F3 :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![g 0 * comm (g 1) (g 2), g 1, g 2])
    (FreeGroup.lift ![g 0 * (comm (g 1) (g 2))⁻¹, g 1, g 2])
    (by ext i; fin_cases i <;> simp [comm, mul_assoc])
    (by ext i; fin_cases i <;> simp [comm, mul_assoc])

private lemma swap_one : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide

private lemma not_prime_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h; exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

/-- **Example after Definition N0.3, change of the distinguished letter.** The word `[g₁, g₂]` in
`F₃` has two normalizations with `n = 0`. The first has `φ = id` and `x = g₁`, commutator matrix
`0` on `(g₂, g₃)`, and no unit residual pair. The second takes `φ` to be the transposition
`g₁ ↔ g₃`, so that `g₃` plays the role of `x`, has commutator matrix `[[0, -1], [1, 0]]` on the two
remaining letters, and has exactly one unit residual pair. Both counts hold for every prime `p`. -/
public theorem unitPairs_depends_on_letter :
    ∃ N₁ N₂ : Normalization
        (comm (FreeGroup.of 0) (FreeGroup.of 1) : FreeGroup (Fin 3)),
      (N₁.phi = MulEquiv.refl _ ∧ N₁.naming ⟨0, by omega⟩ = 0 ∧ N₁.n = 0 ∧
        (Matrix.of fun i j : Fin 2 =>
          commMat (N₁.phi (comm (FreeGroup.of 0) (FreeGroup.of 1))) i.succ j.succ) = 0) ∧
      (N₂.phi = FreeGroup.freeGroupCongr (Equiv.swap 0 2) ∧ N₂.naming ⟨0, by omega⟩ = 0 ∧
        N₂.n = 0 ∧
        (Matrix.of fun i j : Fin 2 =>
          commMat (N₂.phi (comm (FreeGroup.of 0) (FreeGroup.of 1))) i.succ j.succ) =
            !![0, -1; 1, 0]) ∧
      ∀ p : ℕ, p.Prime → unitPairs p N₁ = 0 ∧ unitPairs p N₂ = 1 := by
  refine ⟨
    { phi := MulEquiv.refl _, q := 0, nu := 2, hk := rfl, naming := Equiv.refl (Fin 3)
      n := 0, b := Fin.elim0, c := ![1, 0], e := Fin.elim0, he := fun i => i.elim0
      tail := 1, hTail := ⟨[], rfl⟩
      hCong := ?_ },
    { phi := FreeGroup.freeGroupCongr (Equiv.swap 0 2), q := 1, nu := 0, hk := rfl
      naming := Equiv.refl (Fin 3)
      n := 0, b := fun _ => 0, c := Fin.elim0, e := fun _ => -1, he := fun _ => by decide
      tail := 1, hTail := ⟨[], rfl⟩
      hCong := ?_ }, ⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · convert (gamma4 F3).one_mem using 1
    simp [List.ofFn_succ]
  · convert (gamma4 F3).one_mem using 1
    simp [List.ofFn_succ, comm, swap_one, mul_assoc]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [commMat, comm] <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [commMat, comm, swap_one] <;> rfl
  · intro p hp
    have h := not_prime_dvd_one hp
    simp [unitPairs, h]

/-- **Example after Definition N0.3, change of the residual word.** The automorphism `φ` of `F₃` with
`x ↦ x[y₁, y₂]` that fixes `y₁` and `y₂` acts trivially on the abelianization of `F₃`. The word `x`
has a normalization with automorphism `id` and no unit residual pair, and one with automorphism `φ`
and exactly one. Both have `n = 1`, which no prime divides, and both counts hold for every prime
`p`. -/
public theorem unitPairs_depends_on_residual :
    ∃ φ : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3),
      (φ (FreeGroup.of 0) = FreeGroup.of 0 * comm (FreeGroup.of 1) (FreeGroup.of 2) ∧
        φ (FreeGroup.of 1) = FreeGroup.of 1 ∧ φ (FreeGroup.of 2) = FreeGroup.of 2) ∧
      (∀ h : FreeGroup (Fin 3), Abelianization.of (φ h) = Abelianization.of h) ∧
      ∃ N₁ N₂ : Normalization (FreeGroup.of 0 : FreeGroup (Fin 3)),
        (N₁.phi = MulEquiv.refl _ ∧ N₁.n = 1) ∧ (N₂.phi = φ ∧ N₂.n = 1) ∧
        ∀ p : ℕ, p.Prime → unitPairs p N₁ = 0 ∧ unitPairs p N₂ = 1 := by
  have h0 : shiftAut (g 0) = g 0 * comm (g 1) (g 2) := by simp [shiftAut]
  have h1 : shiftAut (g 1) = g 1 := by simp [shiftAut]
  have h2 : shiftAut (g 2) = g 2 := by simp [shiftAut]
  refine ⟨shiftAut, ⟨h0, h1, h2⟩, fun h => ?_,
    { phi := MulEquiv.refl _, q := 0, nu := 2, hk := rfl, naming := Equiv.refl (Fin 3)
      n := 1, b := Fin.elim0, c := fun _ => 0, e := Fin.elim0, he := fun i => i.elim0
      tail := 1, hTail := ⟨[], rfl⟩
      hCong := ?_ },
    { phi := shiftAut, q := 1, nu := 0, hk := rfl, naming := Equiv.refl (Fin 3)
      n := 1, b := fun _ => 0, c := Fin.elim0, e := fun _ => 1, he := fun _ => one_ne_zero
      tail := 1, hTail := ⟨[], rfl⟩
      hCong := ?_ }, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  · have key : (Abelianization.of (G := F3)).comp shiftAut.toMonoidHom = Abelianization.of := by
      ext i
      fin_cases i <;> simp [shiftAut, comm, mul_comm]
    exact DFunLike.congr_fun key h
  · convert (gamma4 F3).one_mem using 1
    simp [List.ofFn_succ]
  · convert (gamma4 F3).one_mem using 1
    simp [List.ofFn_succ, h0]
  · intro p hp
    have h := not_prime_dvd_one hp
    simp [unitPairs, h]

end AmitWallAMultiletter
