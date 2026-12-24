/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitWallAMultiletter.Defs
import AmitWallAMultiletter.W0
import AmitWallAMultiletter.W1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma W3.0 and Theorem W3: Quadratic Nonzero Density and Sharp `w_eff ≥ 2` Bound

`lemma_W3_0` is for homogeneous quadratics over `𝔽_p` that are not identically zero as functions.
`theorem_W3` gives `ρ_t(Γ) ≥ Q_p(r, t)` for linear maps `Γ` with spanning image between finite
`𝔽_p`-spaces when `r ≥ 2`, `w_eff(Γ) ≥ 2` and `t ≥ 1`. `theorem_W3_sharp` gives, for every prime
`p`, `r ≥ 2` and `t ≥ 1`, one abstract linear map with `w_eff = 2` attaining equality.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

namespace AmitWallAMultiletter

universe u v w

private lemma zmod2_mul_self (b : ZMod 2) : b * b = b := by revert b; decide
private lemma zmod2_sum_univ : (∑ b : ZMod 2, b) = 1 := by decide
private lemma zmod2_sum_one : (∑ _ : ZMod 2, (1 : ZMod 2)) = 0 := by decide

private lemma card_ne_eq {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  haveI : Unique {x : α // x = a} := ⟨⟨⟨a, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
  rw [Fintype.card_subtype_compl, Fintype.card_unique (α := {x : α // x = a})]

/-! ### Multilinear Boolean Polynomial Support Bound over `𝔽_2` -/

/-- Evaluate a multilinear polynomial over `𝔽_2` encoded by coefficients on `Finset (Fin n)`. -/
def evalBool {n : ℕ} (c : Finset (Fin n) → ZMod 2) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i

/-- Product of two multilinear polynomials over `𝔽_2` (using `x_i² = x_i`). -/
def mulBool {n : ℕ} (c₁ c₂ : Finset (Fin n) → ZMod 2) : Finset (Fin n) → ZMod 2 :=
  fun S => ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), if A ∪ B = S then c₁ A * c₂ B else 0

lemma evalBool_mul {n : ℕ} (c₁ c₂ : Finset (Fin n) → ZMod 2) (x : Fin n → ZMod 2) :
    evalBool (mulBool c₁ c₂) x = evalBool c₁ x * evalBool c₂ x := by
  have hz2_sq : ∀ b : ZMod 2, b * b = b := zmod2_mul_self
  have hprod_union : ∀ A B : Finset (Fin n),
      (∏ i ∈ A ∪ B, x i) = (∏ i ∈ A, x i) * (∏ i ∈ B, x i) := by
    intro A B
    have h2 : (∏ i ∈ A ∩ B, x i) * (∏ i ∈ A ∩ B, x i) = ∏ i ∈ A ∩ B, x i := hz2_sq _
    have hA : ∏ i ∈ A, x i = (∏ i ∈ A \ (A ∩ B), x i) * ∏ i ∈ A ∩ B, x i :=
      (Finset.prod_sdiff Finset.inter_subset_left).symm
    have hB : ∏ i ∈ B, x i = (∏ i ∈ B \ (A ∩ B), x i) * ∏ i ∈ A ∩ B, x i :=
      (Finset.prod_sdiff Finset.inter_subset_right).symm
    have hdisj : Disjoint (A \ (A ∩ B)) B := Finset.disjoint_left.mpr fun i hi1 hi2 =>
      (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi1).1, hi2⟩)
    have hun : (A \ (A ∩ B)) ∪ B = A ∪ B := by ext i; simp
    rw [← hun, Finset.prod_union hdisj, hA, hB]
    calc (∏ i ∈ A \ (A ∩ B), x i) * ((∏ i ∈ B \ (A ∩ B), x i) * ∏ i ∈ A ∩ B, x i)
        = (∏ i ∈ A \ (A ∩ B), x i) * (∏ i ∈ B \ (A ∩ B), x i) * ∏ i ∈ A ∩ B, x i := by ring
      _ = (∏ i ∈ A \ (A ∩ B), x i) * (∏ i ∈ B \ (A ∩ B), x i) *
            ((∏ i ∈ A ∩ B, x i) * ∏ i ∈ A ∩ B, x i) := by rw [h2]
      _ = ((∏ i ∈ A \ (A ∩ B), x i) * ∏ i ∈ A ∩ B, x i) *
            ((∏ i ∈ B \ (A ∩ B), x i) * ∏ i ∈ A ∩ B, x i) := by ring
  calc evalBool (mulBool c₁ c₂) x
      = ∑ S, ∑ A, ∑ B, (if A ∪ B = S then c₁ A * c₂ B else 0) * ∏ i ∈ S, x i := by
          simp only [evalBool, mulBool, Finset.sum_mul]
    _ = ∑ A, ∑ S, ∑ B, (if A ∪ B = S then c₁ A * c₂ B else 0) * ∏ i ∈ S, x i := Finset.sum_comm
    _ = ∑ A, ∑ B, ∑ S, (if A ∪ B = S then c₁ A * c₂ B else 0) * ∏ i ∈ S, x i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ A, ∑ B, (c₁ A * ∏ i ∈ A, x i) * (c₂ B * ∏ i ∈ B, x i) := by
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_eq_single (A ∪ B)]
          · simp [hprod_union A B]; ring
          · intro S _ hS; simp [hS.symm]
          · intro ha; exact absurd (Finset.mem_univ _) ha
    _ = evalBool c₁ x * evalBool c₂ x := by
          simp only [evalBool]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]

lemma mulBool_deg {n : ℕ} {c₁ c₂ : Finset (Fin n) → ZMod 2} {d₁ d₂ : ℕ}
    (h₁ : ∀ S, c₁ S ≠ 0 → S.card ≤ d₁) (h₂ : ∀ S, c₂ S ≠ 0 → S.card ≤ d₂) :
    ∀ S, mulBool c₁ c₂ S ≠ 0 → S.card ≤ d₁ + d₂ := by
  intro S hS
  by_contra hgt
  apply hS; unfold mulBool
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  split_ifs with hAB
  · by_cases hA : c₁ A = 0
    · simp [hA]
    · by_cases hB : c₂ B = 0
      · simp [hB]
      · have := Finset.card_union_le A B
        have := h₁ A hA; have := h₂ B hB; rw [hAB] at *; omega
  · rfl

lemma bool_support_lower {n : ℕ} (c : Finset (Fin n) → ZMod 2) {d : ℕ}
    (hdeg : ∀ S, c S ≠ 0 → S.card ≤ d) (hnz : ∃ x : Fin n → ZMod 2, evalBool c x ≠ 0) :
    max 1 (2 ^ (n - d)) ≤ Nat.card {x : Fin n → ZMod 2 // evalBool c x ≠ 0} := by
  have h1 : 1 ≤ Nat.card {x : Fin n → ZMod 2 // evalBool c x ≠ 0} := by
    obtain ⟨x₀, hx₀⟩ := hnz
    exact @natCard_pos_of_nonempty _ inferInstance ⟨⟨x₀, hx₀⟩⟩
  refine max_le h1 ?_
  let supp := Finset.univ.filter fun S : Finset (Fin n) => c S ≠ 0
  have hne : supp.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    obtain ⟨x₀, hx₀⟩ := hnz; apply hx₀; unfold evalBool
    refine Finset.sum_eq_zero fun S _ => ?_
    have : c S = 0 := by
      by_contra h
      have hmem : S ∈ supp := by simp [supp, h]
      rw [hemp] at hmem; exact Finset.notMem_empty S hmem
    simp [this]
  obtain ⟨S₀, hS₀m, hS₀max⟩ := Finset.exists_max_image supp Finset.card hne
  have hS₀_nz : c S₀ ≠ 0 := (Finset.mem_filter.mp hS₀m).2
  have hS₀_le : S₀.card ≤ d := hdeg S₀ hS₀_nz
  let A := {i : Fin n // i ∈ S₀}
  let B := {i : Fin n // i ∉ S₀}
  let merge (y : B → ZMod 2) (z : A → ZMod 2) : Fin n → ZMod 2 :=
    fun i => if hi : i ∈ S₀ then z ⟨i, hi⟩ else y ⟨i, hi⟩
  -- Direct cube sum over (A → ZMod 2) using Fintype.prod_sum
  have hcube : ∀ (T : Finset (Fin n)),
      (∑ z : A → ZMod 2, ∏ a : A, if a.1 ∈ T then z a else 1) = if S₀ ⊆ T then 1 else 0 := by
    intro T
    rw [← Fintype.prod_sum (fun (a : A) (b : ZMod 2) => if a.1 ∈ T then b else 1)]
    have hfac : ∀ a : A, (∑ b : ZMod 2, if a.1 ∈ T then b else 1) = if a.1 ∈ T then 1 else 0 := by
      intro a; by_cases h : a.1 ∈ T
      · simp only [h, ↓reduceIte]; exact zmod2_sum_univ
      · simp only [h, ↓reduceIte]; exact zmod2_sum_one
    simp_rw [hfac]
    by_cases hsub : S₀ ⊆ T
    · rw [if_pos hsub]; refine Finset.prod_eq_one fun a _ => by simp [hsub a.2]
    · rw [if_neg hsub]
      obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hsub
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hiS⟩ : A)) (by simp [hiT])
  have hex_z : ∀ y : B → ZMod 2, ∃ z : A → ZMod 2, evalBool c (merge y z) ≠ 0 := by
    intro y
    by_contra hall; push_neg at hall
    have htot0 : ∑ z : A → ZMod 2, evalBool c (merge y z) = 0 :=
      Finset.sum_eq_zero fun z _ => hall z
    have htot_eq : ∑ z : A → ZMod 2, evalBool c (merge y z) = c S₀ := by
      simp only [evalBool]
      rw [Finset.sum_comm]
      have hterm : ∀ S : Finset (Fin n),
          (∑ z : A → ZMod 2, c S * ∏ i ∈ S, merge y z i) =
            c S * (∏ b : B, if b.1 ∈ S then y b else 1) * (if S₀ ⊆ S then 1 else 0) := by
        intro S
        have hsplit : ∀ z : A → ZMod 2, (∏ i ∈ S, merge y z i) =
            (∏ b : B, if b.1 ∈ S then y b else 1) * (∏ a : A, if a.1 ∈ S then z a else 1) := by
          intro z
          rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => i ∉ S₀)]
          congr 1
          · symm
            rw [← Finset.prod_filter]
            refine Finset.prod_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
            · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact ⟨hb, b.2⟩
            · intro b₁ _ b₂ _ h; exact Subtype.ext h
            · intro i hi; simp only [Finset.mem_filter] at hi
              exact ⟨⟨i, hi.2⟩, by simp [hi.1], rfl⟩
            · intro b _; simp [merge, b.2]
          · symm
            rw [← Finset.prod_filter]
            refine Finset.prod_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
            · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              exact ⟨ha, not_not.mpr a.2⟩
            · intro a₁ _ a₂ _ h; exact Subtype.ext h
            · intro i hi; simp only [Finset.mem_filter] at hi
              exact ⟨⟨i, not_not.mp hi.2⟩, by simp [hi.1], rfl⟩
            · intro a _; simp [merge, a.2]
        calc ∑ z : A → ZMod 2, c S * ∏ i ∈ S, merge y z i
            = ∑ z : A → ZMod 2, (c S * ∏ b : B, if b.1 ∈ S then y b else 1) *
                (∏ a : A, if a.1 ∈ S then z a else 1) := by
                refine Finset.sum_congr rfl fun z _ => by rw [hsplit z, mul_assoc]
          _ = (c S * ∏ b : B, if b.1 ∈ S then y b else 1) *
                ∑ z : A → ZMod 2, (∏ a : A, if a.1 ∈ S then z a else 1) :=
                (Finset.mul_sum _ _ _).symm
          _ = c S * (∏ b : B, if b.1 ∈ S then y b else 1) * (if S₀ ⊆ S then 1 else 0) := by
                rw [hcube S]
      simp_rw [hterm]
      rw [Finset.sum_eq_single S₀]
      · simp only [Finset.Subset.refl, ↓reduceIte, mul_one]
        have : ∏ b : B, (if b.1 ∈ S₀ then y b else 1) = 1 :=
          Finset.prod_eq_one fun b _ => by simp [b.2]
        rw [this, mul_one]
      · intro S _ hne
        by_cases hc0 : c S = 0
        · simp [hc0]
        · rw [if_neg]; · ring
          intro hsub
          have hle := hS₀max S (by simp [supp, hc0])
          exact hne (Finset.eq_of_subset_of_card_le hsub hle).symm
      · intro ha; exact absurd (Finset.mem_univ _) ha
    exact hS₀_nz (htot_eq.symm.trans htot0)
  have hcardB : Fintype.card (B → ZMod 2) = 2 ^ (n - S₀.card) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hinj : Function.Injective fun y : B → ZMod 2 =>
      (⟨merge y (hex_z y).choose, (hex_z y).choose_spec⟩ : {x : Fin n → ZMod 2 // evalBool c x ≠ 0}) := by
    intro y₁ y₂ h
    funext b
    have := congrFun (congrArg Subtype.val h) b.1
    simpa [merge, b.2] using this
  have hle_card := Fintype.card_le_of_injective _ hinj
  rw [hcardB, ← Nat.card_eq_fintype_card] at hle_card
  exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : n - d ≤ n - S₀.card)) hle_card

public lemma quad_f2_zero_count {n k : ℕ} (fs : Fin k → (Fin n → ZMod 2) → ZMod 2)
    (h0 : ∀ j, fs j 0 = 0)
    (hbilin : ∀ j x y z, fs j (x + y + z) - fs j (x + y) - fs j (x + z) - fs j (y + z) +
      fs j x + fs j y + fs j z = 0) :
    max 1 (2 ^ (n - 2 * k)) ≤ Nat.card {x : Fin n → ZMod 2 // ∀ j : Fin k, fs j x = 0} := by
  have hex_poly : ∀ j : Fin k, ∃ c : Finset (Fin n) → ZMod 2,
      (∀ S, c S ≠ 0 → S.card ≤ 2) ∧ ∀ x, fs j x = evalBool c x := by
    intro j
    let f := fs j
    let pol (x y : Fin n → ZMod 2) : ZMod 2 := f (x + y) - f x - f y
    have hpol_sym : ∀ x y, pol x y = pol y x := fun x y => by simp [pol, add_comm]; ring
    have hpol_add : ∀ x y z, pol x (y + z) = pol x y + pol x z := by
      intro x y z; have := hbilin j x y z; simp only [pol, f] at *; rw [← add_assoc]; linear_combination this
    have hpol_0 : ∀ x, pol x 0 = 0 := fun x => by simp [pol, f, h0 j]
    let e (i : Fin n) : Fin n → ZMod 2 := Pi.single i 1
    let c (S : Finset (Fin n)) : ZMod 2 :=
      if S.card = 1 then ∑ i ∈ S, f (e i)
      else if S.card = 2 then
        ∑ a ∈ S, ∑ b ∈ S, if a < b then pol (e a) (e b) else 0
      else 0
    have hdeg : ∀ S, c S ≠ 0 → S.card ≤ 2 := fun S hS => by
      dsimp only [c] at hS
      split_ifs at hS with h1 h2
      · omega
      · omega
      · exact absurd rfl hS
    have hsmul : ∀ (b : ZMod 2) (v : Fin n → ZMod 2), f (b • v) = b * f v := by
      intro b v
      rcases (by fin_cases b <;> [left; right] <;> rfl : b = 0 ∨ b = 1) with rfl | rfl
      · simp [f, h0 j]
      · simp
    have hpol_smul : ∀ (a b : ZMod 2) (u v : Fin n → ZMod 2), pol (a • u) (b • v) = a * b * pol u v := by
      intro a b u v
      rcases (by fin_cases a <;> [left; right] <;> rfl : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by fin_cases b <;> [left; right] <;> rfl : b = 0 ∨ b = 1) with rfl | rfl <;>
        simp [pol, f, h0 j]
    have hind : ∀ (x : Fin n → ZMod 2) (T : Finset (Fin n)),
        f (∑ i ∈ T, x i • e i) =
          (∑ i ∈ T, x i * f (e i)) +
          ∑ i ∈ T, ∑ l ∈ T, if i < l then x i * x l * pol (e i) (e l) else 0 := by
      intro x T
      induction T using Finset.induction_on with
      | empty => simp [f, h0 j]
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hf_step : f (x a • e a + ∑ i ∈ T, x i • e i) =
            f (x a • e a) + f (∑ i ∈ T, x i • e i) + pol (x a • e a) (∑ i ∈ T, x i • e i) := by
          simp [pol]
        have hpol_sum : ∀ (U : Finset (Fin n)),
            pol (x a • e a) (∑ i ∈ U, x i • e i) = ∑ i ∈ U, x a * x i * pol (e a) (e i) := by
          intro U; induction U using Finset.induction_on with
          | empty => simp [hpol_0]
          | insert b U hb ihu => rw [Finset.sum_insert hb, Finset.sum_insert hb, hpol_add, ihu, hpol_smul]
        rw [hf_step, hsmul, ih, hpol_sum]
        rw [Finset.sum_insert ha]
        simp_rw [Finset.sum_insert ha]
        rw [if_neg (lt_irrefl a), zero_add, Finset.sum_add_distrib]
        have hcross : (∑ i ∈ T, if i < a then x i * x a * pol (e i) (e a) else 0) +
            (∑ l ∈ T, if a < l then x a * x l * pol (e a) (e l) else 0) =
            ∑ i ∈ T, x a * x i * pol (e a) (e i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt)), add_zero, hpol_sym]; ring
          · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt, zero_add]
        linear_combination -hcross
    refine ⟨c, hdeg, fun x => ?_⟩
    have hx_eq : x = ∑ i : Fin n, x i • e i := by
      ext i; simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [show fs j x = f x from rfl, hx_eq]
    rw [hind x Finset.univ]
    unfold evalBool
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card = 1)]
    have h1 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), c S * ∏ i ∈ S, x i) =
        ∑ i : Fin n, x i * f (e i) := by
      refine Finset.sum_bij' (fun S hS => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
        (fun i _ => {i}) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; simp
      · intro S hS; exact ((Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec).symm
      · intro i _; simp
      · intro S hS
        have hs := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec
        conv_lhs => rw [hs]
        simp [c, mul_comm]
    rw [h1]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin n) => S.card = 2)]
    have hrest : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card = 1)).filter
        (fun S : Finset (Fin n) => ¬ S.card = 2), c S * ∏ i ∈ S, x i = 0 :=
      Finset.sum_eq_zero fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp [c, hS.1, hS.2]
    rw [hrest, add_zero]
    let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
    have hrhs : (∑ i : Fin n, ∑ l : Fin n, if i < l then x i * x l * pol (e i) (e l) else 0) =
        ∑ p ∈ pairs, x p.1 * x p.2 * pol (e p.1) (e p.2) := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
    rw [hrhs]
    refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro p hp; have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [Finset.card_pair (ne_of_lt hlt)]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have m1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have m2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
      rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2
      · exact absurd (e1.trans e2.symm) (ne_of_lt h1)
      · exact Prod.ext e1 e2
      · exact absurd (e1 ▸ e2 ▸ h1) (not_lt.mpr (le_of_lt h2))
      · exact absurd (e1.trans e2.symm) (ne_of_lt h1)
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [pairs, hlt], rfl⟩
      · exact ⟨(b, a), by simp [pairs, hgt], Finset.pair_comm b a⟩
    · intro p hp; have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := ne_of_lt hlt
      simp only [c, Finset.card_pair hne, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        Finset.sum_pair hne, Finset.prod_pair hne, lt_irrefl, hlt, not_lt.mpr (le_of_lt hlt),
        zero_add, add_zero]
      ring
  let const1 : Finset (Fin n) → ZMod 2 := fun S => if S = ∅ then 1 else 0
  have hconst1_eval : ∀ x, evalBool const1 x = 1 := fun x => by simp [evalBool, const1]
  have hconst1_deg : ∀ S, const1 S ≠ 0 → S.card ≤ 0 := fun S hS => by
    simp only [const1] at hS; split_ifs at hS with h <;> simp_all
  have hbuild : ∀ (m : ℕ) (gs : Fin m → Finset (Fin n) → ZMod 2),
      (∀ j S, gs j S ≠ 0 → S.card ≤ 2) →
      ∃ C : Finset (Fin n) → ZMod 2, (∀ S, C S ≠ 0 → S.card ≤ 2 * m) ∧
        ∀ x, evalBool C x = ∏ j : Fin m, (1 + evalBool (gs j) x) := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨const1, hconst1_deg, fun x => by simp [hconst1_eval]⟩
    | succ m ih =>
      intro gs hgs
      obtain ⟨C', hC'd, hC'e⟩ := ih (fun j => gs j.succ) (fun j => hgs j.succ)
      let g0 := fun S => const1 S + gs 0 S
      have hg0d : ∀ S, g0 S ≠ 0 → S.card ≤ 2 := by
        intro S hS; by_cases h1 : const1 S = 0
        · apply hgs 0; simpa [g0, h1] using hS
        · have := hconst1_deg S h1; omega
      have hg0e : ∀ x, evalBool g0 x = 1 + evalBool (gs 0) x := by
        intro x
        calc evalBool g0 x
            = ∑ S, (const1 S * ∏ i ∈ S, x i + gs 0 S * ∏ i ∈ S, x i) := by
                simp only [evalBool, g0, add_mul]
          _ = evalBool const1 x + evalBool (gs 0) x := Finset.sum_add_distrib
          _ = 1 + evalBool (gs 0) x := by rw [hconst1_eval]
      refine ⟨mulBool g0 C', fun S hS => by have := mulBool_deg hg0d hC'd S hS; omega, fun x => ?_⟩
      rw [evalBool_mul, hg0e, hC'e, Fin.prod_univ_succ]
  obtain ⟨C, hCd, hCe⟩ := hbuild k (fun j => (hex_poly j).choose) (fun j => (hex_poly j).choose_spec.1)
  have hC_iff : ∀ x, evalBool C x ≠ 0 ↔ ∀ j : Fin k, fs j x = 0 := by
    intro x; rw [hCe, Finset.prod_ne_zero_iff]
    constructor
    · intro h j
      have hj := h j (Finset.mem_univ j)
      rw [← (hex_poly j).choose_spec.2 x] at hj
      generalize hv : fs j x = v at hj ⊢
      rcases (by fin_cases v <;> [left; right] <;> rfl : v = 0 ∨ v = 1) with rfl | rfl
      · rfl
      · exact absurd (by decide : (1 : ZMod 2) + 1 = 0) hj
    · intro h j _; rw [← (hex_poly j).choose_spec.2 x, h j, add_zero]; exact one_ne_zero
  have hC0 : evalBool C 0 ≠ 0 := (hC_iff 0).mpr h0
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => (hC_iff x).symm)]
  exact bool_support_lower C hCd ⟨0, hC0⟩

/-! ### Lemma W3.0: Nonzero Density of Homogeneous Quadratics over `𝔽_p` -/

public theorem lemma_W3_0 (p : ℕ) [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hnz : ∃ v : Fin n → ZMod p, evalQuad A v ≠ 0) :
    (1 - (p : ℚ)⁻¹) ^ 2 ≤
      (Nat.card {v : Fin n → ZMod p // evalQuad A v ≠ 0} : ℚ) /
        (Nat.card (Fin n → ZMod p) : ℚ) := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne p 2 with rfl | hp_ne2
  · let e (i : Fin n) : Fin n → ZMod 2 := Pi.single i 1
    let c (S : Finset (Fin n)) : ZMod 2 :=
      if S.card = 1 then ∑ i ∈ S, A i i
      else if S.card = 2 then ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then A i j else 0
      else 0
    have hz2_sq : ∀ b : ZMod 2, b * b = b := zmod2_mul_self
    have hdeg : ∀ S, c S ≠ 0 → S.card ≤ 2 := fun S hS => by
      dsimp only [c] at hS
      split_ifs at hS with h1 h2
      · omega
      · omega
      · exact absurd rfl hS
    have hev : ∀ v, evalQuad A v = evalBool c v := by
      intro v; unfold evalQuad evalBool
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card = 1)]
      have h1 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), c S * ∏ i ∈ S, v i) =
          ∑ i : Fin n, A i i * v i * v i := by
        refine Finset.sum_bij' (fun S hS => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
          (fun i _ => {i}) (fun _ _ => Finset.mem_univ _) (fun _ _ => by simp)
          (fun S hS => ((Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec).symm)
          (fun _ _ => by simp) (fun S hS => ?_)
        have hs := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec
        conv_lhs => rw [hs]
        simp [c, mul_assoc, hz2_sq]
      rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin n) => S.card = 2)]
      have hr : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card = 1)).filter
          (fun S : Finset (Fin n) => ¬ S.card = 2), c S * ∏ i ∈ S, v i = 0 :=
        Finset.sum_eq_zero fun S hS => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; simp [c, hS.1, hS.2]
      rw [hr, add_zero]
      let pairs := Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2
      have h2 : (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card = 1)).filter
            (fun S : Finset (Fin n) => S.card = 2), c S * ∏ i ∈ S, v i) =
          ∑ q ∈ pairs, (A q.1 q.2 + A q.2 q.1) * v q.1 * v q.2 := by
        symm; refine Finset.sum_bij (fun q _ => ({q.1, q.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
        · intro q hq; simp [Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hq).2)]
        · intro q₁ h₁ q₂ h₂ heq
          have l1 := (Finset.mem_filter.mp h₁).2; have l2 := (Finset.mem_filter.mp h₂).2
          have m1 : q₁.1 ∈ ({q₂.1, q₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
          have m2 : q₁.2 ∈ ({q₂.1, q₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
          rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2
          · exact absurd (e1.trans e2.symm) (ne_of_lt l1)
          · exact Prod.ext e1 e2
          · exact absurd (e1 ▸ e2 ▸ l1) (not_lt.mpr (le_of_lt l2))
          · exact absurd (e1.trans e2.symm) (ne_of_lt l1)
        · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
          rcases lt_or_gt_of_ne hab with h | h
          · exact ⟨(a, b), by simp [pairs, h], rfl⟩
          · exact ⟨(b, a), by simp [pairs, h], Finset.pair_comm b a⟩
        · intro q hq; have hne := ne_of_lt (Finset.mem_filter.mp hq).2
          simp [c, Finset.card_pair hne, show (2 : ℕ) ≠ 1 by decide, Finset.sum_pair hne,
            Finset.prod_pair hne, hne, hne.symm]; ring
      rw [h2, ← Fintype.sum_prod_type',
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin n × Fin n => q.1 = q.2)]
      congr 1
      · refine Finset.sum_bij (fun q _ => q.1) (fun _ _ => Finset.mem_univ _)
          (fun q₁ h₁ q₂ h₂ h => Prod.ext h (by rw [← (Finset.mem_filter.mp h₁).2, h, (Finset.mem_filter.mp h₂).2]))
          (fun i _ => ⟨(i, i), by simp, rfl⟩) (fun q h => by simp [(Finset.mem_filter.mp h).2])
      · rw [← Finset.sum_filter_add_sum_filter_not _ (fun q : Fin n × Fin n => q.1 < q.2)]
        have hlt_eq : (Finset.univ.filter (fun q : Fin n × Fin n => ¬ q.1 = q.2)).filter
            (fun q => q.1 < q.2) = pairs := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs, Fin.lt_def, Fin.ext_iff]; omega
        have hgt_sum : ∑ q ∈ (Finset.univ.filter (fun q : Fin n × Fin n => ¬ q.1 = q.2)).filter
            (fun q => ¬ q.1 < q.2), A q.1 q.2 * v q.1 * v q.2 =
            ∑ q ∈ pairs, A q.2 q.1 * v q.2 * v q.1 := by
          refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ⟨a, b⟩ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs, Fin.lt_def, Fin.ext_iff] at h ⊢; omega
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
          · intro ⟨a, b⟩ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs, Fin.lt_def] at h
            exact ⟨(b, a), by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.ext_iff]; omega, rfl⟩
        rw [hlt_eq, hgt_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
    have hsup := bool_support_lower c hdeg (by obtain ⟨v, hv⟩ := hnz; exact ⟨v, by rwa [← hev]⟩)
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun v => by rw [hev])]
    have hcard : (Nat.card (Fin n → ZMod 2) : ℚ) = (2 : ℚ) ^ n := by
      rw [Nat.card_pi]; simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [hcard, le_div_iff₀ (by positivity)]
    have hsup' : (1 : ℚ) ≤ (Nat.card {x : Fin n → ZMod 2 // evalBool c x ≠ 0} : ℚ) := by
      exact_mod_cast le_trans (le_max_left _ _) hsup
    have hsup2 : (2 : ℚ) ^ (n - 2) ≤ (Nat.card {x : Fin n → ZMod 2 // evalBool c x ≠ 0} : ℚ) := by
      exact_mod_cast le_trans (le_max_right _ _) hsup
    by_cases hn2 : 2 ≤ n
    · have : (1 - (2 : ℚ)⁻¹) ^ 2 * (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 2) := by
        have hp2 : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 2) * 4 := by
          rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
        rw [hp2]; ring
      linarith
    · have hle4 : (2 : ℚ) ^ n ≤ 4 := by
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num
      nlinarith
  · -- Odd prime p ≥ 3
    have hp_odd : 3 ≤ p := by have := hp.two_le; omega
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have := Nat.le_of_dvd (by decide) hd; omega
    let V := Fin n → ZMod p
    let q : V → ZMod p := evalQuad A
    let B : V →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p) :=
      { toFun := fun x =>
          { toFun := fun y => ∑ i, ∑ j, (A i j + A j i) * x i * y j
            map_add' := fun y₁ y₂ => by
              change (∑ i, ∑ j, (A i j + A j i) * x i * (y₁ j + y₂ j)) =
                (∑ i, ∑ j, (A i j + A j i) * x i * y₁ j) + (∑ i, ∑ j, (A i j + A j i) * x i * y₂ j)
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            map_smul' := fun c y => by
              change (∑ i, ∑ j, (A i j + A j i) * x i * (c * y j)) =
                c * (∑ i, ∑ j, (A i j + A j i) * x i * y j)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring }
        map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
          change (∑ i, ∑ j, (A i j + A j i) * (x₁ i + x₂ i) * y j) =
            (∑ i, ∑ j, (A i j + A j i) * x₁ i * y j) + (∑ i, ∑ j, (A i j + A j i) * x₂ i * y j)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        map_smul' := fun c x => LinearMap.ext fun y => by
          change (∑ i, ∑ j, (A i j + A j i) * (c * x i) * y j) =
            c * (∑ i, ∑ j, (A i j + A j i) * x i * y j)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hB_sym : ∀ x y, B x y = B y x := by
      intro x y; dsimp [B]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hB_diag : ∀ x, B x x = 2 * q x := by
      intro x; simp only [B, q, evalQuad, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      have : ∀ (f g : Fin n → Fin n → ZMod p), (∑ i, ∑ j, (f i j + g i j)) =
          (∑ i, ∑ j, f i j) + (∑ i, ∑ j, g i j) := by
        intro f g; simp_rw [Finset.sum_add_distrib]
      have h1 : ∑ i, ∑ j, (A i j + A j i) * x i * x j =
          (∑ i, ∑ j, A i j * x i * x j) + (∑ i, ∑ j, A j i * x j * x i) := by
        rw [← this]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have h2 : ∑ i, ∑ j, A j i * x j * x i = ∑ i, ∑ j, A i j * x i * x j := Finset.sum_comm
      rw [h2, ← two_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have hq_add : ∀ x y, q (x + y) = q x + q y + B x y := by
      intro x y
      apply mul_left_cancel₀ htwo
      rw [← hB_diag]
      simp only [map_add, LinearMap.add_apply, hB_diag, hB_sym y x]; ring
    have hq_smul : ∀ (c : ZMod p) x, q (c • x) = c ^ 2 * q x := by
      intro c x; apply mul_left_cancel₀ htwo
      rw [← hB_diag, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hB_diag]; ring
    let R := LinearMap.ker B
    have hq_rad : ∀ x y, x - y ∈ R → q x = q y := by
      intro x y hxy
      have hx : x = y + (x - y) := by abel
      have hB1 : B y (x - y) = 0 := by rw [hB_sym]; exact LinearMap.congr_fun (LinearMap.mem_ker.mp hxy) y
      have hq1 : q (x - y) = 0 := by
        apply mul_left_cancel₀ htwo; rw [← hB_diag, mul_zero]
        exact LinearMap.congr_fun (LinearMap.mem_ker.mp hxy) (x - y)
      rw [hx, hq_add, hB1, hq1, add_zero, add_zero]
    let U := V ⧸ R
    haveI : Finite U := Quotient.finite _
    haveI : Module.Finite (ZMod p) U := Module.Finite.of_finite
    let qU : U → ZMod p := Quotient.lift q fun x y h => hq_rad x y (by
      have hmem := (QuotientAddGroup.leftRel_apply (s := R.toAddSubgroup)).mp h
      have heq : x - y = -(-x + y) := by abel
      rw [heq]; exact R.neg_mem hmem)
    have hqU_mk : ∀ x : V, qU (R.mkQ x) = q x := fun _ => rfl
    change (1 - (p : ℚ)⁻¹) ^ 2 ≤ (Nat.card {v : V // qU (R.mkQ v) ≠ 0} : ℚ) / (Nat.card V : ℚ)
    rw [prob_preimage_linearMap R.mkQ (Submodule.mkQ_surjective R) (P := fun u => qU u ≠ 0)]
    by_cases hiso : ∃ u₁ : V, u₁ ∉ R ∧ q u₁ = 0
    · obtain ⟨e₁, he₁R, hqe₁⟩ := hiso
      have hBe₁_nz : B e₁ ≠ 0 := he₁R
      obtain ⟨w, hw⟩ : ∃ w, B e₁ w ≠ 0 := by
        by_contra ha; push_neg at ha; exact hBe₁_nz (LinearMap.ext ha)
      let e₂' := (B e₁ w)⁻¹ • w
      have hB12' : B e₁ e₂' = 1 := by simp [e₂', inv_mul_cancel₀ hw]
      let e₂ := e₂' - q e₂' • e₁
      have hB11 : B e₁ e₁ = 0 := by rw [hB_diag, hqe₁, mul_zero]
      have hB12 : B e₁ e₂ = 1 := by simp [e₂, hB12', hB11]
      have hqe₂ : q e₂ = 0 := by
        have he2 : e₂ = e₂' + (-q e₂') • e₁ := by simp only [e₂, sub_eq_add_neg, neg_smul]
        rw [he2, hq_add, hq_smul (-q e₂') e₁, hqe₁, mul_zero, add_zero,
          map_smul, smul_eq_mul, hB_sym, hB12']; ring
      let proj2 : V →ₗ[ZMod p] (ZMod p × ZMod p) :=
        (B e₂).prod (B e₁)
      have hproj_surj : Function.Surjective proj2 := by
        rintro ⟨a, b⟩
        refine ⟨a • e₁ + b • e₂, Prod.ext ?_ ?_⟩
        · simp [proj2, hB_sym e₂ e₁, hB12, hB_diag, hqe₂]
        · simp [proj2, hB11, hB12]
      let splitMap : (ZMod p × ZMod p × LinearMap.ker proj2) →ₗ[ZMod p] V :=
        { toFun := fun t => t.1 • e₁ + t.2.1 • e₂ + t.2.2.1
          map_add' := fun a b => by simp [add_smul]; abel
          map_smul' := fun c a => by simp [smul_add, smul_smul] }
      have hsplit_surj : Function.Surjective splitMap := by
        intro x
        let y := x - B e₂ x • e₁ - B e₁ x • e₂
        have hy : y ∈ LinearMap.ker proj2 := by
          rw [LinearMap.mem_ker]; apply Prod.ext
          · simp [proj2, y, hB_sym e₂ e₁, hB12, hB_diag, hqe₂]
          · simp [proj2, y, hB11, hB12]
        exact ⟨(B e₂ x, B e₁ x, ⟨y, hy⟩), by dsimp [splitMap, y]; abel⟩
      rw [← prob_preimage_linearMap R.mkQ (Submodule.mkQ_surjective R) (P := fun u => qU u ≠ 0)]
      change (1 - (p : ℚ)⁻¹) ^ 2 ≤ (Nat.card {v : V // q v ≠ 0} : ℚ) / (Nat.card V : ℚ)
      rw [← prob_preimage_linearMap splitMap hsplit_surj (P := fun v => q v ≠ 0)]
      have hq_split : ∀ t : ZMod p × ZMod p × LinearMap.ker proj2,
          q (splitMap t) = t.1 * t.2.1 + q t.2.2.1 := by
        rintro ⟨a, b, ⟨y, hy⟩⟩
        have hy1 : B e₁ y = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hy)
        have hy2 : B e₂ y = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hy)
        dsimp [splitMap]
        simp only [hq_add, hq_smul, hqe₁, hqe₂, mul_zero, zero_add, add_zero,
          map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hB12, hy1, hy2, smul_zero]
        ring
      have hgood : ∀ a : ZMod p, a ≠ 0 → ∀ y : LinearMap.ker proj2,
          Fintype.card {b : ZMod p // a * b + q y.1 ≠ 0} = p - 1 := by
        intro a ha y
        let b0 := -(q y.1) * a⁻¹
        have hmul : a * b0 = -(q y.1) := by
          dsimp only [b0]
          calc a * (-(q y.1) * a⁻¹) = -(q y.1) * (a * a⁻¹) := by ring
            _ = -(q y.1) * 1 := by rw [mul_inv_cancel₀ ha]
            _ = -(q y.1) := mul_one _
        have hiff : ∀ b : ZMod p, a * b + q y.1 ≠ 0 ↔ b ≠ b0 := by
          intro b; constructor
          · intro h hb; apply h
            rw [hb, hmul, neg_add_cancel]
          · intro hb h; apply hb; apply mul_left_cancel₀ ha
            rw [hmul]; linear_combination h
        rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), card_ne_eq b0, ZMod.card]
      have hcount : (p - 1) * (p - 1) * Nat.card (LinearMap.ker proj2) ≤
          Nat.card {t : ZMod p × ZMod p × LinearMap.ker proj2 // q (splitMap t) ≠ 0} := by
        classical
        haveI := Fintype.ofFinite (LinearMap.ker proj2)
        let sub := {t : ZMod p × ZMod p × LinearMap.ker proj2 // t.1 ≠ 0 ∧ t.1 * t.2.1 + q t.2.2.1 ≠ 0}
        have hle : Nat.card sub ≤ Nat.card {t // q (splitMap t) ≠ 0} := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective (fun s => ⟨s.1, by rw [hq_split]; exact s.2.2⟩)
            (fun a b h => Subtype.ext (Subtype.mk.inj h))
        refine le_trans ?_ hle
        let e : sub ≃ Σ p1 : {a : ZMod p // a ≠ 0} × LinearMap.ker proj2,
            {b : ZMod p // p1.1.1 * b + q p1.2.1 ≠ 0} :=
          { toFun := fun s => ⟨(⟨s.1.1, s.2.1⟩, s.1.2.2), ⟨s.1.2.1, s.2.2⟩⟩
            invFun := fun s => ⟨(s.1.1.1, s.2.1, s.1.2), s.1.1.2, s.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hsum : ∑ p1 : {a : ZMod p // a ≠ 0} × LinearMap.ker proj2,
            Fintype.card {b : ZMod p // p1.1.1 * b + q p1.2.1 ≠ 0} =
            ∑ _p1 : {a : ZMod p // a ≠ 0} × LinearMap.ker proj2, (p - 1) :=
          Finset.sum_congr rfl fun p1 _ => hgood p1.1.1 p1.1.2 p1.2
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          card_ne_eq (0 : ZMod p), ZMod.card, smul_eq_mul]
        ring_nf; exact le_rfl
      have hden : Nat.card (ZMod p × ZMod p × LinearMap.ker proj2) =
          p * p * Nat.card (LinearMap.ker proj2) := by
        simp [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, mul_assoc]
      rw [hden, le_div_iff₀ (Nat.cast_pos.mpr (by
        have := natCard_pos_of_nonempty (α := LinearMap.ker proj2); have := hp.pos; positivity))]
      have hcr : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
      have hcount_q : ((p : ℚ) - 1) ^ 2 * (Nat.card (LinearMap.ker proj2) : ℚ) ≤
          (Nat.card {t // q (splitMap t) ≠ 0} : ℚ) := by
        have h1 : (((p - 1) * (p - 1) * Nat.card (LinearMap.ker proj2) : ℕ) : ℚ) ≤
            (Nat.card {t // q (splitMap t) ≠ 0} : ℚ) := by exact_mod_cast hcount
        push_cast at h1; rw [hcr] at h1; linarith
      have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      calc (1 - (p : ℚ)⁻¹) ^ 2 * ((p * p * Nat.card (LinearMap.ker proj2) : ℕ) : ℚ)
          = ((p : ℚ) - 1) ^ 2 * (Nat.card (LinearMap.ker proj2) : ℚ) := by push_cast; field_simp
        _ ≤ _ := hcount_q
    · -- Anisotropic on U
      push_neg at hiso
      have hall : ∀ u : U, u ≠ 0 → qU u ≠ 0 := by
        intro u hu
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective R u
        have hxR : x ∉ R := fun h => hu ((Submodule.Quotient.mk_eq_zero R).mpr h)
        exact hiso x hxR
      have hqU0 : qU 0 = 0 := by
        change q 0 = 0; simp [q, evalQuad, V]
      have hiff : ∀ u : U, qU u ≠ 0 ↔ u ≠ 0 := fun u => ⟨fun h h0 => h (h0 ▸ hqU0), hall u⟩
      have hU_nt : 1 ≤ Module.finrank (ZMod p) U := by
        obtain ⟨v₀, hv₀⟩ := hnz
        have hv₀R : v₀ ∉ R := fun h => hv₀ (by
          have := hq_rad v₀ 0 (by simpa using h); rwa [show q 0 = 0 by simp [q, evalQuad, V]] at this)
        apply Module.finrank_pos_iff.mpr
        exact ⟨0, R.mkQ v₀, fun h => hv₀R ((Submodule.Quotient.mk_eq_zero R).mp h.symm)⟩
      have hcardU : Nat.card U = p ^ Module.finrank (ZMod p) U := natCard_eq_pow_finrank p
      have hnum : Nat.card {u : U // qU u ≠ 0} = Nat.card U - 1 := by
        classical
        haveI := Fintype.ofFinite U
        rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, card_ne_eq (0 : U)]
      have hge_p : p ≤ Nat.card U := by
        rw [hcardU]; exact le_self_pow₀ hp.one_le (by omega)
      rw [hnum, Nat.cast_sub (by omega), Nat.cast_one]
      have hUq : (p : ℚ) ≤ (Nat.card U : ℚ) := by exact_mod_cast hge_p
      have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_odd
      rw [le_div_iff₀ (by linarith)]
      have hpinv : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
      have h1 : (0 : ℚ) ≤ 1 - (p : ℚ)⁻¹ := by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith)
      have h2 : (1 - (p : ℚ)⁻¹) ^ 2 ≤ 1 - (p : ℚ)⁻¹ := by nlinarith
      have h3 : (1 - (p : ℚ)⁻¹) * (Nat.card U : ℚ) ≤ (Nat.card U : ℚ) - 1 := by
        have : (Nat.card U : ℚ) * (p : ℚ)⁻¹ ≥ 1 := by
          rw [ge_iff_le, le_mul_inv_iff₀ (by linarith)]; linarith
        linarith
      nlinarith

/-! ### Helper Properties of `Q_prob` and Theorem W3 -/

private lemma rank_ge_two_minor (p : ℕ) [Fact p.Prime] {nv nw nd : ℕ}
    (Γ : (Fin nv → ZMod p) →ₗ[ZMod p] ((Fin nw → ZMod p) →ₗ[ZMod p] (Fin nd → ZMod p)))
    {v₀ : Fin nv → ZMod p} (hr2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range (Γ v₀))) :
    (1 - (p : ℚ)⁻¹) ^ 2 ≤
      (Nat.card {v : Fin nv → ZMod p // 2 ≤ Module.finrank (ZMod p) (LinearMap.range (Γ v))} : ℚ) /
        (Nat.card (Fin nv → ZMod p) : ℚ) := by
  let M (v : Fin nv → ZMod p) (r : Fin nd) (c : Fin nw) : ZMod p := Γ v (Pi.single c 1) r
  have hex_minor : ∃ (r₁ r₂ : Fin nd) (c₁ c₂ : Fin nw),
      M v₀ r₁ c₁ * M v₀ r₂ c₂ - M v₀ r₁ c₂ * M v₀ r₂ c₁ ≠ 0 := by
    by_contra hall; push_neg at hall
    have hcols_prop : ∀ c₁ c₂ : Fin nw, Γ v₀ (Pi.single c₁ 1) ≠ 0 →
        ∃ s : ZMod p, Γ v₀ (Pi.single c₂ 1) = s • Γ v₀ (Pi.single c₁ 1) := by
      intro c₁ c₂ hc₁
      obtain ⟨r₁, hr₁⟩ : ∃ r₁, M v₀ r₁ c₁ ≠ 0 := by
        by_contra h0; push_neg at h0; exact hc₁ (funext h0)
      refine ⟨M v₀ r₁ c₂ * (M v₀ r₁ c₁)⁻¹, funext fun r₂ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      change M v₀ r₂ c₂ = M v₀ r₁ c₂ * (M v₀ r₁ c₁)⁻¹ * M v₀ r₂ c₁
      have := sub_eq_zero.mp (hall r₁ r₂ c₁ c₂)
      apply mul_left_cancel₀ hr₁
      calc M v₀ r₁ c₁ * M v₀ r₂ c₂ = M v₀ r₁ c₂ * M v₀ r₂ c₁ := this
        _ = M v₀ r₁ c₁ * (M v₀ r₁ c₂ * (M v₀ r₁ c₁)⁻¹ * M v₀ r₂ c₁) := by field_simp
    by_cases h0 : ∀ c : Fin nw, Γ v₀ (Pi.single c 1) = 0
    · have : Γ v₀ = 0 := LinearMap.ext fun w => funext fun r => by
        rw [show w = ∑ c : Fin nw, w c • Pi.single c 1 by ext c; simp [Finset.sum_apply, Pi.single_apply],
          map_sum]; simp [h0]
      rw [this, LinearMap.range_zero, finrank_bot] at hr2; omega
    · push_neg at h0; obtain ⟨c₁, hc₁⟩ := h0
      have hle : LinearMap.range (Γ v₀) ≤ Submodule.span (ZMod p) {Γ v₀ (Pi.single c₁ 1)} := by
        rintro _ ⟨w, rfl⟩
        rw [show w = ∑ c : Fin nw, w c • Pi.single c 1 by ext c; simp [Finset.sum_apply, Pi.single_apply],
          map_sum]
        refine Submodule.sum_mem _ fun c _ => ?_
        rw [map_smul]; obtain ⟨s, hs⟩ := hcols_prop c₁ c hc₁
        rw [hs, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_singleton hc₁] at h1; omega
  obtain ⟨r₁, r₂, c₁, c₂, hdet0⟩ := hex_minor
  let l (r : Fin nd) (c : Fin nw) (i : Fin nv) : ZMod p := Γ (Pi.single i 1) (Pi.single c 1) r
  have hM_lin : ∀ v r c, M v r c = ∑ i : Fin nv, l r c i * v i := by
    intro v r c
    have hv : v = ∑ i : Fin nv, v i • Pi.single i 1 := by ext i; simp [Finset.sum_apply, Pi.single_apply]
    dsimp only [M]
    conv_lhs => rw [hv]
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, l, mul_comm]
  let A : Matrix (Fin nv) (Fin nv) (ZMod p) :=
    fun i j => l r₁ c₁ i * l r₂ c₂ j - l r₁ c₂ i * l r₂ c₁ j
  have hq_eq : ∀ v, evalQuad A v = M v r₁ c₁ * M v r₂ c₂ - M v r₁ c₂ * M v r₂ c₁ := by
    intro v; simp only [evalQuad, A, hM_lin, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hW30 := lemma_W3_0 p A ⟨v₀, by rwa [hq_eq]⟩
  refine le_trans hW30 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  norm_cast
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_le_of_injective (fun v => ⟨v.1, ?_⟩)
    (fun a b h => Subtype.ext (Subtype.mk.inj h))
  have hnz : M v.1 r₁ c₁ * M v.1 r₂ c₂ - M v.1 r₁ c₂ * M v.1 r₂ c₁ ≠ 0 := by
    rw [← hq_eq]; exact v.2
  have hli : LinearIndependent (ZMod p) ![Γ v.1 (Pi.single c₁ 1), Γ v.1 (Pi.single c₂ 1)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have e1 := congrFun hg r₁; have e2 := congrFun hg r₂
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e1 e2
    have hg0 : g 0 = 0 := by
      apply mul_left_cancel₀ hnz; rw [mul_zero]
      change (M v.1 r₁ c₁ * M v.1 r₂ c₂ - M v.1 r₁ c₂ * M v.1 r₂ c₁) * g 0 = 0
      change g 0 * M v.1 r₁ c₁ + g 1 * M v.1 r₁ c₂ = 0 at e1
      change g 0 * M v.1 r₂ c₁ + g 1 * M v.1 r₂ c₂ = 0 at e2
      linear_combination M v.1 r₂ c₂ * e1 - M v.1 r₁ c₂ * e2
    have hg1 : g 1 = 0 := by
      apply mul_left_cancel₀ hnz; rw [mul_zero]
      change (M v.1 r₁ c₁ * M v.1 r₂ c₂ - M v.1 r₁ c₂ * M v.1 r₂ c₁) * g 1 = 0
      change g 0 * M v.1 r₁ c₁ + g 1 * M v.1 r₁ c₂ = 0 at e1
      change g 0 * M v.1 r₂ c₁ + g 1 * M v.1 r₂ c₂ = 0 at e2
      linear_combination M v.1 r₁ c₁ * e2 - M v.1 r₂ c₁ * e1
    intro i; fin_cases i <;> assumption
  have hle : Submodule.span (ZMod p) (Set.range ![Γ v.1 (Pi.single c₁ 1), Γ v.1 (Pi.single c₂ 1)]) ≤
      LinearMap.range (Γ v.1) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [LinearMap.mem_range]
  have h2 := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h2

private lemma Q_prob_identity {p : ℕ} (hp : 0 < p) {r t : ℕ} (hr : 2 ≤ r) (ht : r - 1 ≤ t) :
    ((p : ℚ) ^ r)⁻¹ * Q_prob p r (t - 1) +
      (1 - ((p : ℚ) ^ r)⁻¹) * Q_prob p (r - 1) (t - 1) +
      (1 - (p : ℚ)⁻¹) ^ 2 * ((p : ℚ) ^ (t - 1))⁻¹ * P_prob p (r - 2) (t - 1) =
    Q_prob p r t := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have ht1 : 1 ≤ t := by omega
  have hQt : Q_prob p r t = (1 - ((p : ℚ) ^ t)⁻¹) ^ 2 * P_prob p (r - 2) (t - 1) := by
    rw [Q_prob]
    have hP : P_prob p (r - 1) t = (1 - ((p : ℚ) ^ t)⁻¹) * P_prob p (r - 2) (t - 1) := by
      have := P_prob_succ_both (p := p) (a := r - 2) (m := t - 1)
      rwa [show r - 2 + 1 = r - 1 by omega, show t - 1 + 1 = t by omega] at this
    rw [hP]; ring
  have hQr1 : Q_prob p (r - 1) (t - 1) = (1 - ((p : ℚ) ^ (t - 1))⁻¹) * P_prob p (r - 2) (t - 1) := by
    rw [Q_prob, show r - 1 - 1 = r - 2 by omega]
  have hQrt1 : Q_prob p r (t - 1) =
      (1 - ((p : ℚ) ^ (t - 1))⁻¹) * (1 - ((p : ℚ) ^ (t + 1 - r))⁻¹) * P_prob p (r - 2) (t - 1) := by
    rw [Q_prob]
    have hP : P_prob p (r - 1) (t - 1) =
        P_prob p (r - 2) (t - 1) * (1 - ((p : ℚ) ^ (t + 1 - r))⁻¹) := by
      by_cases heq : t = r - 1
      · rw [P_prob_of_gt (by omega), show t + 1 - r = 0 by omega]; ring
      · have := P_prob_succ_left (p := p) (a := r - 2) (m := t - 1) (by omega)
        rwa [show r - 2 + 1 = r - 1 by omega, show t - 1 - (r - 2) = t + 1 - r by omega] at this
    rw [hP]; ring
  rw [hQt, hQr1, hQrt1]
  set P := P_prob p (r - 2) (t - 1)
  have e1 : (p : ℚ) ^ t = (p : ℚ) * (p : ℚ) ^ (t - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : (p : ℚ) ^ r * (p : ℚ) ^ (t + 1 - r) = (p : ℚ) ^ 2 * (p : ℚ) ^ (t - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2' : ((p : ℚ) ^ r)⁻¹ * ((p : ℚ) ^ (t + 1 - r))⁻¹ =
      (((p : ℚ) ^ 2) * (p : ℚ) ^ (t - 1))⁻¹ := by rw [← mul_inv, e2]
  have hpow0 : (p : ℚ) ^ (t - 1) ≠ 0 := pow_ne_zero _ hp0
  have hpr0 : (p : ℚ) ^ r ≠ 0 := pow_ne_zero _ hp0
  have hptr0 : (p : ℚ) ^ (t + 1 - r) ≠ 0 := pow_ne_zero _ hp0
  calc ((p : ℚ) ^ r)⁻¹ * ((1 - ((p : ℚ) ^ (t - 1))⁻¹) * (1 - ((p : ℚ) ^ (t + 1 - r))⁻¹) * P) +
        (1 - ((p : ℚ) ^ r)⁻¹) * ((1 - ((p : ℚ) ^ (t - 1))⁻¹) * P) +
        (1 - (p : ℚ)⁻¹) ^ 2 * ((p : ℚ) ^ (t - 1))⁻¹ * P
      = ((1 - ((p : ℚ) ^ (t - 1))⁻¹) * (1 - ((p : ℚ) ^ r)⁻¹ * ((p : ℚ) ^ (t + 1 - r))⁻¹) +
          (1 - (p : ℚ)⁻¹) ^ 2 * ((p : ℚ) ^ (t - 1))⁻¹) * P := by ring
    _ = ((1 - ((p : ℚ) ^ (t - 1))⁻¹) * (1 - ((p : ℚ) ^ 2 * (p : ℚ) ^ (t - 1))⁻¹) +
          (1 - (p : ℚ)⁻¹) ^ 2 * ((p : ℚ) ^ (t - 1))⁻¹) * P := by rw [e2']
    _ = (1 - ((p : ℚ) ^ t)⁻¹) ^ 2 * P := by rw [e1]; field_simp [hp0, hpow0]; ring

private lemma theorem_W3_aux (p : ℕ) [Fact p.Prime] :
    ∀ (N : ℕ) {nv nw nd : ℕ}
      (Γ : (Fin nv → ZMod p) →ₗ[ZMod p] ((Fin nw → ZMod p) →ₗ[ZMod p] (Fin nd → ZMod p))),
      HasSpanningImage Γ → 2 ≤ nd → 2 ≤ wEff p Γ → ∀ t : ℕ, nd - 1 ≤ t → nd + t = N →
      Q_prob p nd t ≤ rho p Γ t := by
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  have hp1 : 1 ≤ p := le_of_lt hp.one_lt
  have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Helper: push a map on ZMod p^n through a quotient to ZMod p^(finrank Q)
  have hrho_quot : ∀ {nv nw nd : ℕ}
      (Γ : (Fin nv → ZMod p) →ₗ[ZMod p] ((Fin nw → ZMod p) →ₗ[ZMod p] (Fin nd → ZMod p)))
      (U : Submodule (ZMod p) (Fin nd → ZMod p)) (t : ℕ),
      ∃ (Γ' : (Fin nv → ZMod p) →ₗ[ZMod p]
          ((Fin nw → ZMod p) →ₗ[ZMod p] (Fin (nd - Module.finrank (ZMod p) U) → ZMod p))),
        (HasSpanningImage Γ → HasSpanningImage Γ') ∧
        wEff p Γ' = wEff p (quotΓ p Γ U) ∧
        rho p Γ' t = rho p (quotΓ p Γ U) t := by
    intro nv nw nd Γ U t
    let Q := (Fin nd → ZMod p) ⧸ U
    have hdim : Module.finrank (ZMod p) Q = nd - Module.finrank (ZMod p) U := by
      have := Submodule.finrank_quotient_add_finrank U
      rw [Module.finrank_fin_fun] at this
      dsimp only [Q]; omega
    let eQ : Q ≃ₗ[ZMod p] (Fin (nd - Module.finrank (ZMod p) U) → ZMod p) :=
      (Module.finBasis (ZMod p) Q).equivFun.trans (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr hdim).symm)
    let Γ' : (Fin nv → ZMod p) →ₗ[ZMod p]
        ((Fin nw → ZMod p) →ₗ[ZMod p] (Fin (nd - Module.finrank (ZMod p) U) → ZMod p)) :=
      { toFun := fun v => eQ.toLinearMap.comp (quotΓ p Γ U v)
        map_add' := fun x y => by ext w; simp
        map_smul' := fun c x => by ext w; simp }
    have hrg : ∀ v, LinearMap.range (Γ' v) = (LinearMap.range (quotΓ p Γ U v)).map eQ.toLinearMap :=
      fun v => LinearMap.range_comp _ _
    have hker : commonKer Γ' = commonKer (quotΓ p Γ U) := by
      ext w; simp only [commonKer, Submodule.mem_iInf, LinearMap.mem_ker]
      exact forall_congr' fun v => ⟨fun h => eQ.injective (by simpa [Γ'] using h),
        fun h => by simp [Γ', h]⟩
    refine ⟨Γ', fun hs => ?_, by rw [wEff, wEff, hker], ?_⟩
    · have hsq := quotΓ_spanning p hs U
      unfold HasSpanningImage at hsq ⊢
      simp_rw [hrg]
      rw [← Submodule.map_iSup, hsq, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr eQ.surjective
    · unfold rho; congr 1; norm_cast; apply Nat.card_congr
      refine Equiv.subtypeEquivRight fun u => ?_
      simp_rw [hrg, ← Submodule.map_iSup]
      constructor
      · intro hu; rw [eq_top_iff]; intro y _
        have hy_mem : eQ y ∈ (⨆ i, LinearMap.range (quotΓ p Γ U (u i))).map eQ.toLinearMap := by
          rw [hu]; exact Submodule.mem_top
        obtain ⟨y', hy', hy'e⟩ := hy_mem
        rwa [eQ.injective hy'e] at hy'
      · intro hu; rw [hu, Submodule.map_top]; exact LinearMap.range_eq_top.mpr eQ.surjective
  -- Case 1 helper: joint event E1 ∩ E2 for ℓ : V → ZMod p, φ : V → ZMod p^(r-1)
  have hcase1_prob : ∀ {nv r : ℕ} (ℓ : (Fin nv → ZMod p) →ₗ[ZMod p] ZMod p)
      (φ : (Fin nv → ZMod p) →ₗ[ZMod p] (Fin (r - 1) → ZMod p)) (t : ℕ),
      ℓ ≠ 0 → Function.Surjective φ → 2 ≤ r → 1 ≤ t →
      Q_prob p r t ≤
        (Nat.card {u : Fin t → Fin nv → ZMod p //
          (∃ i, ℓ (u i) ≠ 0) ∧ Submodule.span (ZMod p) (Set.range fun i => φ (u i)) = ⊤} : ℚ) /
        (Nat.card (Fin t → Fin nv → ZMod p) : ℚ) := by
    intro nv r ℓ φ t hℓ hφ hr ht
    let joint : (Fin nv → ZMod p) →ₗ[ZMod p] (ZMod p × (Fin (r - 1) → ZMod p)) := ℓ.prod φ
    by_cases hsurj : Function.Surjective joint
    · let jt : (Fin t → Fin nv → ZMod p) →ₗ[ZMod p] (Fin t → ZMod p × (Fin (r - 1) → ZMod p)) :=
        { toFun := fun u i => joint (u i)
          map_add' := fun u v => funext fun i => map_add joint (u i) (v i)
          map_smul' := fun c u => funext fun i => map_smul joint c (u i) }
      have hjt : Function.Surjective jt := fun g =>
        ⟨fun i => (hsurj (g i)).choose, funext fun i => (hsurj (g i)).choose_spec⟩
      change Q_prob p r t ≤
        (Nat.card {u : Fin t → Fin nv → ZMod p //
          (∃ i, (jt u i).1 ≠ 0) ∧ Submodule.span (ZMod p) (Set.range fun i => (jt u i).2) = ⊤} : ℚ) /
        (Nat.card (Fin t → Fin nv → ZMod p) : ℚ)
      rw [prob_preimage_linearMap jt hjt
        (fun g => (∃ i, (g i).1 ≠ 0) ∧ Submodule.span (ZMod p) (Set.range fun i => (g i).2) = ⊤)]
      let eprod : (Fin t → ZMod p × (Fin (r - 1) → ZMod p)) ≃
          (Fin t → ZMod p) × (Fin t → Fin (r - 1) → ZMod p) :=
        Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => ZMod p) (fun _ => Fin (r - 1) → ZMod p)
      have he1 : {g : Fin t → ZMod p × (Fin (r - 1) → ZMod p) //
            (∃ i, (g i).1 ≠ 0) ∧ Submodule.span (ZMod p) (Set.range fun i => (g i).2) = ⊤} ≃
          {a : Fin t → ZMod p // a ≠ 0} ×
          {b : Fin t → Fin (r - 1) → ZMod p // Submodule.span (ZMod p) (Set.range b) = ⊤} :=
        { toFun := fun g => (⟨fun i => (g.1 i).1, fun h => by
              obtain ⟨i, hi⟩ := g.2.1; exact hi (congrFun h i)⟩, ⟨fun i => (g.1 i).2, g.2.2⟩)
          invFun := fun ab => ⟨fun i => (ab.1.1 i, ab.2.1 i),
            by by_contra ha; push_neg at ha; exact ab.1.2 (funext ha), ab.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr he1, Nat.card_congr eprod, Nat.card_prod, Nat.card_prod]
      push_cast; rw [mul_div_mul_comm]
      have ha : (Nat.card {a : Fin t → ZMod p // a ≠ 0} : ℚ) / (Nat.card (Fin t → ZMod p) : ℚ) =
          1 - ((p : ℚ) ^ t)⁻¹ := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_ne_eq (0 : Fin t → ZMod p),
          Fintype.card_pi_const, ZMod.card, Nat.cast_sub (pow_pos hp0 t), Nat.cast_one]
        push_cast; field_simp
      have hb : (Nat.card {b : Fin t → Fin (r - 1) → ZMod p // Submodule.span (ZMod p) (Set.range b) = ⊤} : ℚ) /
          (Nat.card (Fin t → Fin (r - 1) → ZMod p) : ℚ) = P_prob p (r - 1) t := by
        simpa [Module.finrank_fin_fun] using vec_span_prob p (V := Fin (r - 1) → ZMod p) t
      rw [ha, hb, Q_prob]
    · -- Not surjective => ker φ ≤ ker ℓ => E₂ ⊆ E₁
      have hker_le : LinearMap.ker φ ≤ LinearMap.ker ℓ := by
        by_contra hnot
        rw [SetLike.not_le_iff_exists] at hnot
        obtain ⟨v₀, hv₀φ, hv₀ℓ⟩ := hnot
        apply hsurj; rintro ⟨a, y⟩
        obtain ⟨v, hv⟩ := hφ y
        refine ⟨v + ((a - ℓ v) * (ℓ v₀)⁻¹) • v₀, Prod.ext ?_ ?_⟩
        · change ℓ (v + ((a - ℓ v) * (ℓ v₀)⁻¹) • v₀) = a
          rw [map_add, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀ℓ, mul_one]; ring
        · simp [joint, hv, LinearMap.mem_ker.mp hv₀φ]
      let φt : (Fin t → Fin nv → ZMod p) →ₗ[ZMod p] (Fin t → Fin (r - 1) → ZMod p) :=
        { toFun := fun u i => φ (u i)
          map_add' := fun u v => funext fun i => map_add φ (u i) (v i)
          map_smul' := fun c u => funext fun i => map_smul φ c (u i) }
      have hφt : Function.Surjective φt := fun g =>
        ⟨fun i => (hφ (g i)).choose, funext fun i => (hφ (g i)).choose_spec⟩
      have hP : P_prob p (r - 1) t =
          (Nat.card {u : Fin t → Fin nv → ZMod p //
            Submodule.span (ZMod p) (Set.range fun i => φ (u i)) = ⊤} : ℚ) /
          (Nat.card (Fin t → Fin nv → ZMod p) : ℚ) := by
        change P_prob p (r - 1) t =
          (Nat.card {u : Fin t → Fin nv → ZMod p //
            Submodule.span (ZMod p) (Set.range (φt u)) = ⊤} : ℚ) /
          (Nat.card (Fin t → Fin nv → ZMod p) : ℚ)
        rw [prob_preimage_linearMap φt hφt (fun g => Submodule.span (ZMod p) (Set.range g) = ⊤)]
        simpa [Module.finrank_fin_fun] using (vec_span_prob p (V := Fin (r - 1) → ZMod p) t).symm
      have hQle : Q_prob p r t ≤ P_prob p (r - 1) t := by
        rw [Q_prob]
        exact mul_le_of_le_one_left (P_prob_nonneg hp1 _ _) (sub_le_self _ (by positivity))
      refine le_trans hQle ?_
      rw [hP]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      norm_cast
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_le_of_injective (fun u => ⟨u.1, ?_, u.2⟩)
        (fun a b h => Subtype.ext (Subtype.mk.inj h))
      by_contra hall; push_neg at hall
      apply hℓ; apply LinearMap.ext; intro v
      have hv : φ v ∈ Submodule.span (ZMod p) (Set.range fun i => φ (u.1 i)) := by
        rw [u.2]; exact Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
      obtain ⟨c, hc⟩ := hv
      have hdiff : v - ∑ i ∈ c.support, c i • u.1 i ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero]
        simp_rw [map_smul]; exact hc.symm
      have hl0 := LinearMap.mem_ker.mp (hker_le hdiff)
      rw [map_sub, map_sum, sub_eq_zero] at hl0
      rw [hl0]; exact Finset.sum_eq_zero fun i _ => by simp [hall i]
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro nv nw nd Γ hspan hnd2 hweff2 t ht hN
    have hfinD : Module.finrank (ZMod p) (Fin nd → ZMod p) = nd := Module.finrank_fin_fun (ZMod p)
    by_cases hbase : nd = 2 ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := hbase
      have hm2 := ((lemma_W0_1 p Γ hspan (by rw [hfinD]; norm_num)).2 (by rw [hfinD]) hweff2).1
      obtain ⟨v₀, hv₀⟩ := exists_maxRank_attained p Γ
      have hmin := rank_ge_two_minor p Γ (by rw [hv₀]; exact hm2)
      have hQ21 : Q_prob p 2 1 = (1 - (p : ℚ)⁻¹) ^ 2 := by
        simp [Q_prob, P_prob]; ring
      rw [hQ21]; refine le_trans hmin ?_
      unfold rho
      let e1 : (Fin nv → ZMod p) ≃ (Fin 1 → Fin nv → ZMod p) :=
        (Equiv.funUnique (Fin 1) (Fin nv → ZMod p)).symm
      rw [Nat.card_congr e1]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      norm_cast; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_le_of_injective
        (fun v => ⟨fun _ => v.1, by
          simp only [iSup_const]
          exact Submodule.eq_top_of_finrank_eq (by
            have := Submodule.finrank_le (LinearMap.range (Γ v.1))
            rw [Module.finrank_fin_fun] at this ⊢; omega)⟩)
        (fun a b h => Subtype.ext (congrFun (Subtype.mk.inj h) 0))
    · by_cases hcase0 : hCodim p Γ ≤ nd - 1
      · have h1 := rho_ge_P_prob_hCodim p Γ hspan t
        have h2 := P_prob_anti_left hp1 (m := t) hcase0
        have h3 : Q_prob p nd t ≤ P_prob p (nd - 1) t := by
          rw [Q_prob]
          exact mul_le_of_le_one_left (P_prob_nonneg hp1 _ _) (sub_le_self _ (by positivity))
        exact le_trans h3 (le_trans h2 h1)
      · by_cases hcase1 : 3 ≤ nd ∧ ∃ L : Submodule (ZMod p) (Fin nd → ZMod p),
            Module.finrank (ZMod p) L = 1 ∧ wEff p (quotΓ p Γ L) = 1
        · obtain ⟨hnd3, L, hL1, hLw1⟩ := hcase1
          have hdimQ : Module.finrank (ZMod p) ((Fin nd → ZMod p) ⧸ L) = nd - 1 := by
            have := Submodule.finrank_quotient_add_finrank L
            rw [Module.finrank_fin_fun] at this; omega
          let eQ := (Module.finBasis (ZMod p) ((Fin nd → ZMod p) ⧸ L)).equivFun.trans
            (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr hdimQ).symm)
          let K := commonKer (quotΓ p Γ L)
          have hK_nt : Nontrivial ((Fin nw → ZMod p) ⧸ K) :=
            (Module.finrank_pos_iff (R := ZMod p)).mp (by rw [← wEff]; omega)
          obtain ⟨q0, hq0⟩ := exists_ne (0 : (Fin nw → ZMod p) ⧸ K)
          obtain ⟨w0, hw0q⟩ := Submodule.mkQ_surjective K q0
          have hw_gen : ∀ w : Fin nw → ZMod p, ∃ c : ZMod p, w - c • w0 ∈ K := by
            intro w
            have htop : Submodule.span (ZMod p) {q0} = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hq0, ← wEff]; exact hLw1.symm)
            have hmem : K.mkQ w ∈ Submodule.span (ZMod p) {q0} := by
              rw [htop]; exact Submodule.mem_top
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
            refine ⟨c, ?_⟩
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, hw0q, hc, sub_self]
          have hK_not_R : ¬ K ≤ commonKer Γ := by
            intro hle
            have h1 := Submodule.finrank_quotient_add_finrank K
            have h2 := Submodule.finrank_quotient_add_finrank (commonKer Γ)
            have h3 := Submodule.finrank_mono hle
            rw [Module.finrank_fin_fun] at h1 h2
            change Module.finrank (ZMod p) (_ ⧸ K) = 1 at hLw1
            change 2 ≤ Module.finrank (ZMod p) (_ ⧸ commonKer Γ) at hweff2
            omega
          rw [SetLike.not_le_iff_exists] at hK_not_R
          obtain ⟨w1, hw1K, hw1not⟩ := hK_not_R
          have hL_nt : Nontrivial L := (Module.finrank_pos_iff (R := ZMod p)).mp (by omega)
          obtain ⟨e1, he1⟩ := exists_ne (0 : L)
          have hL_span : Submodule.span (ZMod p) {e1} = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he1, hL1])
          have hw1_inL : ∀ v, Γ v w1 ∈ L := fun v => by
            have := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw1K v)
            exact (Submodule.Quotient.mk_eq_zero L).mp this
          have hex_ℓ : ∀ v, ∃! c : ZMod p, c • e1.1 = Γ v w1 := by
            intro v
            have hmem : (⟨Γ v w1, hw1_inL v⟩ : L) ∈ Submodule.span (ZMod p) {e1} := by
              rw [hL_span]; exact Submodule.mem_top
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
            have hc1 : c • e1.1 = Γ v w1 := congrArg Subtype.val hc
            refine ⟨c, hc1, fun c' hc' => ?_⟩
            have hsub : (c' - c) • e1.1 = 0 := by rw [sub_smul, hc', hc1, sub_self]
            exact (smul_eq_zero.mp hsub).resolve_right (fun h => he1 (Subtype.ext h)) |> sub_eq_zero.mp
          let ℓ : (Fin nv → ZMod p) →ₗ[ZMod p] ZMod p :=
            { toFun := fun v => (hex_ℓ v).choose
              map_add' := fun x y => (hex_ℓ _).unique (hex_ℓ _).choose_spec.1 (by
                rw [add_smul, (hex_ℓ x).choose_spec.1, (hex_ℓ y).choose_spec.1, map_add, LinearMap.add_apply])
              map_smul' := fun c x => (hex_ℓ _).unique (hex_ℓ _).choose_spec.1 (by
                rw [RingHom.id_apply, smul_assoc, (hex_ℓ x).choose_spec.1, map_smul, LinearMap.smul_apply]) }
          have hℓ_nz : ℓ ≠ 0 := by
            intro h0; apply hw1not; rw [commonKer, Submodule.mem_iInf]; intro v
            rw [LinearMap.mem_ker]; have := (hex_ℓ v).choose_spec.1
            change ℓ v • e1.1 = Γ v w1 at this; simp [h0] at this; exact this.symm
          let φ : (Fin nv → ZMod p) →ₗ[ZMod p] (Fin (nd - 1) → ZMod p) :=
            { toFun := fun v => eQ (L.mkQ (Γ v w0))
              map_add' := fun x y => by simp
              map_smul' := fun c x => by simp }
          have hφ_surj : Function.Surjective φ := by
            have hsq := quotΓ_spanning p hspan L
            intro y
            have hy : eQ.symm y ∈ ⨆ v, LinearMap.range (quotΓ p Γ L v) := by
              rw [hsq]; exact Submodule.mem_top
            have hle : (⨆ v, LinearMap.range (quotΓ p Γ L v)) ≤
                LinearMap.range (eQ.symm.toLinearMap.comp φ) := by
              refine iSup_le fun v => ?_
              rintro _ ⟨w, rfl⟩
              obtain ⟨c, hc⟩ := hw_gen w
              have hz : L.mkQ (Γ v (w - c • w0)) = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hc v)
              rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero] at hz
              refine ⟨c • v, ?_⟩
              change eQ.symm (eQ (L.mkQ (Γ (c • v) w0))) = L.mkQ (Γ v w)
              rw [eQ.symm_apply_apply, map_smul, LinearMap.smul_apply, map_smul, hz]
            obtain ⟨v, hv⟩ := hle hy
            exact ⟨v, by simpa using hv⟩
          refine le_trans (hcase1_prob ℓ φ t hℓ_nz hφ_surj hnd2 (by omega)) ?_
          unfold rho; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          norm_cast; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          refine Fintype.card_le_of_injective (fun u => ⟨u.1, ?_⟩)
            (fun a b h => Subtype.ext (Subtype.mk.inj h))
          rw [eq_top_iff]; intro d _
          have hL_in : L ≤ ⨆ i : Fin t, LinearMap.range (Γ (u.1 i)) := by
            obtain ⟨i₀, hi₀⟩ := u.2.1
            intro z hz
            have hz_mem : (⟨z, hz⟩ : L) ∈ Submodule.span (ZMod p) {e1} := by
              rw [hL_span]; exact Submodule.mem_top
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz_mem
            have he1_in : e1.1 ∈ LinearMap.range (Γ (u.1 i₀)) :=
              ⟨(ℓ (u.1 i₀))⁻¹ • w1, by
                rw [map_smul, ← (hex_ℓ (u.1 i₀)).choose_spec.1]
                change (ℓ (u.1 i₀))⁻¹ • (ℓ (u.1 i₀) • e1.1) = e1.1
                rw [smul_smul, inv_mul_cancel₀ hi₀, one_smul]⟩
            have hzc : c • e1.1 = z := congrArg Subtype.val hc
            rw [← hzc]
            exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem i₀ he1_in)
          have hdq : eQ (L.mkQ d) ∈ Submodule.span (ZMod p) (Set.range fun i => φ (u.1 i)) := by
            rw [u.2.2]; exact Submodule.mem_top
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hdq
          obtain ⟨c, hc⟩ := hdq
          have hdiff : d - ∑ i ∈ c.support, c i • Γ (u.1 i) w0 ∈ L := by
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
            apply eQ.injective
            rw [map_zero, map_sub, map_sub, map_sum, map_sum, sub_eq_zero]
            simp_rw [map_smul]; exact hc.symm
          rw [show d = (d - ∑ i ∈ c.support, c i • Γ (u.1 i) w0) + ∑ i ∈ c.support, c i • Γ (u.1 i) w0 by abel]
          exact Submodule.add_mem _ (hL_in hdiff)
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i ⟨w0, rfl⟩))
        · -- Case 2: h ≥ nd, and either nd = 2 or every 1-dim line L has wEff(π_L ∘ Γ) ≥ 2
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          have hh_ge : nd ≤ hCodim p Γ := by omega
          have hm2 := ((lemma_W0_1 p Γ hspan (by rw [hfinD]; omega)).2 (by rw [hfinD]; omega) hweff2).1
          obtain ⟨v₀, hv₀⟩ := exists_maxRank_attained p Γ
          have hpge2 := rank_ge_two_minor p Γ (by rw [hv₀]; exact hm2)
          have hline_weff : ∀ (L : Submodule (ZMod p) (Fin nd → ZMod p)),
              3 ≤ nd → Module.finrank (ZMod p) L = 1 → 2 ≤ wEff p (quotΓ p Γ L) := by
            intro L hnd3 hL1
            by_contra hlt
            have hpos : 1 ≤ wEff p (quotΓ p Γ L) := by
              by_contra h0
              have hq0 : wEff p (quotΓ p Γ L) = 0 := by omega
              haveI : Subsingleton ((Fin nw → ZMod p) ⧸ commonKer (quotΓ p Γ L)) :=
                Module.finrank_zero_iff.mp hq0
              have htop : commonKer (quotΓ p Γ L) = ⊤ := by
                rw [eq_top_iff]; intro w _
                exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
              have hzero : ∀ v, quotΓ p Γ L v = 0 := fun v => LinearMap.ext fun w => by
                have hmem : w ∈ commonKer (quotΓ p Γ L) := by rw [htop]; exact Submodule.mem_top
                exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hmem v)
              have hsq := quotΓ_spanning p hspan L
              have hbot : (⊤ : Submodule (ZMod p) ((Fin nd → ZMod p) ⧸ L)) ≤ ⊥ := by
                rw [← hsq]; exact iSup_le fun v => by rw [hzero v, LinearMap.range_zero]
              have hsub : Subsingleton ((Fin nd → ZMod p) ⧸ L) := by
                refine ⟨fun x y => ?_⟩
                have hx : x ∈ (⊥ : Submodule (ZMod p) ((Fin nd → ZMod p) ⧸ L)) := hbot Submodule.mem_top
                have hy : y ∈ (⊥ : Submodule (ZMod p) ((Fin nd → ZMod p) ⧸ L)) := hbot Submodule.mem_top
                rw [(Submodule.mem_bot (ZMod p)).mp hx, (Submodule.mem_bot (ZMod p)).mp hy]
              have hdim := Submodule.finrank_quotient_add_finrank L
              rw [Module.finrank_fin_fun, hL1, Module.finrank_zero_iff.mpr hsub] at hdim; omega
            exact hcase1 ⟨hnd3, L, hL1, by omega⟩
          rw [rho_cond_first]
          let S0 := Finset.univ.filter fun v : Fin nv → ZMod p => Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 0
          let S1 := Finset.univ.filter fun v : Fin nv → ZMod p => Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 1
          let S2 := Finset.univ.filter fun v : Fin nv → ZMod p => 2 ≤ Module.finrank (ZMod p) (LinearMap.range (Γ v))
          have hterm : ∀ v : Fin nv → ZMod p,
              (if Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 0 then Q_prob p nd t'
               else if Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 1 then Q_prob p (nd - 1) t'
               else Q_prob p (nd - 1) t' + ((p : ℚ) ^ t')⁻¹ * P_prob p (nd - 2) t') ≤
              rho p (quotΓ p Γ (LinearMap.range (Γ v))) t' := by
            intro v
            set U := LinearMap.range (Γ v)
            set rk := Module.finrank (ZMod p) U
            obtain ⟨Γ', hs', hw', hrho'⟩ := hrho_quot Γ U t'
            rw [← hrho']
            by_cases hrk0 : rk = 0
            · rw [if_pos hrk0]
              have hq_eq : nd - rk = nd := by omega
              by_cases hbd : t' < nd - 1
              · rw [Q_prob, P_prob_of_gt hbd, mul_zero]; exact rho_nonneg p Γ' t'
              · have := ih (nd - rk + t') (by omega) Γ' (hs' hspan) (by omega)
                  (by
                    haveI := Module.finrank_zero_iff.mp hrk0
                    have hUb : U = ⊥ := (Submodule.eq_bot_iff U).mpr fun x hx =>
                      congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 0)
                    rw [hw', wEff]
                    have hk_eq : commonKer (quotΓ p Γ U) = commonKer Γ := by
                      ext w; simp only [commonKer, Submodule.mem_iInf, LinearMap.mem_ker]
                      exact forall_congr' fun u => by
                        simp [quotΓ, Submodule.Quotient.mk_eq_zero, hUb]
                    rwa [hk_eq]) t' (by omega) rfl
                exact le_trans (le_of_eq (congrArg (fun k => Q_prob p k t') hq_eq.symm)) this
            · by_cases hrk1 : rk = 1
              · rw [if_neg hrk0, if_pos hrk1]
                by_cases hnd2_eq : nd = 2
                · subst hnd2_eq
                  have ht'1 : 1 ≤ t' := by omega
                  have hW1 := theorem_W1 p Γ' (hs' hspan) t'
                  have h1 : Q_prob p 1 t' = P_prob p 1 t' := by
                    rw [Q_prob, P_prob_zero, mul_one, P_prob_of_le ht'1]; simp
                  have h2 : 2 - rk = 1 := by omega
                  have h3 : P_prob p (2 - rk) t' ≤ rho p Γ' t' := by
                    simpa [Module.finrank_fin_fun] using le_trans hW1.1 hW1.2.1
                  exact le_trans (le_of_eq (by rw [show (2 - 1 : ℕ) = 1 by rfl, h1, h2])) h3
                · have hnd3 : 3 ≤ nd := by omega
                  have hw2 := hline_weff U hnd3 hrk1
                  have := ih (nd - rk + t') (by omega) Γ' (hs' hspan) (by omega)
                    (by rw [hw']; exact hw2) t' (by omega) rfl
                  exact le_trans (le_of_eq (congrArg (fun k => Q_prob p k t') (show nd - 1 = nd - rk by omega))) this
              · rw [if_neg hrk0, if_neg hrk1]
                have hW1 := theorem_W1 p Γ' (hs' hspan) t'
                have h1 := le_trans hW1.1 hW1.2.1
                rw [Module.finrank_fin_fun] at h1
                have h2 := P_prob_anti_left hp1 (m := t') (by omega : nd - rk ≤ nd - 2)
                have h3 : Q_prob p (nd - 1) t' + ((p : ℚ) ^ t')⁻¹ * P_prob p (nd - 2) t' =
                    P_prob p (nd - 2) t' := by
                  rw [Q_prob, show nd - 1 - 1 = nd - 2 by omega]; ring
                linarith
          have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hterm v
          have hpart : (∑ v : Fin nv → ZMod p,
                if Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 0 then Q_prob p nd t'
                else if Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 1 then Q_prob p (nd - 1) t'
                else Q_prob p (nd - 1) t' + ((p : ℚ) ^ t')⁻¹ * P_prob p (nd - 2) t') =
              (S0.card : ℚ) * Q_prob p nd t' +
              ((S1.card + S2.card : ℕ) : ℚ) * Q_prob p (nd - 1) t' +
              (S2.card : ℚ) * (((p : ℚ) ^ t')⁻¹ * P_prob p (nd - 2) t') := by
            have h012 : ∀ v : Fin nv → ZMod p,
                (if Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 0 then Q_prob p nd t'
                 else if Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 1 then Q_prob p (nd - 1) t'
                 else Q_prob p (nd - 1) t' + ((p : ℚ) ^ t')⁻¹ * P_prob p (nd - 2) t') =
                (if v ∈ S0 then Q_prob p nd t' else 0) +
                (if v ∈ S1 then Q_prob p (nd - 1) t' else 0) +
                (if v ∈ S2 then Q_prob p (nd - 1) t' + ((p : ℚ) ^ t')⁻¹ * P_prob p (nd - 2) t' else 0) := by
              intro v; simp only [S0, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h0 : Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 0
              · rw [if_pos h0, if_pos h0, if_neg (by omega), if_neg (by omega)]; ring
              · by_cases h1 : Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 1
                · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1, if_neg (by omega)]; ring
                · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1, if_pos (by omega)]; ring
            simp_rw [h012, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
            push_cast; ring
          have hcard_tot : S0.card + (S1.card + S2.card) = p ^ nv := by
            have htot : Fintype.card (Fin nv → ZMod p) = p ^ nv := by simp [Fintype.card_pi_const, ZMod.card]
            have hu : (Finset.univ : Finset (Fin nv → ZMod p)) = S0 ∪ (S1 ∪ S2) := by
              ext v; simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
                true_and, true_iff]; omega
            have d01 : Disjoint S0 (S1 ∪ S2) := Finset.disjoint_left.mpr fun v h0 h12 => by
              simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and] at h0 h12; omega
            have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun v h1 h2 => by
              simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            rw [← htot, ← Finset.card_univ, hu, Finset.card_union_of_disjoint d01,
              Finset.card_union_of_disjoint d12]
          classical
          have hS0_eq : S0 = Finset.univ.filter fun v : Fin nv → ZMod p => v ∈ LinearMap.ker Γ := by
            ext v; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
            constructor
            · intro h; haveI := Module.finrank_zero_iff.mp h
              exact LinearMap.ext fun w =>
                congrArg Subtype.val (Subsingleton.elim (⟨Γ v w, ⟨w, rfl⟩⟩ : LinearMap.range (Γ v)) 0)
            · intro h; rw [h, LinearMap.range_zero, finrank_bot]
          have hcard_K : S0.card * p ^ hCodim p Γ = p ^ nv := by
            rw [hS0_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_eq_pow_finrank p,
              ← pow_add, add_comm]
            have := Submodule.finrank_quotient_add_finrank (LinearMap.ker Γ)
            rw [Module.finrank_fin_fun] at this; exact congrArg (p ^ ·) this
          have hcardV : (Nat.card (Fin nv → ZMod p) : ℚ) = (p : ℚ) ^ nv := by
            rw [Nat.card_pi]; simp [Nat.card_eq_fintype_card, ZMod.card]
          have hp0_eq : (S0.card : ℚ) / (p : ℚ) ^ nv = ((p : ℚ) ^ hCodim p Γ)⁻¹ := by
            have hpnv : (p : ℚ) ^ nv ≠ 0 := pow_ne_zero _ hpq0
            have hph : (p : ℚ) ^ hCodim p Γ ≠ 0 := pow_ne_zero _ hpq0
            rw [div_eq_iff hpnv]
            apply mul_left_cancel₀ hph
            rw [← mul_assoc, mul_inv_cancel₀ hph, one_mul, mul_comm]
            exact_mod_cast hcard_K
          have hp12_eq : ((S1.card + S2.card : ℕ) : ℚ) / (p : ℚ) ^ nv = 1 - ((p : ℚ) ^ hCodim p Γ)⁻¹ := by
            have hpnv : (p : ℚ) ^ nv ≠ 0 := pow_ne_zero _ hpq0
            have : ((S1.card + S2.card : ℕ) : ℚ) = (p : ℚ) ^ nv - (S0.card : ℚ) := by
              have : (S0.card : ℚ) + ((S1.card + S2.card : ℕ) : ℚ) = (p : ℚ) ^ nv := by exact_mod_cast hcard_tot
              linarith
            rw [this, sub_div, div_self hpnv, hp0_eq]
          have hp2_ge : (1 - (p : ℚ)⁻¹) ^ 2 ≤ (S2.card : ℚ) / (p : ℚ) ^ nv := by
            rwa [hcardV, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpge2
          have hQ_anti : Q_prob p nd t' ≤ Q_prob p (nd - 1) t' := by
            rw [Q_prob, Q_prob]
            exact mul_le_mul_of_nonneg_left (P_prob_anti_left hp1 (by omega))
              (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp1))))
          have hwt : ((p : ℚ) ^ hCodim p Γ)⁻¹ ≤ ((p : ℚ) ^ nd)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hp1) hh_ge)
          have hbonus_nn : 0 ≤ ((p : ℚ) ^ t')⁻¹ * P_prob p (nd - 2) t' :=
            mul_nonneg (by positivity) (P_prob_nonneg hp1 _ _)
          refine le_trans ?_ (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _))
          rw [hpart, hcardV, add_div, add_div, mul_div_right_comm, mul_div_right_comm, mul_div_right_comm,
            hp0_eq, hp12_eq, ← Q_prob_identity hp0 hnd2 ht, Nat.add_sub_cancel]
          nlinarith

public theorem theorem_W3 (p : ℕ) [Fact p.Prime] {V₁ : Type u} {W₁ : Type v} {D₁ : Type w}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁] [Finite W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (hspan : HasSpanningImage Γ)
    (hr : 2 ≤ Module.finrank (ZMod p) D₁) (hweff : 2 ≤ wEff p Γ)
    {t : ℕ} (ht : 1 ≤ t) :
    Q_prob p (Module.finrank (ZMod p) D₁) t ≤ rho p Γ t := by
  by_cases hlt : t < Module.finrank (ZMod p) D₁ - 1
  · rw [Q_prob, P_prob_of_gt hlt, mul_zero]; exact rho_nonneg p Γ t
  · haveI : Module.Finite (ZMod p) V₁ := Module.Finite.of_finite
    haveI : Module.Finite (ZMod p) W₁ := Module.Finite.of_finite
    haveI : Module.Finite (ZMod p) D₁ := Module.Finite.of_finite
    let eV := (Module.finBasis (ZMod p) V₁).equivFun
    let eW := (Module.finBasis (ZMod p) W₁).equivFun
    let eD := (Module.finBasis (ZMod p) D₁).equivFun
    let Γ' : (Fin (Module.finrank (ZMod p) V₁) → ZMod p) →ₗ[ZMod p]
        ((Fin (Module.finrank (ZMod p) W₁) → ZMod p) →ₗ[ZMod p]
          (Fin (Module.finrank (ZMod p) D₁) → ZMod p)) :=
      { toFun := fun v => eD.toLinearMap.comp ((Γ (eV.symm v)).comp eW.symm.toLinearMap)
        map_add' := fun x y => by ext w; simp
        map_smul' := fun c x => by ext w; simp }
    have hrg : ∀ v, LinearMap.range (Γ' (eV v)) = (LinearMap.range (Γ v)).map eD.toLinearMap := by
      intro v; ext y; constructor
      · rintro ⟨w, rfl⟩; exact ⟨Γ v (eW.symm w), ⟨eW.symm w, rfl⟩, by simp [Γ']⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨eW w, by simp [Γ']⟩
    have hsp' : HasSpanningImage Γ' := by
      rw [HasSpanningImage, eq_top_iff]; intro y _
      have hy : y ∈ (⨆ v : V₁, LinearMap.range (Γ v)).map eD.toLinearMap :=
        ⟨eD.symm y, by rw [hspan]; exact Submodule.mem_top, by simp⟩
      rw [Submodule.map_iSup] at hy
      have hle : (⨆ v : V₁, (LinearMap.range (Γ v)).map eD.toLinearMap) ≤
          ⨆ v', LinearMap.range (Γ' v') :=
        iSup_le fun v => by rw [← hrg v]; exact le_iSup (fun v' => LinearMap.range (Γ' v')) (eV v)
      exact hle hy
    have hck : commonKer Γ' = (commonKer Γ).map eW.toLinearMap := by
      ext w; constructor
      · intro hw; refine ⟨eW.symm w, ?_, eW.apply_symm_apply w⟩
        change eW.symm w ∈ ⨅ v : V₁, LinearMap.ker (Γ v)
        rw [Submodule.mem_iInf]; intro v
        rw [LinearMap.mem_ker]; apply eD.injective; rw [map_zero]
        have := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw (eV v))
        simpa [Γ'] using this
      · rintro ⟨u, hu, rfl⟩
        change eW.toLinearMap u ∈ ⨅ v, LinearMap.ker (Γ' v)
        rw [Submodule.mem_iInf]; intro v
        rw [LinearMap.mem_ker]; simp [Γ', LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu (eV.symm v))]
    have hw' : wEff p Γ' = wEff p Γ := by
      rw [wEff, wEff, hck]
      have h1 := Submodule.finrank_quotient_add_finrank ((commonKer Γ).map eW.toLinearMap)
      have h2 := Submodule.finrank_quotient_add_finrank (commonKer Γ)
      have h3 := (Submodule.equivMapOfInjective eW.toLinearMap eW.injective (commonKer Γ)).symm.finrank_eq
      rw [Module.finrank_fin_fun] at h1; omega
    have hrho' : rho p Γ' t = rho p Γ t := by
      unfold rho
      let eVt := Equiv.piCongrRight fun _ : Fin t => eV.toEquiv
      rw [← Nat.card_congr eVt]; congr 1; norm_cast; symm; apply Nat.card_congr
      refine Equiv.subtypeEquiv eVt fun u => ?_
      have hevt : ∀ i, LinearMap.range (Γ' (eVt u i)) = (LinearMap.range (Γ (u i))).map eD.toLinearMap :=
        fun i => hrg (u i)
      simp_rw [hevt, ← Submodule.map_iSup]
      constructor
      · intro hu; rw [hu, Submodule.map_top]; exact LinearMap.range_eq_top.mpr eD.surjective
      · intro hu; rw [eq_top_iff]; intro d _
        have hd_mem : eD d ∈ (⨆ i, LinearMap.range (Γ (u i))).map eD.toLinearMap := by
          rw [hu]; exact Submodule.mem_top
        obtain ⟨d', hd', hd'e⟩ := hd_mem
        rwa [eD.injective hd'e] at hd'
    rw [← hrho']
    exact theorem_W3_aux p _ Γ' hsp' hr (by omega) t (by omega) rfl

public theorem theorem_W3_sharp (p : ℕ) [Fact p.Prime] (r t : ℕ) (hr : 2 ≤ r) (ht : 1 ≤ t) :
    ∃ Γ : (Fin r → ZMod p) →ₗ[ZMod p] ((Fin 2 → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p)),
      HasSpanningImage Γ ∧ wEff p Γ = 2 ∧ rho p Γ t = Q_prob p r t := by
  let z0 : Fin r := ⟨0, by omega⟩
  let Γ : (Fin r → ZMod p) →ₗ[ZMod p] ((Fin 2 → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p)) :=
    { toFun := fun u =>
        { toFun := fun w i => if i = z0 then u z0 * w 1 else u i * w 0
          map_add' := fun x y => funext fun i => by
            change (if i = z0 then u z0 * (x 1 + y 1) else u i * (x 0 + y 0)) =
              (if i = z0 then u z0 * x 1 else u i * x 0) + (if i = z0 then u z0 * y 1 else u i * y 0)
            by_cases hi : i = z0 <;> simp [hi, mul_add]
          map_smul' := fun c x => funext fun i => by
            change (if i = z0 then u z0 * (c * x 1) else u i * (c * x 0)) =
              c * (if i = z0 then u z0 * x 1 else u i * x 0)
            by_cases hi : i = z0 <;> simp [hi] <;> ring }
      map_add' := fun x y => LinearMap.ext fun w => funext fun i => by
        change (if i = z0 then (x z0 + y z0) * w 1 else (x i + y i) * w 0) =
          (if i = z0 then x z0 * w 1 else x i * w 0) + (if i = z0 then y z0 * w 1 else y i * w 0)
        by_cases hi : i = z0 <;> simp [hi, add_mul]
      map_smul' := fun c x => LinearMap.ext fun w => funext fun i => by
        change (if i = z0 then (c * x z0) * w 1 else (c * x i) * w 0) =
          c * (if i = z0 then x z0 * w 1 else x i * w 0)
        by_cases hi : i = z0 <;> simp [hi] <;> ring }
  have hcol0 : ∀ u, Γ u ![1, 0] = fun i => if i = z0 then 0 else u i := fun u => funext fun i => by
    by_cases hi : i = z0 <;> simp [Γ, hi]
  have hcol1 : ∀ u, Γ u ![0, 1] = u z0 • Pi.single z0 1 := fun u => funext fun i => by
    by_cases hi : i = z0 <;> simp [Γ, hi, Pi.single_apply]
  have hsp : HasSpanningImage Γ := by
    rw [HasSpanningImage, eq_top_iff]; intro y _
    have h1 : Γ y ![1, 0] ∈ ⨆ v, LinearMap.range (Γ v) :=
      Submodule.mem_iSup_of_mem y (show Γ y ![1, 0] ∈ LinearMap.range (Γ y) from ⟨![1, 0], rfl⟩)
    have h2 : Γ y ![0, 1] ∈ ⨆ v, LinearMap.range (Γ v) :=
      Submodule.mem_iSup_of_mem y (show Γ y ![0, 1] ∈ LinearMap.range (Γ y) from ⟨![0, 1], rfl⟩)
    have h := Submodule.add_mem _ h1 h2
    have : Γ y ![1, 0] + Γ y ![0, 1] = y := funext fun i => by by_cases hi : i = z0 <;> simp [Γ, hi]
    rwa [this] at h
  have hck : commonKer Γ = ⊥ := by
    rw [eq_bot_iff]; intro w hw; ext j; fin_cases j
    · have h := congrFun (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw (fun _ => 1))) ⟨1, by omega⟩
      simpa [Γ, z0] using h
    · have h := congrFun (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw (fun _ => 1))) z0
      simpa [Γ, z0] using h
  have hwe : wEff p Γ = 2 := by
    rw [wEff, hck]
    have := Submodule.finrank_quotient_add_finrank (⊥ : Submodule (ZMod p) (Fin 2 → ZMod p))
    rw [finrank_bot, Module.finrank_fin_fun] at this; omega
  let tail (u : Fin r → ZMod p) : Fin (r - 1) → ZMod p := fun i => u ⟨i.val + 1, by omega⟩
  have hiff : ∀ U : Fin t → Fin r → ZMod p,
      (⨆ k : Fin t, LinearMap.range (Γ (U k))) = ⊤ ↔
      (∃ k : Fin t, U k z0 ≠ 0) ∧ Submodule.span (ZMod p) (Set.range fun k => tail (U k)) = ⊤ := by
    intro U; constructor
    · intro htop; constructor
      · by_contra hall; push_neg at hall
        let Z0 : Submodule (ZMod p) (Fin r → ZMod p) :=
          { carrier := {y | y z0 = 0}
            add_mem' := fun {a b} ha hb => by change a z0 + b z0 = 0; rw [ha, hb, add_zero]
            zero_mem' := rfl
            smul_mem' := fun c {x} ha => by change c * x z0 = 0; rw [ha, mul_zero] }
        have hle : (⨆ k : Fin t, LinearMap.range (Γ (U k))) ≤ Z0 := by
          refine iSup_le fun k => ?_; rintro _ ⟨w, rfl⟩; simp [Z0, Γ, hall k]
        have := hle (by rw [htop]; exact Submodule.mem_top (x := fun _ => (1 : ZMod p)))
        exact one_ne_zero this
      · rw [eq_top_iff]; intro y _
        let y' : Fin r → ZMod p := fun i => if h : i.val = 0 then 0 else y ⟨i.val - 1, by omega⟩
        let π : (Fin r → ZMod p) →ₗ[ZMod p] (Fin (r - 1) → ZMod p) :=
          { toFun := tail, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hle : (⨆ k : Fin t, LinearMap.range (Γ (U k))) ≤
            Submodule.comap π (Submodule.span (ZMod p) (Set.range fun k => tail (U k))) := by
          refine iSup_le fun k => ?_; rintro _ ⟨w, rfl⟩
          change π (Γ (U k) w) ∈ Submodule.span (ZMod p) (Set.range fun k => tail (U k))
          have : π (Γ (U k) w) = w 0 • tail (U k) := funext fun i => by
            simp [π, tail, Γ, z0, Fin.ext_iff, mul_comm]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        have := hle (by rw [htop]; exact Submodule.mem_top (x := y'))
        simpa [π, tail, y'] using this
    · rintro ⟨⟨k₀, hk₀⟩, hsp2⟩
      rw [eq_top_iff]; intro y _
      have he0 : Pi.single z0 (1 : ZMod p) ∈ LinearMap.range (Γ (U k₀)) :=
        ⟨(U k₀ z0)⁻¹ • ![0, 1], by rw [map_smul, hcol1, smul_smul, inv_mul_cancel₀ hk₀, one_smul]⟩
      have hty : tail y ∈ Submodule.span (ZMod p) (Set.range fun k => tail (U k)) := by
        rw [hsp2]; exact Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hty
      obtain ⟨c, hc⟩ := hty
      have hy_eq : y = y z0 • Pi.single z0 1 + ∑ k ∈ c.support, c k • Γ (U k) ![1, 0] := by
        ext i; by_cases hi : i = z0
        · subst hi; simp [hcol0, Finset.sum_apply, Pi.single_apply]
        · have hi0 : 1 ≤ i.val := by
            have : i.val ≠ 0 := fun h => hi (Fin.ext (by dsimp [z0]; omega))
            omega
          have hci := congrFun hc ⟨i.val - 1, by omega⟩
          simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tail] at hci
          have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
          rw [hi'] at hci
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hi, ↓reduceIte, smul_zero, zero_add,
            Finset.sum_apply, hcol0, smul_eq_mul, hci]
          ring
      rw [hy_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem k₀ he0))
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem k ⟨![1, 0], rfl⟩))
  refine ⟨Γ, hsp, hwe, ?_⟩
  unfold rho
  let e1 : (Fin r → ZMod p) ≃ ZMod p × (Fin (r - 1) → ZMod p) :=
    { toFun := fun u => (u z0, tail u)
      invFun := fun ab => fun i => if h : i.val = 0 then ab.1 else ab.2 ⟨i.val - 1, by omega⟩
      left_inv := fun u => funext fun i => by
        by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]
          exact congrArg u (Fin.ext (by dsimp [z0]; omega))
        · simp only [h, ↓reduceDIte, tail]
          exact congrArg u (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b⟩ => Prod.ext (by simp [z0]) (funext fun i => by simp [tail]) }
  let et : (Fin t → Fin r → ZMod p) ≃ (Fin t → ZMod p) × (Fin t → Fin (r - 1) → ZMod p) :=
    (Equiv.piCongrRight fun _ => e1).trans
      (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => ZMod p) (fun _ => Fin (r - 1) → ZMod p))
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_congr et]
  let es : {U : Fin t → Fin r → ZMod p //
        (∃ k, U k z0 ≠ 0) ∧ Submodule.span (ZMod p) (Set.range fun k => tail (U k)) = ⊤} ≃
      {a : Fin t → ZMod p // a ≠ 0} ×
      {b : Fin t → Fin (r - 1) → ZMod p // Submodule.span (ZMod p) (Set.range b) = ⊤} :=
    { toFun := fun U => (⟨(et U.1).1, fun h => by obtain ⟨k, hk⟩ := U.2.1; exact hk (congrFun h k)⟩,
        ⟨(et U.1).2, U.2.2⟩)
      invFun := fun ab => ⟨et.symm (ab.1.1, ab.2.1), by
        have h1 : (et (et.symm (ab.1.1, ab.2.1))) = (ab.1.1, ab.2.1) := et.apply_symm_apply _
        have ha : (fun k => et.symm (ab.1.1, ab.2.1) k z0) = ab.1.1 := congrArg Prod.fst h1
        have hb : (fun k => tail (et.symm (ab.1.1, ab.2.1) k)) = ab.2.1 := congrArg Prod.snd h1
        refine ⟨?_, by rw [hb]; exact ab.2.2⟩
        by_contra hall; push_neg at hall; exact ab.1.2 (ha ▸ funext hall)⟩
      left_inv := fun U => Subtype.ext (et.symm_apply_apply U.1)
      right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by ext1 <;> apply Subtype.ext <;> simp [et.apply_symm_apply] }
  rw [Nat.card_congr es, Nat.card_prod, Nat.card_prod]; push_cast; rw [mul_div_mul_comm]
  have ha : (Nat.card {a : Fin t → ZMod p // a ≠ 0} : ℚ) / (Nat.card (Fin t → ZMod p) : ℚ) =
      1 - ((p : ℚ) ^ t)⁻¹ := by
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp0)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_ne_eq (0 : Fin t → ZMod p),
      Fintype.card_pi_const, ZMod.card, Nat.cast_sub (pow_pos hp0 t), Nat.cast_one]
    push_cast; field_simp
  have hb := vec_span_prob p (V := Fin (r - 1) → ZMod p) t
  rw [Module.finrank_fin_fun] at hb
  rw [ha, hb, Q_prob]

end AmitWallAMultiletter
