/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitWallAMultiletter.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem W1 and Corollary W1.1: Multi-Letter Lower Bounds on `ρ_t`

Both are for linear maps `Γ : V₁ → Hom_{𝔽_p}(W₁, D₁)` with spanning image between finite
`𝔽_p`-spaces, with `r = dim D₁`. `theorem_W1` holds for every `t ≥ 0` and is an equality
`ρ_t(Γ) = P_p(r, t)` when `w_eff(Γ) = 1`. `corollary_W1_1` is for `1 ≤ r ≤ t`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

namespace AmitWallAMultiletter

universe u v w

/-! ### Finite Vector Space and Uniform Counting Helpers -/

public lemma natCard_eq_pow_finrank (p : ℕ) [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) V
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_pi]
  simp [Nat.card_eq_fintype_card, ZMod.card]

public lemma natCard_pos_of_nonempty {α : Type*} [Finite α] [Nonempty α] : 0 < Nat.card α := by
  classical
  haveI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos

public lemma natCard_fibre_mulHom {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (y : H) :
    Nat.card {x : G // f x = y} = Nat.card f.ker := by
  obtain ⟨x₀, rfl⟩ := hf y
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨x₀⁻¹ * x.1, by simp [MonoidHom.mem_ker, x.2]⟩
      invFun := fun z => ⟨x₀ * z.1, by simp [MonoidHom.mem_ker.mp z.2]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }

public lemma natCard_preimage_mulHom {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (P : H → Prop) :
    Nat.card {x : G // P (f x)} = Nat.card {y : H // P y} * Nat.card f.ker := by
  have e1 : {x : G // P (f x)} ≃ Σ y : {y : H // P y}, {x : G // f x = y.1} :=
    { toFun := fun x => ⟨⟨f x.1, x.2⟩, ⟨x.1, rfl⟩⟩
      invFun := fun s => ⟨s.2.1, by rw [s.2.2]; exact s.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, h⟩⟩ => by cases h; rfl }
  classical
  haveI := Fintype.ofFinite G
  haveI : Finite H := Finite.of_surjective f hf
  haveI := Fintype.ofFinite H
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, natCard_fibre_mulHom f hf, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

public lemma natCard_domain_eq_range_mul_ker {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) :
    Nat.card G = Nat.card H * Nat.card f.ker := by
  have h := natCard_preimage_mulHom f hf (fun _ => True)
  simpa [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] using h

public lemma natCard_preimage_addHom {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f : A →+ B) (hf : Function.Surjective f) (P : B → Prop) :
    Nat.card {x : A // P (f x)} * Nat.card B = Nat.card {y : B // P y} * Nat.card A := by
  let fm : Multiplicative A →* Multiplicative B :=
    { toFun := fun x => Multiplicative.ofAdd (f (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hfm : Function.Surjective fm := fun y => by
    obtain ⟨x, hx⟩ := hf (Multiplicative.toAdd y)
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    change Multiplicative.ofAdd (f x) = y
    rw [hx]; rfl
  have h1 := natCard_preimage_mulHom fm hfm (fun y => P (Multiplicative.toAdd y))
  have h2 := natCard_domain_eq_range_mul_ker fm hfm
  let eA : Multiplicative A ≃ A := Multiplicative.toAdd
  let eB : Multiplicative B ≃ B := Multiplicative.toAdd
  have cA : Nat.card (Multiplicative A) = Nat.card A := Nat.card_congr eA
  have cB : Nat.card (Multiplicative B) = Nat.card B := Nat.card_congr eB
  have c1 : Nat.card {x : Multiplicative A // P (Multiplicative.toAdd (fm x))} =
      Nat.card {x : A // P (f x)} := Nat.card_congr (Equiv.subtypeEquiv eA fun _ => Iff.rfl)
  have c2 : Nat.card {y : Multiplicative B // P (Multiplicative.toAdd y)} =
      Nat.card {y : B // P y} := Nat.card_congr (Equiv.subtypeEquiv eB fun _ => Iff.rfl)
  rw [c1, c2] at h1; rw [cA, cB] at h2
  rw [h1, h2]; ring

public lemma prob_preimage_linearMap {p : ℕ} {A B : Type*}
    [AddCommGroup A] [Module (ZMod p) A] [Finite A]
    [AddCommGroup B] [Module (ZMod p) B] [Finite B]
    (f : A →ₗ[ZMod p] B) (hf : Function.Surjective f) (P : B → Prop) :
    (Nat.card {x : A // P (f x)} : ℚ) / (Nat.card A : ℚ) =
      (Nat.card {y : B // P y} : ℚ) / (Nat.card B : ℚ) := by
  have h := natCard_preimage_addHom f.toAddMonoidHom hf P
  have hA : (Nat.card A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt natCard_pos_of_nonempty)
  have hB : (Nat.card B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt natCard_pos_of_nonempty)
  rw [div_eq_div_iff hA hB]
  exact_mod_cast h

public lemma natCard_fin_succ_split {α : Type*} [Finite α] [Fintype α] {t : ℕ}
    (P : (Fin (t + 1) → α) → Prop) :
    Nat.card {u : Fin (t + 1) → α // P u} =
      ∑ v : α, Nat.card {w : Fin t → α // P (Fin.cons v w)} := by
  classical
  let e : {u : Fin (t + 1) → α // P u} ≃ Σ v : α, {w : Fin t → α // P (Fin.cons v w)} :=
    { toFun := fun u => ⟨u.1 0, ⟨Fin.tail u.1, by simpa [Fin.cons_self_tail] using u.2⟩⟩
      invFun := fun s => ⟨Fin.cons s.1 s.2.1, s.2.2⟩
      left_inv := fun u => Subtype.ext (Fin.cons_self_tail u.1)
      right_inv := fun s => by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]

public lemma rho_nonneg (p : ℕ) {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (t : ℕ) : 0 ≤ rho p Γ t := by
  unfold rho; positivity

public lemma rho_zero_finrank (p : ℕ) {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (hsub : Subsingleton D₁) (t : ℕ) :
    rho p Γ t = 1 := by
  unfold rho
  have hall : ∀ u : Fin t → V₁, (⨆ i : Fin t, LinearMap.range (Γ (u i))) = ⊤ :=
    fun _ => Subsingleton.elim _ _
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  exact div_self (Nat.cast_ne_zero.mpr (ne_of_gt natCard_pos_of_nonempty))

public lemma rho_zero_t (p : ℕ) {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (hnt : Nontrivial D₁) :
    rho p Γ 0 = 0 := by
  unfold rho
  have hempty : IsEmpty {u : Fin 0 → V₁ // (⨆ i : Fin 0, LinearMap.range (Γ (u i))) = ⊤} :=
    ⟨fun ⟨_, hu⟩ => by
      simp only [iSup_of_empty] at hu
      obtain ⟨x, hx⟩ := exists_ne (0 : D₁)
      have : x ∈ (⊥ : Submodule (ZMod p) D₁) := hu ▸ Submodule.mem_top
      exact hx ((Submodule.mem_bot (ZMod p)).mp this)⟩
  simp [Nat.card_of_isEmpty]

public lemma rho_mono_t (p : ℕ) {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    rho p Γ t₁ ≤ rho p Γ t₂ := by
  unfold rho
  let proj : (Fin t₂ → V₁) →ₗ[ZMod p] (Fin t₁ → V₁) :=
    { toFun := fun u i => u (Fin.castLE ht i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := fun v => by
    classical
    refine ⟨fun j => if h : j.val < t₁ then v ⟨j.val, h⟩ else 0, funext fun i => ?_⟩
    simp [proj, i.isLt]
  rw [← prob_preimage_linearMap proj hsurj]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  classical
  haveI := Fintype.ofFinite V₁
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_le_of_injective
    (fun u => ⟨u.1, by
      rw [eq_top_iff]
      refine le_trans (le_of_eq u.2.symm) ?_
      exact iSup_le fun i => le_iSup (fun j : Fin t₂ => LinearMap.range (Γ (u.1 j))) (Fin.castLE ht i)⟩)
    (fun a b h => Subtype.ext (Subtype.mk.inj h))

/-- Compose `Γ` with the quotient projection `D₁ →ₗ D₁ ⧸ U`. -/
@[expose] public def quotΓ (p : ℕ) {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (U : Submodule (ZMod p) D₁) :
    V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] (D₁ ⧸ U)) :=
  { toFun := fun v => U.mkQ.comp (Γ v)
    map_add' := fun x y => by ext w; simp
    map_smul' := fun c x => by ext w; simp }

public lemma quotΓ_spanning (p : ℕ) {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    {Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)} (hspan : HasSpanningImage Γ)
    (U : Submodule (ZMod p) D₁) : HasSpanningImage (quotΓ p Γ U) := by
  unfold HasSpanningImage at *
  have h : ∀ v, LinearMap.range (quotΓ p Γ U v) = (LinearMap.range (Γ v)).map U.mkQ :=
    fun v => LinearMap.range_comp _ _
  simp_rw [h, ← Submodule.map_iSup, hspan, Submodule.map_top]
  exact Submodule.range_mkQ U

public lemma quotΓ_sup_eq_top_iff (p : ℕ) {W₁ D₁ : Type*}
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    {t : ℕ} (f : Fin t → W₁ →ₗ[ZMod p] D₁) (U : Submodule (ZMod p) D₁) :
    U ⊔ (⨆ i : Fin t, LinearMap.range (f i)) = ⊤ ↔
      (⨆ i : Fin t, LinearMap.range (U.mkQ.comp (f i))) = ⊤ := by
  have h : (⨆ i : Fin t, LinearMap.range (U.mkQ.comp (f i))) =
      (⨆ i : Fin t, LinearMap.range (f i)).map U.mkQ := by
    simp_rw [LinearMap.range_comp, Submodule.map_iSup]
  rw [h, eq_top_iff, eq_top_iff]
  constructor
  · intro htop y _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U y
    have hx : x ∈ U ⊔ ⨆ i : Fin t, LinearMap.range (f i) := htop Submodule.mem_top
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨u, hu, s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu]
  · intro htop x _
    obtain ⟨s, hs, hsq⟩ := htop Submodule.mem_top
    have hdiff : x - s ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsq, sub_self]
    exact Submodule.mem_sup.mpr ⟨x - s, hdiff, s, hs, by abel⟩

public lemma rho_cond_first (p : ℕ) {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁] [Fintype V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (t : ℕ) :
    rho p Γ (t + 1) =
      (∑ v : V₁, rho p (quotΓ p Γ (LinearMap.range (Γ v))) t) / (Nat.card V₁ : ℚ) := by
  unfold rho
  rw [natCard_fin_succ_split]
  have hterm : ∀ v : V₁,
      Nat.card {w : Fin t → V₁ // (⨆ i : Fin (t + 1), LinearMap.range (Γ (Fin.cons (α := fun _ => V₁) v w i))) = ⊤} =
      Nat.card {w : Fin t → V₁ // (⨆ i : Fin t, LinearMap.range (quotΓ p Γ (LinearMap.range (Γ v)) (w i))) = ⊤} := by
    intro v
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun w => ?_
    have hsup_succ : (⨆ i : Fin (t + 1), LinearMap.range (Γ (Fin.cons (α := fun _ => V₁) v w i))) =
        LinearMap.range (Γ v) ⊔ ⨆ i : Fin t, LinearMap.range (Γ (w i)) := by
      apply le_antisymm
      · refine iSup_le fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup (fun j : Fin t => LinearMap.range (Γ (w j))) j)
      · exact sup_le (le_iSup (fun i : Fin (t + 1) => LinearMap.range (Γ (Fin.cons (α := fun _ => V₁) v w i))) 0)
          (iSup_le fun j => le_iSup (fun i : Fin (t + 1) => LinearMap.range (Γ (Fin.cons (α := fun _ => V₁) v w i))) j.succ)
    rw [hsup_succ]
    exact quotΓ_sup_eq_top_iff p (fun i => Γ (w i)) (LinearMap.range (Γ v))
  simp_rw [hterm]
  rw [Nat.card_eq_fintype_card, Fintype.card_pi_const, Nat.card_eq_fintype_card,
    Fintype.card_pi_const, Nat.card_eq_fintype_card]
  push_cast
  rw [← Finset.sum_div, div_div, mul_comm, pow_succ']

/-! ### Helper Properties of `P_prob` -/

public lemma P_prob_zero (p m : ℕ) : P_prob p 0 m = 1 := by simp [P_prob]

public lemma P_prob_of_gt {p a m : ℕ} (h : m < a) : P_prob p a m = 0 := by
  simp [P_prob, show a ≠ 0 by omega, h]

public lemma P_prob_of_le {p a m : ℕ} (h : a ≤ m) :
    P_prob p a m = ∏ j ∈ Finset.range a, (1 - ((p : ℚ) ^ (m - j))⁻¹) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [P_prob]
  · simp [P_prob, ha, not_lt.mpr h]

public lemma P_prob_nonneg {p : ℕ} (hp : 1 ≤ p) (a m : ℕ) : 0 ≤ P_prob p a m := by
  unfold P_prob
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · refine Finset.prod_nonneg fun j _ => ?_
    have : (1 : ℚ) ≤ (p : ℚ) ^ (m - j) := one_le_pow₀ (by exact_mod_cast hp)
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ this

public lemma P_prob_succ_left {p : ℕ} {a m : ℕ} (h : a < m) :
    P_prob p (a + 1) m = P_prob p a m * (1 - ((p : ℚ) ^ (m - a))⁻¹) := by
  rw [P_prob_of_le h, P_prob_of_le (le_of_lt h), Finset.prod_range_succ]

public lemma P_prob_succ_both {p a m : ℕ} :
    P_prob p (a + 1) (m + 1) = (1 - ((p : ℚ) ^ (m + 1))⁻¹) * P_prob p a m := by
  by_cases h : a ≤ m
  · rw [P_prob_of_le (by omega : a + 1 ≤ m + 1), P_prob_of_le h, Finset.prod_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, mul_comm]
  · rw [P_prob_of_gt (by omega), P_prob_of_gt (by omega), mul_zero]

public lemma P_prob_anti_left {p : ℕ} (hp : 1 ≤ p) {a₁ a₂ m : ℕ} (h : a₁ ≤ a₂) :
    P_prob p a₂ m ≤ P_prob p a₁ m := by
  induction h with
  | refl => exact le_rfl
  | @step a _ ih =>
    refine le_trans ?_ ih
    by_cases ham : a < m
    · rw [P_prob_succ_left ham]
      exact mul_le_of_le_one_right (P_prob_nonneg hp a m)
        (sub_le_self _ (inv_nonneg.mpr (by positivity)))
    · rw [P_prob_of_gt (by omega)]; exact P_prob_nonneg hp a m

private lemma prod_le_prod_rat {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hps (le_trans hfa hfga)

public lemma P_prob_mono_right {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    P_prob p a m₁ ≤ P_prob p a m₂ := by
  by_cases h1 : a ≤ m₁
  · rw [P_prob_of_le h1, P_prob_of_le (le_trans h1 h)]
    refine prod_le_prod_rat (Finset.range a) _ _ (fun j _ => ?_) (fun j _ => ?_)
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp))
    · apply sub_le_sub_left
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hp) (by omega))
  · rw [P_prob_of_gt (by omega)]; exact P_prob_nonneg hp a m₂

public lemma P_prob_rec {p : ℕ} (hp : 0 < p) {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    ((p : ℚ) ^ a)⁻¹ * P_prob p a (m - 1) + (1 - ((p : ℚ) ^ a)⁻¹) * P_prob p (a - 1) (m - 1) =
      P_prob p a m := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases hlt : m' < a'
  · rw [P_prob_of_gt (by omega), P_prob_of_gt hlt, P_prob_of_gt (by omega)]; ring
  · by_cases heq : m' = a'
    · subst heq; rw [P_prob_of_gt (by omega), P_prob_succ_both]; ring
    · have hgt : a' < m' := by omega
      rw [P_prob_succ_left hgt, P_prob_succ_both]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
      have hexp : ((p : ℚ) ^ (a' + 1))⁻¹ * ((p : ℚ) ^ (m' - a'))⁻¹ = ((p : ℚ) ^ (m' + 1))⁻¹ := by
        rw [← mul_inv, ← pow_add]; congr 2; omega
      calc ((p : ℚ) ^ (a' + 1))⁻¹ * (P_prob p a' m' * (1 - ((p : ℚ) ^ (m' - a'))⁻¹)) +
            (1 - ((p : ℚ) ^ (a' + 1))⁻¹) * P_prob p a' m'
          = (1 - ((p : ℚ) ^ (a' + 1))⁻¹ * ((p : ℚ) ^ (m' - a'))⁻¹) * P_prob p a' m' := by ring
        _ = (1 - ((p : ℚ) ^ (m' + 1))⁻¹) * P_prob p a' m' := by rw [hexp]

/-! ### Vector-Spanning Probability Equals `P_prob` -/

public lemma vec_span_prob (p : ℕ) [Fact p.Prime] {V : Type u}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] (t : ℕ) :
    (Nat.card {u : Fin t → V // Submodule.span (ZMod p) (Set.range u) = ⊤} : ℚ) /
      (Nat.card (Fin t → V) : ℚ) = P_prob p (Module.finrank (ZMod p) V) t := by
  suffices h : ∀ (N : ℕ) (U : Type u) [AddCommGroup U] [Module (ZMod p) U] [Finite U] (t : ℕ),
      Module.finrank (ZMod p) U + t = N →
      (Nat.card {u : Fin t → U // Submodule.span (ZMod p) (Set.range u) = ⊤} : ℚ) /
        (Nat.card (Fin t → U) : ℚ) = P_prob p (Module.finrank (ZMod p) U) t from
    h _ V t rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro U _ _ _ t hN
    set r := Module.finrank (ZMod p) U
    rcases eq_or_ne r 0 with hr0 | hrpos
    · haveI : Subsingleton U := Module.finrank_zero_iff.mp hr0
      rw [hr0, P_prob_zero, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)]
      exact div_self (Nat.cast_ne_zero.mpr (ne_of_gt natCard_pos_of_nonempty))
    · rcases t with _ | t
      · rw [P_prob_of_gt (by omega)]
        have hrpos' : 0 < Module.finrank (ZMod p) U := Nat.pos_of_ne_zero hrpos
        haveI : Nontrivial U := Module.finrank_pos_iff.mp hrpos'
        have he : IsEmpty {u : Fin 0 → U // Submodule.span (ZMod p) (Set.range u) = ⊤} :=
          ⟨fun ⟨_, hu⟩ => by
            rw [Set.range_eq_empty, Submodule.span_empty] at hu
            obtain ⟨x, hx⟩ := exists_ne (0 : U)
            exact hx ((Submodule.mem_bot (ZMod p)).mp (hu ▸ Submodule.mem_top))⟩
        simp [Nat.card_of_isEmpty]
      · classical
        haveI := Fintype.ofFinite U
        rw [natCard_fin_succ_split, Nat.card_eq_fintype_card, Fintype.card_pi_const]
        push_cast
        rw [pow_succ, ← div_div, Finset.sum_div]
        have hterm : ∀ v : U,
            (Nat.card {w : Fin t → U // Submodule.span (ZMod p) (Set.range (Fin.cons v w)) = ⊤} : ℚ) /
              (Fintype.card U : ℚ) ^ t =
            if v = 0 then P_prob p r t else P_prob p (r - 1) t := by
          intro v
          let L := Submodule.span (ZMod p) {v}
          have hiff : ∀ w : Fin t → U,
              Submodule.span (ZMod p) (Set.range (Fin.cons v w)) = ⊤ ↔
              Submodule.span (ZMod p) (Set.range (fun i => L.mkQ (w i))) = ⊤ := by
            intro w
            rw [Fin.range_cons, Submodule.span_insert]
            have hrc : Set.range (fun i => L.mkQ (w i)) = L.mkQ '' Set.range w :=
              Set.range_comp L.mkQ w
            rw [hrc, ← Submodule.map_span]
            constructor
            · intro ht; rw [eq_top_iff]; intro y _
              obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L y
              have hx : x ∈ L ⊔ Submodule.span (ZMod p) (Set.range w) := by
                rw [ht]; exact Submodule.mem_top
              obtain ⟨u, hu, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
              refine ⟨s, hs, ?_⟩
              have hu0 : L.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hu
              rw [map_add, hu0, zero_add]
            · intro ht; rw [eq_top_iff]; intro x _
              have hqx : L.mkQ x ∈ (Submodule.span (ZMod p) (Set.range w)).map L.mkQ := by
                rw [ht]; exact Submodule.mem_top
              obtain ⟨s, hs, hsq⟩ := hqx
              have hd : x - s ∈ L := by
                rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsq, sub_self]
              exact Submodule.mem_sup.mpr ⟨x - s, hd, s, hs, by abel⟩
          let qmap : (Fin t → U) →ₗ[ZMod p] (Fin t → U ⧸ L) :=
            { toFun := fun w i => L.mkQ (w i)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hqsurj : Function.Surjective qmap := fun g =>
            ⟨fun i => (Submodule.mkQ_surjective L (g i)).choose,
              funext fun i => (Submodule.mkQ_surjective L (g i)).choose_spec⟩
          rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
          have hcU : (Fintype.card U : ℚ) ^ t = (Nat.card (Fin t → U) : ℚ) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_pi_const]; push_cast; rfl
          rw [hcU]
          change (Nat.card {x : Fin t → U // Submodule.span (ZMod p) (Set.range (qmap x)) = ⊤} : ℚ) /
            (Nat.card (Fin t → U) : ℚ) = _
          rw [prob_preimage_linearMap qmap hqsurj
            (P := fun y : Fin t → U ⧸ L => Submodule.span (ZMod p) (Set.range y) = ⊤)]
          haveI : Finite (U ⧸ L) := Quotient.finite _
          have hdim : Module.finrank (ZMod p) (U ⧸ L) + Module.finrank (ZMod p) L = r :=
            Submodule.finrank_quotient_add_finrank L
          have hdimL : Module.finrank (ZMod p) L = if v = 0 then 0 else 1 := by
            by_cases hv : v = 0
            · simp [L, hv]
            · simp [L, hv, finrank_span_singleton hv]
          rw [ih _ (by omega) (U ⧸ L) t rfl]
          by_cases hv : v = 0
          · rw [if_pos hv]; rw [if_pos hv] at hdimL; congr 1; omega
          · rw [if_neg hv]; rw [if_neg hv] at hdimL; congr 1; omega
        rw [Finset.sum_congr rfl fun v _ => hterm v]
        have hsum : ∑ v : U, (if v = 0 then P_prob p r t else P_prob p (r - 1) t) =
            P_prob p r t + ((Fintype.card U : ℚ) - 1) * P_prob p (r - 1) t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : U)), if_pos rfl]
          have hrest : ∑ v ∈ Finset.univ.erase (0 : U),
              (if v = 0 then P_prob p r t else P_prob p (r - 1) t) =
              ∑ _ ∈ Finset.univ.erase (0 : U), P_prob p (r - 1) t :=
            Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)
          rw [hrest, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, Nat.cast_sub (Fintype.card_pos (α := U)), Nat.cast_one]
        rw [hsum]
        have hcard : (Fintype.card U : ℚ) = (p : ℚ) ^ r := by
          have := natCard_eq_pow_finrank p (V := U)
          rw [Nat.card_eq_fintype_card] at this; exact_mod_cast this
        have hpr0 : (p : ℚ) ^ r ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        rw [hcard, ← P_prob_rec (Fact.out : p.Prime).pos (by omega : 1 ≤ r) (by omega : 1 ≤ t + 1)]
        simp only [Nat.add_sub_cancel]
        rw [add_div, mul_div_right_comm, sub_div, div_self hpr0, div_eq_inv_mul, one_div]

public lemma rho_ge_P_prob_hCodim (p : ℕ) [Fact p.Prime] {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (hspan : HasSpanningImage Γ) (t : ℕ) :
    P_prob p (hCodim p Γ) t ≤ rho p Γ t := by
  let Q := V₁ ⧸ LinearMap.ker Γ
  haveI : Finite Q := Quotient.finite _
  rw [hCodim, ← vec_span_prob p (V := Q) t]
  let proj : (Fin t → V₁) →ₗ[ZMod p] (Fin t → Q) :=
    { toFun := fun u i => (LinearMap.ker Γ).mkQ (u i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := fun g =>
    ⟨fun i => (Submodule.mkQ_surjective _ (g i)).choose,
      funext fun i => (Submodule.mkQ_surjective _ (g i)).choose_spec⟩
  rw [← prob_preimage_linearMap proj hsurj]
  unfold rho
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  classical
  haveI := Fintype.ofFinite V₁
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_le_of_injective
    (fun u => ⟨u.1, by
      rw [eq_top_iff, ← hspan]
      refine iSup_le fun v => ?_
      have hv : (LinearMap.ker Γ).mkQ v ∈ Submodule.span (ZMod p) (Set.range (proj u.1)) := by
        rw [u.2]; exact Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
      obtain ⟨c, hc⟩ := hv
      have hΓv : Γ v = ∑ i ∈ c.support, c i • Γ (u.1 i) := by
        have hdiff : v - ∑ i ∈ c.support, c i • u.1 i ∈ LinearMap.ker Γ := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
          simp only [map_smul]
          have : c.sum (fun i a => a • proj u.1 i) = ∑ i ∈ c.support, c i • (LinearMap.ker Γ).mkQ (u.1 i) := rfl
          rw [← this, hc, sub_self]
        rw [LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero] at hdiff
        simpa [map_smul] using hdiff
      rintro _ ⟨w, rfl⟩
      rw [hΓv, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ => by
        rw [LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i ⟨w, rfl⟩)⟩)
    (fun a b h => Subtype.ext (Subtype.mk.inj h))

/-! ### Theorem W1 -/

private lemma theorem_W1_aux (p : ℕ) [Fact p.Prime] :
    ∀ (N : ℕ) {V₁ : Type u} {W₁ : Type v} {D₁ : Type w}
      [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
      [AddCommGroup W₁] [Module (ZMod p) W₁] [Finite W₁]
      [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
      (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)),
      HasSpanningImage Γ → ∀ t : ℕ, Module.finrank (ZMod p) D₁ + t = N →
      P_prob p (min (Module.finrank (ZMod p) D₁) (hCodim p Γ)) t ≤ rho p Γ t := by
  have hp1 : 1 ≤ p := le_of_lt (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  -- Quantify in Type (universe 0) via equiv to Fin n → ZMod p so induction stays universe-polymorphic
  suffices h0 : ∀ (N : ℕ) {nv nw nd : ℕ}
      (Γ : (Fin nv → ZMod p) →ₗ[ZMod p] ((Fin nw → ZMod p) →ₗ[ZMod p] (Fin nd → ZMod p))),
      HasSpanningImage Γ → ∀ t : ℕ, nd + t = N →
      P_prob p (min nd (hCodim p Γ)) t ≤ rho p Γ t by
    intro N V₁ W₁ D₁ _ _ _ _ _ _ _ _ _ Γ hspan t hN
    haveI : Module.Finite (ZMod p) V₁ := Module.Finite.of_finite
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
    have hrange_eq : ∀ v, LinearMap.range (Γ' (eV v)) = (LinearMap.range (Γ v)).map eD.toLinearMap := by
      intro v; ext y; constructor
      · rintro ⟨w, rfl⟩; exact ⟨Γ v (eW.symm w), ⟨eW.symm w, rfl⟩, by simp [Γ']⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨eW w, by simp [Γ']⟩
    have hspan' : HasSpanningImage Γ' := by
      rw [HasSpanningImage, eq_top_iff]; intro y _
      have hy : eD.symm y ∈ ⨆ v : V₁, LinearMap.range (Γ v) := hspan ▸ Submodule.mem_top
      have : y ∈ (⨆ v : V₁, LinearMap.range (Γ v)).map eD.toLinearMap := ⟨eD.symm y, hy, by simp⟩
      rw [Submodule.map_iSup] at this
      have hle : (⨆ v : V₁, (LinearMap.range (Γ v)).map eD.toLinearMap) ≤
          ⨆ v' : Fin (Module.finrank (ZMod p) V₁) → ZMod p, LinearMap.range (Γ' v') :=
        iSup_le fun v => by
          rw [← hrange_eq v]
          exact le_iSup (fun v' => LinearMap.range (Γ' v')) (eV v)
      exact hle this
    have hker' : LinearMap.ker Γ' = (LinearMap.ker Γ).map eV.toLinearMap := by
      ext v; constructor
      · intro hv
        refine ⟨eV.symm v, ?_, eV.apply_symm_apply v⟩
        change eV.symm v ∈ LinearMap.ker Γ
        rw [LinearMap.mem_ker]; ext w
        have := LinearMap.congr_fun hv (eW w)
        simp only [Γ', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at this
        exact eD.injective (by simpa using this)
      · rintro ⟨u, hu, rfl⟩
        change u ∈ LinearMap.ker Γ at hu
        rw [LinearMap.mem_ker] at hu ⊢; ext w; simp [Γ', hu]
    have hh_eq : hCodim p Γ' = hCodim p Γ := by
      rw [hCodim, hCodim, hker']
      have h1 := Submodule.finrank_quotient_add_finrank ((LinearMap.ker Γ).map eV.toLinearMap)
      have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker Γ)
      have h3 : Module.finrank (ZMod p) ((LinearMap.ker Γ).map eV.toLinearMap) =
          Module.finrank (ZMod p) (LinearMap.ker Γ) :=
        (Submodule.equivMapOfInjective eV.toLinearMap eV.injective _).symm.finrank_eq
      rw [Module.finrank_fin_fun] at h1; omega
    have hrho_eq : rho p Γ' t = rho p Γ t := by
      unfold rho
      let eVt : (Fin t → V₁) ≃ (Fin t → Fin (Module.finrank (ZMod p) V₁) → ZMod p) :=
        Equiv.piCongrRight fun _ => eV.toEquiv
      rw [← Nat.card_congr eVt]
      congr 1; norm_cast; symm; apply Nat.card_congr
      refine Equiv.subtypeEquiv eVt fun u => ?_
      have hmap : (⨆ i : Fin t, LinearMap.range (Γ' (eVt u i))) =
          (⨆ i : Fin t, LinearMap.range (Γ (u i))).map eD.toLinearMap := by
        rw [Submodule.map_iSup]
        refine iSup_congr fun i => ?_
        change LinearMap.range (Γ' (eV (u i))) = _
        exact hrange_eq (u i)
      rw [hmap]
      constructor
      · intro hu; rw [hu, Submodule.map_top]; exact LinearMap.range_eq_top.mpr eD.surjective
      · intro hu; rw [eq_top_iff]; intro d _
        have hmem : eD d ∈ (⨆ i : Fin t, LinearMap.range (Γ (u i))).map eD.toLinearMap := by
          rw [hu]; exact Submodule.mem_top
        rcases hmem with ⟨d', hd', hd'e⟩
        rwa [eD.injective hd'e] at hd'
    rw [← hrho_eq, ← hh_eq]
    exact h0 N Γ' hspan' t hN
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro nv nw nd Γ hspan t hN
    rcases eq_or_ne nd 0 with rfl | hnd0
    · simp only [Nat.zero_min, P_prob_zero]
      rw [rho_zero_finrank p Γ (by infer_instance) t]
    · haveI : Nontrivial (Fin nd → ZMod p) := by
        refine ⟨0, fun _ => 1, fun h => zero_ne_one (congrFun h ⟨0, by omega⟩)⟩
      rcases t with _ | t
      · have hh0 : 0 < hCodim p Γ := by
          by_contra hle
          have hq0 : Module.finrank (ZMod p) ((Fin nv → ZMod p) ⧸ LinearMap.ker Γ) = 0 :=
            Nat.eq_zero_of_le_zero (by simpa [hCodim] using le_of_not_gt hle)
          haveI := Module.finrank_zero_iff.mp hq0
          have htop : LinearMap.ker Γ = ⊤ := Submodule.Quotient.subsingleton_iff.mp inferInstance
          have hzero : ∀ v, Γ v = 0 := fun v => LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
          rw [HasSpanningImage] at hspan
          simp only [hzero, LinearMap.range_zero, iSup_const, bot_ne_top] at hspan
        rw [P_prob_of_gt (by omega)]; exact rho_nonneg p Γ 0
      · classical
        haveI := Fintype.ofFinite (LinearMap.ker Γ)
        by_cases hhr : hCodim p Γ ≤ nd
        · rw [min_eq_right hhr]
          exact rho_ge_P_prob_hCodim p Γ hspan (t + 1)
        · rw [min_eq_left (le_of_not_ge hhr), rho_cond_first]
          have hterm : ∀ v : Fin nv → ZMod p,
              (if v ∈ LinearMap.ker Γ then P_prob p nd t else P_prob p (nd - 1) t) ≤
              rho p (quotΓ p Γ (LinearMap.range (Γ v))) t := by
            intro v
            set U := LinearMap.range (Γ v)
            let Q := (Fin nd → ZMod p) ⧸ U
            haveI : Finite Q := Quotient.finite _
            let Γq := quotΓ p Γ U
            have hsq := quotΓ_spanning p hspan U
            let eQ := (Module.finBasis (ZMod p) Q).equivFun
            let Γq' : (Fin nv → ZMod p) →ₗ[ZMod p]
                ((Fin nw → ZMod p) →ₗ[ZMod p] (Fin (Module.finrank (ZMod p) Q) → ZMod p)) :=
              { toFun := fun u => eQ.toLinearMap.comp (Γq u)
                map_add' := fun x y => by ext w; simp
                map_smul' := fun c x => by ext w; simp }
            have hrange_q : ∀ u, LinearMap.range (Γq' u) = (LinearMap.range (Γq u)).map eQ.toLinearMap :=
              fun u => LinearMap.range_comp _ _
            have hsq' : HasSpanningImage Γq' := by
              unfold HasSpanningImage at hsq ⊢
              change (⨆ v, LinearMap.range (Γq v)) = ⊤ at hsq
              simp_rw [hrange_q]
              rw [← Submodule.map_iSup, hsq, Submodule.map_top]
              exact LinearMap.range_eq_top.mpr eQ.surjective
            have hrho_q : rho p Γq t = rho p Γq' t := by
              unfold rho; congr 1; norm_cast; apply Nat.card_congr
              refine Equiv.subtypeEquivRight fun u => ?_
              simp_rw [hrange_q, ← Submodule.map_iSup]
              constructor
              · intro hu; rw [hu, Submodule.map_top]; exact LinearMap.range_eq_top.mpr eQ.surjective
              · intro hu; rw [eq_top_iff]; intro y _
                have hy_mem : eQ y ∈ (⨆ i, LinearMap.range (Γq (u i))).map eQ.toLinearMap := by
                  rw [hu]; exact Submodule.mem_top
                obtain ⟨y', hy', hy'e⟩ := hy_mem
                rwa [eQ.injective hy'e] at hy'
            have hdimQ : Module.finrank (ZMod p) Q + Module.finrank (ZMod p) U = nd := by
              simpa [Q] using Submodule.finrank_quotient_add_finrank U
            have hih := le_trans (P_prob_anti_left hp1 (Nat.min_le_left _ _))
              (ih (Module.finrank (ZMod p) Q + t) (by omega) Γq' hsq' t rfl)
            rw [hrho_q]
            by_cases hv : v ∈ LinearMap.ker Γ
            · rw [if_pos hv]
              have hU0 : Module.finrank (ZMod p) U = 0 := by
                have hUbot : U = ⊥ := by
                  simp [U, LinearMap.mem_ker.mp hv]
                rw [hUbot, finrank_bot]
              have hdim_eq : Module.finrank (ZMod p) Q = nd := by omega
              exact le_trans (le_of_eq (congrArg (fun k => P_prob p k t) hdim_eq.symm)) hih
            · rw [if_neg hv]
              have hUpos : 1 ≤ Module.finrank (ZMod p) U := by
                apply Module.finrank_pos_iff.mpr
                have hne : Γ v ≠ 0 := hv
                obtain ⟨w, hw⟩ : ∃ w, Γ v w ≠ 0 := by
                  by_contra ha; push_neg at ha; exact hne (LinearMap.ext ha)
                exact ⟨0, ⟨Γ v w, ⟨w, rfl⟩⟩, fun h => hw (congrArg Subtype.val h).symm⟩
              exact le_trans (P_prob_anti_left hp1 (by omega : Module.finrank (ZMod p) Q ≤ nd - 1)) hih
          have hcardV : (Nat.card (Fin nv → ZMod p) : ℚ) = (p : ℚ) ^ nv := by
            rw [Nat.card_pi]; simp [Nat.card_eq_fintype_card, ZMod.card]
          have hcardK : (Finset.univ.filter fun v : Fin nv → ZMod p => v ∈ LinearMap.ker Γ).card =
              p ^ Module.finrank (ZMod p) (LinearMap.ker Γ) := by
            rw [← natCard_eq_pow_finrank p, Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hcard_sum : hCodim p Γ + Module.finrank (ZMod p) (LinearMap.ker Γ) = nv := by
            simpa [hCodim] using Submodule.finrank_quotient_add_finrank (LinearMap.ker Γ)
          have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hterm v
          have hKcard_eq : (Finset.univ.filter fun v : Fin nv → ZMod p => v ∈ LinearMap.ker Γ).card *
              p ^ hCodim p Γ = p ^ nv := by
            rw [hcardK, ← pow_add, add_comm, hcard_sum]
          have hK_le : (Finset.univ.filter fun v : Fin nv → ZMod p => v ∈ LinearMap.ker Γ).card ≤ p ^ nv := by
            rw [← hKcard_eq]; exact Nat.le_mul_of_pos_right _ (pow_pos hp0 _)
          have hncard : (Finset.univ.filter fun v : Fin nv → ZMod p => v ∉ LinearMap.ker Γ).card =
              p ^ nv - (Finset.univ.filter fun v : Fin nv → ZMod p => v ∈ LinearMap.ker Γ).card := by
            have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun v : Fin nv → ZMod p => v ∈ LinearMap.ker Γ)
            simp only [Finset.card_univ, Fintype.card_pi_const, ZMod.card] at this; omega
          have hlhs : (∑ v : Fin nv → ZMod p,
                if v ∈ LinearMap.ker Γ then P_prob p nd t else P_prob p (nd - 1) t) /
                (Nat.card (Fin nv → ZMod p) : ℚ) =
              ((p : ℚ) ^ hCodim p Γ)⁻¹ * P_prob p nd t +
                (1 - ((p : ℚ) ^ hCodim p Γ)⁻¹) * P_prob p (nd - 1) t := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
              hncard, hcardV, Nat.cast_sub hK_le]
            have hKrat : ((Finset.univ.filter fun v : Fin nv → ZMod p => v ∈ LinearMap.ker Γ).card : ℚ) =
                (p : ℚ) ^ nv / (p : ℚ) ^ hCodim p Γ := by
              rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt hp0)))]
              exact_mod_cast hKcard_eq
            rw [hKrat]
            have hpnv : (p : ℚ) ^ nv ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt hp0))
            have hph : (p : ℚ) ^ hCodim p Γ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt hp0))
            push_cast
            field_simp [hpnv, hph]
          refine le_trans ?_ (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _))
          rw [hlhs, ← P_prob_rec hp0 (by omega : 1 ≤ nd) (by omega : 1 ≤ t + 1), Nat.add_sub_cancel]
          have hwt : ((p : ℚ) ^ hCodim p Γ)⁻¹ ≤ ((p : ℚ) ^ nd)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega))
          have hval : P_prob p nd t ≤ P_prob p (nd - 1) t := P_prob_anti_left hp1 (by omega)
          nlinarith

public theorem theorem_W1 (p : ℕ) [Fact p.Prime] {V₁ : Type u} {W₁ : Type v} {D₁ : Type w}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁] [Finite W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (hspan : HasSpanningImage Γ) (t : ℕ) :
    P_prob p (Module.finrank (ZMod p) D₁) t ≤
      P_prob p (min (Module.finrank (ZMod p) D₁) (hCodim p Γ)) t ∧
    P_prob p (min (Module.finrank (ZMod p) D₁) (hCodim p Γ)) t ≤ rho p Γ t ∧
    (wEff p Γ = 1 →
      rho p Γ t = P_prob p (Module.finrank (ZMod p) D₁) t ∧
      hCodim p Γ = Module.finrank (ZMod p) D₁) := by
  have hp1 : 1 ≤ p := le_of_lt (Fact.out : p.Prime).one_lt
  refine ⟨P_prob_anti_left hp1 (Nat.min_le_left _ _),
    theorem_W1_aux p _ Γ hspan t rfl, fun hweff => ?_⟩
  haveI : Finite (W₁ ⧸ commonKer Γ) := Quotient.finite _
  haveI : Module.Finite (ZMod p) (W₁ ⧸ commonKer Γ) := Module.Finite.of_finite
  have hpos_weff : 0 < Module.finrank (ZMod p) (W₁ ⧸ commonKer Γ) := by rw [← wEff]; omega
  haveI : Nontrivial (W₁ ⧸ commonKer Γ) := Module.finrank_pos_iff.mp hpos_weff
  obtain ⟨q0, hq0⟩ := exists_ne (0 : W₁ ⧸ commonKer Γ)
  obtain ⟨w0, hw0q⟩ := Submodule.mkQ_surjective (commonKer Γ) q0
  have hw0_not : w0 ∉ commonKer Γ := fun h => hq0 (by rw [← hw0q]; exact (Submodule.Quotient.mk_eq_zero _).mpr h)
  have hgen : ∀ w : W₁, ∃ c : ZMod p, w - c • w0 ∈ commonKer Γ := by
    intro w
    have htop : Submodule.span (ZMod p) {q0} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hq0, ← hweff]; rfl)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top (x := (commonKer Γ).mkQ w))
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, hw0q, hc, sub_self]
  let φ : V₁ →ₗ[ZMod p] D₁ :=
    { toFun := fun v => Γ v w0
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hrange : ∀ v : V₁, LinearMap.range (Γ v) = Submodule.span (ZMod p) {φ v} := by
    intro v; apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨c, hc⟩ := hgen w
      have hz : Γ v (w - c • w0) = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hc v)
      rw [map_sub, map_smul, sub_eq_zero] at hz
      rw [hz]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨w0, rfl⟩
  have hφ_surj : Function.Surjective φ := by
    intro d
    have hd : d ∈ ⨆ v : V₁, Submodule.span (ZMod p) {φ v} := by
      simp_rw [← hrange]; exact hspan ▸ Submodule.mem_top
    have hle : (⨆ v : V₁, Submodule.span (ZMod p) {φ v}) ≤ LinearMap.range φ :=
      iSup_le fun v => by rw [Submodule.span_singleton_le_iff_mem]; exact ⟨v, rfl⟩
    exact hle hd
  have hker_eq : LinearMap.ker Γ = LinearMap.ker φ := by
    ext v; simp only [LinearMap.mem_ker]; constructor
    · intro hv; simp [φ, hv]
    · intro hv; ext w
      obtain ⟨c, hc⟩ := hgen w
      have hz : Γ v (w - c • w0) = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hc v)
      rw [map_sub, map_smul, sub_eq_zero] at hz
      simp [hz, show Γ v w0 = 0 from hv]
  have hh_eq : hCodim p Γ = Module.finrank (ZMod p) D₁ := by
    rw [hCodim, hker_eq]
    exact (LinearMap.quotKerEquivOfSurjective φ hφ_surj).finrank_eq
  refine ⟨?_, hh_eq⟩
  rw [← vec_span_prob p (V := D₁) t]
  let φt : (Fin t → V₁) →ₗ[ZMod p] (Fin t → D₁) :=
    { toFun := fun u i => φ (u i)
      map_add' := fun u v => funext fun i => map_add φ (u i) (v i)
      map_smul' := fun c u => funext fun i => map_smul φ c (u i) }
  have hφt_surj : Function.Surjective φt := fun g =>
    ⟨fun i => (hφ_surj (g i)).choose, funext fun i => (hφ_surj (g i)).choose_spec⟩
  rw [← prob_preimage_linearMap φt hφt_surj]
  unfold rho; congr 1; norm_cast; apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun u => ?_
  have : (⨆ i : Fin t, LinearMap.range (Γ (u i))) = Submodule.span (ZMod p) (Set.range (φt u)) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rw [hrange, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem i (by rw [hrange]; exact Submodule.subset_span (Set.mem_singleton _))
  rw [this]

/-! ### Corollary W1.1 -/

private lemma weierstrass_prod {ι : Type*} (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => (hx i (Finset.mem_insert_of_mem hi)).1
    nlinarith

private lemma geom_sum_inv_pow {q : ℚ} (hq : 1 < q) (n : ℕ) :
    (∑ j ∈ Finset.range n, (q ^ j)⁻¹) < q / (q - 1) := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hsum : (∑ j ∈ Finset.range n, (q ^ j)⁻¹) * (1 - q⁻¹) = 1 - (q ^ n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      field_simp; ring
  have hpos : 0 < 1 - q⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hq
  have hlt : 1 - (q ^ n)⁻¹ < 1 := by rw [sub_lt_self_iff]; positivity
  have : (∑ j ∈ Finset.range n, (q ^ j)⁻¹) < 1 / (1 - q⁻¹) := by
    rw [lt_div_iff₀ hpos, hsum]; exact hlt
  calc (∑ j ∈ Finset.range n, (q ^ j)⁻¹) < 1 / (1 - q⁻¹) := this
    _ = q / (q - 1) := by field_simp

public lemma P_prob_two_lower {r : ℕ} (hr : 1 ≤ r) : (147 : ℚ) / 512 < P_prob 2 r r := by
  rcases r with _ | _ | _ | _ | r
  · omega
  · simp [P_prob]; norm_num
  · simp [P_prob, Finset.prod_range_succ]; norm_num
  · simp [P_prob, Finset.prod_range_succ]; norm_num
  · have hsplit : P_prob 2 (r + 4) (r + 4) =
        (21 : ℚ) / 64 * ∏ j ∈ Finset.range (r + 1), (1 - ((2 : ℚ) ^ (j + 4))⁻¹) := by
      have hrev : ∀ n : ℕ, P_prob 2 n n = ∏ j ∈ Finset.range n, (1 - ((2 : ℚ) ^ (j + 1))⁻¹) := by
        intro n
        rw [P_prob_of_le le_rfl, ← Finset.prod_range_reflect]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        congr 3; omega
      rw [hrev (r + 4), Finset.prod_range_succ', Finset.prod_range_succ', Finset.prod_range_succ']
      norm_num; ring
    rw [hsplit]
    have hw := weierstrass_prod (Finset.range (r + 1)) (fun j => ((2 : ℚ) ^ (j + 4))⁻¹) fun j _ =>
      ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
    have hg : (∑ j ∈ Finset.range (r + 1), ((2 : ℚ) ^ (j + 4))⁻¹) < 1 / 8 := by
      have : (∑ j ∈ Finset.range (r + 1), ((2 : ℚ) ^ (j + 4))⁻¹) =
          (1 / 16 : ℚ) * ∑ j ∈ Finset.range (r + 1), ((2 : ℚ) ^ j)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
      rw [this]
      have h := geom_sum_inv_pow (q := (2 : ℚ)) (by norm_num) (r + 1)
      linarith
    nlinarith

public lemma P_prob_odd_lower {p : ℕ} (hp : 3 ≤ p) {r : ℕ} (hr : 1 ≤ r) :
    ((p : ℚ) ^ 2 - (p : ℚ) - 1) / (p : ℚ) ^ 2 < P_prob p r r := by
  have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hrev : ∀ n : ℕ, P_prob p n n = ∏ j ∈ Finset.range n, (1 - ((p : ℚ) ^ (j + 1))⁻¹) := by
    intro n
    rw [P_prob_of_le le_rfl, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 3; omega
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [hrev (r' + 1), Finset.prod_range_succ']
  simp only [Nat.zero_add, pow_one]
  have hw := weierstrass_prod (Finset.range r') (fun j => ((p : ℚ) ^ (j + 2))⁻¹) fun j _ =>
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩
  have hg : (∑ j ∈ Finset.range r', ((p : ℚ) ^ (j + 2))⁻¹) < 1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
    have : (∑ j ∈ Finset.range r', ((p : ℚ) ^ (j + 2))⁻¹) =
        ((p : ℚ) ^ 2)⁻¹ * ∑ j ∈ Finset.range r', ((p : ℚ) ^ j)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_inv]; ring
    rw [this]
    have h := geom_sum_inv_pow (q := (p : ℚ)) (by linarith) r'
    have hpos : (0 : ℚ) < ((p : ℚ) ^ 2)⁻¹ := by positivity
    calc ((p : ℚ) ^ 2)⁻¹ * ∑ j ∈ Finset.range r', ((p : ℚ) ^ j)⁻¹
        < ((p : ℚ) ^ 2)⁻¹ * ((p : ℚ) / ((p : ℚ) - 1)) := mul_lt_mul_of_pos_left h hpos
      _ = 1 / ((p : ℚ) * ((p : ℚ) - 1)) := by field_simp
  have h1 : (0 : ℚ) < 1 - (p : ℚ)⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hp0q : (p : ℚ) ≠ 0 := by linarith
  have hp1q : (p : ℚ) - 1 ≠ 0 := by linarith
  have hid : (1 - (p : ℚ)⁻¹) * (1 - 1 / ((p : ℚ) * ((p : ℚ) - 1))) =
      ((p : ℚ) ^ 2 - (p : ℚ) - 1) / (p : ℚ) ^ 2 := by field_simp [hp0q, hp1q]
  rw [← hid, mul_comm (1 - (p : ℚ)⁻¹)]
  exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith) hw) h1

public theorem corollary_W1_1 (p : ℕ) [Fact p.Prime] {V₁ : Type u} {W₁ : Type v} {D₁ : Type w}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁] [Finite W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (hspan : HasSpanningImage Γ)
    {t : ℕ} (hr : 1 ≤ Module.finrank (ZMod p) D₁) (hrt : Module.finrank (ZMod p) D₁ ≤ t) :
    (p = 2 →
      (1 : ℚ) / 4 < 147 / 512 ∧
      (147 : ℚ) / 512 < P_prob 2 (Module.finrank (ZMod p) D₁) (Module.finrank (ZMod p) D₁) ∧
      P_prob 2 (Module.finrank (ZMod p) D₁) (Module.finrank (ZMod p) D₁) ≤ rho p Γ t) ∧
    (3 ≤ p →
      (1 : ℚ) / (p : ℚ) < 1 / 2 ∧
      (1 : ℚ) / 2 ≤ 1 - 1 / ((p : ℚ) - 1) ∧
      1 - 1 / ((p : ℚ) - 1) < ((p : ℚ) ^ 2 - (p : ℚ) - 1) / (p : ℚ) ^ 2 ∧
      (5 : ℚ) / 9 ≤ ((p : ℚ) ^ 2 - (p : ℚ) - 1) / (p : ℚ) ^ 2 ∧
      ((p : ℚ) ^ 2 - (p : ℚ) - 1) / (p : ℚ) ^ 2 <
        P_prob p (Module.finrank (ZMod p) D₁) (Module.finrank (ZMod p) D₁) ∧
      P_prob p (Module.finrank (ZMod p) D₁) (Module.finrank (ZMod p) D₁) ≤ rho p Γ t) := by
  have hp1 : 1 ≤ p := le_of_lt (Fact.out : p.Prime).one_lt
  have hrho : P_prob p (Module.finrank (ZMod p) D₁) (Module.finrank (ZMod p) D₁) ≤ rho p Γ t := by
    have h1 := P_prob_mono_right hp1 (Module.finrank (ZMod p) D₁) hrt
    have h2 := theorem_W1 p Γ hspan t
    exact le_trans h1 (le_trans h2.1 h2.2.1)
  refine ⟨fun hp2 => ?_, fun hp3 => ?_⟩
  · refine ⟨by norm_num, P_prob_two_lower hr, by subst hp2; exact hrho⟩
  · have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    have hp0q : (p : ℚ) ≠ 0 := by linarith
    have hp1q : (p : ℚ) - 1 ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_, P_prob_odd_lower hp3 hr, hrho⟩
    · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    · rw [le_sub_iff_add_le]; have : (1 : ℚ) / ((p : ℚ) - 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add]
      have : ((p : ℚ) ^ 2 - (p : ℚ) - 1) / (p : ℚ) ^ 2 - (1 - 1 / ((p : ℚ) - 1)) =
          1 / ((p : ℚ) ^ 2 * ((p : ℚ) - 1)) := by field_simp [hp0q, hp1q]; ring
      have hpos : (0 : ℚ) < 1 / ((p : ℚ) ^ 2 * ((p : ℚ) - 1)) :=
        div_pos one_pos (mul_pos (pow_pos (by linarith) 2) (by linarith))
      linarith
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith

end AmitWallAMultiletter
