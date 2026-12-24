/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitWallAMultiletter.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemmas N0.1–N0.4: Automorphism Invariance, Alternating Smith Normal Form, and Class-≤3 Shifts

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

namespace AmitWallAMultiletter

open scoped commutatorElement Matrix

universe u

/-! ### Exact Group Commutator and Hall–Witt Identities -/

public lemma comm_mul_left_exact {G : Type*} [Group G] (a b c : G) :
    comm (a * b) c = (b⁻¹ * comm a c * b) * comm b c := by
  simp only [comm]; group

public lemma comm_mul_right_exact {G : Type*} [Group G] (a b c : G) :
    comm a (b * c) = comm a c * (c⁻¹ * comm a b * c) := by
  simp only [comm]; group

public lemma comm_swap {G : Type*} [Group G] (a b : G) :
    comm b a = (comm a b)⁻¹ := by
  simp only [comm]; group

public lemma comm_self_eq_one {G : Type*} [Group G] (a : G) : comm a a = 1 := by
  simp only [comm]; group

public lemma comm_one_left {G : Type*} [Group G] (a : G) : comm 1 a = 1 := by
  simp only [comm]; group

public lemma comm_one_right {G : Type*} [Group G] (a : G) : comm a 1 = 1 := by
  simp only [comm]; group

/-- Hall–Witt identity for `[a, b] = a⁻¹ b⁻¹ a b`. -/
public lemma hall_witt {G : Type*} [Group G] (a b c : G) :
    (b⁻¹ * comm3 a b⁻¹ c * b) * (c⁻¹ * comm3 b c⁻¹ a * c) * (a⁻¹ * comm3 c a⁻¹ b * a) = 1 := by
  simp only [comm3, comm]; group

lemma commSub_eq_bracket_pub {G : Type*} [Group G] (H K : Subgroup G) :
    commSub H K = ⁅H, K⁆ := by
  apply le_antisymm
  · rw [commSub, Subgroup.closure_le]
    rintro x ⟨h, hh, k, hk, rfl⟩
    have : comm h k = ⁅h⁻¹, k⁻¹⁆ := by simp [comm, commutatorElement_def]
    rw [this]
    exact Subgroup.commutator_mem_commutator (H.inv_mem hh) (K.inv_mem hk)
  · rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro x ⟨h, hh, k, hk, rfl⟩
    have : ⁅h, k⁆ = comm h⁻¹ k⁻¹ := by simp [comm, commutatorElement_def]
    rw [this]
    exact Subgroup.subset_closure ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, rfl⟩

public lemma gamma2_eq_commutator (G : Type*) [Group G] : gamma2 G = _root_.commutator G := by
  rw [gamma2, commSub_eq_bracket_pub]; rfl

public lemma gamma2_is_normal (G : Type*) [Group G] : (gamma2 G).Normal := by
  rw [gamma2_eq_commutator]; infer_instance

public lemma gamma3_is_normal (G : Type*) [Group G] : (gamma3 G).Normal := by
  rw [gamma3, commSub_eq_bracket_pub, gamma2_eq_commutator]
  change ((⊤ : Subgroup G).lowerCentralSeries 2).Normal
  infer_instance

public lemma gamma4_is_normal (G : Type*) [Group G] : (gamma4 G).Normal := by
  rw [gamma4, commSub_eq_bracket_pub, gamma3, commSub_eq_bracket_pub, gamma2_eq_commutator]
  change ((⊤ : Subgroup G).lowerCentralSeries 3).Normal
  infer_instance

public lemma gamma4_le_gamma3 (G : Type*) [Group G] : gamma4 G ≤ gamma3 G := by
  rw [gamma4, commSub, Subgroup.closure_le]
  rintro x ⟨d, hd, g, -, rfl⟩
  have hN := gamma3_is_normal G
  have h2 : g⁻¹ * d * g ∈ gamma3 G := by simpa using hN.conj_mem' d hd g
  simpa [comm, mul_assoc] using (gamma3 G).mul_mem ((gamma3 G).inv_mem hd) h2

public lemma gamma3_le_gamma2 (G : Type*) [Group G] : gamma3 G ≤ gamma2 G := by
  rw [gamma3, commSub, Subgroup.closure_le]
  rintro x ⟨a, -, g, -, rfl⟩
  exact Subgroup.subset_closure ⟨a, Subgroup.mem_top _, g, Subgroup.mem_top _, rfl⟩

public lemma commSub_map_le {G H : Type*} [Group G] [Group H] (f : G →* H)
    {A B : Subgroup G} {A' B' : Subgroup H}
    (hA : ∀ a ∈ A, f a ∈ A') (hB : ∀ b ∈ B, f b ∈ B') {x : G} (hx : x ∈ commSub A B) :
    f x ∈ commSub A' B' := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, b, hb, rfl⟩
    have : f (comm a b) = comm (f a) (f b) := by simp [comm]
    rw [this]
    exact Subgroup.subset_closure ⟨f a, hA a ha, f b, hB b hb, rfl⟩
  | one => simpa using (commSub A' B').one_mem
  | mul u v _ _ hu hv => simpa using (commSub A' B').mul_mem hu hv
  | inv u _ hu => simpa using (commSub A' B').inv_mem hu

public lemma map_mem_gamma2 {G H : Type*} [Group G] [Group H] (f : G →* H)
    {x : G} (hx : x ∈ gamma2 G) : f x ∈ gamma2 H :=
  commSub_map_le f (fun _ _ => Subgroup.mem_top _) (fun _ _ => Subgroup.mem_top _) hx

public lemma map_mem_gamma3 {G H : Type*} [Group G] [Group H] (f : G →* H)
    {x : G} (hx : x ∈ gamma3 G) : f x ∈ gamma3 H :=
  commSub_map_le f (fun _ h => map_mem_gamma2 f h) (fun _ _ => Subgroup.mem_top _) hx

public lemma map_mem_gamma4 {G H : Type*} [Group G] [Group H] (f : G →* H)
    {x : G} (hx : x ∈ gamma4 G) : f x ∈ gamma4 H :=
  commSub_map_le f (fun _ h => map_mem_gamma3 f h) (fun _ _ => Subgroup.mem_top _) hx

public lemma comm_mem_g2 {G : Type*} [Group G] (a b : G) : comm a b ∈ gamma2 G :=
  Subgroup.subset_closure ⟨a, Subgroup.mem_top _, b, Subgroup.mem_top _, rfl⟩

public lemma comm_mem_g3 {G : Type*} [Group G] {a : G} (ha : a ∈ gamma2 G) (b : G) :
    comm a b ∈ gamma3 G :=
  Subgroup.subset_closure ⟨a, ha, b, Subgroup.mem_top _, rfl⟩

public lemma comm_mem_g3_right {G : Type*} [Group G] (a : G) {b : G} (hb : b ∈ gamma2 G) :
    comm a b ∈ gamma3 G := by
  rw [comm_swap]; exact (gamma3 G).inv_mem (comm_mem_g3 hb a)

public lemma comm3_mem_g3 {G : Type*} [Group G] (a b c : G) : comm3 a b c ∈ gamma3 G :=
  comm_mem_g3 (comm_mem_g2 a b) c

public lemma comm_mem_g4 {G : Type*} [Group G] {d : G} (hd : d ∈ gamma3 G) (g : G) :
    comm d g ∈ gamma4 G :=
  Subgroup.subset_closure ⟨d, hd, g, Subgroup.mem_top _, rfl⟩

public lemma map_comm {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) :
    f (comm a b) = comm (f a) (f b) := by simp [comm]

public lemma map_comm3 {G H : Type*} [Group G] [Group H] (f : G →* H) (a b c : G) :
    f (comm3 a b c) = comm3 (f a) (f b) (f c) := by simp [comm3, comm]

/-! ### Lemma N0.1 -/

public theorem lemma_N0_1_aut {k : ℕ} {G : Type u} [Group G] [Finite G]
    (φ : FreeGroup (Fin k) ≃* FreeGroup (Fin k)) (w : FreeGroup (Fin k)) :
    idFibreCard (G := G) (φ w) = idFibreCard (G := G) w := by
  unfold idFibreCard
  apply Nat.card_congr
  refine
    { toFun := fun a => ⟨fun i => FreeGroup.lift a.1 (φ (FreeGroup.of i)), ?_⟩
      invFun := fun b => ⟨fun i => FreeGroup.lift b.1 (φ.symm (FreeGroup.of i)), ?_⟩
      left_inv := fun a => Subtype.ext <| funext fun i => ?_
      right_inv := fun b => Subtype.ext <| funext fun i => ?_ }
  · have hc : FreeGroup.lift (fun i => FreeGroup.lift a.1 (φ (FreeGroup.of i))) =
        (FreeGroup.lift a.1).comp φ.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by simp
    change FreeGroup.lift _ w = 1; rw [hc]; exact a.2
  · have hc : FreeGroup.lift (fun i => FreeGroup.lift b.1 (φ.symm (FreeGroup.of i))) =
        (FreeGroup.lift b.1).comp φ.symm.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by simp
    change FreeGroup.lift _ (φ w) = 1
    rw [hc, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, φ.symm_apply_apply]
    exact b.2
  · have hc : FreeGroup.lift (fun j => FreeGroup.lift a.1 (φ (FreeGroup.of j))) =
        (FreeGroup.lift a.1).comp φ.toMonoidHom := FreeGroup.ext_hom _ _ fun j => by simp
    dsimp only; rw [hc]; simp
  · have hc : FreeGroup.lift (fun j => FreeGroup.lift b.1 (φ.symm (FreeGroup.of j))) =
        (FreeGroup.lift b.1).comp φ.symm.toMonoidHom := FreeGroup.ext_hom _ _ fun j => by simp
    dsimp only; rw [hc]; simp

public theorem lemma_N0_1_mod_gamma4 {k : ℕ} {G : Type u} [Group G] [Finite G]
    (hclass : gamma4 G = ⊥) {w w' : FreeGroup (Fin k)}
    (hcong : w * w'⁻¹ ∈ gamma4 (FreeGroup (Fin k))) :
    idFibreCard (G := G) w = idFibreCard (G := G) w' := by
  have hev : ∀ a : Fin k → G, evalWord w a = evalWord w' a := by
    intro a
    have hm : FreeGroup.lift a (w * w'⁻¹) ∈ gamma4 G := map_mem_gamma4 (FreeGroup.lift a) hcong
    rw [hclass, Subgroup.mem_bot, map_mul, map_inv, mul_inv_eq_one] at hm
    exact hm
  unfold idFibreCard
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by rw [hev a])

/-! ### Lemma N0.4 -/

public lemma class3_gamma3_central {G : Type*} [Group G] (hclass : gamma4 G = ⊥)
    {d : G} (hd : d ∈ gamma3 G) (g : G) : d * g = g * d := by
  have h := comm_mem_g4 hd g
  rw [hclass, Subgroup.mem_bot] at h
  calc d * g = g * d * comm d g := by simp only [comm]; group
    _ = g * d * 1 := by rw [h]
    _ = g * d := mul_one _

public lemma class3_comm_mul_left {G : Type*} [Group G] (hclass : gamma4 G = ⊥)
    {a₁ a₂ : G} (ha₁ : a₁ ∈ gamma2 G) (g : G) :
    comm (a₁ * a₂) g = comm a₁ g * comm a₂ g := by
  rw [comm_mul_left_exact]
  have hc := class3_gamma3_central hclass (comm_mem_g3 ha₁ g) a₂⁻¹
  rw [hc.symm]; group

public lemma class3_comm_mul_right {G : Type*} [Group G] (hclass : gamma4 G = ⊥)
    {a : G} (ha : a ∈ gamma2 G) (g₁ g₂ : G) :
    comm a (g₁ * g₂) = comm a g₁ * comm a g₂ := by
  rw [comm_mul_right_exact]
  have hc1 := class3_gamma3_central hclass (comm_mem_g3 ha g₁) g₂⁻¹
  have hc2 := class3_gamma3_central hclass (comm_mem_g3 ha g₁) (comm a g₂)
  rw [hc1.symm]
  have h : comm a g₁ * g₂⁻¹ * g₂ = comm a g₁ := by group
  rw [h, hc2.symm]

public lemma class3_comm_gamma3_left {G : Type*} [Group G] (hclass : gamma4 G = ⊥)
    {d : G} (hd : d ∈ gamma3 G) (g : G) : comm d g = 1 := by
  have h := comm_mem_g4 hd g
  rwa [hclass, Subgroup.mem_bot] at h

public lemma class3_gamma2_comm {G : Type*} [Group G] (hclass : gamma4 G = ⊥)
    {a b : G} (ha : a ∈ gamma2 G) (hb : b ∈ gamma2 G) : a * b = b * a := by
  have hcomm_one : ∀ u ∈ gamma2 G, comm u b = 1 := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨x, -, y, -, rfl⟩
      have hw := hall_witt y⁻¹ b x
      have h1 : comm3 y⁻¹ b⁻¹ x = 1 :=
        class3_comm_gamma3_left hclass (comm_mem_g3_right y⁻¹ ((gamma2 G).inv_mem hb)) x
      have h2 : comm3 b x⁻¹ y⁻¹ = 1 :=
        class3_comm_gamma3_left hclass (comm_mem_g3 hb x⁻¹) y⁻¹
      simp only [h1, h2, mul_one, inv_mul_cancel, one_mul, inv_inv] at hw
      calc comm3 x y b = y⁻¹ * (y * comm3 x y b * y⁻¹) * y := by group
        _ = y⁻¹ * 1 * y := by rw [hw]
        _ = 1 := by group
    | one => exact comm_one_left b
    | mul u v hu _ ihu ihv => rw [class3_comm_mul_left hclass hu b, ihu, ihv, mul_one]
    | inv u hu ihu =>
      have h := class3_comm_mul_left hclass ((gamma2 G).inv_mem hu) (a₂ := u) b
      rw [inv_mul_cancel, comm_one_left, ihu, mul_one] at h
      exact h.symm
  calc a * b = b * a * comm a b := by simp only [comm]; group
    _ = b * a := by rw [hcomm_one a ha, mul_one]

public lemma class3_comm3_shift {G : Type*} [Group G] (hclass : gamma4 G = ⊥)
    (g₁ g₂ g₃ : G) {a₁ a₂ a₃ : G}
    (ha₁ : a₁ ∈ gamma2 G) (ha₂ : a₂ ∈ gamma2 G) (ha₃ : a₃ ∈ gamma2 G) :
    comm3 (g₁ * a₁) (g₂ * a₂) (g₃ * a₃) = comm3 g₁ g₂ g₃ := by
  have hc1 : comm (g₁ * a₁) g₂ = comm g₁ g₂ * comm a₁ g₂ := by
    rw [comm_mul_left_exact]
    have h := class3_gamma2_comm hclass (comm_mem_g2 g₁ g₂) ((gamma2 G).inv_mem ha₁)
    rw [h.symm]; group
  have hc2 : comm (g₁ * a₁) (g₂ * a₂) = comm g₁ g₂ * (comm (g₁ * a₁) a₂ * comm a₁ g₂) := by
    rw [comm_mul_right_exact, hc1]
    have h1 := class3_gamma2_comm hclass (comm_mem_g2 g₁ g₂) ((gamma2 G).inv_mem ha₂)
    have h2 := class3_gamma3_central hclass (comm_mem_g3 ha₁ g₂) a₂⁻¹
    have h3 := class3_gamma3_central hclass (comm_mem_g3_right (g₁ * a₁) ha₂) (comm g₁ g₂)
    have h4 : a₂⁻¹ * (comm g₁ g₂ * comm a₁ g₂) * a₂ = comm g₁ g₂ * comm a₁ g₂ := by
      calc a₂⁻¹ * (comm g₁ g₂ * comm a₁ g₂) * a₂
          = (a₂⁻¹ * comm g₁ g₂ * a₂) * (a₂⁻¹ * comm a₁ g₂ * a₂) := by group
        _ = (comm g₁ g₂ * a₂⁻¹ * a₂) * (comm a₁ g₂ * a₂⁻¹ * a₂) := by rw [← h1, ← h2]
        _ = comm g₁ g₂ * comm a₁ g₂ := by group
    rw [h4, ← mul_assoc, h3, mul_assoc]
  set d := comm (g₁ * a₁) a₂ * comm a₁ g₂
  have hd : d ∈ gamma3 G :=
    (gamma3 G).mul_mem (comm_mem_g3_right (g₁ * a₁) ha₂) (comm_mem_g3 ha₁ g₂)
  unfold comm3
  rw [hc2, class3_comm_mul_left hclass (comm_mem_g2 g₁ g₂),
    class3_comm_gamma3_left hclass hd, mul_one,
    class3_comm_mul_right hclass (comm_mem_g2 g₁ g₂)]
  have ha3_zero : comm (comm g₁ g₂) a₃ = 1 := by
    have h := class3_gamma2_comm hclass (comm_mem_g2 g₁ g₂) ha₃
    calc comm (comm g₁ g₂) a₃
        = (comm g₁ g₂)⁻¹ * a₃⁻¹ * (comm g₁ g₂ * a₃) := by simp only [comm]; group
      _ = (comm g₁ g₂)⁻¹ * a₃⁻¹ * (a₃ * comm g₁ g₂) := by rw [h]
      _ = 1 := by group
  rw [ha3_zero, mul_one]

public lemma class3_comm_shift_right {G : Type*} [Group G] (hclass : gamma4 G = ⊥)
    (u v : G) {a : G} (ha : a ∈ gamma2 G) :
    comm u (v * a) = comm u v * comm u a := by
  rw [comm_mul_right_exact]
  have h1 := class3_gamma2_comm hclass (comm_mem_g2 u v) ((gamma2 G).inv_mem ha)
  have h2 := class3_gamma3_central hclass (comm_mem_g3_right u ha) (comm u v)
  have h3 : a⁻¹ * comm u v * a = comm u v := by rw [← h1]; group
  rw [h3, h2]

public theorem lemma_N0_4 {G : Type u} [Group G] (hclass : gamma4 G = ⊥) :
    (∀ d ∈ gamma3 G, ∀ g : G, d * g = g * d) ∧
    (∀ a ∈ gamma2 G, ∀ b ∈ gamma2 G, a * b = b * a) ∧
    (∀ g₁ g₂ g₃ : G, ∀ a₁ ∈ gamma2 G, ∀ a₂ ∈ gamma2 G, ∀ a₃ ∈ gamma2 G,
      comm3 (g₁ * a₁) (g₂ * a₂) (g₃ * a₃) = comm3 g₁ g₂ g₃) ∧
    (∀ u v : G, ∀ a ∈ gamma2 G, ∀ e : ℤ,
      comm u (v * a) = comm u v * comm u a ∧
      (∀ g : G, comm u a * g = g * comm u a) ∧
      comm u (v * a) ^ e = comm u v ^ e * comm u a ^ e) ∧
    (∀ g : G, (∀ a ∈ gamma2 G, ∀ b ∈ gamma2 G, comm (a * b) g = comm a g * comm b g) ∧
      (∀ d ∈ gamma3 G, comm d g = 1)) := by
  refine ⟨fun d hd g => class3_gamma3_central hclass hd g,
    fun a ha b hb => class3_gamma2_comm hclass ha hb,
    fun g₁ g₂ g₃ a₁ ha₁ a₂ ha₂ a₃ ha₃ => class3_comm3_shift hclass g₁ g₂ g₃ ha₁ ha₂ ha₃,
    fun u v a ha e => ?_,
    fun g => ⟨fun a ha b _ => class3_comm_mul_left hclass ha g,
      fun d hd => class3_comm_gamma3_left hclass hd g⟩⟩
  have hs := class3_comm_shift_right hclass u v ha
  have hc : ∀ g : G, comm u a * g = g * comm u a :=
    fun g => class3_gamma3_central hclass (comm_mem_g3_right u ha) g
  exact ⟨hs, hc, by rw [hs]; exact Commute.mul_zpow (hc (comm u v)).symm e⟩

public lemma eval_triple_shift {k : ℕ} {G : Type*} [Group G] (hclass : gamma4 G = ⊥)
    {T : FreeGroup (Fin k)} (hT : IsTripleCommProd T)
    (x a : Fin k → G) (ha : ∀ i, a i ∈ gamma2 G) :
    evalWord T (fun i => x i * a i) = evalWord T x := by
  rcases hT with ⟨fs, rfl⟩
  unfold evalWord
  induction fs with
  | nil => simp
  | cons p fs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, map_zpow, ih, map_comm3,
      FreeGroup.lift_apply_of]
    rw [class3_comm3_shift hclass _ _ _ (ha _) (ha _) (ha _)]

public lemma triple_mem_gamma3 {k : ℕ} {T : FreeGroup (Fin k)} (hT : IsTripleCommProd T) :
    T ∈ gamma3 (FreeGroup (Fin k)) := by
  rcases hT with ⟨fs, rfl⟩
  induction fs with
  | nil => exact (gamma3 _).one_mem
  | cons p fs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (gamma3 _).mul_mem ((gamma3 _).zpow_mem (comm3_mem_g3 _ _ _) _) ih

public lemma comm_mem_gamma2_of_list {k : ℕ} {m : ℕ} (f : Fin m → FreeGroup (Fin k))
    (hf : ∀ i, f i ∈ gamma2 (FreeGroup (Fin k))) :
    (List.ofFn f).prod ∈ gamma2 (FreeGroup (Fin k)) := by
  induction m with
  | zero => simp [(gamma2 _).one_mem]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact (gamma2 _).mul_mem (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

lemma isTripleCommProd_of_mem_gamma3 {k : ℕ} {T : FreeGroup (Fin k)}
    (hT : T ∈ gamma3 (FreeGroup (Fin k))) :
    ∃ T' : FreeGroup (Fin k), IsTripleCommProd T' ∧ T * T'⁻¹ ∈ gamma4 (FreeGroup (Fin k)) := by
  haveI : (gamma4 (FreeGroup (Fin k))).Normal := gamma4_is_normal _
  let S : Subgroup (FreeGroup (Fin k)) :=
    Subgroup.closure {t | ∃ a b c : Fin k, comm3 (FreeGroup.of a) (FreeGroup.of b) (FreeGroup.of c) = t} ⊔
      gamma4 (FreeGroup (Fin k))
  have hS_tri : ∀ x ∈ S, ∃ T', IsTripleCommProd T' ∧ x * T'⁻¹ ∈ gamma4 (FreeGroup (Fin k)) := by
    let Q := FreeGroup (Fin k) ⧸ gamma4 (FreeGroup (Fin k))
    let mk : FreeGroup (Fin k) →* Q := QuotientGroup.mk' (gamma4 (FreeGroup (Fin k)))
    intro x hx
    have hq : mk x ∈ Subgroup.map mk
        (Subgroup.closure {t | ∃ a b c : Fin k, comm3 (FreeGroup.of a) (FreeGroup.of b) (FreeGroup.of c) = t}) := by
      have : S ≤ Subgroup.comap mk (Subgroup.map mk
          (Subgroup.closure {t | ∃ a b c : Fin k, comm3 (FreeGroup.of a) (FreeGroup.of b) (FreeGroup.of c) = t})) := by
        apply sup_le
        · intro y hy; exact ⟨y, hy, rfl⟩
        · intro y hy
          refine ⟨1, (Subgroup.closure _).one_mem, ?_⟩
          rw [map_one]; symm
          exact (QuotientGroup.eq_one_iff y).mpr hy
      exact this hx
    rcases hq with ⟨T', hT'mem, hT'eq⟩
    refine ⟨T', ?_, ?_⟩
    · clear hT'eq
      induction hT'mem using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with ⟨a, b, c, rfl⟩
        exact ⟨[(a, b, c, 1)], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul u v _ _ hu hv =>
        rcases hu with ⟨fu, rfl⟩; rcases hv with ⟨fv, rfl⟩
        exact ⟨fu ++ fv, by simp⟩
      | inv u hmem hu =>
        clear hmem
        rcases hu with ⟨fu, rfl⟩
        refine ⟨(fu.reverse.map fun p => (p.1, p.2.1, p.2.2.1, -p.2.2.2)), ?_⟩
        induction fu with
        | nil => simp
        | cons p fu ih =>
          simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
            List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, zpow_neg, ih,
            List.map_nil, List.prod_nil, mul_one]
    · have : mk (x * T'⁻¹) = 1 := by rw [map_mul, map_inv, hT'eq, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff _).mp this
  apply hS_tri T
  let Q := FreeGroup (Fin k) ⧸ gamma4 (FreeGroup (Fin k))
  let mk : FreeGroup (Fin k) →* Q := QuotientGroup.mk' (gamma4 (FreeGroup (Fin k)))
  have hclassQ : gamma4 Q = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hsurj : Function.Surjective mk := QuotientGroup.mk_surjective
    have hmap : ∀ (A B : Subgroup (FreeGroup (Fin k))),
        commSub (A.map mk) (B.map mk) = (commSub A B).map mk := by
      intro A B
      apply le_antisymm
      · rw [commSub, Subgroup.closure_le]
        rintro z ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨comm a b, Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩, map_comm mk a b⟩
      · rintro z ⟨w, hw, rfl⟩
        exact commSub_map_le mk (A' := A.map mk) (B' := B.map mk)
          (fun a ha => ⟨a, ha, rfl⟩) (fun b hb => ⟨b, hb, rfl⟩) hw
    have htop : (⊤ : Subgroup (FreeGroup (Fin k))).map mk = ⊤ := Subgroup.map_top_of_surjective mk hsurj
    have hg4 : gamma4 Q = (gamma4 (FreeGroup (Fin k))).map mk := by
      simp only [gamma4, gamma3, gamma2, ← htop, hmap]
    rw [hg4] at hy
    rcases hy with ⟨z, hz, rfl⟩
    exact (QuotientGroup.eq_one_iff z).mpr hz
  have hmemS : ∀ z : FreeGroup (Fin k), mk z ∈ S.map mk → z ∈ S := by
    rintro z ⟨w, hw, hwz⟩
    have hdiff : w⁻¹ * z ∈ gamma4 (FreeGroup (Fin k)) := by
      have h1 : mk (w⁻¹ * z) = 1 := by rw [map_mul, map_inv, hwz, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff _).mp h1
    have : z = w * (w⁻¹ * z) := by group
    rw [this]; exact S.mul_mem hw (Subgroup.mem_sup_right hdiff)
  have htri_gen : ∀ a b c : Fin k, comm3 (FreeGroup.of a) (FreeGroup.of b) (FreeGroup.of c) ∈ S :=
    fun a b c => Subgroup.mem_sup_left (Subgroup.subset_closure ⟨a, b, c, rfl⟩)
  have htri_c : ∀ a b : Fin k, ∀ c : FreeGroup (Fin k),
      comm3 (FreeGroup.of a) (FreeGroup.of b) c ∈ S := by
    intro a b c
    induction c using FreeGroup.induction_on with
    | one => simp [comm3, comm_one_right, S.one_mem]
    | of i => exact htri_gen a b i
    | inv_of i =>
      apply hmemS
      have h := class3_comm_mul_right hclassQ (map_mem_gamma2 mk (comm_mem_g2 (FreeGroup.of a) (FreeGroup.of b)))
        (mk (FreeGroup.of i)) (mk (FreeGroup.of i)⁻¹)
      rw [← map_mul, mul_inv_cancel, map_one, comm_one_right] at h
      have hi : comm (mk (comm (FreeGroup.of a) (FreeGroup.of b))) (mk (FreeGroup.of i)⁻¹) =
          (mk (comm3 (FreeGroup.of a) (FreeGroup.of b) (FreeGroup.of i)))⁻¹ := by
        rw [map_comm3]; exact eq_inv_of_mul_eq_one_right h.symm
      rw [comm3, map_comm, hi]
      exact (S.map mk).inv_mem ⟨_, htri_gen a b i, rfl⟩
    | mul c₁ c₂ ih₁ ih₂ =>
      apply hmemS
      rw [comm3, map_comm, map_mul,
        class3_comm_mul_right hclassQ (map_mem_gamma2 mk (comm_mem_g2 (FreeGroup.of a) (FreeGroup.of b)))]
      exact (S.map mk).mul_mem ⟨_, ih₁, map_comm mk _ _⟩ ⟨_, ih₂, map_comm mk _ _⟩
  have htri_bc : ∀ a : Fin k, ∀ b c : FreeGroup (Fin k),
      comm3 (FreeGroup.of a) b c ∈ S := by
    intro a b c
    have hmul_b : ∀ u v : FreeGroup (Fin k),
        mk (comm3 (FreeGroup.of a) (u * v) c) =
          mk (comm3 (FreeGroup.of a) u c) * mk (comm3 (FreeGroup.of a) v c) := by
      intro u v
      have h1 : comm (FreeGroup.of a) (u * v) =
          comm (FreeGroup.of a) u * comm (FreeGroup.of a) v *
            ((comm (FreeGroup.of a) u * comm (FreeGroup.of a) v)⁻¹ * comm (FreeGroup.of a) (u * v)) := by group
      have hd : (comm (FreeGroup.of a) u * comm (FreeGroup.of a) v)⁻¹ *
          comm (FreeGroup.of a) (u * v) ∈ gamma3 (FreeGroup (Fin k)) := by
        rw [comm_mul_right_exact]
        have hN := gamma3_is_normal (FreeGroup (Fin k))
        have hc1 : v⁻¹ * comm (FreeGroup.of a) u * v = comm (FreeGroup.of a) u * comm (comm (FreeGroup.of a) u) v := by
          simp [comm]; group
        rw [hc1]
        have hg2 := fun x y => comm_mem_g2 (G := FreeGroup (Fin k)) x y
        let Q3 := FreeGroup (Fin k) ⧸ gamma3 (FreeGroup (Fin k))
        let mk3 : FreeGroup (Fin k) →* Q3 := QuotientGroup.mk' _
        apply (QuotientGroup.eq_one_iff _).mp
        change mk3 _ = 1
        have hcent : ∀ x ∈ gamma2 (FreeGroup (Fin k)), ∀ q : Q3, mk3 x * q = q * mk3 x := by
          intro x hx q
          refine Quotient.inductionOn' q fun g => ?_
          change QuotientGroup.mk (x * g) = QuotientGroup.mk (g * x)
          rw [QuotientGroup.eq]
          have : (x * g)⁻¹ * (g * x) = (comm x g)⁻¹ := by simp [comm]; group
          rw [this]; exact (gamma3 _).inv_mem (comm_mem_g3 hx g)
        have hkill : mk3 (comm (comm (FreeGroup.of a) u) v) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (comm3_mem_g3 _ _ _)
        simp only [map_mul, map_inv, hkill, mul_one, mul_inv_rev]
        rw [hcent _ (hg2 (FreeGroup.of a) v) (mk3 (comm (FreeGroup.of a) u))]; group
      unfold comm3
      rw [h1, map_comm, map_mul, map_mul,
        class3_comm_mul_left hclassQ ((gamma2 Q).mul_mem (map_mem_gamma2 mk (comm_mem_g2 _ _))
          (map_mem_gamma2 mk (comm_mem_g2 _ _))),
        class3_comm_gamma3_left hclassQ (map_mem_gamma3 mk hd), mul_one,
        class3_comm_mul_left hclassQ (map_mem_gamma2 mk (comm_mem_g2 _ _))]
      simp only [map_comm]
    induction b using FreeGroup.induction_on with
    | one => simp [comm3, comm_one_right, comm_one_left, S.one_mem]
    | of i => exact htri_c a i c
    | inv_of i =>
      apply hmemS
      have h := hmul_b (FreeGroup.of i) (FreeGroup.of i)⁻¹
      rw [mul_inv_cancel, comm3, comm_one_right, comm_one_left, map_one] at h
      have hi := eq_inv_of_mul_eq_one_right h.symm
      rw [hi]; exact (S.map mk).inv_mem ⟨_, htri_c a i c, rfl⟩
    | mul u v ihu ihv =>
      apply hmemS; rw [hmul_b]; exact (S.map mk).mul_mem ⟨_, ihu, rfl⟩ ⟨_, ihv, rfl⟩
  have htri_abc : ∀ a b c : FreeGroup (Fin k), comm3 a b c ∈ S := by
    intro a b c
    have hmul_a : ∀ u v : FreeGroup (Fin k),
        mk (comm3 (u * v) b c) = mk (comm3 u b c) * mk (comm3 v b c) := by
      intro u v
      have h1 : comm (u * v) b =
          comm u b * comm v b * ((comm u b * comm v b)⁻¹ * comm (u * v) b) := by group
      have hd : (comm u b * comm v b)⁻¹ * comm (u * v) b ∈ gamma3 (FreeGroup (Fin k)) := by
        rw [comm_mul_left_exact]
        have hc1 : v⁻¹ * comm u b * v = comm u b * comm (comm u b) v := by simp [comm]; group
        rw [hc1]
        have hN := gamma3_is_normal (FreeGroup (Fin k))
        have heq : (comm u b * comm v b)⁻¹ * (comm u b * comm (comm u b) v * comm v b) =
            (comm v b)⁻¹ * comm (comm u b) v * comm v b := by group
        rw [heq]; exact hN.conj_mem' (comm3 u b v) (comm3_mem_g3 u b v) (comm v b)
      unfold comm3
      rw [h1, map_comm, map_mul, map_mul,
        class3_comm_mul_left hclassQ ((gamma2 Q).mul_mem (map_mem_gamma2 mk (comm_mem_g2 _ _))
          (map_mem_gamma2 mk (comm_mem_g2 _ _))),
        class3_comm_gamma3_left hclassQ (map_mem_gamma3 mk hd), mul_one,
        class3_comm_mul_left hclassQ (map_mem_gamma2 mk (comm_mem_g2 _ _))]
      simp only [map_comm]
    induction a using FreeGroup.induction_on with
    | one => simp [comm3, comm_one_left, S.one_mem]
    | of i => exact htri_bc i b c
    | inv_of i =>
      apply hmemS
      have h := hmul_a (FreeGroup.of i) (FreeGroup.of i)⁻¹
      rw [mul_inv_cancel, comm3, comm_one_left, comm_one_left, map_one] at h
      rw [eq_inv_of_mul_eq_one_right h.symm]
      exact (S.map mk).inv_mem ⟨_, htri_bc i b c, rfl⟩
    | mul u v ihu ihv =>
      apply hmemS; rw [hmul_a]; exact (S.map mk).mul_mem ⟨_, ihu, rfl⟩ ⟨_, ihv, rfl⟩
  have htri_uc : ∀ u ∈ gamma2 (FreeGroup (Fin k)), ∀ c : FreeGroup (Fin k), comm u c ∈ S := by
    intro u hu c
    induction hu using Subgroup.closure_induction with
    | mem y hy => rcases hy with ⟨a, -, b, -, rfl⟩; exact htri_abc a b c
    | one => rw [comm_one_left]; exact S.one_mem
    | mul u₁ u₂ hu₁ _ ih₁ ih₂ =>
      apply hmemS
      rw [map_comm, map_mul, class3_comm_mul_left hclassQ (map_mem_gamma2 mk hu₁)]
      exact (S.map mk).mul_mem ⟨_, ih₁, map_comm mk _ _⟩ ⟨_, ih₂, map_comm mk _ _⟩
    | inv u₁ hu₁ ih₁ =>
      apply hmemS
      have h := class3_comm_mul_left hclassQ (map_mem_gamma2 mk hu₁) (a₂ := mk u₁⁻¹) (mk c)
      rw [← map_mul, mul_inv_cancel, map_one, comm_one_left] at h
      have hi : comm (mk u₁⁻¹) (mk c) = (comm (mk u₁) (mk c))⁻¹ :=
        eq_inv_of_mul_eq_one_right h.symm
      rw [map_comm, hi]
      exact (S.map mk).inv_mem ⟨_, ih₁, map_comm mk _ _⟩
  induction hT using Subgroup.closure_induction with
  | mem y hy => rcases hy with ⟨u, hu, c, -, rfl⟩; exact htri_uc u hu c
  | one => exact S.one_mem
  | mul u v _ _ ihu ihv => exact S.mul_mem ihu ihv
  | inv u _ ihu => exact S.inv_mem ihu

/-! ### Heisenberg Projections and Commutator Matrix -/

private lemma heis3_ext {a b : Heis3} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b :=
  congr (congr (congrArg Heis3.mk hx) hy) hz

private lemma heis3_comm (a b : Heis3) :
    comm a b = ⟨0, 0, a.x * b.y - a.y * b.x⟩ := by
  exact heis3_ext
    (by change -a.x + -b.x + a.x + b.x = 0; ring)
    (by change -a.y + -b.y + a.y + b.y = 0; ring)
    (by change -a.z + a.x * a.y + (-b.z + b.x * b.y) + -a.x * -b.y + a.z + (-a.x + -b.x) * a.y +
          b.z + (-a.x + -b.x + a.x) * b.y = a.x * b.y - a.y * b.x; ring)

private def thetaHeis {k : ℕ} (r s : Fin k) : FreeGroup (Fin k) →* Heis3 :=
  FreeGroup.lift fun i : Fin k =>
    if i = r then (⟨1, 0, 0⟩ : Heis3) else if i = s then ⟨0, 1, 0⟩ else 1

private lemma heis3_gamma2_xy {k : ℕ} (f : FreeGroup (Fin k) →* Heis3)
    {h : FreeGroup (Fin k)} (hh : h ∈ gamma2 (FreeGroup (Fin k))) :
    (f h).x = 0 ∧ (f h).y = 0 := by
  induction hh using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, -, b, -, rfl⟩
    rw [map_comm, heis3_comm]; exact ⟨rfl, rfl⟩
  | one => rw [map_one]; exact ⟨rfl, rfl⟩
  | mul u v _ _ hu hv =>
    rw [map_mul]
    exact ⟨by change (f u).x + (f v).x = 0; omega, by change (f u).y + (f v).y = 0; omega⟩
  | inv u _ hu =>
    rw [map_inv]
    exact ⟨by change -(f u).x = 0; omega, by change -(f u).y = 0; omega⟩

private lemma heis3_gamma3_eq_one {k : ℕ} (f : FreeGroup (Fin k) →* Heis3)
    {t : FreeGroup (Fin k)} (ht : t ∈ gamma3 (FreeGroup (Fin k))) : f t = 1 := by
  induction ht using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, b, -, rfl⟩
    rw [map_comm, heis3_comm]
    obtain ⟨hx, hy'⟩ := heis3_gamma2_xy f ha
    exact heis3_ext rfl rfl (by change _ = 0; rw [hx, hy']; ring)
  | one => exact map_one f
  | mul u v _ _ hu hv => rw [map_mul, hu, hv, mul_one]
  | inv u _ hu => rw [map_inv, hu, inv_one]

private def abVec {k : ℕ} (w : FreeGroup (Fin k)) : Fin k → ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun i : Fin k => Multiplicative.ofAdd (Pi.single i (1 : ℤ))) w)

private lemma abVec_of {k : ℕ} (i : Fin k) : abVec (FreeGroup.of i) = Pi.single i 1 := by simp [abVec]
private lemma abVec_one {k : ℕ} : abVec (1 : FreeGroup (Fin k)) = 0 := by simp [abVec]
private lemma abVec_mul {k : ℕ} (u v : FreeGroup (Fin k)) : abVec (u * v) = abVec u + abVec v := by simp [abVec]
private lemma abVec_inv {k : ℕ} (u : FreeGroup (Fin k)) : abVec u⁻¹ = -abVec u := by simp [abVec]
private lemma abVec_zpow {k : ℕ} (u : FreeGroup (Fin k)) (m : ℤ) : abVec (u ^ m) = m • abVec u := by simp [abVec]

private lemma thetaHeis_xy {k : ℕ} (w : FreeGroup (Fin k)) {r s : Fin k} (hrs : r ≠ s) :
    (thetaHeis r s w).x = abVec w r ∧ (thetaHeis r s w).y = abVec w s := by
  induction w using FreeGroup.induction_on with
  | one => simp only [thetaHeis, map_one, abVec_one, Pi.zero_apply]; exact ⟨rfl, rfl⟩
  | of i =>
    simp only [thetaHeis, FreeGroup.lift_apply_of, abVec_of, Pi.single_apply]
    by_cases hir : i = r
    · subst hir; rw [if_pos rfl, if_pos rfl, if_neg hrs.symm]; exact ⟨rfl, rfl⟩
    · by_cases his : i = s
      · subst his; rw [if_neg hir, if_pos rfl, if_neg hrs, if_pos rfl]; exact ⟨rfl, rfl⟩
      · rw [if_neg hir, if_neg his, if_neg (Ne.symm hir), if_neg (Ne.symm his)]; exact ⟨rfl, rfl⟩
  | inv_of i =>
    simp only [map_inv, thetaHeis, FreeGroup.lift_apply_of, abVec_inv, abVec_of, Pi.neg_apply,
      Pi.single_apply]
    by_cases hir : i = r
    · subst hir; rw [if_pos rfl, if_pos rfl, if_neg hrs.symm]; exact ⟨rfl, rfl⟩
    · by_cases his : i = s
      · subst his; rw [if_neg hir, if_pos rfl, if_neg hrs, if_pos rfl]; exact ⟨rfl, rfl⟩
      · rw [if_neg hir, if_neg his, if_neg (Ne.symm hir), if_neg (Ne.symm his)]; exact ⟨rfl, rfl⟩
  | mul u v ihu ihv =>
    simp only [map_mul, abVec_mul, Pi.add_apply]
    exact ⟨by change (thetaHeis r s u).x + (thetaHeis r s v).x = _; omega,
      by change (thetaHeis r s u).y + (thetaHeis r s v).y = _; omega⟩

private lemma commMat_one {k : ℕ} : commMat (1 : FreeGroup (Fin k)) = 0 := by
  ext r s; by_cases hrs : r = s <;> simp [commMat, hrs]; rfl

private lemma commMat_mul {k : ℕ} {h₁ h₂ : FreeGroup (Fin k)}
    (hh₁ : h₁ ∈ gamma2 (FreeGroup (Fin k))) :
    commMat (h₁ * h₂) = commMat h₁ + commMat h₂ := by
  ext r s
  by_cases hrs : r = s
  · subst hrs; simp [commMat]
  · simp only [commMat, hrs, ↓reduceIte, Matrix.add_apply]
    change (thetaHeis r s (h₁ * h₂)).z = (thetaHeis r s h₁).z + (thetaHeis r s h₂).z
    rw [map_mul]
    obtain ⟨hx, _⟩ := heis3_gamma2_xy (thetaHeis r s) hh₁
    change (thetaHeis r s h₁).z + (thetaHeis r s h₂).z +
      (thetaHeis r s h₁).x * (thetaHeis r s h₂).y = _
    rw [hx, zero_mul, add_zero]

private lemma commMat_inv {k : ℕ} {h : FreeGroup (Fin k)}
    (hh : h ∈ gamma2 (FreeGroup (Fin k))) : commMat h⁻¹ = -commMat h := by
  have hm := commMat_mul hh (h₂ := h⁻¹)
  rw [mul_inv_cancel, commMat_one] at hm
  exact eq_neg_of_add_eq_zero_right hm.symm

private lemma commMat_zpow {k : ℕ} {h : FreeGroup (Fin k)}
    (hh : h ∈ gamma2 (FreeGroup (Fin k))) (m : ℤ) :
    commMat (h ^ m) = m • commMat h := by
  induction m using Int.induction_on with
  | zero => simp [commMat_one]
  | succ n ih =>
    rw [zpow_add_one, commMat_mul ((gamma2 _).zpow_mem hh _), ih, add_smul, one_smul]
  | pred n ih =>
    rw [zpow_sub_one, commMat_mul ((gamma2 _).zpow_mem hh _), ih, commMat_inv hh,
      sub_smul, one_smul, sub_eq_add_neg]

private lemma commMat_of_gamma3 {k : ℕ} {t : FreeGroup (Fin k)}
    (ht : t ∈ gamma3 (FreeGroup (Fin k))) : commMat t = 0 := by
  ext r s
  by_cases hrs : r = s
  · subst hrs; simp [commMat]
  · simp only [commMat, hrs, ↓reduceIte, Matrix.zero_apply]
    change (thetaHeis r s t).z = 0
    rw [heis3_gamma3_eq_one _ ht]; rfl

private lemma commMat_comm {k : ℕ} (u v : FreeGroup (Fin k)) (r s : Fin k) :
    commMat (comm u v) r s = abVec u r * abVec v s - abVec u s * abVec v r := by
  by_cases hrs : r = s
  · subst hrs; simp [commMat]
  · simp only [commMat, hrs, ↓reduceIte]
    change (thetaHeis r s (comm u v)).z = _
    rw [map_comm, heis3_comm]
    obtain ⟨hux, huy⟩ := thetaHeis_xy u hrs
    obtain ⟨hvx, hvy⟩ := thetaHeis_xy v hrs
    dsimp; rw [hux, huy, hvx, hvy]

private lemma commMat_skew {k : ℕ} {h : FreeGroup (Fin k)}
    (hh : h ∈ gamma2 (FreeGroup (Fin k))) (r s : Fin k) :
    commMat h s r = -commMat h r s := by
  induction hh using Subgroup.closure_induction with
  | mem y hy => rcases hy with ⟨u, -, v, -, rfl⟩; simp [commMat_comm]
  | one => simp [commMat_one]
  | mul u v hu _ ihu ihv => simp [commMat_mul hu, ihu, ihv, add_comm]
  | inv u hu ihu => simp [commMat_inv hu, ihu]

private lemma commMat_diag {k : ℕ} (h : FreeGroup (Fin k)) (r : Fin k) :
    commMat h r r = 0 := by simp [commMat]

private lemma commMat_ofFn {k m : ℕ} (f : Fin m → FreeGroup (Fin k))
    (hf : ∀ i, f i ∈ gamma2 (FreeGroup (Fin k))) :
    commMat (List.ofFn f).prod = ∑ i : Fin m, commMat (f i) := by
  induction m with
  | zero => simp [commMat_one]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, commMat_mul (hf 0), ih (fun i => f i.succ) (fun i => hf i.succ),
      Fin.sum_univ_succ]

private def abMat {k : ℕ} (φ : FreeGroup (Fin k) →* FreeGroup (Fin k)) : Matrix (Fin k) (Fin k) ℤ :=
  fun r s => abVec (φ (FreeGroup.of s)) r

private lemma abVec_map {k : ℕ} (φ : FreeGroup (Fin k) →* FreeGroup (Fin k))
    (w : FreeGroup (Fin k)) (r : Fin k) :
    abVec (φ w) r = ∑ i : Fin k, abMat φ r i * abVec w i := by
  induction w using FreeGroup.induction_on with
  | one => simp [abVec_one]
  | of j => simp [abVec_of, abMat, Pi.single_apply]
  | inv_of j => simp [abVec_inv, abVec_of, abMat, Pi.single_apply]
  | mul u v ihu ihv =>
    simp only [map_mul, abVec_mul, Pi.add_apply, ihu, ihv, mul_add, Finset.sum_add_distrib]

private lemma abMat_comp {k : ℕ} (ψ φ : FreeGroup (Fin k) →* FreeGroup (Fin k)) :
    abMat (ψ.comp φ) = abMat ψ * abMat φ := by
  ext r s
  change abVec (ψ (φ (FreeGroup.of s))) r = ∑ i : Fin k, abMat ψ r i * abMat φ i s
  exact abVec_map ψ (φ (FreeGroup.of s)) r

private lemma commMat_map {k : ℕ} (φ : FreeGroup (Fin k) →* FreeGroup (Fin k))
    {h : FreeGroup (Fin k)} (hh : h ∈ gamma2 (FreeGroup (Fin k))) :
    commMat (φ h) = abMat φ * commMat h * (abMat φ)ᵀ := by
  induction hh using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨u, -, v, -, rfl⟩
    rw [map_comm]
    ext r s
    simp only [commMat_comm, abVec_map, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  | one => simp [commMat_one]
  | mul u v hu _ ihu ihv =>
    rw [map_mul, commMat_mul (map_mem_gamma2 φ hu), commMat_mul hu, ihu, ihv,
      Matrix.mul_add, Matrix.add_mul]
  | inv u hu ihu =>
    rw [map_inv, commMat_inv (map_mem_gamma2 φ hu), commMat_inv hu, ihu,
      Matrix.mul_neg, Matrix.neg_mul]

private lemma abVec_eq_zero_iff_mem_gamma2 {k : ℕ} (w : FreeGroup (Fin k)) :
    abVec w = 0 ↔ w ∈ gamma2 (FreeGroup (Fin k)) := by
  constructor
  · intro hw
    rw [gamma2_eq_commutator]
    let toAb : Multiplicative (Fin k → ℤ) →* Abelianization (FreeGroup (Fin k)) :=
      { toFun := fun v => ∏ i : Fin k, Abelianization.of (FreeGroup.of i) ^ (Multiplicative.toAdd v i)
        map_one' := by simp
        map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }
    have hcomp : toAb.comp (FreeGroup.lift fun i : Fin k => Multiplicative.ofAdd (Pi.single i (1 : ℤ))) =
        Abelianization.of := FreeGroup.ext_hom _ _ fun i => by simp [toAb, Pi.single_apply]
    have h1 : Abelianization.of w = 1 := by
      rw [← hcomp]; simp only [MonoidHom.comp_apply]
      have : FreeGroup.lift (fun i : Fin k => Multiplicative.ofAdd (Pi.single i (1 : ℤ))) w = 1 :=
        Multiplicative.toAdd.injective (by simpa [abVec] using hw)
      rw [this, map_one]
    exact (Abelianization.ker_of _).le h1
  · intro hw
    induction hw using Subgroup.closure_induction with
    | mem y hy => rcases hy with ⟨a, -, b, -, rfl⟩; simp [comm, abVec_mul, abVec_inv]
    | one => exact abVec_one
    | mul u v _ _ hu hv => simp [abVec_mul, hu, hv]
    | inv u _ hu => simp [abVec_inv, hu]

private lemma commMat_eq_implies_div_mem_gamma3 {k : ℕ} {h h' : FreeGroup (Fin k)}
    (hh : h ∈ gamma2 (FreeGroup (Fin k))) (hh' : h' ∈ gamma2 (FreeGroup (Fin k)))
    (hM : commMat h = commMat h') : h'⁻¹ * h ∈ gamma3 (FreeGroup (Fin k)) := by
  haveI : (gamma3 (FreeGroup (Fin k))).Normal := gamma3_is_normal _
  haveI : ((gamma3 (FreeGroup (Fin k))).subgroupOf (gamma2 (FreeGroup (Fin k)))).Normal :=
    Subgroup.normal_subgroupOf
  let F := FreeGroup (Fin k)
  let mkW : gamma2 F →* WQuot F := QuotientGroup.mk' ((gamma3 F).subgroupOf (gamma2 F))
  let pairW (i j : Fin k) : WQuot F := mkW ⟨comm (FreeGroup.of i) (FreeGroup.of j), comm_mem_g2 _ _⟩
  have hmkW_comm : ∀ a b : F, mkW ⟨comm a b, comm_mem_g2 a b⟩ =
      ∏ i : Fin k, ∏ j : Fin k, pairW i j ^ (abVec a i * abVec b j) := by
    let Q3 := F ⧸ gamma3 F
    let mk3 : F →* Q3 := QuotientGroup.mk' (gamma3 F)
    have hcent : ∀ x ∈ gamma2 F, ∀ q : Q3, mk3 x * q = q * mk3 x := by
      intro x hx q
      refine Quotient.inductionOn' q fun g => ?_
      change QuotientGroup.mk (x * g) = QuotientGroup.mk (g * x)
      rw [QuotientGroup.eq]
      have : (x * g)⁻¹ * (g * x) = (comm x g)⁻¹ := by simp [comm]; group
      rw [this]; exact (gamma3 F).inv_mem (comm_mem_g3 hx g)
    have hinj : ∀ x y : gamma2 F, mk3 x.1 = mk3 y.1 → mkW x = mkW y := by
      intro x y hxy
      change QuotientGroup.mk x = QuotientGroup.mk y
      rw [QuotientGroup.eq]
      change x.1⁻¹ * y.1 ∈ gamma3 F
      exact QuotientGroup.eq.mp hxy
    have hmul_l : ∀ u v b : F, mkW ⟨comm (u * v) b, comm_mem_g2 _ _⟩ =
        mkW ⟨comm u b, comm_mem_g2 _ _⟩ * mkW ⟨comm v b, comm_mem_g2 _ _⟩ := by
      intro u v b; rw [← map_mul]; apply hinj
      change mk3 (comm (u * v) b) = mk3 (comm u b * comm v b)
      rw [comm_mul_left_exact, map_mul, map_mul, map_mul, map_mul, map_inv,
        ← hcent _ (comm_mem_g2 u b) (mk3 v)⁻¹]
      group
    have hmul_r : ∀ a u v : F, mkW ⟨comm a (u * v), comm_mem_g2 _ _⟩ =
        mkW ⟨comm a u, comm_mem_g2 _ _⟩ * mkW ⟨comm a v, comm_mem_g2 _ _⟩ := by
      intro a u v; rw [← map_mul]; apply hinj
      change mk3 (comm a (u * v)) = mk3 (comm a u * comm a v)
      rw [comm_mul_right_exact, map_mul, map_mul, map_mul, map_mul, map_inv,
        ← hcent _ (comm_mem_g2 a u) (mk3 v)⁻¹]
      have h1 : mk3 (comm a u) * (mk3 v)⁻¹ * mk3 v = mk3 (comm a u) := by group
      rw [h1, hcent _ (comm_mem_g2 a v) (mk3 (comm a u))]
    intro a b
    let g_a : F →* WQuot F :=
      { toFun := fun b' => mkW ⟨comm a b', comm_mem_g2 _ _⟩
        map_one' := by
          apply hinj; change mk3 (comm a 1) = mk3 1; rw [comm_one_right]
        map_mul' := hmul_r a }
    let r_a : F →* WQuot F :=
      { toFun := fun b' => ∏ i : Fin k, ∏ j : Fin k, pairW i j ^ (abVec a i * abVec b' j)
        map_one' := by
          change (∏ i : Fin k, ∏ j : Fin k, pairW i j ^ (abVec a i * abVec (1 : FreeGroup (Fin k)) j)) = 1
          simp [abVec_one]
        map_mul' := fun u v => by
          have hm : ∀ j : Fin k, abVec ((u : FreeGroup (Fin k)) * (v : FreeGroup (Fin k))) j =
              abVec u j + abVec v j := fun j => congrFun (abVec_mul u v) j
          change (∏ i : Fin k, ∏ j : Fin k,
              pairW i j ^ (abVec a i * abVec ((u : FreeGroup (Fin k)) * (v : FreeGroup (Fin k))) j)) =
            (∏ i : Fin k, ∏ j : Fin k, pairW i j ^ (abVec a i * abVec u j)) *
            (∏ i : Fin k, ∏ j : Fin k, pairW i j ^ (abVec a i * abVec v j))
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hm j, mul_add, zpow_add] }
    have hgr : g_a = r_a := by
      apply FreeGroup.ext_hom; intro j0
      let g2 : F →* WQuot F :=
        { toFun := fun a' => mkW ⟨comm a' (FreeGroup.of j0), comm_mem_g2 _ _⟩
          map_one' := by apply hinj; change mk3 (comm 1 _) = mk3 1; rw [comm_one_left]
          map_mul' := fun u v => hmul_l u v (FreeGroup.of j0) }
      let r2 : F →* WQuot F :=
        { toFun := fun a' => ∏ i : Fin k, pairW i j0 ^ abVec a' i
          map_one' := by
            change (∏ i : Fin k, pairW i j0 ^ abVec (1 : FreeGroup (Fin k)) i) = 1
            simp [abVec_one]
          map_mul' := fun u v => by
            have hm : ∀ i : Fin k, abVec ((u : FreeGroup (Fin k)) * (v : FreeGroup (Fin k))) i =
                abVec u i + abVec v i := fun i => congrFun (abVec_mul u v) i
            change (∏ i : Fin k, pairW i j0 ^ abVec ((u : FreeGroup (Fin k)) * (v : FreeGroup (Fin k))) i) =
              (∏ i : Fin k, pairW i j0 ^ abVec u i) * (∏ i : Fin k, pairW i j0 ^ abVec v i)
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hm i, zpow_add] }
      have hgr2 : g2 = r2 := FreeGroup.ext_hom _ _ fun i0 => by
        change pairW i0 j0 = ∏ i : Fin k, pairW i j0 ^ abVec (FreeGroup.of i0) i
        rw [Finset.prod_eq_single i0]
        · simp [abVec_of]
        · intro i _ hi; simp [abVec_of, Pi.single_apply, hi]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      have hr : r_a (FreeGroup.of j0) = r2 a := by
        change (∏ i : Fin k, ∏ j : Fin k, pairW i j ^ (abVec a i * abVec (FreeGroup.of j0) j)) =
          ∏ i : Fin k, pairW i j0 ^ abVec a i
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_eq_single j0]
        · simp [abVec_of]
        · intro j _ hj; simp [abVec_of, Pi.single_apply, hj]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      change g2 a = r_a (FreeGroup.of j0)
      rw [hr]
      exact congrArg (fun f => f a) hgr2
    exact congrArg (fun f => f b) hgr
  have hpair_skew : ∀ i j : Fin k, pairW j i = (pairW i j)⁻¹ := by
    intro i j
    simp only [pairW, ← map_inv]
    exact congrArg mkW (Subtype.ext (comm_swap _ _))
  have hpair_self : ∀ i : Fin k, pairW i i = 1 := by
    intro i
    have h1 : (⟨comm (FreeGroup.of i) (FreeGroup.of i), comm_mem_g2 _ _⟩ : gamma2 F) = 1 :=
      Subtype.ext (comm_self_eq_one _)
    change mkW ⟨comm (FreeGroup.of i) (FreeGroup.of i), comm_mem_g2 _ _⟩ = 1
    rw [h1, map_one]
  let toW (M : Matrix (Fin k) (Fin k) ℤ) : WQuot F :=
    ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), pairW i j ^ M i j
  have htoW_add : ∀ M₁ M₂, toW (M₁ + M₂) = toW M₁ * toW M₂ := by
    intro M₁ M₂; simp [toW, zpow_add, Finset.prod_mul_distrib]
  have htoW_zero : toW 0 = 1 := by simp [toW]
  have htoW_eq : ∀ z : gamma2 F, mkW z = toW (commMat z.1) := by
    rintro ⟨z, hz⟩
    induction hz using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, -, b, -, rfl⟩
      rw [hmkW_comm]
      -- Split Fin k × Fin k into i < j, i = j, j < i
      have hsplit : ∀ f : Fin k → Fin k → WQuot F,
          (∏ i : Fin k, ∏ j : Fin k, f i j) =
          (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => i < j), f i j) *
          (∏ i : Fin k, f i i) *
          (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
        intro f
        have hi : ∀ i : Fin k, (∏ j : Fin k, f i j) =
            (∏ j ∈ Finset.univ.filter (fun j => i < j), f i j) * f i i *
            (∏ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
          intro i
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => i < j)]
          have hrest : Finset.univ.filter (fun j : Fin k => ¬ i < j) =
              insert i (Finset.univ.filter (fun j : Fin k => j < i)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
          rw [hrest, Finset.prod_insert (by simp), mul_assoc]
        simp_rw [hi, Finset.prod_mul_distrib]
      rw [hsplit]
      have hdiag : (∏ i : Fin k, pairW i i ^ (abVec a i * abVec b i)) = 1 :=
        Finset.prod_eq_one fun i _ => by rw [hpair_self, one_zpow]
      rw [hdiag, mul_one]
      have hlow : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => j < i),
            pairW i j ^ (abVec a i * abVec b j)) =
          (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => i < j),
            pairW i j ^ (-(abVec a j * abVec b i))) := by
        calc (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => j < i),
                pairW i j ^ (abVec a i * abVec b j))
            = ∏ p ∈ (Finset.univ : Finset (Fin k)).sigma (fun i => Finset.univ.filter (fun j : Fin k => j < i)),
                pairW p.1 p.2 ^ (abVec a p.1 * abVec b p.2) := by
                symm; exact Finset.prod_sigma _ _ _
          _ = ∏ p ∈ (Finset.univ : Finset (Fin k)).sigma (fun i => Finset.univ.filter (fun j : Fin k => i < j)),
                pairW p.1 p.2 ^ (-(abVec a p.2 * abVec b p.1)) := by
              refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
              · rintro ⟨i, j⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
                exact hp
              · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
              · rintro ⟨i, j⟩ hp
                refine ⟨⟨j, i⟩, ?_, rfl⟩
                simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
                exact hp
              · rintro ⟨i, j⟩ _; dsimp only; rw [hpair_skew, zpow_neg, inv_zpow]
          _ = ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => i < j),
                pairW i j ^ (-(abVec a j * abVec b i)) := Finset.prod_sigma _ _ _
      rw [hlow]
      dsimp only [toW]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_add, commMat_comm, sub_eq_add_neg]
    | one =>
      change mkW 1 = toW (commMat (1 : F))
      rw [map_one, commMat_one, htoW_zero]
    | mul u v hu hv ihu ihv =>
      change mkW ((⟨u, hu⟩ : gamma2 F) * ⟨v, hv⟩) = toW (commMat (u * v))
      rw [map_mul, ihu, ihv, commMat_mul hu, htoW_add]
    | inv u hu ihu =>
      change mkW (⟨u, hu⟩ : gamma2 F)⁻¹ = toW (commMat u⁻¹)
      rw [map_inv, ihu, commMat_inv hu]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← htoW_add, neg_add_cancel, htoW_zero]
  have heq : mkW ⟨h', hh'⟩ = mkW ⟨h, hh⟩ := by rw [htoW_eq, htoW_eq, hM]
  have hsub : (⟨h', hh'⟩ : gamma2 F)⁻¹ * ⟨h, hh⟩ ∈ (gamma3 F).subgroupOf (gamma2 F) :=
    QuotientGroup.eq.mp heq
  exact hsub

/-! ### Elementary Nielsen Automorphisms and Step 1 -/

private def nielsenInv {k : ℕ} (i : Fin k) : FreeGroup (Fin k) ≃* FreeGroup (Fin k) :=
  let f := FreeGroup.lift fun j : Fin k => if j = i then (FreeGroup.of j)⁻¹ else FreeGroup.of j
  { toFun := f
    invFun := f
    map_mul' := f.map_mul
    left_inv := fun w => by
      have : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun j => by
        by_cases hj : j = i <;> simp [f, hj]
      exact congrArg (fun g => g w) this
    right_inv := fun w => by
      have : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun j => by
        by_cases hj : j = i <;> simp [f, hj]
      exact congrArg (fun g => g w) this }

private def nielsenPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : FreeGroup (Fin k) ≃* FreeGroup (Fin k) :=
  FreeGroup.freeGroupCongr σ

private def nielsenShear {k : ℕ} (s r : Fin k) (hsr : s ≠ r) (m : ℤ) :
    FreeGroup (Fin k) ≃* FreeGroup (Fin k) :=
  let mk (c : ℤ) := FreeGroup.lift fun j : Fin k =>
    if j = s then FreeGroup.of s * FreeGroup.of r ^ c else FreeGroup.of j
  { toFun := mk m
    invFun := mk (-m)
    map_mul' := (mk m).map_mul
    left_inv := fun w => by
      have : (mk (-m)).comp (mk m) = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun j => by
        by_cases hj : j = s
        · subst hj; simp [mk, hsr.symm, mul_assoc, ← zpow_add]
        · simp [mk, hj]
      exact congrArg (fun g => g w) this
    right_inv := fun w => by
      have : (mk m).comp (mk (-m)) = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun j => by
        by_cases hj : j = s
        · subst hj; simp [mk, hsr.symm, mul_assoc, ← zpow_add]
        · simp [mk, hj]
      exact congrArg (fun g => g w) this }

private lemma abVec_nielsenShear {k : ℕ} (s r : Fin k) (hsr : s ≠ r) (m : ℤ)
    (w : FreeGroup (Fin k)) (t : Fin k) :
    abVec (nielsenShear s r hsr m w) t = abVec w t + if t = r then m * abVec w s else 0 := by
  change abVec ((nielsenShear s r hsr m).toMonoidHom w) t = _
  rw [abVec_map]
  have hcol : ∀ i : Fin k, abMat (nielsenShear s r hsr m).toMonoidHom t i =
      (if t = i then 1 else 0) + (if t = r ∧ i = s then m else 0) := by
    intro i
    simp only [abMat, MulEquiv.coe_toMonoidHom, nielsenShear, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      FreeGroup.lift_apply_of]
    by_cases his : i = s
    · subst his
      simp only [↓reduceIte, abVec_mul, abVec_of, abVec_zpow, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_one, and_true]
      by_cases hts : t = i <;> by_cases htr : t = r <;> simp [hts, htr, eq_comm]
    · simp only [his, ↓reduceIte, abVec_of, Pi.single_apply, and_false, add_zero, eq_comm]
  simp_rw [hcol, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp
  · by_cases htr : t = r <;> simp [htr]

private lemma abMat_nielsenShear {k : ℕ} (s r : Fin k) (hsr : s ≠ r) (m : ℤ) (a b : Fin k) :
    abMat (nielsenShear s r hsr m).toMonoidHom a b =
      (if a = b then 1 else 0) + (if a = r ∧ b = s then m else 0) := by
  simp only [abMat, MulEquiv.coe_toMonoidHom, nielsenShear, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    FreeGroup.lift_apply_of]
  by_cases hbs : b = s
  · subst hbs
    simp only [↓reduceIte, abVec_mul, abVec_of, abVec_zpow, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_one, and_true]
    by_cases has : a = b <;> by_cases har : a = r <;> simp [has, har, eq_comm]
  · simp [hbs, abVec_of, Pi.single_apply, eq_comm]

private lemma step1_reduce {k : ℕ} (hk : 1 ≤ k) (w : FreeGroup (Fin k)) :
    ∃ (φ : FreeGroup (Fin k) ≃* FreeGroup (Fin k)) (n : ℤ),
      0 ≤ n ∧ ∀ i : Fin k, abVec (φ w) i = if i = ⟨0, hk⟩ then n else 0 := by
  suffices h : ∀ (M : ℕ) (w : FreeGroup (Fin k)), (∑ i : Fin k, (abVec w i).natAbs) = M →
      ∃ φ : FreeGroup (Fin k) ≃* FreeGroup (Fin k),
        ∃ i₀ : Fin k, ∀ i : Fin k, i ≠ i₀ → abVec (φ w) i = 0 by
    obtain ⟨φ₀, i₀, hi₀⟩ := h _ w rfl
    let z0 : Fin k := ⟨0, hk⟩
    let φ₁ := φ₀.trans (nielsenPerm (Equiv.swap z0 i₀))
    have hφ₁ : ∀ i : Fin k, abVec (φ₁ w) i = abVec (φ₀ w) (Equiv.swap z0 i₀ i) := by
      intro i
      change abVec ((nielsenPerm (Equiv.swap z0 i₀)).toMonoidHom (φ₀ w)) i = _
      rw [abVec_map]
      have hcol : ∀ j, abMat (nielsenPerm (Equiv.swap z0 i₀)).toMonoidHom i j =
          if Equiv.swap z0 i₀ j = i then 1 else 0 := by
        intro j
        simp [abMat, nielsenPerm, abVec_of, Pi.single_apply, eq_comm]
      simp_rw [hcol, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (Equiv.swap z0 i₀ i)]
      · simp
      · intro j _ hj; rw [if_neg]; intro heq; apply hj; rw [← heq, Equiv.swap_apply_self]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have honly0 : ∀ i : Fin k, i ≠ z0 → abVec (φ₁ w) i = 0 := by
      intro i hi; rw [hφ₁]; apply hi₀
      intro heq; apply hi
      have := congrArg (Equiv.swap z0 i₀) heq; simpa using this
    by_cases hneg : 0 ≤ abVec (φ₁ w) z0
    · refine ⟨φ₁, abVec (φ₁ w) z0, hneg, fun i => ?_⟩
      by_cases hi : i = z0
      · subst hi; simp [z0]
      · simp [z0, hi, honly0 i hi]
    · let φ₂ := φ₁.trans (nielsenInv z0)
      have hφ₂ : ∀ i : Fin k, abVec (φ₂ w) i = if i = z0 then -abVec (φ₁ w) z0 else abVec (φ₁ w) i := by
        intro i
        change abVec ((nielsenInv z0).toMonoidHom (φ₁ w)) i = _
        rw [abVec_map]
        have hcol : ∀ j, abMat (nielsenInv z0).toMonoidHom i j =
            if j = i then (if i = z0 then -1 else 1) else 0 := by
          intro j
          simp only [abMat, MulEquiv.coe_toMonoidHom, nielsenInv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
            FreeGroup.lift_apply_of]
          by_cases hj : j = z0
          · subst hj; by_cases hji : z0 = i
            · subst hji; simp [abVec_inv, abVec_of]
            · simp [hji, Ne.symm hji, abVec_inv, abVec_of, Pi.single_apply]
          · by_cases hji : j = i
            · subst hji; simp [hj, abVec_of]
            · simp [hj, hji, Ne.symm hji, abVec_of, Pi.single_apply]
        simp_rw [hcol]
        rw [Finset.sum_eq_single i]
        · by_cases hi : i = z0 <;> simp [hi]
        · intro j _ hj; simp [hj]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      refine ⟨φ₂, -abVec (φ₁ w) z0, by omega, fun i => ?_⟩
      rw [hφ₂]
      by_cases hi : i = z0
      · simp [z0, hi]
      · simp [z0, hi, honly0 i hi]
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro w hM
    let nz := Finset.univ.filter fun i : Fin k => abVec w i ≠ 0
    by_cases hcard : nz.card ≤ 1
    · rcases eq_or_ne nz.card 0 with h0 | hne
      · refine ⟨MulEquiv.refl _, ⟨0, hk⟩, fun i _ => ?_⟩
        simp only [MulEquiv.refl_apply]
        by_contra hne'
        have : i ∈ nz := by simp [nz, hne']
        have := Finset.card_pos.mpr ⟨i, this⟩; omega
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : nz.card = 1)
        refine ⟨MulEquiv.refl _, i₀, fun i hi => ?_⟩
        simp only [MulEquiv.refl_apply]
        by_contra hne'
        have : i ∈ nz := by simp [nz, hne']
        rw [hi₀, Finset.mem_singleton] at this; exact hi this
    · have hne : nz.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, him, hmin⟩ := Finset.exists_min_image nz (fun l => (abVec w l).natAbs) hne
      have hi_nz : abVec w i ≠ 0 := (Finset.mem_filter.mp him).2
      have hne2 : (nz.erase i).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_erase_of_mem him
        rw [hemp, Finset.card_empty] at this; omega
      obtain ⟨j, hjm⟩ := hne2
      have hji : j ≠ i := (Finset.mem_erase.mp hjm).1
      have hj_nz : abVec w j ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hjm).2).2
      have hle : (abVec w i).natAbs ≤ (abVec w j).natAbs := hmin j (Finset.mem_erase.mp hjm).2
      let q0 := abVec w j / abVec w i
      let ψ := nielsenShear i j hji.symm (-q0)
      have hrem : abVec (ψ w) j = abVec w j % abVec w i := by
        rw [abVec_nielsenShear, if_pos rfl]
        have := Int.emod_add_mul_ediv (abVec w j) (abVec w i)
        linarith
      have hlt : (abVec (ψ w) j).natAbs < (abVec w j).natAbs := by
        rw [hrem]
        have h1 : 0 ≤ abVec w j % abVec w i := Int.emod_nonneg _ hi_nz
        have h2 : abVec w j % abVec w i < |abVec w i| := Int.emod_lt_abs _ hi_nz
        rw [Int.abs_eq_natAbs] at h2
        omega
      have hsum_lt : (∑ l : Fin k, (abVec (ψ w) l).natAbs) < M := by
        rw [← hM]
        apply Finset.sum_lt_sum
        · intro l _
          by_cases hlj : l = j
          · subst hlj; exact le_of_lt hlt
          · rw [abVec_nielsenShear, if_neg hlj, add_zero]
        · exact ⟨j, Finset.mem_univ j, hlt⟩
      obtain ⟨φ', i₀, hi₀⟩ := ih _ hsum_lt (ψ w) rfl
      exact ⟨ψ.trans φ', i₀, hi₀⟩

/-! ### Step 3: Alternating Smith Normal Form via Elementary Operations -/

private inductive ElemOp (m : ℕ) where
  | swap (a b : Fin m) : ElemOp m
  | shear (r s : Fin m) (hrs : r ≠ s) (c : ℤ) : ElemOp m

private def ElemOp.mat {m : ℕ} : ElemOp m → Matrix (Fin m) (Fin m) ℤ
  | .swap a b => fun i j => if i = Equiv.swap a b j then 1 else 0
  | .shear r s _ c => fun i j => (if i = j then 1 else 0) + (if i = r ∧ j = s then c else 0)

private def ElemOp.lift {m : ℕ} : ElemOp m → FreeGroup (Fin (m + 1)) ≃* FreeGroup (Fin (m + 1))
  | .swap a b => nielsenPerm (Equiv.swap a.succ b.succ)
  | .shear r s hrs c => nielsenShear s.succ r.succ (fun h => hrs (Fin.succ_injective _ h).symm) c

private lemma ElemOp.lift_zero {m : ℕ} (op : ElemOp m) :
    op.lift (FreeGroup.of 0) = FreeGroup.of 0 := by
  cases op with
  | swap a b =>
    simp [ElemOp.lift, nielsenPerm, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
      (Fin.succ_ne_zero _).symm]
  | shear r s hrs c =>
    simp [ElemOp.lift, nielsenShear, (Fin.succ_ne_zero _).symm]

private lemma ElemOp.abMat_lift {m : ℕ} (op : ElemOp m) :
    (∀ i, abMat op.lift.toMonoidHom 0 i = if i = 0 then 1 else 0) ∧
    (∀ i, abMat op.lift.toMonoidHom i 0 = if i = 0 then 1 else 0) ∧
    (∀ i j : Fin m, abMat op.lift.toMonoidHom i.succ j.succ = op.mat i j) := by
  cases op with
  | swap a b =>
    have h : ∀ x y : Fin (m + 1), abMat (nielsenPerm (Equiv.swap a.succ b.succ)).toMonoidHom x y =
        if x = Equiv.swap a.succ b.succ y then 1 else 0 := by
      intro x y; simp [abMat, nielsenPerm, abVec_of, Pi.single_apply, eq_comm]
    refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · rw [ElemOp.lift, h]; by_cases hi : i = 0
      · subst hi; simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        have hsw : Equiv.swap a.succ b.succ j.succ = (Equiv.swap a b j).succ := by
          by_cases hja : j = a
          · subst hja; simp
          · by_cases hjb : j = b
            · subst hjb; simp
            · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hja (Fin.succ_injective _ h))
                (fun h => hjb (Fin.succ_injective _ h)),
                Equiv.swap_apply_of_ne_of_ne hja hjb]
        rw [hsw, if_neg (Fin.succ_ne_zero _).symm, if_neg (Fin.succ_ne_zero _)]
    · rw [ElemOp.lift, h]; simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
    · rw [ElemOp.lift, h]; dsimp [ElemOp.mat]
      have hsw : Equiv.swap a.succ b.succ j.succ = (Equiv.swap a b j).succ := by
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hja (Fin.succ_injective _ h))
              (fun h => hjb (Fin.succ_injective _ h)),
              Equiv.swap_apply_of_ne_of_ne hja hjb]
      simp only [hsw, Fin.succ_inj]
  | shear r s hrs c =>
    refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · rw [ElemOp.lift, abMat_nielsenShear]
      simp [(Fin.succ_ne_zero _).symm, eq_comm]
    · rw [ElemOp.lift, abMat_nielsenShear]
      simp [(Fin.succ_ne_zero _).symm]
    · rw [ElemOp.lift, abMat_nielsenShear]
      simp [ElemOp.mat, Fin.succ_inj]

private def opsMat {m : ℕ} : List (ElemOp m) → Matrix (Fin m) (Fin m) ℤ
  | [] => 1
  | op :: rest => op.mat * opsMat rest

private def opsLift {m : ℕ} : List (ElemOp m) → FreeGroup (Fin (m + 1)) ≃* FreeGroup (Fin (m + 1))
  | [] => MulEquiv.refl _
  | op :: rest => (opsLift rest).trans op.lift

private lemma opsMat_append {m : ℕ} (l₁ l₂ : List (ElemOp m)) :
    opsMat (l₁ ++ l₂) = opsMat l₁ * opsMat l₂ := by
  induction l₁ with
  | nil => simp [opsMat]
  | cons op rest ih => simp [opsMat, ih, Matrix.mul_assoc]

private lemma opsLift_zero {m : ℕ} (ops : List (ElemOp m)) :
    opsLift ops (FreeGroup.of 0) = FreeGroup.of 0 := by
  induction ops with
  | nil => rfl
  | cons op rest ih => simp [opsLift, ih, op.lift_zero]

private lemma opsLift_abMat {m : ℕ} (ops : List (ElemOp m)) :
    (∀ i, abMat (opsLift ops).toMonoidHom 0 i = if i = 0 then 1 else 0) ∧
    (∀ i, abMat (opsLift ops).toMonoidHom i 0 = if i = 0 then 1 else 0) ∧
    (∀ i j : Fin m, abMat (opsLift ops).toMonoidHom i.succ j.succ = opsMat ops i j) := by
  induction ops with
  | nil =>
    refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · simp [opsLift, abMat, abVec_of, Pi.single_apply, eq_comm]
    · simp [opsLift, abMat, abVec_of, Pi.single_apply]
    · by_cases hij : i = j <;>
        simp [opsLift, opsMat, abMat, abVec_of, Pi.single_apply, Matrix.one_apply, hij, Fin.succ_inj]
  | cons op rest ih =>
    obtain ⟨h0r, hr0, hrr⟩ := ih
    obtain ⟨h0o, ho0, hoo⟩ := op.abMat_lift
    have hcomp : abMat (opsLift (op :: rest)).toMonoidHom =
        abMat op.lift.toMonoidHom * abMat (opsLift rest).toMonoidHom := by
      have h1 : (opsLift (op :: rest)).toMonoidHom =
          op.lift.toMonoidHom.comp (opsLift rest).toMonoidHom := rfl
      rw [h1, abMat_comp]
    rw [hcomp]
    refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · simp only [Matrix.mul_apply, h0o, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, h0r]
    · simp only [Matrix.mul_apply, hr0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ho0]
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, ho0, Fin.succ_ne_zero, ↓reduceIte, zero_mul,
        zero_add, hoo, hrr, opsMat]

private lemma shear_conj_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hdiag : ∀ i, B i i = 0) (r s : Fin m) (hrs : r ≠ s) (c : ℤ) (i j : Fin m) :
    ((ElemOp.shear r s hrs c).mat * B * (ElemOp.shear r s hrs c).matᵀ) i j =
      B i j + (if i = r then c * B s j else 0) + (if j = r then c * B i s else 0) := by
  have h1 : ∀ x y, ((ElemOp.shear r s hrs c).mat * B) x y =
      B x y + (if x = r then c * B s y else 0) := by
    intro x y
    rw [Matrix.mul_apply]
    simp only [ElemOp.mat, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp
    · by_cases hxr : x = r <;> simp [hxr]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, h1]
  dsimp only [ElemOp.mat]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have ha : ∑ x : Fin m, (B i x + if i = r then c * B s x else 0) * (if j = x then 1 else 0) =
      B i j + if i = r then c * B s j else 0 := by simp
  have hb : ∑ x : Fin m, (B i x + if i = r then c * B s x else 0) * (if j = r ∧ x = s then c else 0) =
      if j = r then c * B i s else 0 := by
    by_cases hjr : j = r
    · subst hjr; simp [hdiag s, mul_comm]
    · simp [hjr]
  rw [ha, hb]

private lemma swap_conj_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (a b i j : Fin m) :
    ((ElemOp.swap a b).mat * B * (ElemOp.swap a b).matᵀ) i j =
      B (Equiv.swap a b i) (Equiv.swap a b j) := by
  have h1 : ∀ x y, ((ElemOp.swap a b).mat * B) x y = B (Equiv.swap a b x) y := by
    intro x y
    rw [Matrix.mul_apply]
    simp only [ElemOp.mat]
    rw [Finset.sum_eq_single (Equiv.swap a b x)]
    · simp
    · intro k _ hk
      rw [if_neg (fun heq => hk (by rw [heq, Equiv.swap_apply_self])), zero_mul]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, h1]
  dsimp only [ElemOp.mat]
  rw [Finset.sum_eq_single (Equiv.swap a b j)]
  · simp
  · intro k _ hk
    rw [if_neg (fun heq => hk (by rw [heq, Equiv.swap_apply_self])), mul_zero]
  · intro ha; exact absurd (Finset.mem_univ _) ha

private lemma conj_skew {m : ℕ} (U B : Matrix (Fin m) (Fin m) ℤ)
    (hdiag : ∀ i, B i i = 0) (hskew : ∀ i j, B j i = -B i j) :
    (∀ i, (U * B * Uᵀ) i i = 0) ∧ (∀ i j, (U * B * Uᵀ) j i = -(U * B * Uᵀ) i j) := by
  have hs : ∀ i j, (U * B * Uᵀ) j i = -(U * B * Uᵀ) i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hskew b a]; ring
  exact ⟨fun i => by have := hs i i; omega, hs⟩

private lemma alt_smith_ops : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ),
    (∀ i, A i i = 0) → (∀ i j, A j i = -A i j) →
    ∃ (ops : List (ElemOp m)) (q : ℕ) (e : Fin q → ℤ),
      2 * q ≤ m ∧ (∀ i, 0 < e i) ∧ (∀ i j : Fin q, i.val ≤ j.val → e i ∣ e j) ∧
      opsMat ops * A * (opsMat ops)ᵀ = altBlockMat m q e := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A hdiag hskew
    by_cases hzero : ∀ i j, A i j = 0
    · refine ⟨[], 0, Fin.elim0, by omega, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      ext i j; simp [opsMat, altBlockMat, hzero]
    · push_neg at hzero
      obtain ⟨r₁, s₁, hrs₁⟩ := hzero
      have hne : r₁ ≠ s₁ := fun h => hrs₁ (h ▸ hdiag r₁)
      have hm2 : 2 ≤ m := by
        by_contra hlt; apply hne; apply Fin.ext; omega
      let S : Set ℕ := {d | 0 < d ∧ ∃ (ops : List (ElemOp m)) (r s : Fin m),
        (opsMat ops * A * (opsMat ops)ᵀ) r s = (d : ℤ)}
      have hSne : S.Nonempty := by
        by_cases hpos : 0 < A r₁ s₁
        · exact ⟨(A r₁ s₁).toNat, by omega, [], r₁, s₁, by simp [opsMat]; omega⟩
        · have : 0 < A s₁ r₁ := by rw [hskew]; omega
          exact ⟨(A s₁ r₁).toNat, by omega, [], s₁, r₁, by simp [opsMat]; omega⟩
      classical
      let e₁ := Nat.find hSne
      obtain ⟨he₁_pos, ops₀, r₀, s₀, hB0_eq⟩ := Nat.find_spec hSne
      have he₁_pos' : (0 : ℤ) < (e₁ : ℤ) := Nat.cast_pos.mpr he₁_pos
      have he₁_ne : (e₁ : ℤ) ≠ 0 := ne_of_gt he₁_pos'
      have he₁_min : ∀ (ops : List (ElemOp m)) (r s : Fin m),
          let v := (opsMat ops * A * (opsMat ops)ᵀ) r s
          0 < v → (e₁ : ℤ) ≤ v := by
        intro ops r s v hv
        have hmem : v.toNat ∈ S := ⟨by omega, ops, r, s, by omega⟩
        have hle : e₁ ≤ v.toNat := Nat.find_min' hSne hmem
        omega
      let z0 : Fin m := ⟨0, by omega⟩
      let z1 : Fin m := ⟨1, by omega⟩
      have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
      let B0 := opsMat ops₀ * A * (opsMat ops₀)ᵀ
      have hB0_eq' : B0 r₀ s₀ = (e₁ : ℤ) := hB0_eq
      have hB0d : ∀ i, B0 i i = 0 := (conj_skew (opsMat ops₀) A hdiag hskew).1
      have hB0s : ∀ i j, B0 j i = -B0 i j := (conj_skew (opsMat ops₀) A hdiag hskew).2
      have hr0s0 : r₀ ≠ s₀ := fun h => he₁_ne.symm (by rwa [h, hB0d] at hB0_eq')
      -- Move (r₀, s₀) to (z0, z1)
      let ops_sw : List (ElemOp m) :=
        if r₀ = z1 ∧ s₀ = z0 then [ElemOp.swap z0 z1]
        else if s₀ = z0 then [ElemOp.swap z0 z1, ElemOp.swap z1 r₀]
        else [ElemOp.swap z1 s₀, ElemOp.swap z0 r₀]
      let ops1 := ops_sw ++ ops₀
      let B1 := opsMat ops1 * A * (opsMat ops1)ᵀ
      have hB1_01 : B1 z0 z1 = (e₁ : ℤ) := by
        have hrew : B1 = opsMat ops_sw * B0 * (opsMat ops_sw)ᵀ := by
          simp only [B1, B0, ops1, opsMat_append, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hrew]
        dsimp only [ops_sw]
        split_ifs with h1 h2
        · simp only [opsMat, Matrix.mul_one, swap_conj_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right, ← h1.1, ← h1.2, hB0_eq']
        · have hne1 : r₀ ≠ z0 := h2 ▸ hr0s0
          have hne2 : r₀ ≠ z1 := fun h => h1 ⟨h, h2⟩
          simp only [opsMat, Matrix.mul_one]
          have : (ElemOp.swap z0 z1).mat * (ElemOp.swap z1 r₀).mat * B0 *
              ((ElemOp.swap z0 z1).mat * (ElemOp.swap z1 r₀).mat)ᵀ =
              (ElemOp.swap z0 z1).mat * ((ElemOp.swap z1 r₀).mat * B0 * (ElemOp.swap z1 r₀).matᵀ) *
              (ElemOp.swap z0 z1).matᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [this, swap_conj_apply, swap_conj_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz01 hne1.symm]
          exact h2 ▸ hB0_eq'
        · have hs0ne : s₀ ≠ z0 := h2
          simp only [opsMat, Matrix.mul_one]
          have : (ElemOp.swap z1 s₀).mat * (ElemOp.swap z0 r₀).mat * B0 *
              ((ElemOp.swap z1 s₀).mat * (ElemOp.swap z0 r₀).mat)ᵀ =
              (ElemOp.swap z1 s₀).mat * ((ElemOp.swap z0 r₀).mat * B0 * (ElemOp.swap z0 r₀).matᵀ) *
              (ElemOp.swap z1 s₀).matᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [this, swap_conj_apply, swap_conj_apply,
            Equiv.swap_apply_of_ne_of_ne hz01 hs0ne.symm, Equiv.swap_apply_left,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hs0ne hr0s0.symm]
          exact hB0_eq'
      have hmin_B1 : ∀ (op : ElemOp m) (r s : Fin m),
          0 < (op.mat * B1 * op.matᵀ) r s → (e₁ : ℤ) ≤ (op.mat * B1 * op.matᵀ) r s := by
        intro op r s hv
        have := he₁_min (op :: ops1) r s
        dsimp only at this
        simp only [opsMat, Matrix.transpose_mul, Matrix.mul_assoc] at this
        have hpos : 0 < (op.mat * (opsMat ops1 * (A * ((opsMat ops1)ᵀ * op.matᵀ)))) r s := by
          simpa only [B1, Matrix.transpose_mul, Matrix.mul_assoc] using hv
        have hle := this hpos
        simpa only [B1, Matrix.transpose_mul, Matrix.mul_assoc] using hle
      have hB1d : ∀ i, B1 i i = 0 := (conj_skew (opsMat ops1) A hdiag hskew).1
      have hB1s : ∀ i j, B1 j i = -B1 i j := (conj_skew (opsMat ops1) A hdiag hskew).2
      have hdiv0 : ∀ j : Fin m, 2 ≤ j.val → (e₁ : ℤ) ∣ B1 z0 j := by
        intro j hj
        have hj1 : j ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z1] at this; omega
        have hj0 : j ≠ z0 := fun h => by have := congrArg Fin.val h; dsimp [z0] at this; omega
        let c := B1 z0 j / (e₁ : ℤ)
        let rem := B1 z0 j % (e₁ : ℤ)
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ he₁_ne
        have hrem_lt : rem < (e₁ : ℤ) := Int.emod_lt_of_pos _ he₁_pos'
        have hval : ((ElemOp.shear j z1 hj1 (-c)).mat * B1 * (ElemOp.shear j z1 hj1 (-c)).matᵀ) z0 j = rem := by
          rw [shear_conj_apply B1 hB1d, if_neg hj0.symm, if_pos rfl, hB1_01]
          have := Int.emod_add_mul_ediv (B1 z0 j) (e₁ : ℤ); linarith
        have hrem0 : rem = 0 := by
          by_contra hne0
          have := hmin_B1 (ElemOp.shear j z1 hj1 (-c)) z0 j (by omega)
          omega
        exact Int.dvd_of_emod_eq_zero hrem0
      -- Clean fold over Subtype {j : Fin m // 2 ≤ j.val}
      let clearRow (B : Matrix (Fin m) (Fin m) ℤ) (piv : Fin m) (hpiv : piv.val < 2)
          (coef : Fin m → ℤ) :
          ∃ ops : List (ElemOp m),
            ∀ i j : Fin m, (opsMat ops * B * (opsMat ops)ᵀ) i j =
              B i j + (if 2 ≤ i.val then coef i * B piv j else 0) +
                (if 2 ≤ j.val then coef j * B i piv else 0) +
                (if 2 ≤ i.val ∧ 2 ≤ j.val then coef i * coef j * B piv piv else 0) := by
        let P : Matrix (Fin m) (Fin m) ℤ := fun i j =>
          (if i = j then 1 else 0) + (if 2 ≤ i.val ∧ j = piv then coef i else 0)
        have hP_build : ∀ (S : List {x : Fin m // 2 ≤ x.val}), S.Nodup →
            ∃ ops : List (ElemOp m), ∀ i j : Fin m, opsMat ops i j =
              (if i = j then 1 else 0) + (if ∃ h : 2 ≤ i.val, ⟨i, h⟩ ∈ S ∧ j = piv then coef i else 0) := by
          intro S
          induction S with
          | nil =>
            intro _; refine ⟨[], fun i j => ?_⟩
            simp [opsMat, Matrix.one_apply]
          | cons x rest ih =>
            intro hnd
            rw [List.nodup_cons] at hnd
            obtain ⟨ops_r, hops_r⟩ := ih hnd.2
            have hxp : x.1 ≠ piv := fun h => by have := congrArg Fin.val h; omega
            refine ⟨ElemOp.shear x.1 piv hxp (coef x.1) :: ops_r, fun i j => ?_⟩
            rw [opsMat, Matrix.mul_apply]
            simp only [ElemOp.mat, hops_r]
            simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
            have h1 : ∑ t : Fin m, (if i = t then (1 : ℤ) else 0) * (if t = j then (1 : ℤ) else 0) =
                if i = j then (1 : ℤ) else 0 := by simp [ite_mul, one_mul, zero_mul]
            have h2 : ∑ t : Fin m, (if i = t then (1 : ℤ) else 0) *
                (if ∃ h : 2 ≤ t.val, ⟨t, h⟩ ∈ rest ∧ j = piv then coef t else 0) =
                if ∃ h : 2 ≤ i.val, ⟨i, h⟩ ∈ rest ∧ j = piv then coef i else 0 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro t _ ht; simp [ht.symm]
              · intro ha; exact absurd (Finset.mem_univ _) ha
            have h3 : ∑ t : Fin m, (if i = x.1 ∧ t = piv then coef x.1 else 0) *
                (if t = j then (1 : ℤ) else 0) =
                if i = x.1 ∧ j = piv then coef x.1 else 0 := by
              by_cases hix : i = x.1 <;> simp [hix, eq_comm, mul_ite, mul_one, mul_zero]
            have h4 : ∑ t : Fin m, (if i = x.1 ∧ t = piv then coef x.1 else 0) *
                (if ∃ h : 2 ≤ t.val, ⟨t, h⟩ ∈ rest ∧ j = piv then coef t else 0) = 0 := by
              refine Finset.sum_eq_zero fun t _ => ?_
              by_cases htp : t = piv
              · subst htp; simp [Nat.not_le_of_lt hpiv]
              · simp [htp]
            rw [h1, h2, h3, h4, add_zero, add_assoc]
            congr 1
            by_cases hix : i = x.1
            · subst hix
              have hnot : ¬ ∃ h : 2 ≤ x.1.val, ⟨x.1, h⟩ ∈ rest ∧ j = piv := by
                rintro ⟨h, hm, _⟩; exact hnd.1 hm
              rw [if_neg hnot, zero_add]
              by_cases hjp : j = piv
              · simp [hjp, x.2]
              · simp [hjp]
            · rw [if_neg (fun h : i = x.1 ∧ j = piv => hix h.1), add_zero]
              congr 1; apply propext; constructor
              · rintro ⟨h, hm, hj⟩; exact ⟨h, List.mem_cons_of_mem _ hm, hj⟩
              · rintro ⟨h, hm, hj⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · exact absurd (congrArg Subtype.val heq) hix
                · exact ⟨h, hm', hj⟩
        let allGt : List {x : Fin m // 2 ≤ x.val} :=
          ((List.finRange m).filterMap fun j =>
            if hj : 2 ≤ j.val then some ⟨j, hj⟩ else none).dedup
        obtain ⟨ops, hops⟩ := hP_build allGt (List.nodup_dedup _)
        have hops' : opsMat ops = P := by
          ext i j; rw [hops]; dsimp [P]; congr 1
          congr 1; apply propext; constructor
          · rintro ⟨h, _, hj⟩; exact ⟨h, hj⟩
          · rintro ⟨h, hj⟩
            refine ⟨h, ?_, hj⟩
            rw [List.mem_dedup, List.mem_filterMap]
            exact ⟨i, List.mem_finRange i, by simp [h]⟩
        refine ⟨ops, fun i j => ?_⟩
        rw [hops']
        have hPB : ∀ x y, (P * B) x y = B x y + if 2 ≤ x.val then coef x * B piv y else 0 := by
          intro x y; rw [Matrix.mul_apply]; simp only [P, add_mul, Finset.sum_add_distrib]
          congr 1
          · simp
          · by_cases hx : 2 ≤ x.val <;> simp [hx]
        rw [Matrix.mul_apply]
        simp_rw [Matrix.transpose_apply, hPB]
        dsimp only [P]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have ha : ∑ x : Fin m, (B i x + if 2 ≤ i.val then coef i * B piv x else 0) *
            (if j = x then 1 else 0) = B i j + if 2 ≤ i.val then coef i * B piv j else 0 := by simp
        have hb : ∑ x : Fin m, (B i x + if 2 ≤ i.val then coef i * B piv x else 0) *
            (if 2 ≤ j.val ∧ x = piv then coef j else 0) =
            (if 2 ≤ j.val then coef j * B i piv else 0) +
            (if 2 ≤ i.val ∧ 2 ≤ j.val then coef i * coef j * B piv piv else 0) := by
          by_cases hj : 2 ≤ j.val
          · by_cases hi : 2 ≤ i.val <;> simp [hi, hj] <;> ring
          · simp [hj]
        rw [ha, hb, ← add_assoc]
      obtain ⟨ops_c0, hc0⟩ := clearRow B1 z1 (show (1 : ℕ) < 2 by omega) (fun j => -(B1 z0 j / (e₁ : ℤ)))
      let ops2 := ops_c0 ++ ops1
      let B2 := opsMat ops2 * A * (opsMat ops2)ᵀ
      have hB2_eq : ∀ i j, B2 i j = B1 i j +
          (if 2 ≤ i.val then -(B1 z0 i / (e₁ : ℤ)) * B1 z1 j else 0) +
          (if 2 ≤ j.val then -(B1 z0 j / (e₁ : ℤ)) * B1 i z1 else 0) := by
        intro i j
        have hrew : B2 = opsMat ops_c0 * B1 * (opsMat ops_c0)ᵀ := by
          simp only [B2, B1, ops2, opsMat_append, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hrew, hc0, hB1d z1]; simp
      have hB2_01 : B2 z0 z1 = (e₁ : ℤ) := by rw [hB2_eq]; simp [z0, z1, hB1_01]
      have hB2_0j : ∀ j : Fin m, 2 ≤ j.val → B2 z0 j = 0 := by
        intro j hj; rw [hB2_eq, if_neg (by simp [z0]), add_zero, if_pos hj, hB1_01]
        have := Int.mul_ediv_cancel' (hdiv0 j hj); linarith
      have hB2d : ∀ i, B2 i i = 0 := (conj_skew (opsMat ops2) A hdiag hskew).1
      have hB2s : ∀ i j, B2 j i = -B2 i j := (conj_skew (opsMat ops2) A hdiag hskew).2
      have hdiv1 : ∀ j : Fin m, 2 ≤ j.val → (e₁ : ℤ) ∣ B2 z1 j := by
        intro j hj
        have hj0 : j ≠ z0 := fun h => by have := congrArg Fin.val h; dsimp [z0] at this; omega
        have hj1 : j ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z1] at this; omega
        let c := B2 z1 j / (e₁ : ℤ)
        let rem := B2 z1 j % (e₁ : ℤ)
        have hval : ((ElemOp.shear j z0 hj0 c).mat * B2 * (ElemOp.shear j z0 hj0 c).matᵀ) z1 j = rem := by
          rw [shear_conj_apply B2 hB2d, if_neg hj1.symm, if_pos rfl, hB2s z0 z1, hB2_01]
          have := Int.emod_add_mul_ediv (B2 z1 j) (e₁ : ℤ); linarith
        have hrem0 : rem = 0 := by
          by_contra hne0
          have hnn := Int.emod_nonneg (B2 z1 j) he₁_ne
          have hlt := Int.emod_lt_of_pos (B2 z1 j) he₁_pos'
          have hmin := he₁_min (ElemOp.shear j z0 hj0 c :: ops2) z1 j
          dsimp only at hmin
          simp only [opsMat, Matrix.transpose_mul, Matrix.mul_assoc] at hmin
          have := hmin (by simpa only [B2, Matrix.transpose_mul, Matrix.mul_assoc] using
            (show 0 < ((ElemOp.shear j z0 hj0 c).mat * B2 * (ElemOp.shear j z0 hj0 c).matᵀ) z1 j by omega))
          have hval' : ((ElemOp.shear j z0 hj0 c).mat * (opsMat ops2 * (A * ((opsMat ops2)ᵀ * (ElemOp.shear j z0 hj0 c).matᵀ)))) z1 j = rem := by
            simpa only [B2, Matrix.transpose_mul, Matrix.mul_assoc] using hval
          omega
        exact Int.dvd_of_emod_eq_zero hrem0
      obtain ⟨ops_c1, hc1⟩ := clearRow B2 z0 (show (0 : ℕ) < 2 by omega) (fun j => B2 z1 j / (e₁ : ℤ))
      let ops3 := ops_c1 ++ ops2
      let B3 := opsMat ops3 * A * (opsMat ops3)ᵀ
      have hB3_eq : ∀ i j, B3 i j = B2 i j +
          (if 2 ≤ i.val then (B2 z1 i / (e₁ : ℤ)) * B2 z0 j else 0) +
          (if 2 ≤ j.val then (B2 z1 j / (e₁ : ℤ)) * B2 i z0 else 0) := by
        intro i j
        have hrew : B3 = opsMat ops_c1 * B2 * (opsMat ops_c1)ᵀ := by
          simp only [B3, B2, ops3, opsMat_append, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hrew, hc1, hB2d z0]; simp
      have hB3d : ∀ i, B3 i i = 0 := (conj_skew (opsMat ops3) A hdiag hskew).1
      have hB3s : ∀ i j, B3 j i = -B3 i j := (conj_skew (opsMat ops3) A hdiag hskew).2
      have hB3_01 : B3 z0 z1 = (e₁ : ℤ) := by rw [hB3_eq]; simp [z0, z1, hB2_01]
      have hB3_10 : B3 z1 z0 = -(e₁ : ℤ) := by rw [hB3s, hB3_01]
      have hB3_0j : ∀ j : Fin m, 2 ≤ j.val → B3 z0 j = 0 := by
        intro j hj; rw [hB3_eq, if_neg (by simp [z0]), add_zero, if_pos hj, hB2d z0, mul_zero,
          add_zero, hB2_0j j hj]
      have hB3_j0 : ∀ j : Fin m, 2 ≤ j.val → B3 j z0 = 0 := fun j hj => by
        rw [hB3s, hB3_0j j hj, neg_zero]
      have hB3_1j : ∀ j : Fin m, 2 ≤ j.val → B3 z1 j = 0 := by
        intro j hj; rw [hB3_eq, if_neg (by simp [z1]), add_zero, if_pos hj, hB2s z0 z1, hB2_01]
        have := Int.mul_ediv_cancel' (hdiv1 j hj); linarith
      have hB3_j1 : ∀ j : Fin m, 2 ≤ j.val → B3 j z1 = 0 := fun j hj => by
        rw [hB3s, hB3_1j j hj, neg_zero]
      have hB3_div : ∀ i j : Fin m, 2 ≤ i.val → 2 ≤ j.val → (e₁ : ℤ) ∣ B3 i j := by
        intro i j hi hj
        have hi0 : z0 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [z0] at this; omega
        have hj1 : j ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z1] at this; omega
        have hj0 : j ≠ z0 := fun h => by have := congrArg Fin.val h; dsimp [z0] at this; omega
        let opA := ElemOp.shear z0 i hi0 1
        let B4 := opA.mat * B3 * opA.matᵀ
        have hB4d : ∀ x, B4 x x = 0 := (conj_skew opA.mat B3 hB3d hB3s).1
        have hB4_01 : B4 z0 z1 = (e₁ : ℤ) := by
          change ((ElemOp.shear z0 i hi0 1).mat * B3 * (ElemOp.shear z0 i hi0 1).matᵀ) z0 z1 = (e₁ : ℤ)
          rw [shear_conj_apply B3 hB3d, if_pos rfl, if_neg hz01.symm, hB3_01, hB3_j1 i hi]
          ring
        have hB4_0j : B4 z0 j = B3 i j := by
          change ((ElemOp.shear z0 i hi0 1).mat * B3 * (ElemOp.shear z0 i hi0 1).matᵀ) z0 j = B3 i j
          rw [shear_conj_apply B3 hB3d, if_pos rfl, if_neg hj0, hB3_0j j hj]
          ring
        let c := B3 i j / (e₁ : ℤ)
        let rem := B3 i j % (e₁ : ℤ)
        let opB := ElemOp.shear j z1 hj1 (-c)
        have hval : (opB.mat * B4 * opB.matᵀ) z0 j = rem := by
          change ((ElemOp.shear j z1 hj1 (-c)).mat * B4 * (ElemOp.shear j z1 hj1 (-c)).matᵀ) z0 j = rem
          rw [shear_conj_apply B4 hB4d, if_neg hj0.symm, if_pos rfl, hB4_0j, hB4_01]
          have := Int.emod_add_mul_ediv (B3 i j) (e₁ : ℤ); linarith
        have hrem0 : rem = 0 := by
          by_contra hne0
          have hnn := Int.emod_nonneg (B3 i j) he₁_ne
          have hlt := Int.emod_lt_of_pos (B3 i j) he₁_pos'
          have hmin := he₁_min (opB :: opA :: ops3) z0 j
          dsimp only at hmin
          simp only [opsMat, Matrix.transpose_mul, Matrix.mul_assoc] at hmin
          have := hmin (by simpa only [B4, B3, Matrix.transpose_mul, Matrix.mul_assoc] using
            (show 0 < (opB.mat * B4 * opB.matᵀ) z0 j by omega))
          have hval' : (opB.mat * (opA.mat * (opsMat ops3 * (A * ((opsMat ops3)ᵀ * (opA.matᵀ * opB.matᵀ)))))) z0 j = rem := by
            simpa only [B4, B3, Matrix.transpose_mul, Matrix.mul_assoc] using hval
          omega
        exact Int.dvd_of_emod_eq_zero hrem0
      let lift2 : Fin (m - 2) → Fin m := fun x => ⟨x.val + 2, by omega⟩
      have hlift2_inj : Function.Injective lift2 := fun a b h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [lift2] at this; omega)
      let A' : Matrix (Fin (m - 2)) (Fin (m - 2)) ℤ := fun i j => B3 (lift2 i) (lift2 j)
      obtain ⟨ops', q', e', hq', he'_pos, he'_dvd, hA'eq⟩ :=
        ih (m - 2) (by omega) A' (fun i => hB3d _) (fun i j => hB3s _ _)
      let embedOp : ElemOp (m - 2) → ElemOp m
        | .swap a b => .swap (lift2 a) (lift2 b)
        | .shear r s hrs c => .shear (lift2 r) (lift2 s) (fun h => hrs (hlift2_inj h)) c
      let ops'_emb := ops'.map embedOp
      have hemb_mat : ∀ (l : List (ElemOp (m - 2))) (i j : Fin m),
          opsMat (l.map embedOp) i j =
            if hi : 2 ≤ i.val then
              if hj : 2 ≤ j.val then opsMat l ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ else 0
            else if i = j then 1 else 0 := by
        intro l
        induction l with
        | nil =>
          intro i j; simp only [List.map_nil, opsMat, Matrix.one_apply]
          by_cases hi : 2 ≤ i.val
          · by_cases hj : 2 ≤ j.val
            · simp [hi, hj, Fin.ext_iff]; omega
            · simp [hi, hj]; intro heq; subst heq; omega
          · simp [hi]
        | cons op rest ihl =>
          intro i j
          rw [List.map_cons, opsMat, Matrix.mul_apply]
          simp only [ihl]
          have hop_m : ∀ x y : Fin m, (embedOp op).mat x y =
              if hx : 2 ≤ x.val then
                if hy : 2 ≤ y.val then op.mat ⟨x.val - 2, by omega⟩ ⟨y.val - 2, by omega⟩ else 0
              else if x = y then 1 else 0 := by
            intro x y; cases op with
            | swap a b =>
              dsimp [embedOp, ElemOp.mat, lift2]
              by_cases hx : 2 ≤ x.val <;> by_cases hy : 2 ≤ y.val
              · simp only [hx, hy, ↓reduceDIte]
                have : Equiv.swap (lift2 a) (lift2 b) y = lift2 (Equiv.swap a b ⟨y.val - 2, by omega⟩) := by
                  have hy' : y = lift2 ⟨y.val - 2, by omega⟩ := Fin.ext (by dsimp [lift2]; omega)
                  conv_lhs => rw [hy']
                  by_cases ha : ⟨y.val - 2, by omega⟩ = a
                  · rw [ha]; simp
                  · by_cases hb : ⟨y.val - 2, by omega⟩ = b
                    · rw [hb]; simp
                    · simp [Equiv.swap_apply_of_ne_of_ne ha hb,
                        Equiv.swap_apply_of_ne_of_ne (fun h => ha (hlift2_inj h)) (fun h => hb (hlift2_inj h))]
                dsimp [lift2] at this; rw [this]
                simp [Fin.ext_iff]; omega
              · simp only [hx, hy, ↓reduceDIte]
                rw [if_neg]
                intro heq
                have hne : Equiv.swap (⟨a.val + 2, by omega⟩ : Fin m) ⟨b.val + 2, by omega⟩ y = y :=
                  Equiv.swap_apply_of_ne_of_ne
                    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                rw [hne] at heq; subst heq; omega
              · simp only [hx, ↓reduceDIte]
                have hne_xy : x ≠ y := fun h => by subst h; omega
                rw [if_neg hne_xy, if_neg]
                intro heq
                have hswap_ge : ∀ z : Fin m, 2 ≤ z.val →
                    2 ≤ (Equiv.swap (⟨a.val + 2, by have := a.isLt; omega⟩ : Fin m)
                      ⟨b.val + 2, by have := b.isLt; omega⟩ z).val := by
                  intro z hz
                  by_cases ha : z = ⟨a.val + 2, by have := a.isLt; omega⟩
                  · rw [ha, Equiv.swap_apply_left]; dsimp; omega
                  · by_cases hb : z = ⟨b.val + 2, by have := b.isLt; omega⟩
                    · rw [hb, Equiv.swap_apply_right]; dsimp; omega
                    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]; exact hz
                have : 2 ≤ (Equiv.swap (⟨a.val + 2, by omega⟩ : Fin m) ⟨b.val + 2, by omega⟩ y).val :=
                  hswap_ge y hy
                rw [← heq] at this; omega
              · simp only [hx, ↓reduceDIte]
                rw [Equiv.swap_apply_of_ne_of_ne
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
            | shear r s hrs c =>
              dsimp [embedOp, ElemOp.mat, lift2]
              by_cases hx : 2 ≤ x.val <;> by_cases hy : 2 ≤ y.val
              · simp only [hx, hy, ↓reduceDIte, Fin.ext_iff]
                have h1 : x.val = y.val ↔ x.val - 2 = y.val - 2 := by omega
                have h2 : x.val = r.val + 2 ↔ x.val - 2 = r.val := by omega
                have h3 : y.val = s.val + 2 ↔ y.val - 2 = s.val := by omega
                simp only [h1, h2, h3]
              · simp only [hx, hy, ↓reduceDIte]
                have hne1 : x ≠ y := fun h => by subst h; omega
                have hne2 : ¬ (x = ⟨r.val + 2, by omega⟩ ∧ y = ⟨s.val + 2, by omega⟩) := by
                  rintro ⟨_, h2⟩; have := congrArg Fin.val h2; dsimp at this; omega
                rw [if_neg hne1, if_neg hne2, add_zero]
              · simp only [hx, ↓reduceDIte]
                have hne2 : ¬ (x = ⟨r.val + 2, by omega⟩ ∧ y = ⟨s.val + 2, by omega⟩) := by
                  rintro ⟨h1, _⟩; have := congrArg Fin.val h1; dsimp at this; omega
                rw [if_neg hne2, add_zero]
              · simp only [hx, ↓reduceDIte]
                have hne2 : ¬ (x = ⟨r.val + 2, by omega⟩ ∧ y = ⟨s.val + 2, by omega⟩) := by
                  rintro ⟨h1, _⟩; have := congrArg Fin.val h1; dsimp at this; omega
                rw [if_neg hne2, add_zero]
          simp_rw [hop_m]
          by_cases hi : 2 ≤ i.val
          · by_cases hj : 2 ≤ j.val
            · simp only [hi, hj, ↓reduceDIte]
              rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin m => 2 ≤ t.val) Finset.univ)
                (fun t _ ht => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; simp [ht])]
              rw [opsMat, Matrix.mul_apply]
              refine Finset.sum_bij (fun t ht => ⟨t.val - 2, by have := (Finset.mem_filter.mp ht).2; omega⟩)
                ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro t₁ ht₁ t₂ ht₂ heq
                have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
                have hv := congrArg Fin.val heq; dsimp only at hv; apply Fin.ext; omega
              · intro t _; exact ⟨lift2 t, by simp [lift2], Fin.ext (by dsimp [lift2]; omega)⟩
              · intro t ht; simp [(Finset.mem_filter.mp ht).2]
            · simp only [hi, hj, ↓reduceDIte]
              refine Finset.sum_eq_zero fun t _ => ?_
              by_cases ht : 2 ≤ t.val <;> simp [ht]
          · simp only [hi, ↓reduceDIte]
            rw [Finset.sum_eq_single i]
            · simp [hi]
            · intro t _ ht; simp [ht.symm]
            · intro ha; exact absurd (Finset.mem_univ _) ha
      have hemb_ops' : ∀ i j : Fin m,
          opsMat ops'_emb i j =
            if hi : 2 ≤ i.val then
              if hj : 2 ≤ j.val then opsMat ops' ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ else 0
            else if i = j then 1 else 0 := hemb_mat ops'
      let e : Fin (q' + 1) → ℤ := Fin.cons (e₁ : ℤ) e'
      let opsF := ops'_emb ++ ops3
      have hres : opsMat opsF * A * (opsMat opsF)ᵀ = altBlockMat m (q' + 1) e := by
        have hrew : opsMat opsF * A * (opsMat opsF)ᵀ = opsMat ops'_emb * B3 * (opsMat ops'_emb)ᵀ := by
          simp only [opsF, B3, opsMat_append, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hrew]
        ext i j
        have hL : ∀ x y, (opsMat ops'_emb * B3) x y =
            if hx : 2 ≤ x.val then
              if hy : 2 ≤ y.val then (opsMat ops' * A') ⟨x.val - 2, by omega⟩ ⟨y.val - 2, by omega⟩ else 0
            else B3 x y := by
          intro x y; rw [Matrix.mul_apply]; simp_rw [hemb_ops']
          by_cases hx : 2 ≤ x.val
          · by_cases hy : 2 ≤ y.val
            · simp only [hx, hy, ↓reduceDIte]
              rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin m => 2 ≤ t.val) Finset.univ)
                (fun t _ ht => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; simp [ht])]
              rw [Matrix.mul_apply]
              refine Finset.sum_bij (fun t ht => ⟨t.val - 2, by have := (Finset.mem_filter.mp ht).2; omega⟩)
                ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro t₁ ht₁ t₂ ht₂ heq
                have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
                have hv := congrArg Fin.val heq; dsimp only at hv; apply Fin.ext; omega
              · intro t _; exact ⟨lift2 t, by simp [lift2], Fin.ext (by dsimp [lift2]; omega)⟩
              · intro t ht
                simp only [(Finset.mem_filter.mp ht).2, ↓reduceDIte, A', lift2]
                congr 2 <;> apply Fin.ext <;> dsimp <;> have := (Finset.mem_filter.mp ht).2 <;> omega
            · simp only [hx, hy, ↓reduceDIte]
              refine Finset.sum_eq_zero fun t _ => ?_
              by_cases ht : 2 ≤ t.val
              · simp only [ht, ↓reduceDIte]
                have hy01 : y = z0 ∨ y = z1 := by
                  rcases (by omega : y.val = 0 ∨ y.val = 1) with h | h
                  · left; exact Fin.ext h
                  · right; exact Fin.ext h
                rcases hy01 with rfl | rfl <;> simp [hB3_j0 t ht, hB3_j1 t ht]
              · simp [ht]
          · simp [hx]
        rw [Matrix.mul_apply]
        simp_rw [Matrix.transpose_apply, hL]
        simp_rw [hemb_ops']
        rw [altBlockMat, Fin.sum_univ_succ]
        simp only [e, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
        by_cases hi : 2 ≤ i.val
        · by_cases hj : 2 ≤ j.val
          · simp only [hi, hj, ↓reduceDIte]
            rw [if_neg (by omega), if_neg (by omega), zero_add]
            rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin m => 2 ≤ t.val) Finset.univ)
              (fun t _ ht => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; simp [ht])]
            have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin m => 2 ≤ t.val),
                (if ht : 2 ≤ t.val then (opsMat ops' * A') ⟨i.val - 2, by omega⟩ ⟨t.val - 2, by omega⟩ else 0) *
                (if ht : 2 ≤ t.val then opsMat ops' ⟨j.val - 2, by omega⟩ ⟨t.val - 2, by omega⟩ else 0) =
                (opsMat ops' * A' * (opsMat ops')ᵀ) ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by
              rw [Matrix.mul_apply]
              refine Finset.sum_bij (fun t ht => ⟨t.val - 2, by have := (Finset.mem_filter.mp ht).2; omega⟩)
                ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro t₁ ht₁ t₂ ht₂ heq
                have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
                have hv := congrArg Fin.val heq; dsimp only at hv; apply Fin.ext; omega
              · intro t _; exact ⟨lift2 t, by simp [lift2], Fin.ext (by dsimp [lift2]; omega)⟩
              · intro t ht; simp [(Finset.mem_filter.mp ht).2, Matrix.transpose_apply]
            rw [hbij, hA'eq, altBlockMat]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hiff1 : i.val - 2 = 2 * l.val ∧ j.val - 2 = 2 * l.val + 1 ↔
                i.val = 2 * (l.val + 1) ∧ j.val = 2 * (l.val + 1) + 1 := by omega
            have hiff2 : i.val - 2 = 2 * l.val + 1 ∧ j.val - 2 = 2 * l.val ↔
                i.val = 2 * (l.val + 1) + 1 ∧ j.val = 2 * (l.val + 1) := by omega
            simp only [hiff1, hiff2]
          · simp only [hi, hj, ↓reduceDIte]
            rw [if_neg (by omega), if_neg (by omega), zero_add]
            trans (0 : ℤ)
            · refine Finset.sum_eq_zero fun x _ => by
                by_cases hx : 2 ≤ x.val
                · simp only [hx, ↓reduceDIte, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
                  right; intro h; subst h; omega
                · simp [hx]
            · symm; refine Finset.sum_eq_zero fun l _ => by rw [if_neg (by omega), if_neg (by omega)]
        · simp only [hi, ↓reduceDIte]
          have htail0 : ∑ l : Fin q', (if i.val = 2 * (l.val + 1) ∧ j.val = 2 * (l.val + 1) + 1 then e' l
              else if i.val = 2 * (l.val + 1) + 1 ∧ j.val = 2 * (l.val + 1) then -e' l else 0) = 0 :=
            Finset.sum_eq_zero fun l _ => by rw [if_neg (by omega), if_neg (by omega)]
          rw [htail0, add_zero]
          have hi01 : i = z0 ∨ i = z1 := by
            rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          by_cases hj : 2 ≤ j.val
          · simp only [hj, ↓reduceDIte]
            rw [if_neg (by omega), if_neg (by omega)]
            refine Finset.sum_eq_zero fun x _ => by
              by_cases hx : 2 ≤ x.val
              · rcases hi01 with rfl | rfl <;> simp [hx, hB3_0j x hx, hB3_1j x hx]
              · simp [hx]
          · simp only [hj, ↓reduceDIte]
            have hlhs : ∑ x : Fin m, B3 i x * (if j = x then 1 else 0) = B3 i j := by
              simp [mul_ite]
            rw [hlhs]
            have hj01 : j = z0 ∨ j = z1 := by
              rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h
              · left; exact Fin.ext h
              · right; exact Fin.ext h
            rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl <;>
              (simp only [hB3d, hB3_01, hB3_10]; simp [z0, z1])
      have he1_dvd_e' : ∀ l : Fin q', (e₁ : ℤ) ∣ e' l := by
        intro l
        have hlt1 : 2 * l.val < m - 2 := by have := l.isLt; omega
        have hlt2 : 2 * l.val + 1 < m - 2 := by have := l.isLt; omega
        have hval := congrArg (fun M => M ⟨2 * l.val, hlt1⟩ ⟨2 * l.val + 1, hlt2⟩) hA'eq
        have halt : altBlockMat (m - 2) q' e' ⟨2 * l.val, hlt1⟩ ⟨2 * l.val + 1, hlt2⟩ = e' l := by
          unfold altBlockMat
          rw [Finset.sum_eq_single l]
          · simp
          · intro l' _ hne; rw [if_neg (by intro h; apply hne; apply Fin.ext; dsimp at h; omega),
              if_neg (by intro h; dsimp at h; omega)]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        rw [halt] at hval
        rw [← hval, Matrix.mul_apply]
        refine Finset.dvd_sum fun b _ => ?_
        rw [Matrix.mul_apply]
        exact dvd_mul_of_dvd_left (Finset.dvd_sum fun a _ =>
          dvd_mul_of_dvd_right (hB3_div _ _ (by simp [lift2]) (by simp [lift2])) _) _
      refine ⟨opsF, q' + 1, e, by omega, ?_, ?_, hres⟩
      · intro i; refine Fin.cases he₁_pos' he'_pos i
      · intro i j
        refine Fin.cases (fun _ => ?_) (fun i' => Fin.cases (fun hij => ?_) (fun j' hij => ?_) j) i
        · refine Fin.cases dvd_rfl he1_dvd_e' j
        · exfalso; simp only [Fin.val_succ, Fin.val_zero] at hij; omega
        · exact he'_dvd i' j' (by simp only [Fin.val_succ] at hij; omega)

/-! ### Step 4: SL₂(ℤ) Pair Orientation -/

private lemma abMat_trans {k : ℕ} (e₁ e₂ : FreeGroup (Fin k) ≃* FreeGroup (Fin k)) :
    abMat (e₁.trans e₂).toMonoidHom = abMat e₂.toMonoidHom * abMat e₁.toMonoidHom :=
  abMat_comp e₂.toMonoidHom e₁.toMonoidHom

private lemma sl2_orient (a b : ℤ) :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℤ) (b₀ : ℤ) (ψ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)),
      abMat ψ.toMonoidHom = S ∧ S.det = 1 ∧
      S 0 0 * a + S 0 1 * b = b₀ ∧ S 1 0 * a + S 1 1 * b = 0 := by
  suffices h : ∀ (M : ℕ) (a b : ℤ), b.natAbs = M →
      ∃ (ψ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)),
        (abMat ψ.toMonoidHom).det = 1 ∧
        abMat ψ.toMonoidHom 1 0 * a + abMat ψ.toMonoidHom 1 1 * b = 0 by
    obtain ⟨ψ, hdet, h0⟩ := h b.natAbs a b rfl
    exact ⟨abMat ψ.toMonoidHom, abMat ψ.toMonoidHom 0 0 * a + abMat ψ.toMonoidHom 0 1 * b,
      ψ, rfl, hdet, rfl, h0⟩
  have hL : ∀ c : ℤ,
      let ψ := nielsenShear (0 : Fin 2) (1 : Fin 2) (by decide) c
      (abMat ψ.toMonoidHom).det = 1 ∧
      abMat ψ.toMonoidHom = !![1, 0; c, 1] := by
    intro c
    have hmL : abMat (nielsenShear (0 : Fin 2) (1 : Fin 2) (by decide) c).toMonoidHom =
        !![1, 0; c, 1] := by
      ext i j; rw [abMat_nielsenShear]; fin_cases i <;> fin_cases j <;> simp
    exact ⟨by rw [hmL, Matrix.det_fin_two]; simp, hmL⟩
  have hJ :
      let ψ := (nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) (-1)).trans
        ((nielsenShear (0 : Fin 2) (1 : Fin 2) (by decide) 1).trans
          (nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) (-1)))
      (abMat ψ.toMonoidHom).det = 1 ∧ abMat ψ.toMonoidHom = !![0, -1; 1, 0] := by
    have hU : ∀ c : ℤ,
        abMat (nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) c).toMonoidHom = !![1, c; 0, 1] := by
      intro c; ext i j; rw [abMat_nielsenShear]; fin_cases i <;> fin_cases j <;> simp
    have hm : abMat (((nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) (-1)).trans
        ((nielsenShear (0 : Fin 2) (1 : Fin 2) (by decide) 1).trans
          (nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) (-1)))).toMonoidHom) =
        !![0, -1; 1, 0] := by
      rw [abMat_trans, abMat_trans, hU (-1), (hL 1).2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨by rw [hm, Matrix.det_fin_two]; simp, hm⟩
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a b hM
    by_cases hb0 : b = 0
    · refine ⟨MulEquiv.refl _, ?_, ?_⟩
      · have : abMat (MulEquiv.refl (FreeGroup (Fin 2))).toMonoidHom = 1 := by
          ext i j; simp [abMat, abVec_of, Pi.single_apply, Matrix.one_apply, eq_comm]
        rw [this, Matrix.det_one]
      · simp [abMat, abVec_of, Pi.single_apply, hb0]
    · by_cases ha0 : a = 0 ∨ b.natAbs < a.natAbs
      · rcases ha0 with rfl | hgt
        · let ψJ := (nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) (-1)).trans
            ((nielsenShear (0 : Fin 2) (1 : Fin 2) (by decide) 1).trans
              (nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) (-1)))
          exact ⟨ψJ, hJ.1, by dsimp only [ψJ]; rw [hJ.2]; simp⟩
        · let q0 := a / (-b)
          let ψJ := (nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) (-1)).trans
            ((nielsenShear (0 : Fin 2) (1 : Fin 2) (by decide) 1).trans
              (nielsenShear (1 : Fin 2) (0 : Fin 2) (by decide) (-1)))
          let ψ1 := ψJ.trans (nielsenShear (0 : Fin 2) (1 : Fin 2) (by decide) (-q0))
          have hS1 : abMat ψ1.toMonoidHom = !![0, -1; 1, q0] := by
            dsimp only [ψ1, ψJ]
            rw [abMat_trans, (hL (-q0)).2, hJ.2]
            ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          have hdet1 : (abMat ψ1.toMonoidHom).det = 1 := by rw [hS1, Matrix.det_fin_two]; simp
          have hb' : a + q0 * b = a % (-b) := by
            have := Int.emod_add_mul_ediv a (-b); linarith
          have hlt : (a + q0 * b).natAbs < M := by
            rw [hb']
            have h1 : 0 ≤ a % (-b) := Int.emod_nonneg a (by omega : -b ≠ 0)
            have h2 : a % (-b) < |(-b)| := Int.emod_lt_abs a (by omega : -b ≠ 0)
            rw [abs_neg, Int.abs_eq_natAbs] at h2
            omega
          obtain ⟨ψ2, hdet2, h02⟩ := ih _ hlt (-b) (a + q0 * b) rfl
          refine ⟨ψ1.trans ψ2, ?_, ?_⟩
          · rw [abMat_trans, Matrix.det_mul, hdet2, hdet1, mul_one]
          · rw [abMat_trans, hS1]
            simp [Matrix.mul_apply, Fin.sum_univ_two]
            calc abMat ψ2.toMonoidHom 1 1 * a + (-abMat ψ2.toMonoidHom 1 0 + abMat ψ2.toMonoidHom 1 1 * q0) * b
                = abMat ψ2.toMonoidHom 1 0 * -b + abMat ψ2.toMonoidHom 1 1 * (a + q0 * b) := by ring
              _ = 0 := h02
      · push_neg at ha0
        let q0 := b / a
        let ψ1 := nielsenShear (0 : Fin 2) (1 : Fin 2) (by decide) (-q0)
        have hS1 := (hL (-q0)).2
        have hdet1 := (hL (-q0)).1
        have hb' : -q0 * a + b = b % a := by
          have := Int.emod_add_mul_ediv b a; linarith
        have hlt : (-q0 * a + b).natAbs < M := by
          rw [hb']
          have h1 : 0 ≤ b % a := Int.emod_nonneg b ha0.1
          have h2 : b % a < |a| := Int.emod_lt_abs b ha0.1
          rw [Int.abs_eq_natAbs] at h2
          omega
        obtain ⟨ψ2, hdet2, h02⟩ := ih _ hlt a (-q0 * a + b) rfl
        refine ⟨ψ1.trans ψ2, ?_, ?_⟩
        · rw [abMat_trans, Matrix.det_mul, hdet2]; dsimp only [ψ1]; rw [hdet1, mul_one]
        · rw [abMat_trans]; dsimp only [ψ1]; rw [hS1]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
          calc (abMat ψ2.toMonoidHom 1 0 + -(abMat ψ2.toMonoidHom 1 1 * q0)) * a + abMat ψ2.toMonoidHom 1 1 * b
              = abMat ψ2.toMonoidHom 1 0 * a + abMat ψ2.toMonoidHom 1 1 * (-q0 * a + b) := by ring
            _ = 0 := h02

/-! ### Lemma N0.2 -/

private def embedPairAut {k : ℕ} (iu iv : Fin k) (huv : iu ≠ iv)
    (ψ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)) : FreeGroup (Fin k) ≃* FreeGroup (Fin k) :=
  let emb : FreeGroup (Fin 2) →* FreeGroup (Fin k) :=
    FreeGroup.lift fun t : Fin 2 => if t = 0 then FreeGroup.of iu else FreeGroup.of iv
  let mk (θ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)) : FreeGroup (Fin k) →* FreeGroup (Fin k) :=
    FreeGroup.lift fun i : Fin k =>
      if i = iu then emb (θ (FreeGroup.of 0))
      else if i = iv then emb (θ (FreeGroup.of 1))
      else FreeGroup.of i
  have hmk_emb : ∀ (θ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)) (z : FreeGroup (Fin 2)),
      mk θ (emb z) = emb (θ z) := by
    intro θ z
    have : (mk θ).comp emb = emb.comp θ.toMonoidHom := FreeGroup.ext_hom _ _ fun t => by
      fin_cases t <;> simp [mk, emb, huv.symm]
    exact congrArg (fun f => f z) this
  { toFun := mk ψ
    invFun := mk ψ.symm
    map_mul' := (mk ψ).map_mul
    left_inv := fun w => by
      have : (mk ψ.symm).comp (mk ψ) = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
        by_cases h1 : i = iu
        · subst h1; simp [mk, hmk_emb, emb]
        · by_cases h2 : i = iv
          · subst h2; simp [mk, h1, hmk_emb, emb]
          · simp [mk, h1, h2]
      exact congrArg (fun f => f w) this
    right_inv := fun w => by
      have : (mk ψ).comp (mk ψ.symm) = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
        by_cases h1 : i = iu
        · subst h1; simp [mk, hmk_emb, emb]
        · by_cases h2 : i = iv
          · subst h2; simp [mk, h1, hmk_emb, emb]
          · simp [mk, h1, h2]
      exact congrArg (fun f => f w) this }

private lemma abMat_embedPairAut {k : ℕ} (iu iv : Fin k) (huv : iu ≠ iv)
    (ψ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)) (r s : Fin k) :
    abMat (embedPairAut iu iv huv ψ).toMonoidHom r s =
      if s = iu then
        (if r = iu then abMat ψ.toMonoidHom 0 0 else 0) +
        (if r = iv then abMat ψ.toMonoidHom 1 0 else 0)
      else if s = iv then
        (if r = iu then abMat ψ.toMonoidHom 0 1 else 0) +
        (if r = iv then abMat ψ.toMonoidHom 1 1 else 0)
      else if r = s then 1 else 0 := by
  let emb : FreeGroup (Fin 2) →* FreeGroup (Fin k) :=
    FreeGroup.lift fun t : Fin 2 => if t = 0 then FreeGroup.of iu else FreeGroup.of iv
  have hemb_ab : ∀ z : FreeGroup (Fin 2),
      abVec (emb z) r = (if r = iu then abVec z 0 else 0) + (if r = iv then abVec z 1 else 0) := by
    intro z
    induction z using FreeGroup.induction_on with
    | one => simp [abVec_one]
    | of t =>
      fin_cases t
      · simp [emb, FreeGroup.lift_apply_of, abVec_of, Pi.single_apply, eq_comm]
      · simp [emb, FreeGroup.lift_apply_of, abVec_of, Pi.single_apply, eq_comm]
    | inv_of t =>
      fin_cases t
      · by_cases h : iu = r <;>
          simp [emb, FreeGroup.lift_apply_of, abVec_inv, abVec_of, Pi.single_apply, eq_comm, h]
      · by_cases h : iv = r <;>
          simp [emb, FreeGroup.lift_apply_of, abVec_inv, abVec_of, Pi.single_apply, eq_comm, h]
    | mul u v ihu ihv =>
      simp only [map_mul, abVec_mul, Pi.add_apply, ihu, ihv]
      by_cases h1 : r = iu
      · subst h1; simp [huv]
      · by_cases h2 : r = iv
        · subst h2; simp [huv.symm]
        · simp [h1, h2]
  simp only [abMat, MulEquiv.coe_toMonoidHom, embedPairAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    FreeGroup.lift_apply_of]
  by_cases h1 : s = iu
  · subst h1; simpa using hemb_ab (ψ (FreeGroup.of 0))
  · by_cases h2 : s = iv
    · subst h2; simpa [h1] using hemb_ab (ψ (FreeGroup.of 1))
    · simp [h1, h2, abVec_of, Pi.single_apply, eq_comm]

public theorem lemma_N0_2 {k : ℕ} (hk : 1 ≤ k) (w : FreeGroup (Fin k)) :
    ∃ N : Normalization w,
      0 ≤ N.n ∧ (∀ i : Fin N.q, 0 < N.e i) ∧
      (∀ i j : Fin N.q, i.val ≤ j.val → N.e i ∣ N.e j) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨φ₁, n, hn0, hφ₁_ab⟩ := step1_reduce (by omega : 1 ≤ m + 1) w
  let w₁ : FreeGroup (Fin (m + 1)) := (FreeGroup.of 0) ^ (-n) * φ₁ w
  have hw₁_mem : w₁ ∈ gamma2 (FreeGroup (Fin (m + 1))) := by
    rw [← abVec_eq_zero_iff_mem_gamma2]
    ext i
    simp only [w₁, abVec_mul, abVec_zpow, abVec_of, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_one, Pi.zero_apply]
    have hi := hφ₁_ab i
    by_cases h0 : i = 0
    · subst h0; simp at hi ⊢; omega
    · simp [h0, Ne.symm h0] at hi ⊢; exact hi
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j => commMat w₁ i.succ j.succ
  obtain ⟨ops, q, e, hqm, he_pos, he_dvd, hA_diag⟩ :=
    alt_smith_ops m A (fun i => commMat_diag w₁ i.succ) (fun i j => commMat_skew hw₁_mem i.succ j.succ)
  let φ₂ := opsLift ops
  let w₂ := φ₂ w₁
  have hw₂_mem : w₂ ∈ gamma2 (FreeGroup (Fin (m + 1))) := map_mem_gamma2 φ₂.toMonoidHom hw₁_mem
  have hw₂_block : ∀ i j : Fin m, commMat w₂ i.succ j.succ = altBlockMat m q e i j := by
    intro i j
    change commMat (φ₂.toMonoidHom w₁) i.succ j.succ = _
    rw [commMat_map _ hw₁_mem, ← hA_diag]
    obtain ⟨h0r, hr0, hrr⟩ := opsLift_abMat ops
    simp only [φ₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hr0, Fin.succ_ne_zero,
      ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, hrr]
    rfl
  -- Step 4: orient each pair (1 + 2i, 2 + 2i) for i < q by SL₂(ℤ)
  have horient : ∀ t : ℕ, t ≤ q →
      ∃ φ : FreeGroup (Fin (m + 1)) ≃* FreeGroup (Fin (m + 1)),
        φ (FreeGroup.of 0) = FreeGroup.of 0 ∧
        (∀ i j : Fin m, commMat (φ w₂) i.succ j.succ = altBlockMat m q e i j) ∧
        (∀ i : Fin q, i.val < t → commMat (φ w₂) 0 ⟨2 + 2 * i.val, by omega⟩ = 0) := by
    intro t
    induction t with
    | zero =>
      intro _; refine ⟨MulEquiv.refl _, rfl, hw₂_block, fun _ h => by omega⟩
    | succ t iht =>
      intro htq
      obtain ⟨φ, hφ0, hφB, hφv⟩ := iht (by omega)
      let i0 : Fin q := ⟨t, htq⟩
      let iu : Fin (m + 1) := ⟨1 + 2 * t, by omega⟩
      let iv : Fin (m + 1) := ⟨2 + 2 * t, by omega⟩
      have huv : iu ≠ iv := fun h => by have := congrArg Fin.val h; dsimp [iu, iv] at this; omega
      let wt := φ w₂
      have hwt_mem : wt ∈ gamma2 (FreeGroup (Fin (m + 1))) := map_mem_gamma2 φ.toMonoidHom hw₂_mem
      obtain ⟨S, _, ψ, hS, hdet, _, hzero⟩ := sl2_orient (commMat wt 0 iu) (commMat wt 0 iv)
      let χ := embedPairAut iu iv huv ψ
      have hsum2 : ∀ f : Fin (m + 1) → ℤ, (∀ a, a ≠ iu → a ≠ iv → f a = 0) →
          ∑ a : Fin (m + 1), f a = f iu + f iv := by
        intro f hf
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iu),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ iv⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase iu).erase iv, f a = 0 :=
          Finset.sum_eq_zero fun a ha => by
            rw [Finset.mem_erase, Finset.mem_erase] at ha
            exact hf a ha.2.1 ha.1
        rw [hrest, add_zero]
      refine ⟨φ.trans χ, ?_, ?_, ?_⟩
      · simp only [MulEquiv.trans_apply, hφ0, χ, embedPairAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          FreeGroup.lift_apply_of]
        rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp [iu] at this; omega),
          if_neg (fun h => by have := congrArg Fin.val h; dsimp [iv] at this; omega)]
      · have hconj : ∀ r s : Fin (m + 1),
            commMat (χ wt) r s = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              abMat χ.toMonoidHom r a * commMat wt a b * abMat χ.toMonoidHom s b := by
          intro r s
          change commMat (χ.toMonoidHom wt) r s = _
          rw [commMat_map _ hwt_mem, Matrix.mul_apply]
          simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        have hrow : ∀ (r : Fin (m + 1)) (v : Fin (m + 1) → ℤ),
            ∑ a : Fin (m + 1), abMat χ.toMonoidHom r a * v a =
              if r = iu then S 0 0 * v iu + S 0 1 * v iv
              else if r = iv then S 1 0 * v iu + S 1 1 * v iv
              else v r := by
          intro r v
          have hab : ∀ a : Fin (m + 1), abMat χ.toMonoidHom r a =
              if a = iu then (if r = iu then S 0 0 else 0) + (if r = iv then S 1 0 else 0)
              else if a = iv then (if r = iu then S 0 1 else 0) + (if r = iv then S 1 1 else 0)
              else if r = a then 1 else 0 := fun a => by
            dsimp only [χ]; rw [abMat_embedPairAut, hS]
          simp_rw [hab]
          by_cases hru : r = iu
          · subst hru
            rw [hsum2 _ (fun a ha1 ha2 => by simp [ha1, ha2, Ne.symm ha1])]
            simp [huv, huv.symm]
          · by_cases hrv : r = iv
            · subst hrv
              rw [hsum2 _ (fun a ha1 ha2 => by simp [ha1, ha2, Ne.symm ha2])]
              simp [huv, huv.symm]
            · rw [if_neg hru, if_neg hrv, Finset.sum_eq_single r]
              · simp [hru, hrv]
              · intro a _ ha; by_cases h1 : a = iu <;> by_cases h2 : a = iv <;>
                  simp [h1, h2, hru, hrv, ha.symm]
              · intro ha; exact absurd (Finset.mem_univ _) ha
        have hdet_eq : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using hdet
        have hiu_eq : iu = Fin.succ ⟨2 * t, by omega⟩ := Fin.ext (by dsimp [iu]; omega)
        have hiv_eq : iv = Fin.succ ⟨2 * t + 1, by omega⟩ := Fin.ext (by dsimp [iv]; omega)
        have hM_uv : commMat wt iu iv = e i0 := by
          have h1 := hφB ⟨2 * t, by omega⟩ ⟨2 * t + 1, by omega⟩
          rw [← hiu_eq, ← hiv_eq] at h1
          change commMat wt iu iv = _ at h1
          rw [h1, altBlockMat, Finset.sum_eq_single i0]
          · simp [i0]
          · intro l _ hl; rw [if_neg (by intro h; apply hl; apply Fin.ext; dsimp [i0] at h ⊢; omega),
              if_neg (by intro h; dsimp at h; omega)]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        have hM_vu : commMat wt iv iu = -e i0 := by rw [commMat_skew hwt_mem, hM_uv]
        have hM_uu : commMat wt iu iu = 0 := commMat_diag wt iu
        have hM_vv : commMat wt iv iv = 0 := commMat_diag wt iv
        have hM_other : ∀ x : Fin m, x.succ ≠ iu → x.succ ≠ iv →
            commMat wt iu x.succ = 0 ∧ commMat wt iv x.succ = 0 ∧
            commMat wt x.succ iu = 0 ∧ commMat wt x.succ iv = 0 := by
          intro x hxu hxv
          have hx1 : x.val ≠ 2 * t := fun h => hxu (Fin.ext (by simp [iu]; omega))
          have hx2 : x.val ≠ 2 * t + 1 := fun h => hxv (Fin.ext (by simp [iv]; omega))
          have h1 : commMat wt iu x.succ = 0 := by
            have h0 := hφB ⟨2 * t, by omega⟩ x
            rw [← hiu_eq] at h0
            change commMat wt iu x.succ = _ at h0; rw [h0, altBlockMat]
            exact Finset.sum_eq_zero fun l _ => by
              rw [if_neg (by intro h; dsimp at h; omega), if_neg (by intro h; dsimp at h; omega)]
          have h2 : commMat wt iv x.succ = 0 := by
            have h0 := hφB ⟨2 * t + 1, by omega⟩ x
            rw [← hiv_eq] at h0
            change commMat wt iv x.succ = _ at h0; rw [h0, altBlockMat]
            exact Finset.sum_eq_zero fun l _ => by
              rw [if_neg (by intro h; dsimp at h; omega), if_neg (by intro h; dsimp at h; omega)]
          exact ⟨h1, h2, by rw [commMat_skew hwt_mem, h1, neg_zero],
            by rw [commMat_skew hwt_mem, h2, neg_zero]⟩
        intro i j
        change commMat (χ wt) i.succ j.succ = _
        rw [hconj, ← hφB i j]
        change (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          abMat χ.toMonoidHom i.succ a * commMat wt a b * abMat χ.toMonoidHom j.succ b) =
          commMat wt i.succ j.succ
        have hr_rw : ∀ r s : Fin (m + 1),
            (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              abMat χ.toMonoidHom r a * commMat wt a b * abMat χ.toMonoidHom s b) =
            ∑ a : Fin (m + 1), abMat χ.toMonoidHom r a *
              (∑ b : Fin (m + 1), abMat χ.toMonoidHom s b * commMat wt a b) := by
          intro r s; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hr_rw]
        simp_rw [hrow]
        by_cases hiu : i.succ = iu
        · by_cases hju : j.succ = iu
          · rw [hiu, hju]; simp [huv, huv.symm, hM_uu, hM_vv, hM_uv, hM_vu]; ring
          · by_cases hjv : j.succ = iv
            · rw [hiu, hjv]; simp [huv, huv.symm, hM_uu, hM_vv, hM_uv, hM_vu]
              calc S 0 0 * (S 1 1 * e i0) + -(S 0 1 * (S 1 0 * e i0))
                  = (S 0 0 * S 1 1 - S 0 1 * S 1 0) * e i0 := by ring
                _ = e i0 := by rw [hdet_eq, one_mul]
            · obtain ⟨h1, h2, _, _⟩ := hM_other j hju hjv
              simp [hiu, hju, hjv, h1, h2]
        · by_cases hiv : i.succ = iv
          · by_cases hju : j.succ = iu
            · rw [hiv, hju]; simp [huv, huv.symm, hM_uu, hM_vv, hM_uv, hM_vu]
              calc S 1 0 * (S 0 1 * e i0) + -(S 1 1 * (S 0 0 * e i0))
                  = -(S 0 0 * S 1 1 - S 0 1 * S 1 0) * e i0 := by ring
                _ = -e i0 := by rw [hdet_eq]; ring
            · by_cases hjv : j.succ = iv
              · rw [hiv, hjv]; simp [huv, huv.symm, hM_uu, hM_vv, hM_uv, hM_vu]; ring
              · obtain ⟨h1, h2, _, _⟩ := hM_other j hju hjv
                simp [hiv, hju, hjv, h1, h2]
          · obtain ⟨_, _, h3, h4⟩ := hM_other i hiu hiv
            by_cases hju : j.succ = iu
            · simp [hiu, hiv, hju, h3, h4]
            · by_cases hjv : j.succ = iv
              · simp [hiu, hiv, hju, hjv, h3, h4]
              · simp [hiu, hiv, hju, hjv]
      · intro i hi
        change commMat (χ wt) 0 ⟨2 + 2 * i.val, by omega⟩ = 0
        have hrow0 : ∀ r : Fin (m + 1),
            commMat (χ wt) 0 r =
              if r = iu then S 0 0 * commMat wt 0 iu + S 0 1 * commMat wt 0 iv
              else if r = iv then S 1 0 * commMat wt 0 iu + S 1 1 * commMat wt 0 iv
              else commMat wt 0 r := by
          intro r
          change commMat (χ.toMonoidHom wt) 0 r = _
          rw [commMat_map _ hwt_mem, Matrix.mul_apply]
          have h0_eq : ∀ b, (abMat χ.toMonoidHom * commMat wt) 0 b = commMat wt 0 b := by
            intro b; rw [Matrix.mul_apply]
            have h0c : ∀ a, abMat χ.toMonoidHom 0 a = if a = 0 then 1 else 0 := by
              intro a; dsimp only [χ]; rw [abMat_embedPairAut]
              have h0u : (0 : Fin (m + 1)) ≠ iu := fun h => by
                have := congrArg Fin.val h; dsimp [iu] at this; omega
              have h0v : (0 : Fin (m + 1)) ≠ iv := fun h => by
                have := congrArg Fin.val h; dsimp [iv] at this; omega
              by_cases h1 : a = iu <;> by_cases h2 : a = iv <;>
                simp [h1, h2, h0u, h0v, h0u.symm, h0v.symm, eq_comm]
            change ∑ a : Fin (m + 1), abMat χ.toMonoidHom 0 a * commMat wt a b = commMat wt 0 b
            simp_rw [h0c]
            simp
          simp_rw [h0_eq, Matrix.transpose_apply]
          have hab : ∀ a : Fin (m + 1), abMat χ.toMonoidHom r a =
              if a = iu then (if r = iu then S 0 0 else 0) + (if r = iv then S 1 0 else 0)
              else if a = iv then (if r = iu then S 0 1 else 0) + (if r = iv then S 1 1 else 0)
              else if r = a then 1 else 0 := fun a => by
            dsimp only [χ]; rw [abMat_embedPairAut, hS]
          simp_rw [hab]
          by_cases hru : r = iu
          · subst hru
            rw [hsum2 _ (fun a ha1 ha2 => by simp [ha1, ha2, Ne.symm ha1])]
            simp [huv, huv.symm, mul_comm]
          · by_cases hrv : r = iv
            · subst hrv
              rw [hsum2 _ (fun a ha1 ha2 => by simp [ha1, ha2, Ne.symm ha2])]
              simp [huv, huv.symm, mul_comm]
            · rw [if_neg hru, if_neg hrv, Finset.sum_eq_single r]
              · simp [hru, hrv]
              · intro a _ ha; by_cases h1 : a = iu <;> by_cases h2 : a = iv <;>
                  simp [h1, h2, hru, hrv, ha.symm]
              · intro ha; exact absurd (Finset.mem_univ _) ha
        rw [hrow0]
        by_cases hit : i.val = t
        · have heq : (⟨2 + 2 * i.val, by omega⟩ : Fin (m + 1)) = iv := Fin.ext (by simp [iv, hit])
          rw [heq, if_neg huv.symm, if_pos rfl, hzero]
        · rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp [iu] at this; omega),
            if_neg (fun h => by have := congrArg Fin.val h; dsimp [iv] at this; omega)]
          exact hφv i (by omega)
  obtain ⟨φ₃, hφ₃0, hφ₃B, hφ₃v⟩ := horient q le_rfl
  let φ := φ₁.trans (φ₂.trans φ₃)
  let nu := m - 2 * q
  have hk_eq : 1 + 2 * q + nu = m + 1 := by omega
  let naming : Fin (1 + 2 * q + nu) ≃ Fin (m + 1) := finCongr hk_eq
  let w₃ := φ₃ w₂
  have hw₃_mem : w₃ ∈ gamma2 (FreeGroup (Fin (m + 1))) := map_mem_gamma2 φ₃.toMonoidHom hw₂_mem
  have hφw : φ w = FreeGroup.of 0 ^ n * w₃ := by
    have h1 : φ₁ w = FreeGroup.of 0 ^ n * w₁ := by simp [w₁, ← mul_assoc, ← zpow_add]
    simp only [φ, MulEquiv.trans_apply, h1, map_mul, map_zpow, φ₂, opsLift_zero, hφ₃0, w₃, w₂]
  let gx : FreeGroup (Fin (m + 1)) := FreeGroup.of (naming ⟨0, by omega⟩)
  let gu (i : Fin q) : FreeGroup (Fin (m + 1)) := FreeGroup.of (naming ⟨1 + 2 * i.val, by omega⟩)
  let gv (i : Fin q) : FreeGroup (Fin (m + 1)) := FreeGroup.of (naming ⟨2 + 2 * i.val, by omega⟩)
  let gz (j : Fin nu) : FreeGroup (Fin (m + 1)) := FreeGroup.of (naming ⟨1 + 2 * q + j.val, by omega⟩)
  let b (i : Fin q) : ℤ := commMat w₃ 0 ⟨1 + 2 * i.val, by omega⟩
  let c (j : Fin nu) : ℤ := commMat w₃ 0 ⟨1 + 2 * q + j.val, by omega⟩
  let W₀ := (List.ofFn fun i : Fin q => comm gx (gu i) ^ b i).prod *
    (List.ofFn fun j : Fin nu => comm gx (gz j) ^ c j).prod *
    (List.ofFn fun i : Fin q => comm (gu i) (gv i) ^ e i).prod
  have hW₀_mem : W₀ ∈ gamma2 (FreeGroup (Fin (m + 1))) :=
    (gamma2 _).mul_mem ((gamma2 _).mul_mem
      (comm_mem_gamma2_of_list _ fun i => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _)
      (comm_mem_gamma2_of_list _ fun j => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _))
      (comm_mem_gamma2_of_list _ fun i => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _)
  have hW₀_mat : commMat W₀ = commMat w₃ := by
    rw [commMat_mul ((gamma2 _).mul_mem
        (comm_mem_gamma2_of_list _ fun i => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _)
        (comm_mem_gamma2_of_list _ fun j => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _)),
      commMat_mul (comm_mem_gamma2_of_list _ fun i => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _),
      commMat_ofFn _ (fun i => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _),
      commMat_ofFn _ (fun j => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _),
      commMat_ofFn _ (fun i => (gamma2 _).zpow_mem (comm_mem_g2 _ _) _)]
    have hcm : ∀ (u v : Fin (m + 1)) (t : ℤ) (r s : Fin (m + 1)),
        commMat (comm (FreeGroup.of u) (FreeGroup.of v) ^ t) r s =
          t * ((if u = r ∧ v = s then 1 else 0) - (if u = s ∧ v = r then 1 else 0)) := by
      intro u v t r s
      rw [commMat_zpow (comm_mem_g2 _ _), Matrix.smul_apply, smul_eq_mul, commMat_comm,
        abVec_of, abVec_of]
      by_cases h1 : u = r <;> by_cases h2 : v = s <;> by_cases h3 : u = s <;> by_cases h4 : v = r <;>
        simp [h1, h2, h3, h4, Pi.single_apply, eq_comm]
    ext r s
    simp only [Matrix.add_apply, Matrix.sum_apply, gx, gu, gv, gz, hcm]
    have hcheck_0s : ∀ s' : Fin (m + 1),
        (∑ i : Fin q, b i * ((if (naming ⟨0, by omega⟩) = 0 ∧ (naming ⟨1 + 2 * i.val, by omega⟩) = s' then 1 else 0) -
          (if (naming ⟨0, by omega⟩) = s' ∧ (naming ⟨1 + 2 * i.val, by omega⟩) = 0 then 1 else 0))) +
        (∑ j : Fin nu, c j * ((if (naming ⟨0, by omega⟩) = 0 ∧ (naming ⟨1 + 2 * q + j.val, by omega⟩) = s' then 1 else 0) -
          (if (naming ⟨0, by omega⟩) = s' ∧ (naming ⟨1 + 2 * q + j.val, by omega⟩) = 0 then 1 else 0))) +
        (∑ i : Fin q, e i * ((if (naming ⟨1 + 2 * i.val, by omega⟩) = 0 ∧ (naming ⟨2 + 2 * i.val, by omega⟩) = s' then 1 else 0) -
          (if (naming ⟨1 + 2 * i.val, by omega⟩) = s' ∧ (naming ⟨2 + 2 * i.val, by omega⟩) = 0 then 1 else 0))) =
        commMat w₃ 0 s' := by
      intro s'
      simp only [naming, finCongr_apply, Fin.cast_mk, Fin.ext_iff, Fin.val_zero, true_and]
      have h3 : (∑ i : Fin q, e i * ((if 1 + 2 * i.val = 0 ∧ 2 + 2 * i.val = s'.val then 1 else 0) -
          (if 1 + 2 * i.val = s'.val ∧ 2 + 2 * i.val = 0 then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega), if_neg (by omega)]; simp
      rw [h3, add_zero]
      by_cases hs0 : s'.val = 0
      · have : s' = 0 := Fin.ext hs0
        subst this; simp [commMat_diag]
      · by_cases hsq : s'.val < 1 + 2 * q
        · have h2 : (∑ j : Fin nu, c j * ((if 1 + 2 * q + j.val = s'.val then 1 else 0) -
              (if 0 = s'.val ∧ 1 + 2 * q + j.val = 0 then 1 else 0))) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), if_neg (by omega)]; simp
          rw [h2, add_zero]
          by_cases hodd : s'.val % 2 = 1
          · let i0 : Fin q := ⟨(s'.val - 1) / 2, by omega⟩
            rw [Finset.sum_eq_single i0]
            · simp only [i0, b,
                if_pos (by omega : 1 + 2 * ((s'.val - 1) / 2) = s'.val),
                if_neg (by omega : ¬ (0 = s'.val ∧ 1 + 2 * ((s'.val - 1) / 2) = 0)), sub_zero, mul_one]
              congr 1; exact Fin.ext (by dsimp; omega)
            · intro i _ hi
              rw [if_neg (by intro h; apply hi; apply Fin.ext; dsimp [i0]; omega),
                if_neg (by omega)]; simp
            · intro ha; exact absurd (Finset.mem_univ _) ha
          · have h1 : (∑ i : Fin q, b i * ((if 1 + 2 * i.val = s'.val then 1 else 0) -
                (if 0 = s'.val ∧ 1 + 2 * i.val = 0 then 1 else 0))) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega), if_neg (by omega)]; simp
            rw [h1]
            let i0 : Fin q := ⟨(s'.val - 2) / 2, by omega⟩
            have hs' : s' = ⟨2 + 2 * i0.val, by omega⟩ := Fin.ext (by dsimp [i0]; omega)
            rw [hs', hφ₃v i0 i0.isLt]
        · have h1 : (∑ i : Fin q, b i * ((if 1 + 2 * i.val = s'.val then 1 else 0) -
              (if 0 = s'.val ∧ 1 + 2 * i.val = 0 then 1 else 0))) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega), if_neg (by omega)]; simp
          rw [h1, zero_add]
          let j0 : Fin nu := ⟨s'.val - (1 + 2 * q), by omega⟩
          rw [Finset.sum_eq_single j0]
          · simp only [j0, c, if_pos (by omega : 1 + 2 * q + (s'.val - (1 + 2 * q)) = s'.val),
              if_neg (by omega : ¬ (0 = s'.val ∧ 1 + 2 * q + (s'.val - (1 + 2 * q)) = 0)), sub_zero, mul_one]
            congr 1; exact Fin.ext (by dsimp; omega)
          · intro j _ hj
            rw [if_neg (by intro h; apply hj; apply Fin.ext; dsimp [j0]; omega),
              if_neg (by omega)]; simp
          · intro ha; exact absurd (Finset.mem_univ _) ha
    refine Fin.cases ?_ (fun r' => Fin.cases ?_ (fun s' => ?_) s) r
    · exact hcheck_0s s
    · rw [commMat_skew hw₃_mem, ← hcheck_0s r'.succ]
      simp only [naming, finCongr_apply, Fin.cast_mk, Fin.ext_iff, Fin.val_zero, Fin.val_succ, true_and]
      rw [neg_add, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    · simp only [naming, finCongr_apply, Fin.cast_mk, Fin.ext_iff, Fin.val_succ]
      have h1 : (∑ i : Fin q, b i * ((if 0 = r'.val + 1 ∧ 1 + 2 * i.val = s'.val + 1 then (1 : ℤ) else 0) -
          (if 0 = s'.val + 1 ∧ 1 + 2 * i.val = r'.val + 1 then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega), if_neg (by omega)]; simp
      have h2 : (∑ j : Fin nu, c j * ((if 0 = r'.val + 1 ∧ 1 + 2 * q + j.val = s'.val + 1 then (1 : ℤ) else 0) -
          (if 0 = s'.val + 1 ∧ 1 + 2 * q + j.val = r'.val + 1 then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), if_neg (by omega)]; simp
      rw [h1, h2, zero_add, zero_add, hφ₃B r' s', altBlockMat]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : 1 + 2 * i.val = r'.val + 1 ∧ 2 + 2 * i.val = s'.val + 1 ↔
          r'.val = 2 * i.val ∧ s'.val = 2 * i.val + 1 := by omega
      have hi2 : 1 + 2 * i.val = s'.val + 1 ∧ 2 + 2 * i.val = r'.val + 1 ↔
          r'.val = 2 * i.val + 1 ∧ s'.val = 2 * i.val := by omega
      simp only [hi1, hi2]
      by_cases p1 : r'.val = 2 * i.val ∧ s'.val = 2 * i.val + 1
      · rw [if_pos p1, if_pos p1, if_neg (by omega)]; ring
      · by_cases p2 : r'.val = 2 * i.val + 1 ∧ s'.val = 2 * i.val
        · rw [if_neg p1, if_neg p1, if_pos p2, if_pos p2]; ring
        · rw [if_neg p1, if_neg p1, if_neg p2, if_neg p2]; ring
  have hT0_mem : W₀⁻¹ * w₃ ∈ gamma3 (FreeGroup (Fin (m + 1))) :=
    commMat_eq_implies_div_mem_gamma3 hw₃_mem hW₀_mem hW₀_mat.symm
  obtain ⟨tail, hTail, hcongT⟩ := isTripleCommProd_of_mem_gamma3 hT0_mem
  refine ⟨⟨φ, q, nu, hk_eq, naming, n, b, c, e, fun i => ne_of_gt (he_pos i), tail, hTail, ?_⟩,
    hn0, he_pos, he_dvd⟩
  have hN4 := gamma4_is_normal (FreeGroup (Fin (m + 1)))
  have hgx : gx = FreeGroup.of 0 := congrArg FreeGroup.of (Fin.ext rfl)
  dsimp only
  have hnf : gx ^ n * (List.ofFn fun i : Fin q => comm gx (gu i) ^ b i).prod *
      (List.ofFn fun j : Fin nu => comm gx (gz j) ^ c j).prod *
      (List.ofFn fun i : Fin q => comm (gu i) (gv i) ^ e i).prod * tail =
      gx ^ n * W₀ * tail := by
    simp only [W₀, mul_assoc]
  rw [hnf, hφw, hgx]
  have heq : FreeGroup.of 0 ^ n * w₃ * (FreeGroup.of 0 ^ n * W₀ * tail)⁻¹ =
      (FreeGroup.of 0 ^ n * W₀) * (W₀⁻¹ * w₃ * tail⁻¹) * (FreeGroup.of 0 ^ n * W₀)⁻¹ := by group
  rw [heq]
  exact hN4.conj_mem _ hcongT _

/-! ### Definition N0.3 Invariance -/

public theorem lemma_N0_3_invariance (p : ℕ) [Fact p.Prime] {m q : ℕ} (hq : 2 * q ≤ m)
    (w₁ : FreeGroup (Fin (m + 1))) (_hw₁ : w₁ ∈ gamma2 (FreeGroup (Fin (m + 1))))
    (P : Matrix (Fin m) (Fin m) ℤ) (hP : IsUnit P.det) (e : Fin q → ℤ)
    (hdiag : P * (Matrix.of fun i j : Fin m => commMat w₁ i.succ j.succ) * Pᵀ =
      altBlockMat m q e) :
    2 * (Finset.univ.filter fun i : Fin q => ¬ (p : ℤ) ∣ e i).card =
      ((Matrix.of fun i j : Fin m => commMat w₁ i.succ j.succ).map
        (Int.cast : ℤ → ZMod p)).rank := by
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let A := Matrix.of fun i j : Fin m => commMat w₁ i.succ j.succ
  let Pp := P.map f
  let Ap := A.map f
  let Bp := (altBlockMat m q e).map f
  have hBp : Pp * Ap * Ppᵀ = Bp := by
    have h1 := congrArg (fun M => M.map f) hdiag
    have hPt : Pᵀ.map f = Ppᵀ := rfl
    simpa [Pp, Ap, Bp, Matrix.map_mul, hPt] using h1
  have hPp_unit : IsUnit Pp.det := by
    have hd : Pp.det = f P.det := (RingHom.map_det f P).symm
    rw [hd]; exact hP.map f
  have hPpt_unit : IsUnit Ppᵀ.det := by rwa [Matrix.det_transpose]
  have hrank_eq : Ap.rank = Bp.rank := by
    rw [← hBp, Matrix.rank_mul_eq_left_of_isUnit_det Ppᵀ (Pp * Ap) hPpt_unit,
      Matrix.rank_mul_eq_right_of_isUnit_det Pp Ap hPp_unit]
  change _ = Ap.rank
  rw [hrank_eq, Matrix.rank_eq_finrank_span_cols]
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m =>
    ∃ i : Fin q, ¬ (p : ℤ) ∣ e i ∧ (j.val = 2 * i.val ∨ j.val = 2 * i.val + 1)
  have hspan : Submodule.span (ZMod p) (Set.range Bp.col) =
      Submodule.span (ZMod p) ((S : Set (Fin m)).image fun j => Pi.single j (1 : ZMod p)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : ∃ i : Fin q, j.val = 2 * i.val
      · obtain ⟨i, hi⟩ := hj
        by_cases hdvd : (p : ℤ) ∣ e i
        · have hzero : Bp.col j = 0 := by
            ext r; simp only [Bp, Matrix.col_apply, Matrix.map_apply, altBlockMat, map_sum,
              Pi.zero_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            by_cases hl : l = i
            · subst hl
              split_ifs
              · simp only [f, Int.coe_castRingHom]
                exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
              · simp only [map_neg, f, Int.coe_castRingHom]
                rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, neg_zero]
              · exact map_zero f
            · have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
              rw [if_neg (by omega), if_neg (by omega), map_zero]
          rw [hzero]; exact Submodule.zero_mem _
        · let j' : Fin m := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
          have hcol : Bp.col j = (-f (e i)) • Pi.single j' (1 : ZMod p) := by
            ext r; simp only [Bp, Matrix.col_apply, Matrix.map_apply, altBlockMat, map_sum,
              Pi.smul_apply, Pi.single_apply, smul_eq_mul]
            rw [Finset.sum_eq_single i]
            · rw [if_neg (by omega)]
              by_cases hr : r = j'
              · rw [hr, if_pos ⟨rfl, hi⟩, if_pos rfl, map_neg, mul_one]
              · rw [if_neg (fun h => hr (Fin.ext (by dsimp [j']; omega))), if_neg hr, map_zero, mul_zero]
            · intro l _ hl
              have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
              rw [if_neg (by omega), if_neg (by omega), map_zero]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          rw [hcol]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨j', by simp [S]; exact ⟨i, hdvd, Or.inr rfl⟩, rfl⟩)
      · by_cases hj2 : ∃ i : Fin q, j.val = 2 * i.val + 1
        · obtain ⟨i, hi⟩ := hj2
          by_cases hdvd : (p : ℤ) ∣ e i
          · have hzero : Bp.col j = 0 := by
              ext r; simp only [Bp, Matrix.col_apply, Matrix.map_apply, altBlockMat, map_sum,
                Pi.zero_apply]
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hl : l = i
              · subst hl; split_ifs
                · simp only [f, Int.coe_castRingHom]
                  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
                · simp only [map_neg, f, Int.coe_castRingHom]
                  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, neg_zero]
                · exact map_zero f
              · have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
                rw [if_neg (by omega), if_neg (by omega), map_zero]
            rw [hzero]; exact Submodule.zero_mem _
          · let j' : Fin m := ⟨2 * i.val, by have := i.isLt; omega⟩
            have hcol : Bp.col j = f (e i) • Pi.single j' (1 : ZMod p) := by
              ext r; simp only [Bp, Matrix.col_apply, Matrix.map_apply, altBlockMat, map_sum,
                Pi.smul_apply, Pi.single_apply, smul_eq_mul]
              rw [Finset.sum_eq_single i]
              · by_cases hr : r = j'
                · rw [hr, if_pos ⟨rfl, hi⟩, if_pos rfl, mul_one]
                · rw [if_neg (fun h => hr (Fin.ext (by dsimp [j']; omega))), if_neg (by omega),
                    if_neg hr, map_zero, mul_zero]
              · intro l _ hl
                have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
                rw [if_neg (by omega), if_neg (by omega), map_zero]
              · intro ha; exact absurd (Finset.mem_univ _) ha
            rw [hcol]
            exact Submodule.smul_mem _ _ (Submodule.subset_span
              ⟨j', by simp [S]; exact ⟨i, hdvd, Or.inl rfl⟩, rfl⟩)
        · have hzero : Bp.col j = 0 := by
            ext r; simp only [Bp, Matrix.col_apply, Matrix.map_apply, altBlockMat, map_sum,
              Pi.zero_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [if_neg (fun h => hj2 ⟨l, h.2⟩), if_neg (fun h => hj ⟨l, h.2⟩), map_zero]
          rw [hzero]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hdvd, hcas⟩ := hj
      have hne0 : f (e i) ≠ 0 := by
        intro hz
        simp only [f, Int.coe_castRingHom] at hz
        exact hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      rcases hcas with h0 | h1
      · let j' : Fin m := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
        have hcol : Bp.col j' = f (e i) • Pi.single j (1 : ZMod p) := by
          ext r; simp only [Bp, Matrix.col_apply, Matrix.map_apply, altBlockMat, map_sum,
            Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · by_cases hr : r = j
            · rw [hr, if_pos ⟨h0, rfl⟩, if_pos rfl, mul_one]
            · rw [if_neg (fun h => hr (Fin.ext (by dsimp [j'] at h; omega))),
                if_neg (by dsimp [j']; omega), if_neg hr, map_zero, mul_zero]
          · intro l _ hl
            have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
            rw [if_neg (by dsimp [j']; omega), if_neg (by dsimp [j']; omega), map_zero]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        have : Pi.single j (1 : ZMod p) = (f (e i))⁻¹ • Bp.col j' := by
          rw [hcol, smul_smul, inv_mul_cancel₀ hne0, one_smul]
        dsimp only
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩)
      · let j' : Fin m := ⟨2 * i.val, by have := i.isLt; omega⟩
        have hcol : Bp.col j' = (-f (e i)) • Pi.single j (1 : ZMod p) := by
          ext r; simp only [Bp, Matrix.col_apply, Matrix.map_apply, altBlockMat, map_sum,
            Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [if_neg (by dsimp [j']; omega)]
            by_cases hr : r = j
            · rw [hr, if_pos ⟨h1, rfl⟩, if_pos rfl, map_neg, mul_one]
            · rw [if_neg (fun h => hr (Fin.ext (by dsimp [j'] at h; omega))), if_neg hr, map_zero, mul_zero]
          · intro l _ hl
            have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
            rw [if_neg (by dsimp [j']; omega), if_neg (by dsimp [j']; omega), map_zero]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        have : Pi.single j (1 : ZMod p) = (-f (e i))⁻¹ • Bp.col j' := by
          rw [hcol, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne0), one_smul]
        dsimp only
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩)
  rw [hspan]
  have hli : LinearIndependent (ZMod p) (fun j : S => Pi.single (M := fun _ : Fin m => ZMod p) j.1 (1 : ZMod p)) := by
    have h := (Pi.basisFun (ZMod p) (Fin m)).linearIndependent.comp (Subtype.val : S → Fin m) Subtype.val_injective
    simpa only [Function.comp_def, Pi.basisFun_apply] using h
  have hrange : Set.range (fun j : S => Pi.single (M := fun _ : Fin m => ZMod p) j.1 (1 : ZMod p)) =
      (S : Set (Fin m)).image fun j => Pi.single j (1 : ZMod p) := by
    ext x; simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
  let U := Finset.univ.filter fun i : Fin q => ¬ (p : ℤ) ∣ e i
  have hS_eq : S = U.biUnion fun i =>
      {⟨2 * i.val, by have := i.isLt; omega⟩, ⟨2 * i.val + 1, by have := i.isLt; omega⟩} := by
    ext j; simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rw [hS_eq, Finset.card_biUnion]
  · have hpair : ∀ i : Fin q,
        ({(⟨2 * i.val, by have := i.isLt; omega⟩ : Fin m),
          ⟨2 * i.val + 1, by have := i.isLt; omega⟩} : Finset (Fin m)).card = 2 :=
      fun i => Finset.card_pair fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.sum_congr rfl fun i _ => hpair i, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx hy
    exact hij (Fin.ext (by omega))

end AmitWallAMultiletter
