/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Sanity Tests of the Specification

Hypothesis-satisfiability witnesses for all 16 compared theorems (polymorphic in universes
`u, v, w` using `ULift` and powers of the dihedral group `D16` of order 16 and nilpotency class 3),
plus concrete affirmative and negative tests covering all 36 `def`/`structure` declarations in
`Challenge.lean` (72 definition tests). No test uses any theorem stated in `Challenge.lean`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace AmitWallAMultiletter.Sanity

open AmitWallAMultiletter
open scoped Matrix

universe u v w

/-! ### Concrete Class-3 2-Group `D16` and Powers `Fin m → D16` -/

@[ext]
structure D16 where
  r : ZMod 8
  s : ZMod 2
  deriving DecidableEq

instance : Fintype D16 :=
  Fintype.ofEquiv (ZMod 8 × ZMod 2)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.r, g.s)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Group D16 where
  one := ⟨0, 0⟩
  mul a b := ⟨a.r + if a.s = 0 then b.r else -b.r, a.s + b.s⟩
  inv a := ⟨if a.s = 0 then -a.r else a.r, a.s⟩
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

private lemma d16_pow16 (g : D16) : g ^ (2 ^ 4) = 1 := by
  revert g; decide

private lemma d16_g2_sub : ∀ a b : D16,
    (comm a b).s = 0 ∧ (4 : ZMod 8) * (comm a b).r = 0 := by decide

private lemma d16_mem_gamma2 (g : D16) :
    g ∈ gamma2 D16 ↔ g.s = 0 ∧ (4 : ZMod 8) * g.r = 0 := by
  constructor
  · intro hg
    let H : Subgroup D16 :=
      { carrier := {x | x.s = 0 ∧ (4 : ZMod 8) * x.r = 0}
        one_mem' := by decide
        mul_mem' := by intro x y hx hy; revert x y; decide
        inv_mem' := by intro x hx; revert x; decide }
    have hle : gamma2 D16 ≤ H := by
      rw [gamma2, commSub, Subgroup.closure_le]
      rintro _ ⟨a, -, b, -, rfl⟩; exact d16_g2_sub a b
    exact hle hg
  · intro hg
    have hc : comm (⟨1, 0⟩ : D16) ⟨0, 1⟩ ∈ gamma2 D16 :=
      Subgroup.subset_closure ⟨⟨1, 0⟩, Subgroup.mem_top _, ⟨0, 1⟩, Subgroup.mem_top _, rfl⟩
    have hc_eq : comm (⟨1, 0⟩ : D16) ⟨0, 1⟩ = ⟨6, 0⟩ := by decide
    rw [hc_eq] at hc
    have hcases : g = 1 ∨ g = ⟨6, 0⟩ ∨ g = ⟨6, 0⟩ * ⟨6, 0⟩ ∨ g = ⟨6, 0⟩ * ⟨6, 0⟩ * ⟨6, 0⟩ := by
      revert g hg; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (gamma2 D16).one_mem
    · exact hc
    · exact (gamma2 D16).mul_mem hc hc
    · exact (gamma2 D16).mul_mem ((gamma2 D16).mul_mem hc hc) hc

private lemma d16_mem_gamma3 (g : D16) :
    g ∈ gamma3 D16 ↔ g = ⟨0, 0⟩ ∨ g = ⟨4, 0⟩ := by
  constructor
  · intro hg
    let H : Subgroup D16 :=
      { carrier := {x | x = ⟨0, 0⟩ ∨ x = ⟨4, 0⟩}
        one_mem' := Or.inl rfl
        mul_mem' := by intro x y; revert x y; decide
        inv_mem' := by intro x; revert x; decide }
    have hle : gamma3 D16 ≤ H := by
      rw [gamma3, commSub, Subgroup.closure_le]
      rintro _ ⟨a, ha, b, -, rfl⟩
      have ha' := (d16_mem_gamma2 a).mp ha
      change comm a b = ⟨0, 0⟩ ∨ comm a b = ⟨4, 0⟩
      clear ha
      revert a b ha'; decide
    exact hle hg
  · rintro (rfl | rfl)
    · exact (gamma3 D16).one_mem
    · have h6 : (⟨6, 0⟩ : D16) ∈ gamma2 D16 := (d16_mem_gamma2 _).mpr (by decide)
      have hc : comm (⟨6, 0⟩ : D16) ⟨0, 1⟩ ∈ gamma3 D16 :=
        Subgroup.subset_closure ⟨⟨6, 0⟩, h6, ⟨0, 1⟩, Subgroup.mem_top _, rfl⟩
      have heq : comm (⟨6, 0⟩ : D16) ⟨0, 1⟩ = ⟨4, 0⟩ := by decide
      rwa [heq] at hc

lemma d16_gamma4 : gamma4 D16 = ⊥ := by
  rw [eq_bot_iff, gamma4, commSub, Subgroup.closure_le]
  rintro _ ⟨d, hd, g, -, rfl⟩
  change comm d g ∈ (⊥ : Subgroup D16)
  rw [Subgroup.mem_bot]
  have hd' := (d16_mem_gamma3 d).mp hd
  clear hd
  revert d g hd'; decide

private lemma map_commSub_le {G H : Type*} [Group G] [Group H] (f : G →* H)
    {A B : Subgroup G} {A' B' : Subgroup H}
    (hA : ∀ a ∈ A, f a ∈ A') (hB : ∀ b ∈ B, f b ∈ B') {x : G} (hx : x ∈ commSub A B) :
    f x ∈ commSub A' B' := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, b, hb, rfl⟩
    have : f (comm a b) = comm (f a) (f b) := by simp [comm]
    rw [this]; exact Subgroup.subset_closure ⟨f a, hA a ha, f b, hB b hb, rfl⟩
  | one => simpa using (commSub A' B').one_mem
  | mul u v _ _ hu hv => simpa using (commSub A' B').mul_mem hu hv
  | inv u _ hu => simpa using (commSub A' B').inv_mem hu

private lemma list_prod_eval {G : Type*} [Group G] {m : ℕ} (L : List (Fin m → G)) (j : Fin m) :
    L.prod j = (L.map fun g => g j).prod := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private lemma d16Pow_prod_single (m : ℕ) (f : Fin m → D16) :
    f = (List.ofFn fun i : Fin m => Pi.mulSingle i (f i)).prod := by
  funext j
  rw [list_prod_eval, List.map_ofFn]
  have haux : ∀ (n : ℕ) (g : Fin n → D16) (k : Fin n),
      (List.ofFn fun i : Fin n => Pi.mulSingle i (g i) k).prod = g k := by
    intro n
    induction n with
    | zero => intro _ k; exact Fin.elim0 k
    | succ n ih =>
      intro g k
      rw [List.ofFn_succ, List.prod_cons]
      refine Fin.cases ?_ (fun k' => ?_) k
      · simp only [Pi.mulSingle_eq_same]
        have h1 : (List.ofFn fun i : Fin n =>
            (Pi.mulSingle i.succ (g i.succ) : Fin (n + 1) → D16) 0).prod = 1 :=
          List.prod_eq_one fun y hy => by
            rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
            exact Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero i).symm _
        rw [h1, mul_one]
      · rw [Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero k'), one_mul]
        have heq : (fun i : Fin n => (Pi.mulSingle i.succ (g i.succ) : Fin (n + 1) → D16) k'.succ) =
            (fun i : Fin n => (Pi.mulSingle i (g i.succ) : Fin n → D16) k') := by
          funext i
          by_cases h : i = k'
          · subst h; simp
          · rw [Pi.mulSingle_eq_of_ne (fun he => h (Fin.succ_injective _ he).symm),
              Pi.mulSingle_eq_of_ne (Ne.symm h)]
        rw [heq]
        exact ih (fun i => g i.succ) k'
  exact (haux m f j).symm

private def mulSingleHom (m : ℕ) (i : Fin m) : D16 →* (Fin m → D16) where
  toFun g := Pi.mulSingle i g
  map_one' := funext fun j => by by_cases h : j = i <;> simp [h]
  map_mul' a b := funext fun j => by by_cases h : j = i <;> simp [h]

private lemma d16Pow_mem_gamma2 (m : ℕ) (f : Fin m → D16) :
    f ∈ gamma2 (Fin m → D16) ↔ ∀ i, f i ∈ gamma2 D16 := by
  constructor
  · intro hf i
    exact map_commSub_le (Pi.evalMonoidHom (fun _ : Fin m => D16) i)
      (fun _ _ => Subgroup.mem_top _) (fun _ _ => Subgroup.mem_top _) hf
  · intro hf
    rw [d16Pow_prod_single m f]
    refine (gamma2 _).list_prod_mem fun g hg => ?_
    rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩
    exact map_commSub_le (mulSingleHom m i)
      (fun _ _ => Subgroup.mem_top _) (fun _ _ => Subgroup.mem_top _) (hf i)

private lemma d16Pow_mem_gamma3 (m : ℕ) (f : Fin m → D16) :
    f ∈ gamma3 (Fin m → D16) ↔ ∀ i, f i ∈ gamma3 D16 := by
  constructor
  · intro hf i
    exact map_commSub_le (Pi.evalMonoidHom (fun _ : Fin m => D16) i)
      (fun a ha => (d16Pow_mem_gamma2 m a).mp ha i) (fun _ _ => Subgroup.mem_top _) hf
  · intro hf
    rw [d16Pow_prod_single m f]
    refine (gamma3 _).list_prod_mem fun g hg => ?_
    rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩
    exact map_commSub_le (mulSingleHom m i)
      (fun a ha => (d16Pow_mem_gamma2 m _).mpr fun j => by
        by_cases h : j = i
        · subst h; simpa [mulSingleHom] using ha
        · simpa [mulSingleHom, Pi.mulSingle_eq_of_ne h] using (gamma2 D16).one_mem)
      (fun _ _ => Subgroup.mem_top _) (hf i)

private lemma d16Pow_gamma4 (m : ℕ) : gamma4 (Fin m → D16) = ⊥ := by
  rw [eq_bot_iff]
  rintro f hf
  rw [Subgroup.mem_bot]; funext i
  have hi : f i ∈ gamma4 D16 :=
    map_commSub_le (Pi.evalMonoidHom (fun _ : Fin m => D16) i)
      (fun a ha => (d16Pow_mem_gamma3 m a).mp ha i) (fun _ _ => Subgroup.mem_top _) hf
  rw [d16_gamma4, Subgroup.mem_bot] at hi
  exact hi

private def uliftMulEquiv {G : Type*} [Group G] : ULift.{u} G ≃* G where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma d16_00_sq : (⟨0, 0⟩ : D16) ^ 2 = 1 := by decide
private lemma d16_40_sq : (⟨4, 0⟩ : D16) ^ 2 = 1 := by decide
private lemma d16_00_ne_40 : (⟨0, 0⟩ : D16) ≠ ⟨4, 0⟩ := by decide

private lemma map_mem_gamma2_s {G H : Type*} [Group G] [Group H] (f : G →* H)
    {x : G} (hx : x ∈ gamma2 G) : f x ∈ gamma2 H :=
  map_commSub_le f (A' := ⊤) (B' := ⊤)
    (fun _ _ => Subgroup.mem_top _) (fun _ _ => Subgroup.mem_top _) hx

private lemma map_mem_gamma3_s {G H : Type*} [Group G] [Group H] (f : G →* H)
    {x : G} (hx : x ∈ gamma3 G) : f x ∈ gamma3 H :=
  map_commSub_le f (A' := gamma2 H) (B' := ⊤)
    (fun _ h => map_mem_gamma2_s f h) (fun _ _ => Subgroup.mem_top _) hx

private lemma map_mem_gamma4_s {G H : Type*} [Group G] [Group H] (f : G →* H)
    {x : G} (hx : x ∈ gamma4 G) : f x ∈ gamma4 H :=
  map_commSub_le f (A' := gamma3 H) (B' := ⊤)
    (fun _ h => map_mem_gamma3_s f h) (fun _ _ => Subgroup.mem_top _) hx

lemma ulift_gamma4 (m : ℕ) : gamma4 (ULift.{u} (Fin m → D16)) = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨f⟩ hf
  rw [Subgroup.mem_bot]
  have h1 : f ∈ gamma4 (Fin m → D16) := map_mem_gamma4_s uliftMulEquiv.toMonoidHom hf
  rw [d16Pow_gamma4, Subgroup.mem_bot] at h1
  exact ULift.ext h1

private lemma ulift_isPGroup (m : ℕ) : IsPGroup 2 (ULift.{u} (Fin m → D16)) := by
  rintro ⟨f⟩; refine ⟨4, ULift.ext (funext fun i => d16_pow16 (f i))⟩

private lemma ulift_dRank (m : ℕ) :
    dRank 2 (ULift.{u} (Fin m → D16)) (ulift_gamma4 m) = m := by
  let G := ULift.{u} (Fin m → D16)
  have hc := ulift_gamma4.{u} m
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite (DQuot G hc) := Subtype.finite
  haveI : Finite (Additive (DQuot G hc)) := Finite.of_equiv _ Additive.ofMul
  haveI : Finite (D1 2 G hc) := Quotient.finite _
  haveI : Module.Finite (ZMod 2) (D1 2 G hc) := Module.Finite.of_finite
  have hmem3 : ∀ g : G, g ∈ gamma3 G ↔ ∀ i, g.down i = ⟨0, 0⟩ ∨ g.down i = ⟨4, 0⟩ := by
    rintro ⟨f⟩
    constructor
    · intro hf i
      have h1 : f ∈ gamma3 (Fin m → D16) := map_mem_gamma3_s uliftMulEquiv.toMonoidHom hf
      exact (d16_mem_gamma3 (f i)).mp ((d16Pow_mem_gamma3 m f).mp h1 i)
    · intro hf
      have h1 : f ∈ gamma3 (Fin m → D16) :=
        (d16Pow_mem_gamma3 m f).mpr fun i => (d16_mem_gamma3 (f i)).mpr (hf i)
      exact map_mem_gamma3_s uliftMulEquiv.symm.toMonoidHom h1
  have h2zero : ∀ x : Additive (DQuot G hc), 2 • x = 0 := by
    intro x
    apply Additive.toMul.injective
    apply Subtype.ext; apply ULift.ext; funext i
    have hi := (hmem3 (Additive.toMul x).1).mp (Additive.toMul x).2 i
    change ((Additive.toMul x).1.down i) ^ 2 = 1
    rcases hi with h | h
    · rw [h]; exact d16_00_sq
    · rw [h]; exact d16_40_sq
  have eQ : D1 2 G hc ≃ Additive (DQuot G hc) :=
    { toFun := QuotientAddGroup.lift (pMulSub 2 (Additive (DQuot G hc))) (AddMonoidHom.id _)
        (by rintro _ ⟨y, rfl⟩; exact h2zero y)
      invFun := QuotientAddGroup.mk' _
      left_inv := fun x => Quotient.inductionOn' x fun _ => rfl
      right_inv := fun _ => rfl }
  have eB : Additive (DQuot G hc) ≃ (Fin m → Bool) :=
    { toFun := fun x i => decide ((Additive.toMul x).1.down i = ⟨4, 0⟩)
      invFun := fun b => Additive.ofMul ⟨⟨fun i => if b i then ⟨4, 0⟩ else ⟨0, 0⟩⟩,
        (hmem3 _).mpr fun i => by cases hbi : b i <;> simp [hbi]⟩
      left_inv := fun x => by
        apply Additive.toMul.injective; apply Subtype.ext; apply ULift.ext; funext i
        rcases (hmem3 (Additive.toMul x).1).mp (Additive.toMul x).2 i with h | h
        · change (if decide ((Additive.toMul x).1.down i = ⟨4, 0⟩) then (⟨4, 0⟩ : D16) else ⟨0, 0⟩) = _
          rw [h, if_neg (by simp only [decide_eq_true_eq]; exact d16_00_ne_40)]
        · change (if decide ((Additive.toMul x).1.down i = ⟨4, 0⟩) then (⟨4, 0⟩ : D16) else ⟨0, 0⟩) = _
          rw [h, if_pos (by simp)]
      right_inv := fun b => funext fun i => by
        change decide ((if b i then (⟨4, 0⟩ : D16) else ⟨0, 0⟩) = ⟨4, 0⟩) = b i
        cases hbi : b i
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          exact d16_00_ne_40
        · simp only [↓reduceIte, decide_true] }
  have hcard1 : Nat.card (D1 2 G hc) = 2 ^ m := by
    rw [Nat.card_congr (eQ.trans eB), Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, Nat.card_fin]
  have hcard2 : Nat.card (D1 2 G hc) = 2 ^ dRank 2 G hc := by
    let b := Module.finBasis (ZMod 2) (D1 2 G hc)
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod 2),
      ZMod.card, Nat.card_fin]
    rfl
  rw [hcard1] at hcard2
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) hcard2.symm

lemma punit_gamma4 : gamma4 PUnit.{u + 1} = ⊥ := by
  rw [eq_bot_iff]; intro x _; exact Subsingleton.elim x 1

def trivialNorm (q : ℕ) :
    Normalization (k := 1 + 2 * q)
      ((List.ofFn fun i : Fin q =>
        comm (FreeGroup.of ⟨1 + 2 * i.val, by omega⟩)
          (FreeGroup.of ⟨2 + 2 * i.val, by omega⟩) ^ (1 : ℤ)).prod) where
  phi := MulEquiv.refl _
  q := q
  nu := 0
  hk := by omega
  naming := Equiv.refl _
  n := 0
  b := fun _ => 0
  c := Fin.elim0
  e := fun _ => 1
  he := fun _ => one_ne_zero
  tail := 1
  hTail := ⟨[], rfl⟩
  hCong := by
    have h0 : ∀ m, (List.ofFn fun _ : Fin m => (1 : FreeGroup (Fin (1 + 2 * q)))).prod = 1 :=
      fun _ => List.prod_eq_one fun _ h => by rcases List.mem_ofFn.mp h with ⟨_, rfl⟩; rfl
    simp [h0, (gamma4 _).one_mem]

private lemma trivialNorm_unitPairs (q : ℕ) : unitPairs 2 (trivialNorm q) = q := by
  have hnd : ¬ ((2 : ℕ) : ℤ) ∣ 1 := by decide
  simp only [unitPairs, trivialNorm, hnd, not_false_eq_true, Finset.filter_true]
  exact Finset.card_fin q

/-! ### Linear-Map Witnesses for `W0.1`, `W1`, `W1.1`, `W3` -/

def diagGamma (n : ℕ) :
    ULift.{u} (Fin n → ZMod 2) →ₗ[ZMod 2]
      (ULift.{v} (Fin n → ZMod 2) →ₗ[ZMod 2] ULift.{w} (Fin n → ZMod 2)) where
  toFun a :=
    { toFun := fun b => ULift.up fun i => a.down i * b.down i
      map_add' := fun x y => ULift.ext (funext fun i => by simp [mul_add])
      map_smul' := fun c x => ULift.ext (funext fun i => by simp [mul_left_comm]) }
  map_add' x y := by ext b i; simp [add_mul]
  map_smul' c x := by ext b i; simp [mul_assoc]

private lemma diagGamma_spanning (n : ℕ) : HasSpanningImage (diagGamma.{u, v, w} n) := by
  rw [HasSpanningImage, eq_top_iff]; intro x _
  refine Submodule.mem_iSup_of_mem (ULift.up fun _ => 1) ⟨ULift.up x.down, ?_⟩
  apply ULift.ext; funext i; simp [diagGamma]

private lemma ulift_fin_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (ULift.{u} (Fin n → ZMod 2)) = n := by
  let e : ULift.{u} (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma diagGamma_wEff (n : ℕ) : wEff 2 (diagGamma.{u, v, w} n) = n := by
  have hker : commonKer (diagGamma.{u, v, w} n) = ⊥ := by
    rw [eq_bot_iff]; intro b hb
    rw [Submodule.mem_bot]; apply ULift.ext; funext i
    have h1 := (Submodule.mem_iInf _).mp hb (ULift.up fun _ => 1)
    have h2 := congrArg (fun z => z.down i) (LinearMap.mem_ker.mp h1)
    simpa [diagGamma] using h2
  rw [wEff, hker]
  exact (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq.trans (ulift_fin_finrank.{v} n)

/-! ### Hypothesis-Satisfiability Witnesses (16 of 16 Compared Theorems) -/

theorem lemma_N0_1_aut_nonvacuous :
    ∃ (k : ℕ) (G : Type u) (_ : Group G) (_ : Finite G)
      (_ : FreeGroup (Fin k) ≃* FreeGroup (Fin k)) (_ : FreeGroup (Fin k)), True :=
  ⟨1, PUnit.{u + 1}, inferInstance, inferInstance, MulEquiv.refl _, 1, trivial⟩

theorem lemma_N0_1_mod_gamma4_nonvacuous :
    ∃ (k : ℕ) (G : Type u) (_ : Group G) (_ : Finite G)
      (_ : gamma4 G = ⊥) (w w' : FreeGroup (Fin k))
      (_ : w * w'⁻¹ ∈ gamma4 (FreeGroup (Fin k))), True :=
  ⟨1, PUnit.{u + 1}, inferInstance, inferInstance, punit_gamma4, 1, 1,
    by simpa using (gamma4 _).one_mem, trivial⟩

theorem lemma_N0_2_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : FreeGroup (Fin k)), True :=
  ⟨1, le_rfl, 1, trivial⟩

theorem lemma_N0_3_invariance_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (m q : ℕ) (_ : 2 * q ≤ m)
      (w₁ : FreeGroup (Fin (m + 1))) (_ : w₁ ∈ gamma2 (FreeGroup (Fin (m + 1))))
      (P : Matrix (Fin m) (Fin m) ℤ) (_ : IsUnit P.det) (e : Fin q → ℤ)
      (_ : P * (Matrix.of fun i j : Fin m => commMat w₁ i.succ j.succ) * Pᵀ =
        altBlockMat m q e), True :=
  ⟨2, ⟨Nat.prime_two⟩, 0, 0, le_rfl, 1, (gamma2 _).one_mem, 1, by simp, Fin.elim0,
    by ext i; exact Fin.elim0 i, trivial⟩

theorem lemma_N0_4_nonvacuous :
    ∃ (G : Type u) (_ : Group G) (_ : gamma4 G = ⊥), True :=
  ⟨PUnit.{u + 1}, inferInstance, punit_gamma4, trivial⟩

theorem lemma_W0_1_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (V₁ : Type u) (W₁ : Type v) (D₁ : Type w)
      (_ : AddCommGroup V₁) (_ : Module (ZMod p) V₁) (_ : Finite V₁)
      (_ : AddCommGroup W₁) (_ : Module (ZMod p) W₁) (_ : Finite W₁)
      (_ : AddCommGroup D₁) (_ : Module (ZMod p) D₁) (_ : Finite D₁)
      (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁))
      (_ : HasSpanningImage Γ) (_ : 1 ≤ Module.finrank (ZMod p) D₁), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 1 → ZMod 2), ULift.{v} (Fin 1 → ZMod 2),
    ULift.{w} (Fin 1 → ZMod 2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    diagGamma 1, diagGamma_spanning 1, by rw [ulift_fin_finrank], trivial⟩

theorem theorem_W0_2_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (G : Type u) (_ : Group G) (_ : Finite G)
      (_ : IsPGroup p G) (hclass : gamma4 G = ⊥) (_ : 1 ≤ dRank p G hclass), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 1 → D16), inferInstance, inferInstance,
    ulift_isPGroup 1, ulift_gamma4 1, by rw [ulift_dRank 1], trivial⟩

theorem corollary_W0_3_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (G : Type u) (_ : Group G) (_ : Finite G)
      (_ : IsPGroup p G) (hclass : gamma4 G = ⊥) (_ : 3 ≤ dRank p G hclass), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 3 → D16), inferInstance, inferInstance,
    ulift_isPGroup 3, ulift_gamma4 3, by rw [ulift_dRank 3], trivial⟩

theorem theorem_W1_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (V₁ : Type u) (W₁ : Type v) (D₁ : Type w)
      (_ : AddCommGroup V₁) (_ : Module (ZMod p) V₁) (_ : Finite V₁)
      (_ : AddCommGroup W₁) (_ : Module (ZMod p) W₁) (_ : Finite W₁)
      (_ : AddCommGroup D₁) (_ : Module (ZMod p) D₁) (_ : Finite D₁)
      (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (_ : HasSpanningImage Γ) (_ : ℕ), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 1 → ZMod 2), ULift.{v} (Fin 1 → ZMod 2),
    ULift.{w} (Fin 1 → ZMod 2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    diagGamma 1, diagGamma_spanning 1, 1, trivial⟩

theorem corollary_W1_1_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (V₁ : Type u) (W₁ : Type v) (D₁ : Type w)
      (_ : AddCommGroup V₁) (_ : Module (ZMod p) V₁) (_ : Finite V₁)
      (_ : AddCommGroup W₁) (_ : Module (ZMod p) W₁) (_ : Finite W₁)
      (_ : AddCommGroup D₁) (_ : Module (ZMod p) D₁) (_ : Finite D₁)
      (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (_ : HasSpanningImage Γ)
      (t : ℕ) (_ : 1 ≤ Module.finrank (ZMod p) D₁) (_ : Module.finrank (ZMod p) D₁ ≤ t), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 1 → ZMod 2), ULift.{v} (Fin 1 → ZMod 2),
    ULift.{w} (Fin 1 → ZMod 2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    diagGamma 1, diagGamma_spanning 1, 1, by rw [ulift_fin_finrank],
    by rw [ulift_fin_finrank], trivial⟩

theorem theorem_W2_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (G : Type u) (_ : Group G) (_ : Finite G)
      (_ : IsPGroup p G) (hclass : gamma4 G = ⊥) (_ : 1 ≤ dRank p G hclass)
      (k : ℕ) (_ : 1 ≤ k) (w : FreeGroup (Fin k)) (N : Normalization w)
      (_ : (p : ℤ) ∣ N.n) (_ : 1 ≤ unitPairs p N), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 1 → D16), inferInstance, inferInstance,
    ulift_isPGroup 1, ulift_gamma4 1, by rw [ulift_dRank 1],
    3, by omega, _, trivialNorm 1, dvd_zero _, by rw [trivialNorm_unitPairs 1], trivial⟩

theorem lemma_W3_0_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod p))
      (_ : ∃ v : Fin n → ZMod p, evalQuad A v ≠ 0), True :=
  ⟨2, ⟨Nat.prime_two⟩, 1, 1, ⟨fun _ => 1, by decide⟩, trivial⟩

theorem theorem_W3_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (V₁ : Type u) (W₁ : Type v) (D₁ : Type w)
      (_ : AddCommGroup V₁) (_ : Module (ZMod p) V₁) (_ : Finite V₁)
      (_ : AddCommGroup W₁) (_ : Module (ZMod p) W₁) (_ : Finite W₁)
      (_ : AddCommGroup D₁) (_ : Module (ZMod p) D₁) (_ : Finite D₁)
      (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (_ : HasSpanningImage Γ)
      (_ : 2 ≤ Module.finrank (ZMod p) D₁) (_ : 2 ≤ wEff p Γ)
      (t : ℕ) (_ : 1 ≤ t), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 2 → ZMod 2), ULift.{v} (Fin 2 → ZMod 2),
    ULift.{w} (Fin 2 → ZMod 2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    diagGamma 2, diagGamma_spanning 2, by rw [ulift_fin_finrank],
    by rw [diagGamma_wEff], 1, le_rfl, trivial⟩

theorem theorem_W3_sharp_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r t : ℕ) (_ : 2 ≤ r) (_ : 1 ≤ t), True :=
  ⟨2, ⟨Nat.prime_two⟩, 2, 1, le_rfl, le_rfl, trivial⟩

theorem theorem_T2_cor_W2_1_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (G : Type u) (_ : Group G) (_ : Finite G)
      (_ : IsPGroup p G) (hclass : gamma4 G = ⊥) (_ : 1 ≤ dRank p G hclass)
      (k : ℕ) (_ : 1 ≤ k) (w : FreeGroup (Fin k))
      (_ : ∃ N : Normalization w, dRank p G hclass ≤ unitPairs p N), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 1 → D16), inferInstance, inferInstance,
    ulift_isPGroup 1, ulift_gamma4 1, by rw [ulift_dRank 1],
    3, by omega, _, ⟨trivialNorm 1, by rw [ulift_dRank 1, trivialNorm_unitPairs 1]⟩, trivial⟩

theorem theorem_T1_cor_W3_1_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (G : Type u) (_ : Group G) (_ : Finite G)
      (_ : IsPGroup p G) (hclass : gamma4 G = ⊥) (_ : 3 ≤ dRank p G hclass)
      (k : ℕ) (_ : 1 ≤ k) (w : FreeGroup (Fin k))
      (_ : ∃ N : Normalization w, dRank p G hclass - 1 ≤ unitPairs p N), True :=
  ⟨2, ⟨Nat.prime_two⟩, ULift.{u} (Fin 3 → D16), inferInstance, inferInstance,
    ulift_isPGroup 3, ulift_gamma4 3, by rw [ulift_dRank 3],
    5, by omega, _, ⟨trivialNorm 2, by rw [ulift_dRank 3, trivialNorm_unitPairs 2]⟩, trivial⟩

/-! ### Definition Tests (Affirmative and Negative for All 36 `def`/`structure` Declarations) -/

-- 1. comm
theorem sanity_pos_comm : comm (⟨1, 0⟩ : D16) ⟨0, 1⟩ = ⟨6, 0⟩ := by decide
theorem sanity_neg_comm : comm (⟨1, 0⟩ : D16) ⟨0, 1⟩ ≠ 1 := by decide

-- 2. comm3
theorem sanity_pos_comm3 : comm3 (⟨1, 0⟩ : D16) ⟨0, 1⟩ ⟨0, 1⟩ = ⟨4, 0⟩ := by decide
theorem sanity_neg_comm3 : comm3 (⟨1, 0⟩ : D16) ⟨0, 1⟩ ⟨0, 1⟩ ≠ 1 := by decide

-- 3. commSub
theorem sanity_pos_commSub : (⟨6, 0⟩ : D16) ∈ commSub (⊤ : Subgroup D16) ⊤ :=
  (d16_mem_gamma2 _).mpr (by decide)
theorem sanity_neg_commSub : ¬ ((⟨1, 0⟩ : D16) ∈ commSub (⊤ : Subgroup D16) ⊤) := by
  rw [show commSub (⊤ : Subgroup D16) ⊤ = gamma2 D16 from rfl, d16_mem_gamma2]; decide

-- 4. commElemSub
theorem sanity_pos_commElemSub : (⟨4, 0⟩ : D16) ∈ commElemSub (gamma2 D16) ⟨0, 1⟩ := by
  have hc : comm (⟨6, 0⟩ : D16) ⟨0, 1⟩ ∈ commElemSub (gamma2 D16) ⟨0, 1⟩ :=
    Subgroup.subset_closure ⟨⟨6, 0⟩, (d16_mem_gamma2 _).mpr (by decide), rfl⟩
  have heq : comm (⟨6, 0⟩ : D16) ⟨0, 1⟩ = ⟨4, 0⟩ := by decide
  rwa [heq] at hc
theorem sanity_neg_commElemSub : ¬ ((⟨4, 0⟩ : D16) ∈ commElemSub (gamma2 D16) 1) := by
  have hle : commElemSub (gamma2 D16) 1 ≤ ⊥ := by
    rw [commElemSub, Subgroup.closure_le]
    rintro _ ⟨a, -, rfl⟩; simp [comm]
  intro h; have := hle h; rw [Subgroup.mem_bot] at this; revert this; decide

-- 5. gamma2
theorem sanity_pos_gamma2 : (⟨2, 0⟩ : D16) ∈ gamma2 D16 := (d16_mem_gamma2 _).mpr (by decide)
theorem sanity_neg_gamma2 : ¬ ((⟨0, 1⟩ : D16) ∈ gamma2 D16) := by
  rw [d16_mem_gamma2]; decide

-- 6. gamma3
theorem sanity_pos_gamma3 : (⟨4, 0⟩ : D16) ∈ gamma3 D16 := (d16_mem_gamma3 _).mpr (Or.inr rfl)
theorem sanity_neg_gamma3 : ¬ ((⟨2, 0⟩ : D16) ∈ gamma3 D16) := by
  rw [d16_mem_gamma3]; decide

-- 7. gamma4
theorem sanity_pos_gamma4 : gamma4 D16 = ⊥ := d16_gamma4
theorem sanity_neg_gamma4 : ¬ ((⟨4, 0⟩ : D16) ∈ gamma4 D16) := by
  rw [d16_gamma4, Subgroup.mem_bot]; decide

-- 8. mulNatHom
theorem sanity_pos_mulNatHom : mulNatHom 2 (ZMod 4) 1 = 2 := by decide
theorem sanity_neg_mulNatHom : mulNatHom 2 (ZMod 4) 1 ≠ 0 := by decide

-- 9. pMulSub
theorem sanity_pos_pMulSub : (2 : ZMod 4) ∈ pMulSub 2 (ZMod 4) := ⟨1, by decide⟩
theorem sanity_neg_pMulSub : ¬ ((1 : ZMod 4) ∈ pMulSub 2 (ZMod 4)) := by
  rintro ⟨x, hx⟩; revert x hx; decide

-- 10. pTorsSub
theorem sanity_pos_pTorsSub : (2 : ZMod 4) ∈ pTorsSub 2 (ZMod 4) := by
  change (2 : ℕ) • (2 : ZMod 4) = 0; decide
theorem sanity_neg_pTorsSub : ¬ ((1 : ZMod 4) ∈ pTorsSub 2 (ZMod 4)) := by
  change ¬ ((2 : ℕ) • (1 : ZMod 4) = 0); decide

-- 11. ModP
theorem sanity_pos_ModP : Nat.card (ModP 2 (ZMod 4)) = 2 := by
  let e : ModP 2 (ZMod 4) ≃ ZMod 2 :=
    { toFun := QuotientAddGroup.lift (pMulSub 2 (ZMod 4)) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
        (by rintro _ ⟨y, rfl⟩; revert y; decide)
      invFun := fun x => QuotientAddGroup.mk (x.val : ZMod 4)
      left_inv := fun q => Quotient.inductionOn' q fun x => by
        change QuotientAddGroup.mk ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x).val : ZMod 4) =
          QuotientAddGroup.mk x
        rw [QuotientAddGroup.eq]
        fin_cases x
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
      right_inv := fun x => by fin_cases x <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
theorem sanity_neg_ModP : Nat.card (ModP 2 (ZMod 4)) ≠ 4 := by
  rw [sanity_pos_ModP]; decide

-- 12. WQuot
theorem sanity_pos_WQuot : Nat.card (WQuot PUnit.{1}) = 1 := by
  haveI : Subsingleton (WQuot PUnit.{1}) :=
    ⟨fun x y => Quotient.inductionOn₂' x y fun a b => by
      congr 1; apply Subtype.ext; rfl⟩
  exact Nat.card_unique
theorem sanity_neg_WQuot : Nat.card (WQuot D16) ≠ 1 := by
  intro h
  have hs : Subsingleton (WQuot D16) := (Nat.card_eq_one_iff_unique.mp h).1
  let a : gamma2 D16 := ⟨⟨2, 0⟩, (d16_mem_gamma2 _).mpr (by decide)⟩
  have heq : (QuotientGroup.mk a : WQuot D16) = 1 := hs.elim _ _
  have hm : (⟨2, 0⟩ : D16) ∈ gamma3 D16 := (QuotientGroup.eq_one_iff a).mp heq
  exact sanity_neg_gamma3 hm

-- 13. DQuot
theorem sanity_pos_DQuot : Nat.card (DQuot D16 d16_gamma4) = 2 := by
  let e : DQuot D16 d16_gamma4 ≃ Bool :=
    { toFun := fun d => decide (d.1 = ⟨4, 0⟩)
      invFun := fun b => if b then ⟨⟨4, 0⟩, (d16_mem_gamma3 _).mpr (Or.inr rfl)⟩
        else ⟨⟨0, 0⟩, (d16_mem_gamma3 _).mpr (Or.inl rfl)⟩
      left_inv := fun d => by
        apply Subtype.ext
        rcases (d16_mem_gamma3 d.1).mp d.2 with h | h <;> simp [h] <;> decide
      right_inv := fun b => by cases b <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
theorem sanity_neg_DQuot : Nat.card (DQuot D16 d16_gamma4) ≠ 1 := by
  rw [sanity_pos_DQuot]; decide

-- 14. dRank
theorem sanity_pos_dRank : dRank 2 (ULift.{0} (Fin 1 → D16)) (ulift_gamma4 1) = 1 := ulift_dRank 1
theorem sanity_neg_dRank : dRank 2 (ULift.{0} (Fin 1 → D16)) (ulift_gamma4 1) ≠ 0 := by
  rw [ulift_dRank 1]; decide

private lemma zmod2_two_nsmul (z : ZMod 2) : 2 • z = 0 := by revert z; decide
private lemma zmod4_two_smul (z t : ZMod 4) (h1 : t = 2 • z) : t = 0 ∨ t = 2 := by
  revert z t h1; decide

-- 15. vRank
theorem sanity_pos_vRank : vRank 2 (Multiplicative (ZMod 2)) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : Nat.card (V1 2 (Multiplicative (ZMod 2))) = 2 := by
    let f : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) := MonoidHom.id _
    let e : V1 2 (Multiplicative (ZMod 2)) ≃ ZMod 2 :=
      { toFun := QuotientAddGroup.lift (pMulSub 2 _)
          { toFun := fun v => Multiplicative.toAdd (Abelianization.lift f (Additive.toMul v))
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
          (by
            rintro _ ⟨y, rfl⟩
            change Multiplicative.toAdd (Abelianization.lift f (Additive.toMul (2 • y))) = 0
            rw [toMul_nsmul, map_pow, toAdd_pow]
            exact zmod2_two_nsmul _)
        invFun := fun x => QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (Multiplicative.ofAdd x)))
        left_inv := fun q => Quotient.inductionOn' q fun y => by
          rcases QuotientGroup.mk_surjective (Additive.toMul y) with ⟨g, hg⟩
          have hy : y = Additive.ofMul (Abelianization.of g) := by
            apply Additive.toMul.injective; exact hg.symm
          subst hy
          change QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (Multiplicative.ofAdd
            (Multiplicative.toAdd (Abelianization.lift f (Abelianization.of g)))))) =
            QuotientAddGroup.mk (Additive.ofMul (Abelianization.of g))
          simp [Abelianization.lift_of, f]
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  haveI : Finite (Abelianization (Multiplicative (ZMod 2))) := Quotient.finite _
  haveI : Finite (VQuot (Multiplicative (ZMod 2))) := Finite.of_equiv _ Additive.ofMul
  haveI : Finite (V1 2 (Multiplicative (ZMod 2))) := Quotient.finite _
  haveI : Module.Finite (ZMod 2) (V1 2 (Multiplicative (ZMod 2))) := Module.Finite.of_finite
  have h2 : Nat.card (V1 2 (Multiplicative (ZMod 2))) = 2 ^ vRank 2 (Multiplicative (ZMod 2)) := by
    let b := Module.finBasis (ZMod 2) (V1 2 (Multiplicative (ZMod 2)))
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod 2),
      ZMod.card, Nat.card_fin]; rfl
  rw [h1] at h2
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) (by simpa using h2.symm)
theorem sanity_neg_vRank : vRank 2 (Multiplicative (ZMod 2)) ≠ 0 := by
  rw [sanity_pos_vRank]; decide

-- 16. s2Rank
theorem sanity_pos_s2Rank : s2Rank (Multiplicative (ZMod 4)) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := Multiplicative (ZMod 4)
  let S : AddSubgroup (VQuot G) := pMulSub 2 (VQuot G) ⊓ pTorsSub 2 (VQuot G)
  letI : Module (ZMod 2) S := AddCommGroup.zmodModule fun x => Subtype.ext x.2.2
  let ab : VQuot G ≃+ ZMod 4 :=
    { toFun := fun v => Multiplicative.toAdd (Abelianization.lift (MonoidHom.id G) (Additive.toMul v))
      invFun := fun x => Additive.ofMul (Abelianization.of (Multiplicative.ofAdd x))
      left_inv := fun v => by
        rcases QuotientGroup.mk_surjective (Additive.toMul v) with ⟨g, hg⟩
        have hv : v = Additive.ofMul (Abelianization.of g) := by
          apply Additive.toMul.injective; exact hg.symm
        subst hv
        apply Additive.toMul.injective
        change Abelianization.of (Multiplicative.ofAdd (Multiplicative.toAdd
          (Abelianization.lift (MonoidHom.id G) (Abelianization.of g)))) = Abelianization.of g
        simp [Abelianization.lift_of]
      right_inv := fun _ => rfl
      map_add' := fun x y => by
        change Multiplicative.toAdd (Abelianization.lift (MonoidHom.id G) (Additive.toMul (x + y))) = _
        rw [toMul_add, map_mul, toAdd_mul] }
  let e : S ≃ Bool :=
    { toFun := fun x => decide (ab x.1 = 2)
      invFun := fun b => if b then
          ⟨ab.symm 2,
            ⟨ab.symm 1, by
              change 2 • ab.symm 1 = ab.symm 2
              rw [← map_nsmul]; exact congrArg ab.symm (by decide : 2 • (1 : ZMod 4) = 2)⟩,
            by
              change 2 • ab.symm 2 = 0
              rw [← map_nsmul]; exact (congrArg ab.symm (by decide : 2 • (2 : ZMod 4) = 0)).trans (map_zero ab.symm)⟩
        else 0
      left_inv := fun x => by
        apply Subtype.ext; apply ab.injective
        rcases x.2.1 with ⟨y, hy⟩
        have h1 : ab x.1 = 2 • ab y := by rw [← hy]; exact map_nsmul ab 2 y
        have hc : ab x.1 = 0 ∨ ab x.1 = 2 := zmod4_two_smul (ab y) (ab x.1) h1
        rcases hc with h | h
        · simp only [h, show (0 : ZMod 4) ≠ 2 by decide, decide_false, Bool.false_eq_true,
            ↓reduceIte, ZeroMemClass.coe_zero, map_zero]
        · simp only [h, decide_true, ↓reduceIte, AddEquiv.apply_symm_apply]
      right_inv := fun b => by
        cases b
        · simp [show (0 : ZMod 4) ≠ 2 by decide]
        · simp }
  have h1 : Nat.card S = 2 := by rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  haveI : Finite (Abelianization G) := Quotient.finite _
  haveI : Finite (VQuot G) := Finite.of_equiv _ Additive.ofMul
  haveI : Module.Finite (ZMod 2) S := Module.Finite.of_finite
  have h2 : Nat.card S = 2 ^ s2Rank G := by
    let b := Module.finBasis (ZMod 2) S
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod 2),
      ZMod.card, Nat.card_fin]; rfl
  rw [h1] at h2
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) (by simpa using h2.symm)
theorem sanity_neg_s2Rank : s2Rank (Multiplicative (ZMod 4)) ≠ 0 := by
  rw [sanity_pos_s2Rank]; decide

-- 17. gamma1Map
theorem sanity_pos_gamma1Map : gamma1Map 2 PUnit.{1} punit_gamma4 = 0 := by
  haveI : Subsingleton (D1 2 PUnit.{1} punit_gamma4) :=
    ⟨fun x y => Quotient.inductionOn₂' x y fun a b => by
      congr 1; apply Additive.toMul.injective; apply Subtype.ext; rfl⟩
  ext v w; exact Subsingleton.elim _ _
theorem sanity_neg_gamma1Map : gamma1Map 2 D16 d16_gamma4 ≠ 0 := by
  intro h
  let v : V1 2 D16 := QuotientAddGroup.mk (Additive.ofMul (Abelianization.of ⟨0, 1⟩))
  let a : gamma2 D16 := ⟨⟨6, 0⟩, (d16_mem_gamma2 _).mpr (by decide)⟩
  let w : W1 2 D16 := QuotientAddGroup.mk (Additive.ofMul (QuotientGroup.mk a : WQuot D16))
  have hv : gamma1Map 2 D16 d16_gamma4 v w = 0 := by rw [h]; rfl
  have hm := (QuotientAddGroup.eq_zero_iff _).mp hv
  rcases hm with ⟨y, hy⟩
  have hy' : comm (⟨6, 0⟩ : D16) ⟨0, 1⟩ = (Additive.toMul y).1 ^ 2 := by
    have := congrArg (fun z => (Additive.toMul z).1) hy
    exact this.symm
  have h4 : comm (⟨6, 0⟩ : D16) ⟨0, 1⟩ = ⟨4, 0⟩ := by decide
  rw [h4] at hy'
  rcases (d16_mem_gamma3 (Additive.toMul y).1).mp (Additive.toMul y).2 with h0 | h4'
  · rw [h0, d16_00_sq] at hy'; exact d16_00_ne_40 hy'.symm
  · rw [h4', d16_40_sq] at hy'; exact d16_00_ne_40 hy'.symm

-- 18. evalWord
theorem sanity_pos_evalWord : evalWord (FreeGroup.of (0 : Fin 1)) (fun _ => (⟨1, 0⟩ : D16)) = ⟨1, 0⟩ := rfl
theorem sanity_neg_evalWord : evalWord (FreeGroup.of (0 : Fin 1)) (fun _ => (⟨1, 0⟩ : D16)) ≠ 1 := by decide

-- 19. idFibreCard
theorem sanity_pos_idFibreCard : idFibreCard (G := D16) (1 : FreeGroup (Fin 1)) = 16 := by
  unfold idFibreCard
  have hall : ∀ a : Fin 1 → D16, evalWord (1 : FreeGroup (Fin 1)) a = 1 := fun _ => rfl
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card]; decide
theorem sanity_neg_idFibreCard : idFibreCard (G := D16) (FreeGroup.of (0 : Fin 1)) ≠ 16 := by
  unfold idFibreCard
  have h1 : Nat.card {a : Fin 1 → D16 // evalWord (FreeGroup.of 0) a = 1} = 1 := by
    haveI : Unique {a : Fin 1 → D16 // evalWord (FreeGroup.of 0) a = 1} :=
      ⟨⟨⟨fun _ => 1, rfl⟩⟩, fun a => Subtype.ext (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simpa [evalWord, FreeGroup.lift_apply_of] using a.2)⟩
    exact Nat.card_unique
  rw [h1]; decide

-- 20. Heis3
theorem sanity_pos_Heis3 : (⟨1, 0, 0⟩ : Heis3) * ⟨0, 1, 0⟩ = ⟨1, 1, 1⟩ := rfl
theorem sanity_neg_Heis3 : (⟨1, 0, 0⟩ : Heis3) * ⟨0, 1, 0⟩ ≠ ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by
  intro h; have := congrArg Heis3.z h; change (1 : ℤ) = 0 at this; norm_num at this

-- 21. commMat
theorem sanity_pos_commMat :
    commMat (comm (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2))) 0 1 = 1 := rfl
theorem sanity_neg_commMat :
    commMat (comm (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2))) 0 0 ≠ 1 := by decide

-- 22. altBlockMat
theorem sanity_pos_altBlockMat : altBlockMat 2 1 (fun _ => 3) 0 1 = 3 := by decide
theorem sanity_neg_altBlockMat : altBlockMat 2 1 (fun _ => 3) 1 0 ≠ 3 := by decide

-- 23. IsTripleCommProd
theorem sanity_pos_IsTripleCommProd : IsTripleCommProd (1 : FreeGroup (Fin 1)) := ⟨[], rfl⟩
theorem sanity_neg_IsTripleCommProd : ¬ IsTripleCommProd (FreeGroup.of (0 : Fin 1)) := by
  rintro ⟨fs, hfs⟩
  have hmem : FreeGroup.of (0 : Fin 1) ∈ gamma3 (FreeGroup (Fin 1)) := by
    rw [hfs]
    clear hfs
    induction fs with
    | nil => exact (gamma3 _).one_mem
    | cons p fs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (gamma3 _).mul_mem ((gamma3 _).zpow_mem
        (Subgroup.subset_closure ⟨comm _ _,
          Subgroup.subset_closure ⟨_, Subgroup.mem_top _, _, Subgroup.mem_top _, rfl⟩,
          _, Subgroup.mem_top _, rfl⟩) _) ih
  have h1 : (FreeGroup.lift (fun _ : Fin 1 => (⟨0, 1⟩ : D16)) (FreeGroup.of 0)) ∈ gamma3 D16 :=
    map_commSub_le (FreeGroup.lift _)
      (fun a ha => map_commSub_le (FreeGroup.lift _) (fun _ _ => Subgroup.mem_top _) (fun _ _ => Subgroup.mem_top _) ha)
      (fun _ _ => Subgroup.mem_top _) hmem
  have h2 := (d16_mem_gamma3 _).mp (by simpa using h1)
  rcases h2 with h | h <;> cases h

-- 24. Normalization
theorem sanity_pos_Normalization :
    Nonempty (Normalization (1 : FreeGroup (Fin 1))) := ⟨trivialNorm 0⟩
theorem sanity_neg_Normalization :
    ¬ ∃ N : Normalization (1 : FreeGroup (Fin 1)), 1 ≤ N.q := by
  rintro ⟨N, hq⟩; have := N.hk; omega

-- 25. unitPairs
theorem sanity_pos_unitPairs : unitPairs 2 (trivialNorm 2) = 2 := trivialNorm_unitPairs 2
theorem sanity_neg_unitPairs : unitPairs 2 (trivialNorm 2) ≠ 1 := by
  rw [trivialNorm_unitPairs 2]; decide

-- 26. HasSpanningImage
theorem sanity_pos_HasSpanningImage : HasSpanningImage (diagGamma.{0, 0, 0} 1) :=
  diagGamma_spanning 1
theorem sanity_neg_HasSpanningImage :
    ¬ HasSpanningImage (0 : ULift.{0} (Fin 1 → ZMod 2) →ₗ[ZMod 2]
      (ULift.{0} (Fin 1 → ZMod 2) →ₗ[ZMod 2] ULift.{0} (Fin 1 → ZMod 2))) := by
  intro h
  have hm : ULift.up (fun _ : Fin 1 => (1 : ZMod 2)) ∈
      ⨆ v : ULift.{0} (Fin 1 → ZMod 2), LinearMap.range
        ((0 : ULift.{0} (Fin 1 → ZMod 2) →ₗ[ZMod 2]
          (ULift.{0} (Fin 1 → ZMod 2) →ₗ[ZMod 2] ULift.{0} (Fin 1 → ZMod 2))) v) :=
    h ▸ Submodule.mem_top
  simp at hm
  have h0 := congrArg (fun z => z.down 0) hm
  exact one_ne_zero h0

-- 27. commonKer
theorem sanity_pos_commonKer : commonKer (diagGamma.{0, 0, 0} 1) = ⊥ := by
  rw [eq_bot_iff]; intro b hb; rw [Submodule.mem_bot]
  apply ULift.ext; funext i
  have h1 := congrArg (fun z => z.down i) (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hb (ULift.up fun _ => 1)))
  simpa [diagGamma] using h1
theorem sanity_neg_commonKer :
    ¬ (ULift.up (fun _ : Fin 1 => (1 : ZMod 2)) ∈ commonKer (diagGamma.{0, 0, 0} 1)) := by
  rw [sanity_pos_commonKer, Submodule.mem_bot]; intro h
  have := congrArg (fun z => z.down 0) h; revert this; decide

-- 28. wEff
theorem sanity_pos_wEff : wEff 2 (diagGamma.{0, 0, 0} 2) = 2 := diagGamma_wEff 2
theorem sanity_neg_wEff : wEff 2 (diagGamma.{0, 0, 0} 2) ≠ 1 := by
  rw [diagGamma_wEff 2]; decide

-- 29. hCodim
theorem sanity_pos_hCodim : hCodim 2 (diagGamma.{0, 0, 0} 1) = 1 := by
  have hk : LinearMap.ker (diagGamma.{0, 0, 0} 1) = ⊥ := by
    rw [eq_bot_iff]; intro a ha; rw [Submodule.mem_bot]
    apply ULift.ext; funext i
    have h1 := congrArg (fun z => z.down i) (LinearMap.congr_fun (LinearMap.mem_ker.mp ha) (ULift.up fun _ => 1))
    simpa [diagGamma] using h1
  rw [hCodim, hk]
  exact (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq.trans (ulift_fin_finrank 1)
theorem sanity_neg_hCodim : hCodim 2 (diagGamma.{0, 0, 0} 1) ≠ 0 := by
  rw [sanity_pos_hCodim]; decide

-- 30. maxRank
theorem sanity_pos_maxRank : maxRank 2 (diagGamma.{0, 0, 0} 1) = 1 := by
  have h1 : Module.finrank (ZMod 2) (LinearMap.range (diagGamma.{0, 0, 0} 1 (ULift.up fun _ => 1))) = 1 := by
    have hr : LinearMap.range (diagGamma.{0, 0, 0} 1 (ULift.up fun _ => 1)) = ⊤ := by
      rw [eq_top_iff]; intro x _; refine ⟨ULift.up x.down, ?_⟩
      apply ULift.ext; funext i; simp [diagGamma]
    rw [hr, finrank_top, ulift_fin_finrank]
  haveI : Module.Finite (ZMod 2) (ULift.{0} (Fin 1 → ZMod 2)) := Module.Finite.of_finite
  apply le_antisymm
  · refine csSup_le ⟨1, ULift.up fun _ => 1, h1⟩ ?_
    rintro _ ⟨v, rfl⟩
    exact (Submodule.finrank_le _).trans (by rw [ulift_fin_finrank])
  · refine le_csSup ⟨1, ?_⟩ ⟨ULift.up fun _ => 1, h1⟩
    rintro _ ⟨v, rfl⟩
    exact (Submodule.finrank_le _).trans (by rw [ulift_fin_finrank])
theorem sanity_neg_maxRank : maxRank 2 (diagGamma.{0, 0, 0} 1) ≠ 0 := by
  rw [sanity_pos_maxRank]; decide

-- 31. rho
theorem sanity_pos_rho : rho 2 (diagGamma.{0, 0, 0} 1) 1 = 1 / 2 := by
  unfold rho
  have hnum : Nat.card {u : Fin 1 → ULift.{0} (Fin 1 → ZMod 2) //
      (⨆ i : Fin 1, LinearMap.range (diagGamma.{0, 0, 0} 1 (u i))) = ⊤} = 1 := by
    have huniq : ∀ u : Fin 1 → ULift.{0} (Fin 1 → ZMod 2),
        (⨆ i : Fin 1, LinearMap.range (diagGamma.{0, 0, 0} 1 (u i))) = ⊤ →
        u = fun _ => ULift.up fun _ => 1 := by
      intro u hu
      funext i; apply ULift.ext; funext j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      by_contra h0
      have hz : (u 0).down 0 = 0 := by
        generalize hx : (u 0).down 0 = x at h0 ⊢
        fin_cases x
        · rfl
        · exact absurd rfl h0
      have hmem : ULift.up (fun _ : Fin 1 => (1 : ZMod 2)) ∈
          ⨆ i : Fin 1, LinearMap.range (diagGamma.{0, 0, 0} 1 (u i)) := by
        rw [hu]; exact Submodule.mem_top
      have hm : ULift.up (fun _ : Fin 1 => (1 : ZMod 2)) ∈
          LinearMap.range (diagGamma.{0, 0, 0} 1 (u 0)) := by
        simpa [iSup_unique] using hmem
      rcases hm with ⟨b, hb⟩
      have := congrArg (fun z => z.down 0) hb
      simp [diagGamma, hz] at this
    have hex : (⨆ i : Fin 1, LinearMap.range (diagGamma.{0, 0, 0} 1 (ULift.up fun _ => 1))) = ⊤ := by
      rw [eq_top_iff]; intro x _; refine Submodule.mem_iSup_of_mem (0 : Fin 1) ⟨ULift.up x.down, ?_⟩
      apply ULift.ext; funext i; simp [diagGamma]
    haveI : Unique {u : Fin 1 → ULift.{0} (Fin 1 → ZMod 2) //
        (⨆ i : Fin 1, LinearMap.range (diagGamma.{0, 0, 0} 1 (u i))) = ⊤} :=
      ⟨⟨⟨fun _ => ULift.up fun _ => 1, hex⟩⟩, fun u => Subtype.ext (huniq u.1 u.2)⟩
    exact Nat.card_unique
  have hden : Nat.card (Fin 1 → ULift.{0} (Fin 1 → ZMod 2)) = 2 := by
    rw [Nat.card_fun, Nat.card_congr Equiv.ulift, Nat.card_fun,
      Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]
    simp only [Nat.card_fin]; norm_num
  rw [hnum, hden]; norm_num
theorem sanity_neg_rho : rho 2 (diagGamma.{0, 0, 0} 1) 1 ≠ 0 := by
  rw [sanity_pos_rho]; norm_num

-- 32. rhoG
theorem sanity_pos_rhoG : rhoG PUnit.{1} 1 = 1 := by
  unfold rhoG
  have hall : ∀ u : Fin 1 → PUnit.{1}, (⨆ i : Fin 1, commElemSub (gamma2 PUnit.{1}) (u i)) = gamma3 PUnit.{1} :=
    fun _ => Subsingleton.elim _ _
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_unique]; norm_num
theorem sanity_neg_rhoG : rhoG D16 0 ≠ 1 := by
  unfold rhoG
  have he : IsEmpty {u : Fin 0 → D16 // (⨆ i : Fin 0, commElemSub (gamma2 D16) (u i)) = gamma3 D16} :=
    ⟨fun ⟨_, h⟩ => by
      simp only [iSup_of_empty] at h
      have hm : (⟨4, 0⟩ : D16) ∈ (⊥ : Subgroup D16) := h ▸ (d16_mem_gamma3 _).mpr (Or.inr rfl)
      rw [Subgroup.mem_bot] at hm; revert hm; decide⟩
  rw [Nat.card_of_isEmpty]; norm_num

-- 33. tMin
theorem sanity_pos_tMin : tMin 2 (diagGamma.{0, 0, 0} 1) = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨le_rfl, by rw [sanity_pos_rho]; norm_num⟩
  · exact le_csInf ⟨1, le_rfl, by rw [sanity_pos_rho]; norm_num⟩ (fun _ h => h.1)
theorem sanity_neg_tMin : tMin 2 (diagGamma.{0, 0, 0} 1) ≠ 0 := by
  rw [sanity_pos_tMin]; decide

-- 34. P_prob
theorem sanity_pos_P_prob : P_prob 2 2 2 = 3 / 8 := by
  simp [P_prob, Finset.prod_range_succ]; norm_num
theorem sanity_neg_P_prob : P_prob 2 3 2 ≠ 1 := by
  simp [P_prob]

-- 35. Q_prob
theorem sanity_pos_Q_prob : Q_prob 2 3 2 = 9 / 32 := by
  simp [Q_prob, P_prob, Finset.prod_range_succ]; norm_num
theorem sanity_neg_Q_prob : Q_prob 2 3 1 ≠ 1 := by
  simp [Q_prob, P_prob]

-- 36. evalQuad
theorem sanity_pos_evalQuad : evalQuad (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (fun _ => 1) = 0 := by decide
theorem sanity_neg_evalQuad : evalQuad (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (fun _ => 1) ≠ 0 := by decide

end AmitWallAMultiletter.Sanity
